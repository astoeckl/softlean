import SoftLean.Ledger.Impl
import SoftLean.Ledger.Theory
/-!
# Ledger core – correctness proof (NOT trusted, checked by the kernel)
-/
namespace SoftLean.Ledger

theorem foldl_applyPosting (ps : List Posting) (m : Std.HashMap Account Int) (a : Account) :
    (ps.foldl applyPosting m).getD a 0 = m.getD a 0 + sumFor ps a := by
  induction ps generalizing m with
  | nil => simp [sumFor]
  | cons p ps ih =>
    rw [List.foldl_cons, ih, sumFor_cons]
    by_cases h : p.account = a
    · simp [applyPosting, h]; omega
    · simp [applyPosting, Std.HashMap.getD_insert, h]

theorem floorOk_iff (C : Chart) (a : Account) (v : Int) :
    floorOk C a v = true ↔ ∀ m, C.floor a = some m → m ≤ v := by
  unfold floorOk
  split <;> simp_all

/-- The implementation's check (touched accounts only) is equivalent to
admissibility in the specification (all accounts), provided the state matches
the journal and the floors have held so far. -/
theorem check_iff (C : Chart) (s : State) (j : Journal) (t : Txn)
    (hbal : ∀ a, balance s a = balanceOf j a) (hfl : FloorsOk C (balanceOf j)) :
    check C s t = true ↔ Admissible C j t := by
  have hnew : ∀ a, (t.postings.foldl applyPosting s.balances).getD a 0
      = balanceOf j a + t.delta a := by
    intro a
    rw [foldl_applyPosting, ← hbal a]
    rfl
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, floorOk_iff, hnew]
  constructor
  · intro ⟨htot, hall⟩
    refine ⟨htot, fun p hp => (hall p hp).1, ?_⟩
    intro a ha m hm
    show m ≤ balanceOf j a + t.delta a
    by_cases hex : ∃ p ∈ t.postings, p.account = a
    · obtain ⟨p, hp, rfl⟩ := hex
      exact (hall p hp).2 m hm
    · have hz : t.delta a = 0 :=
        sumFor_eq_zero _ _ (fun p hp e => hex ⟨p, hp, e⟩)
      rw [hz, Int.add_zero]
      exact hfl a ha m hm
  · intro ⟨hb, hk, hf⟩
    exact ⟨hb, fun p hp => ⟨hk p hp, fun m hm => hf _ (hk p hp) m hm⟩⟩

theorem mark_contains (h : Std.HashSet Nat) (ref : Option Nat) (i : Nat) :
    (mark h ref).contains i = true ↔ (ref = some i ∨ h.contains i = true) := by
  cases ref with
  | none => simp [mark]
  | some k => simp [mark, Std.HashSet.contains_insert]

/-- Invariant relating the implementation's state to the specification's journal. -/
structure Inv (C : Chart) (s : State) (j : Journal) : Prop where
  bal : ∀ a, balance s a = balanceOf j a
  floors : FloorsOk C (balanceOf j)
  journal : s.journal.toList = j
  reversed : ∀ i, s.reversed.contains i = true ↔ ∃ e ∈ j, e.reversalOf = some i

theorem tryTxn_some {C : Chart} {s : State} {j : Journal} {t : Txn} (h : Inv C s j)
    (ha : Admissible C j t) (ref : Option Nat) :
    ∃ s', tryTxn C s t ref = .ok s' ∧ Inv C s' (j ++ [⟨t, ref⟩]) := by
  have hc : check C s t = true := (check_iff C s j t h.bal h.floors).mpr ha
  refine ⟨{ balances := t.postings.foldl applyPosting s.balances
            journal := s.journal.push ⟨t, ref⟩
            reversed := mark s.reversed ref }, by simp [tryTxn, hc], ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    rw [balanceOf_append, ← h.bal a]
    simp [balance, foldl_applyPosting, Txn.delta]
  · intro a hmem m hm
    rw [balanceOf_append]
    exact ha.floors a hmem m hm
  · simp [h.journal]
  · intro i
    rw [mark_contains, h.reversed i]
    constructor
    · rintro (hv | ⟨e, he, hs⟩)
      · exact ⟨⟨t, ref⟩, by simp, hv⟩
      · exact ⟨e, by simp [he], hs⟩
    · rintro ⟨e, he, hs⟩
      rcases List.mem_append.mp he with he | he
      · exact Or.inr ⟨e, he, hs⟩
      · have hee : e = ⟨t, ref⟩ := by simpa using he
        subst hee
        exact Or.inl hs

theorem tryTxn_adm {C : Chart} {s s' : State} {j : Journal} {t : Txn} {ref : Option Nat}
    (h : Inv C s j) (hp : tryTxn C s t ref = .ok s') : Admissible C j t := by
  unfold tryTxn at hp
  split at hp
  · rename_i hc
    exact (check_iff C s j t h.bal h.floors).mp hc
  · cases hp

/-- The reason computed by `explain` truly applies whenever `check` fails. -/
theorem explain_valid {C : Chart} {s : State} {j : Journal} {t : Txn}
    (hbal : ∀ a, balance s a = balanceOf j a) (hc : ¬ check C s t = true) :
    TxnViolates C j t (explain C s t) := by
  have hnew : ∀ a, (t.postings.foldl applyPosting s.balances).getD a 0
      = balanceOf j a + t.delta a := by
    intro a
    rw [foldl_applyPosting, ← hbal a]
    rfl
  unfold explain
  split
  · rename_i htot
    split
    · rename_i p hp
      have hq := List.find?_some hp
      exact .unknownAccount p (List.mem_of_find?_eq_some hp) (by simpa using hq)
    · rename_i hnone
      split
      · rename_i p hp
        have hq := List.find?_some hp
        have hknown : p.account ∈ C.accounts := by
          have := List.find?_eq_none.mp hnone p (List.mem_of_find?_eq_some hp)
          simpa using this
        have hf : floorOk C p.account (balanceOf j p.account + t.delta p.account) = false := by
          rw [← hnew]; simpa using hq
        unfold floorOk at hf
        split at hf
        · cases hf
        · rename_i m hm
          exact .belowFloor p.account m hknown hm (by simpa using hf)
      · rename_i hnone2
        refine absurd ?_ hc
        simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨htot, fun p hp => ?_⟩
        have h1 := List.find?_eq_none.mp hnone p hp
        have h2 := List.find?_eq_none.mp hnone2 p hp
        exact ⟨by simpa using h1, by simpa using h2⟩
  · rename_i htot
    exact .unbalanced htot

theorem tryTxn_error {C : Chart} {s : State} {j : Journal} {t : Txn} {ref : Option Nat}
    {ρ : Reason} (h : Inv C s j) (hp : tryTxn C s t ref = .error ρ) :
    TxnViolates C j t ρ := by
  unfold tryTxn at hp
  split at hp
  · cases hp
  · rename_i hc
    cases hp
    exact explain_valid h.bal hc

/-- Admissible requests are accepted, and the invariant is preserved. -/
theorem post_of_accepts {C : Chart} {s : State} {j : Journal} {r : Request} {e : Entry}
    (h : Inv C s j) (he : Accepts C j r e) :
    ∃ s', post C s r = .ok s' ∧ Inv C s' (j ++ [e]) := by
  cases he with
  | txn t ha => exact tryTxn_some h ha none
  | reversal i o hget hnone hfresh hadm =>
    have hj : s.journal[i]? = some o := by
      rw [← h.journal] at hget
      simpa using hget
    have hs : s.reversed.contains i = false := by
      cases hc : s.reversed.contains i with
      | false => rfl
      | true =>
        obtain ⟨e', he', h'⟩ := (h.reversed i).mp hc
        exact absurd h' (hfresh e' he')
    have hpost : post C s (.reversal i) = tryTxn C s o.txn.reverse (some i) := by
      simp [post, hj, hnone, hs]
    rw [hpost]
    exact tryTxn_some h hadm (some i)

/-- Accepted requests were admissible. -/
theorem accepts_of_post {C : Chart} {s s' : State} {j : Journal} {r : Request}
    (h : Inv C s j) (hp : post C s r = .ok s') : ∃ e, Accepts C j r e := by
  cases r with
  | txn t => exact ⟨_, .txn t (tryTxn_adm h hp)⟩
  | reversal i =>
    simp only [post] at hp
    split at hp
    · cases hp
    · rename_i o hj
      split at hp
      · cases hp
      · rename_i hrev
        split at hp
        · cases hp
        · rename_i hcon
          have hget : j[i]? = some o := by
            rw [← h.journal]
            simpa using hj
          refine ⟨_, .reversal i o hget (by simpa using hrev) ?_ (tryTxn_adm h hp)⟩
          intro e' he' h'
          exact hcon ((h.reversed i).mpr ⟨e', he', h'⟩)

/-- A reported reason truly applies. -/
theorem justified_of_post {C : Chart} {s : State} {j : Journal} {r : Request} {ρ : Reason}
    (h : Inv C s j) (hp : post C s r = .error ρ) : Justified C j r ρ := by
  cases r with
  | txn t => exact .txn t ρ (tryTxn_error h hp)
  | reversal i =>
    simp only [post] at hp
    split at hp
    · rename_i hj
      cases hp
      refine .noSuchEntry i ?_
      rw [← h.journal]
      simpa using hj
    · rename_i o hj
      have hget : j[i]? = some o := by
        rw [← h.journal]
        simpa using hj
      split at hp
      · rename_i hrev
        cases hp
        exact .isReversal i o hget (by intro hn; simp [hn] at hrev)
      · split at hp
        · rename_i hcon
          cases hp
          obtain ⟨e, he, h'⟩ := (h.reversed i).mp hcon
          exact .alreadyReversed i e he h'
        · exact .reversal i o ρ hget (tryTxn_error h hp)

theorem impl_inv {C : Chart} {s : (impl C).State} {j : Journal}
    (hr : Reachable C (impl C) s j) : Inv C s j := by
  induction hr with
  | empty =>
    refine ⟨by intro a; simp [impl, balance, balanceOf], ?_, by simp [impl], by simp [impl]⟩
    intro a _ m hm
    simpa [balanceOf] using C.floor_nonpos a m hm
  | @step s s' j r e hr hp he ih =>
    obtain ⟨s'', hp', hinv⟩ := post_of_accepts ih he
    have hp2 : post C s r = .ok s' := hp
    rw [hp'] at hp2
    cases hp2
    exact hinv

/-- **Main theorem:** the implementation satisfies the specification, for every chart of accounts. -/
theorem correct (C : Chart) : Correct C (impl C) where
  accepts := by
    intro s j r e hr he
    obtain ⟨s', hp, _⟩ := post_of_accepts (impl_inv hr) he
    exact ⟨s', hp⟩
  rejects := by
    intro s j r hr hn
    show ∃ ρ, post C s r = .error ρ
    cases hp : post C s r with
    | error ρ => exact ⟨ρ, rfl⟩
    | ok s' =>
      obtain ⟨e, he⟩ := accepts_of_post (impl_inv hr) hp
      exact absurd he (hn e)
  reason_valid := fun _ _ hr hp => justified_of_post (impl_inv hr) hp
  balance_eq := fun hr a => (impl_inv hr).bal a
  size_eq := by
    intro s j hr
    show s.journal.size = j.length
    rw [← (impl_inv hr).journal]
    simp
  entry_eq := by
    intro s j hr i
    show s.journal[i]? = j[i]?
    rw [← (impl_inv hr).journal]
    simp

end SoftLean.Ledger
