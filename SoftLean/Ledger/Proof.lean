import SoftLean.Ledger.Impl
import SoftLean.Ledger.Theory
/-!
# Buchungskern – Korrektheitsbeweis (NICHT vertrauenswürdig, vom Kernel geprüft)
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

/-- Die Prüfung der Implementierung (nur berührte Konten) ist gleichwertig zur
Zulässigkeit laut Spezifikation (alle Konten), sofern der Zustand zum Journal
passt und die Untergrenzen bisher eingehalten sind. -/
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

theorem markiere_contains (h : Std.HashSet Nat) (von : Option Nat) (i : Nat) :
    (markiere h von).contains i = true ↔ (von = some i ∨ h.contains i = true) := by
  cases von with
  | none => simp [markiere]
  | some k => simp [markiere, Std.HashSet.contains_insert]

/-- Invariante zwischen Zustand der Implementierung und Journal der Spezifikation. -/
structure Inv (C : Chart) (s : State) (j : Journal) : Prop where
  bal : ∀ a, balance s a = balanceOf j a
  floors : FloorsOk C (balanceOf j)
  journal : s.journal.toList = j
  storniert : ∀ i, s.storniert.contains i = true ↔ ∃ e ∈ j, e.stornoVon = some i

theorem tryTxn_some {C : Chart} {s : State} {j : Journal} {t : Txn} (h : Inv C s j)
    (ha : Admissible C j t) (von : Option Nat) :
    ∃ s', tryTxn C s t von = some s' ∧ Inv C s' (j ++ [⟨t, von⟩]) := by
  have hc : check C s t = true := (check_iff C s j t h.bal h.floors).mpr ha
  refine ⟨{ balances := t.postings.foldl applyPosting s.balances
            journal := s.journal.push ⟨t, von⟩
            storniert := markiere s.storniert von }, by simp [tryTxn, hc], ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    rw [balanceOf_append, ← h.bal a]
    simp [balance, foldl_applyPosting, Txn.delta]
  · intro a hmem m hm
    rw [balanceOf_append]
    exact ha.floors a hmem m hm
  · simp [h.journal]
  · intro i
    rw [markiere_contains, h.storniert i]
    constructor
    · rintro (hv | ⟨e, he, hs⟩)
      · exact ⟨⟨t, von⟩, by simp, hv⟩
      · exact ⟨e, by simp [he], hs⟩
    · rintro ⟨e, he, hs⟩
      rcases List.mem_append.mp he with he | he
      · exact Or.inr ⟨e, he, hs⟩
      · have hee : e = ⟨t, von⟩ := by simpa using he
        subst hee
        exact Or.inl hs

theorem tryTxn_adm {C : Chart} {s s' : State} {j : Journal} {t : Txn} {von : Option Nat}
    (h : Inv C s j) (hp : tryTxn C s t von = some s') : Admissible C j t := by
  unfold tryTxn at hp
  split at hp
  · rename_i hc
    exact (check_iff C s j t h.bal h.floors).mp hc
  · cases hp

/-- Zulässige Anfragen werden angenommen, und die Invariante bleibt erhalten. -/
theorem post_of_accepts {C : Chart} {s : State} {j : Journal} {r : Request} {e : Entry}
    (h : Inv C s j) (he : Accepts C j r e) :
    ∃ s', post C s r = some s' ∧ Inv C s' (j ++ [e]) := by
  cases he with
  | buchung t ha => exact tryTxn_some h ha none
  | storno i o hget hnone hfresh hadm =>
    have hj : s.journal[i]? = some o := by
      rw [← h.journal] at hget
      simpa using hget
    have hs : s.storniert.contains i = false := by
      cases hc : s.storniert.contains i with
      | false => rfl
      | true =>
        obtain ⟨e', he', h'⟩ := (h.storniert i).mp hc
        exact absurd h' (hfresh e' he')
    simp only [post, hj, hnone, hs]
    exact tryTxn_some h hadm (some i)

/-- Angenommene Anfragen waren zulässig. -/
theorem accepts_of_post {C : Chart} {s s' : State} {j : Journal} {r : Request}
    (h : Inv C s j) (hp : post C s r = some s') : ∃ e, Accepts C j r e := by
  cases r with
  | buchung t => exact ⟨_, .buchung t (tryTxn_adm h hp)⟩
  | storno i =>
    simp only [post] at hp
    split at hp
    · cases hp
    · rename_i o hj
      split at hp
      · rename_i hcond
        simp at hcond
        have hget : j[i]? = some o := by
          rw [← h.journal]
          simpa using hj
        refine ⟨_, .storno i o hget hcond.1 ?_ (tryTxn_adm h hp)⟩
        intro e' he' h'
        have := (h.storniert i).mpr ⟨e', he', h'⟩
        simp [hcond.2] at this
      · cases hp

theorem impl_inv {C : Chart} {s : (impl C).State} {j : Journal}
    (hr : Reachable C (impl C) s j) : Inv C s j := by
  induction hr with
  | empty =>
    refine ⟨by intro a; simp [impl, balance, balanceOf], ?_, by simp [impl], by simp [impl]⟩
    intro a _ m hm
    simpa [balanceOf] using C.floor_nonpos a m hm
  | @step s s' j r e hr hp he ih =>
    obtain ⟨s'', hp', hinv⟩ := post_of_accepts ih he
    have hp2 : post C s r = some s' := hp
    rw [hp'] at hp2
    cases hp2
    exact hinv

/-- **Hauptsatz:** die Implementierung erfüllt die Spezifikation, für jeden Kontenplan. -/
theorem correct (C : Chart) : Correct C (impl C) where
  accepts := by
    intro s j r e hr he
    obtain ⟨s', hp, _⟩ := post_of_accepts (impl_inv hr) he
    show (post C s r).isSome
    simp [hp]
  rejects := by
    intro s j r hr hn
    show post C s r = none
    cases hp : post C s r with
    | none => rfl
    | some s' =>
      obtain ⟨e, he⟩ := accepts_of_post (impl_inv hr) hp
      exact absurd he (hn e)
  balance_eq := fun hr a => (impl_inv hr).bal a
  size_eq := by
    intro s j hr
    show s.journal.size = j.length
    rw [← (impl_inv hr).journal]
    simp

end SoftLean.Ledger
