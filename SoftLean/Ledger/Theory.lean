import SoftLean.Ledger.Spec
/-!
# Ledger core – consequences of the specification

Theorems that hold for **every** correct implementation. Proved once,
reusable for all implementations (this is the Mathlib idea).
-/
namespace SoftLean.Ledger

theorem sum_map_add {α} (l : List α) (f g : α → Int) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem sum_map_zero {α} (l : List α) : (l.map (fun _ => (0 : Int))).sum = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem sum_indicator_of_not_mem (accts : List Account) (b : Account) (v : Int)
    (h : b ∉ accts) : (accts.map (fun a => if b = a then v else 0)).sum = 0 := by
  induction accts with
  | nil => simp
  | cons x xs ih =>
    have hbx : b ≠ x := by intro e; simp [e] at h
    have hxs : b ∉ xs := by intro m; simp [m] at h
    simp [hbx, ih hxs]

theorem sum_indicator (accts : List Account) (b : Account) (v : Int)
    (hnd : accts.Nodup) (hmem : b ∈ accts) :
    (accts.map (fun a => if b = a then v else 0)).sum = v := by
  induction accts with
  | nil => simp at hmem
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    by_cases h : b = x
    · subst h
      simp [sum_indicator_of_not_mem xs b v hx]
    · have hm : b ∈ xs := by simpa [h] using hmem
      simp [h, ih hxs hm]

theorem sumFor_cons (p : Posting) (ps : List Posting) (a : Account) :
    sumFor (p :: ps) a = (if p.account = a then p.amount else 0) + sumFor ps a := by
  unfold sumFor
  by_cases h : p.account = a <;> simp [h]

/-- Summed over all accounts involved, the effect of a transaction equals its total. -/
theorem sum_sumFor (accts : List Account) (ps : List Posting) (hnd : accts.Nodup)
    (h : ∀ p ∈ ps, p.account ∈ accts) :
    (accts.map (sumFor ps)).sum = (ps.map (·.amount)).sum := by
  induction ps with
  | nil =>
    have : sumFor [] = fun _ => (0 : Int) := by funext a; simp [sumFor]
    simp [this, sum_map_zero]
  | cons p ps ih =>
    have hf : sumFor (p :: ps) =
        fun a => (if p.account = a then p.amount else 0) + sumFor ps a := by
      funext a; exact sumFor_cons p ps a
    have hp : p.account ∈ accts := h p (by simp)
    have hps : ∀ q ∈ ps, q.account ∈ accts := fun q hq => h q (by simp [hq])
    rw [hf, sum_map_add, sum_indicator accts _ _ hnd hp, ih hps]
    simp

theorem sumFor_eq_zero (ps : List Posting) (a : Account) (h : ∀ p ∈ ps, p.account ≠ a) :
    sumFor ps a = 0 := by
  have : ps.filter (fun p => p.account = a) = [] := by
    simpa [List.filter_eq_nil_iff] using h
  simp [sumFor, this]

theorem balanceOf_append (j : Journal) (e : Entry) (a : Account) :
    balanceOf (j ++ [e]) a = balanceOf j a + e.txn.delta a := by
  simp [balanceOf]

/-- Every accepted entry contains an admissible transaction. -/
theorem Accepts.admissible {C : Chart} {j : Journal} {r : Request} {e : Entry}
    (h : Accepts C j r e) : Admissible C j e.txn := by
  cases h with
  | txn t h => exact h
  | reversal i o _ _ _ h => exact h

/-- Whatever a correct implementation accepts was admissible. So the states
reachable in the sense of the specification are exactly those that can occur. -/
theorem reachable_of_post {C : Chart} {I : Impl} (hc : Correct C I) {s s' : I.State}
    {j : Journal} {r : Request} (hr : Reachable C I s j) (hp : I.post s r = .ok s') :
    ∃ e, Accepts C j r e ∧ Reachable C I s' (j ++ [e]) := by
  refine Classical.byContradiction fun hn => ?_
  have hno : ∀ e, ¬ Accepts C j r e := fun e he => hn ⟨e, he, Reachable.step hr hp he⟩
  obtain ⟨ρ, hρ⟩ := hc.rejects r hr hno
  simp [hρ] at hp

/-- A reachable journal contains only balanced transactions on known accounts,
and its balances respect all floors. -/
theorem journal_valid {C : Chart} {I : Impl} {s : I.State} {j : Journal}
    (hr : Reachable C I s j) :
    (∀ e ∈ j, e.txn.Balanced ∧ ∀ p ∈ e.txn.postings, p.account ∈ C.accounts) ∧
      FloorsOk C (balanceOf j) := by
  induction hr with
  | empty =>
    refine ⟨by simp, ?_⟩
    intro a _ m hm
    simpa [balanceOf] using C.floor_nonpos a m hm
  | @step s s' j r e hr hp he ih =>
    have ha := he.admissible
    refine ⟨?_, ?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact ih.1 u hu
      · have hue : u = e := by simpa using hu
        subst hue
        exact ⟨ha.balanced, ha.known⟩
    · intro a hmem m hm
      rw [balanceOf_append]
      exact ha.floors a hmem m hm

/-- The journal balances of all accounts involved sum to 0. -/
theorem balanceOf_sum_zero (accts : List Account) (hnd : accts.Nodup) (j : Journal)
    (hbal : ∀ e ∈ j, e.txn.Balanced)
    (hcov : ∀ e ∈ j, ∀ p ∈ e.txn.postings, p.account ∈ accts) :
    (accts.map (balanceOf j)).sum = 0 := by
  induction j with
  | nil =>
    have : balanceOf [] = fun _ => (0 : Int) := by funext a; simp [balanceOf]
    simp [this, sum_map_zero]
  | cons e j ih =>
    have hf : balanceOf (e :: j) = fun a => sumFor e.txn.postings a + balanceOf j a := by
      funext a; simp [balanceOf, Txn.delta]
    have ht : e.txn.total = 0 := hbal e (by simp)
    rw [hf, sum_map_add, sum_sumFor accts _ hnd (hcov e (by simp)),
      ih (fun u hu => hbal u (by simp [hu])) (fun u hu => hcov u (by simp [hu]))]
    simpa [Txn.total] using ht

/-- **Conservation.** In every reachable state of a correct implementation,
the balances of all accounts in the chart sum to 0.
Money is neither created nor destroyed. -/
theorem conservation {C : Chart} {I : Impl} (hc : Correct C I) {s : I.State} {j : Journal}
    (hr : Reachable C I s j) : (C.accounts.map (I.balance s)).sum = 0 := by
  have : I.balance s = balanceOf j := by funext a; exact hc.balance_eq hr a
  rw [this]
  have hv := (journal_valid hr).1
  exact balanceOf_sum_zero C.accounts C.nodup j (fun e he => (hv e he).1)
    (fun e he => (hv e he).2)

/-- **Floors hold.** In every reachable state of a correct implementation,
no account is below its floor. -/
theorem floors_respected {C : Chart} {I : Impl} (hc : Correct C I) {s : I.State}
    {j : Journal} (hr : Reachable C I s j) : FloorsOk C (I.balance s) := by
  intro a ha m hm
  rw [hc.balance_eq hr a]
  exact (journal_valid hr).2 a ha m hm

/-- **Accounts not involved stay unchanged.** -/
theorem untouched {C : Chart} {I : Impl} (hc : Correct C I) {s s' : I.State} {j : Journal}
    {r : Request} {e : Entry} (hr : Reachable C I s j) (hp : I.post s r = .ok s')
    (he : Accepts C j r e) (a : Account) (ha : ∀ p ∈ e.txn.postings, p.account ≠ a) :
    I.balance s' a = I.balance s a := by
  have hz : e.txn.delta a = 0 := sumFor_eq_zero _ _ ha
  rw [hc.balance_eq (Reachable.step hr hp he) a, hc.balance_eq hr a, balanceOf_append, hz]
  simp

/-! ## Rejection reasons -/

/-- A transaction to which a reason applies is not admissible. -/
theorem TxnViolates.not_admissible {C : Chart} {j : Journal} {t : Txn} {ρ : Reason}
    (h : TxnViolates C j t ρ) : ¬ Admissible C j t := by
  intro ha
  cases h with
  | unbalanced hb => exact hb ha.balanced
  | unknownAccount p hp hn => exact hn (ha.known p hp)
  | belowFloor a m hmem hm hlt =>
    have : m ≤ balanceOf j a + t.delta a := ha.floors a hmem m hm
    omega

/-- **Reasons are sound.** A request to which a reason applies is not admissible.
So no request can be both accepted and justifiably rejected. -/
theorem Justified.not_accepts {C : Chart} {j : Journal} {r : Request} {ρ : Reason}
    (h : Justified C j r ρ) : ∀ e, ¬ Accepts C j r e := by
  intro e he
  cases h with
  | txn t ρ hv =>
    cases he with
    | txn _ ha => exact hv.not_admissible ha
  | noSuchEntry i hn =>
    cases he with
    | reversal _ o hget _ _ _ => simp [hn] at hget
  | isReversal i o hget hne =>
    cases he with
    | reversal _ o' hget' hnone _ _ =>
      have : o = o' := by simpa [hget] using hget'
      subst this
      exact hne hnone
  | alreadyReversed i e' hmem hrev =>
    cases he with
    | reversal _ o _ _ hfresh _ => exact hfresh e' hmem hrev
  | reversal i o ρ hget hv =>
    cases he with
    | reversal _ o' hget' _ _ ha =>
      have : o = o' := by simpa [hget] using hget'
      subst this
      exact hv.not_admissible ha

/-- A transaction that is not admissible has a reason. -/
theorem exists_violation {C : Chart} {j : Journal} {t : Txn}
    (h : ¬ Admissible C j t) : ∃ ρ, TxnViolates C j t ρ := by
  refine Classical.byContradiction fun hn => h ⟨?_, ?_, ?_⟩
  · exact Classical.byContradiction fun hb => hn ⟨_, .unbalanced hb⟩
  · intro p hp
    exact Classical.byContradiction fun hk => hn ⟨_, .unknownAccount p hp hk⟩
  · intro a ha m hm
    show m ≤ balanceOf j a + t.delta a
    exact Classical.byContradiction fun hlt =>
      hn ⟨_, .belowFloor a m ha hm (by omega)⟩

/-- **Reasons are complete.** Every inadmissible request has a reason that
applies. The reasons of the specification cover every rejection. -/
theorem exists_reason {C : Chart} {j : Journal} {r : Request}
    (h : ∀ e, ¬ Accepts C j r e) : ∃ ρ, Justified C j r ρ := by
  cases r with
  | txn t =>
    have hna : ¬ Admissible C j t := fun ha => h _ (.txn t ha)
    obtain ⟨ρ, hv⟩ := exists_violation hna
    exact ⟨ρ, .txn t ρ hv⟩
  | reversal i =>
    cases hget : j[i]? with
    | none => exact ⟨_, .noSuchEntry i hget⟩
    | some o =>
      refine Classical.byContradiction fun hn => ?_
      have hnone : o.reversalOf = none :=
        Classical.byContradiction fun hne => hn ⟨_, .isReversal i o hget hne⟩
      have hfresh : ∀ e ∈ j, e.reversalOf ≠ some i :=
        fun e he hrev => hn ⟨_, .alreadyReversed i e he hrev⟩
      have hadm : Admissible C j o.txn.reverse :=
        Classical.byContradiction fun hna => by
          obtain ⟨ρ, hv⟩ := exists_violation hna
          exact hn ⟨ρ, .reversal i o ρ hget hv⟩
      exact h _ (.reversal i o hget hnone hfresh hadm)

/-- A correct implementation reports a reason only for requests that are not
admissible. -/
theorem error_not_accepts {C : Chart} {I : Impl} (hc : Correct C I) {s : I.State}
    {j : Journal} {r : Request} {ρ : Reason} (hr : Reachable C I s j)
    (hp : I.post s r = .error ρ) : ∀ e, ¬ Accepts C j r e :=
  (hc.reason_valid r ρ hr hp).not_accepts

/-! ## Reversal -/

theorem sumFor_reverse (ps : List Posting) (a : Account) :
    sumFor (ps.map (fun p => (⟨p.account, -p.amount⟩ : Posting))) a = -sumFor ps a := by
  induction ps with
  | nil => simp [sumFor]
  | cons p ps ih =>
    rw [List.map_cons, sumFor_cons, sumFor_cons, ih]
    by_cases h : p.account = a <;> simp [h] <;> omega

theorem delta_reverse (t : Txn) (a : Account) : t.reverse.delta a = -t.delta a :=
  sumFor_reverse t.postings a

theorem total_reverse (t : Txn) : t.reverse.total = -t.total := by
  cases t with | mk ps =>
  simp only [Txn.reverse, Txn.total]
  induction ps with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- The reverse of a balanced transaction is balanced. -/
theorem reverse_balanced (t : Txn) (h : t.Balanced) : t.reverse.Balanced := by
  simp only [Txn.Balanced] at *
  rw [total_reverse, h]; rfl

/-- **A reversal cancels the transaction.** If the reverse of an entry appears
later in the journal, all balances are as if neither had ever existed,
no matter what was posted in between. -/
theorem reversal_cancels (j₁ j₂ : Journal) (t : Txn) (x y : Option Nat) (a : Account) :
    balanceOf (j₁ ++ [⟨t, x⟩] ++ j₂ ++ [⟨t.reverse, y⟩]) a = balanceOf (j₁ ++ j₂) a := by
  simp [balanceOf, delta_reverse]
  omega

/-- **Only once.** In a reachable journal, every entry has at most one
reversal entry. -/
theorem reversal_once {C : Chart} {I : Impl} {s : I.State} {j : Journal}
    (hr : Reachable C I s j) (i : Nat) :
    (j.filter (fun e => e.reversalOf = some i)).length ≤ 1 := by
  induction hr with
  | empty => simp
  | @step s s' j r e hr hp he ih =>
    rw [List.filter_append, List.length_append]
    cases he with
    | txn t h => simpa using ih
    | reversal k o hget hnone hfresh hadm =>
      by_cases hk : k = i
      · subst hk
        have : j.filter (fun e => e.reversalOf = some k) = [] := by
          simpa [List.filter_eq_nil_iff] using hfresh
        simp [this]
      · simpa [hk] using ih

/-- **Bound to the original.** Every reversal entry in a reachable journal
refers to an earlier entry that is not itself a reversal, and contains exactly
the reverse of that entry's transaction. -/
theorem reversal_bound {C : Chart} {I : Impl} {s : I.State} {j : Journal}
    (hr : Reachable C I s j) :
    ∀ (k : Nat) (e : Entry) (i : Nat), j[k]? = some e → e.reversalOf = some i →
      i < k ∧ ∃ o, j[i]? = some o ∧ o.reversalOf = none ∧ e.txn = o.txn.reverse := by
  induction hr with
  | empty => simp
  | @step s s' j r e hr hp he ih =>
    intro k u i hk hu
    by_cases hlt : k < j.length
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨hik, o, ho, hon, heq⟩ := ih k u i hk hu
      exact ⟨hik, o, by rw [List.getElem?_append_left (by omega)]; exact ho, hon, heq⟩
    · have hkl : k < (j ++ [e]).length := (List.getElem?_eq_some_iff.mp hk).1
      have hk' : k = j.length := by simp at hkl; omega
      subst hk'
      have hue : e = u := by simpa using hk
      subst hue
      cases he with
      | txn t h => simp at hu
      | reversal n o hget hnone hfresh hadm =>
        have hni : n = i := by simpa using hu
        subst hni
        have hlt' : n < j.length := (List.getElem?_eq_some_iff.mp hget).1
        exact ⟨hlt', o, by rw [List.getElem?_append_left hlt']; exact hget, hnone, rfl⟩

/-! ## Replaying a journal

The journal determines the state. These theorems are the basis for persistence:
a ledger can be stored as the list of its requests and rebuilt by replaying them. -/

/-- The request that produced a journal entry. -/
def Entry.request (e : Entry) : Request :=
  match e.reversalOf with
  | none => .txn e.txn
  | some i => .reversal i

/-- An accepted request can be read back from the entry it produced. -/
theorem Accepts.request_eq {C : Chart} {j : Journal} {r : Request} {e : Entry}
    (h : Accepts C j r e) : e.request = r := by
  cases h <;> rfl

/-- Execute the requests one after the other, starting from state `s`.
Stops at the first rejected request and returns its reason. -/
def replayFrom (I : Impl) : I.State → List Request → Except Reason I.State
  | s, [] => .ok s
  | s, r :: rs =>
    match I.post s r with
    | .ok s' => replayFrom I s' rs
    | .error ρ => .error ρ

/-- Execute the requests one after the other, starting from the empty ledger. -/
def replay (I : Impl) (rs : List Request) : Except Reason I.State :=
  replayFrom I I.empty rs

theorem replayFrom_append {I : Impl} {s s' : I.State} {rs : List Request}
    (rs' : List Request) (h : replayFrom I s rs = .ok s') :
    replayFrom I s (rs ++ rs') = replayFrom I s' rs' := by
  induction rs generalizing s with
  | nil =>
    cases h
    rfl
  | cons r rs ih =>
    cases hp : I.post s r with
    | ok s₁ =>
      simp only [replayFrom, hp, List.cons_append] at h ⊢
      exact ih h
    | error ρ => simp [replayFrom, hp] at h

/-- **Replay restores the ledger.** Replaying the requests of a reachable
journal succeeds and leads to a state with exactly that journal. -/
theorem replay_journal {C : Chart} {I : Impl} (hc : Correct C I) {s : I.State}
    {j : Journal} (hr : Reachable C I s j) :
    ∃ s', replay I (j.map Entry.request) = .ok s' ∧ Reachable C I s' j := by
  induction hr with
  | empty => exact ⟨I.empty, rfl, .empty⟩
  | @step s s₂ j r e hr hp he ih =>
    obtain ⟨s₁, h₁, hr₁⟩ := ih
    obtain ⟨s₃, hp₃⟩ := hc.accepts r e hr₁ he
    refine ⟨s₃, ?_, .step hr₁ hp₃ he⟩
    unfold replay at h₁ ⊢
    rw [List.map_append, replayFrom_append _ h₁]
    simp [replayFrom, he.request_eq, hp₃]

theorem replayFrom_reachable {C : Chart} {I : Impl} (hc : Correct C I)
    (rs : List Request) {s s' : I.State} {j : Journal} (hr : Reachable C I s j)
    (h : replayFrom I s rs = .ok s') :
    ∃ j', Reachable C I s' (j ++ j') ∧ j'.map Entry.request = rs := by
  induction rs generalizing s j with
  | nil =>
    cases h
    exact ⟨[], by simpa using hr, rfl⟩
  | cons r rs ih =>
    cases hp : I.post s r with
    | ok s₁ =>
      simp only [replayFrom, hp] at h
      obtain ⟨e, he, hr₁⟩ := reachable_of_post hc hr hp
      obtain ⟨j', hr', hm⟩ := ih hr₁ h
      exact ⟨e :: j', by simpa [List.append_assoc] using hr', by simp [he.request_eq, hm]⟩
    | error ρ => simp [replayFrom, hp] at h

/-- **Whatever replays is valid.** If replaying a list of requests succeeds,
the resulting state is reachable, and its journal consists of exactly those
requests. An invalid or manipulated list cannot produce a state. -/
theorem replay_reachable {C : Chart} {I : Impl} (hc : Correct C I)
    {rs : List Request} {s : I.State} (h : replay I rs = .ok s) :
    ∃ j, Reachable C I s j ∧ j.map Entry.request = rs := by
  obtain ⟨j, hr, hm⟩ := replayFrom_reachable hc rs .empty h
  exact ⟨j, by simpa using hr, hm⟩

/-- The first `n` values of `f` that exist, in order. -/
def collect {α} (f : Nat → Option α) : Nat → List α
  | 0 => []
  | n + 1 => collect f n ++ (f n).toList

theorem collect_getElem? {α} (l : List α) (n : Nat) :
    collect (fun i => l[i]?) n = l.take n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [collect, ih, List.take_add_one]

/-- The journal as read from a state through the interface. -/
def journalOf (I : Impl) (s : I.State) : Journal := collect (I.entry s) (I.size s)

/-- Reading the journal from a correct implementation returns the journal. -/
theorem journalOf_eq {C : Chart} {I : Impl} (hc : Correct C I) {s : I.State}
    {j : Journal} (hr : Reachable C I s j) : journalOf I s = j := by
  have hf : I.entry s = fun i => j[i]? := funext (hc.entry_eq hr)
  rw [journalOf, hf, hc.size_eq hr, collect_getElem?, List.take_length]

end SoftLean.Ledger
