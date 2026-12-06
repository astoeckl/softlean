import SoftLean.Ledger.Spec
/-!
# Buchungskern – Folgerungen aus der Spezifikation

Sätze, die für **jede** korrekte Implementierung gelten. Einmal bewiesen,
für alle Implementierungen wiederverwendbar (das ist der Mathlib-Gedanke).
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

/-- Über alle beteiligten Konten summiert ergibt die Wirkung einer Buchung ihre Gesamtsumme. -/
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

/-- Jeder angenommene Eintrag enthält eine zulässige Buchung. -/
theorem Accepts.admissible {C : Chart} {j : Journal} {r : Request} {e : Entry}
    (h : Accepts C j r e) : Admissible C j e.txn := by
  cases h with
  | buchung t h => exact h
  | storno i o _ _ _ h => exact h

/-- Was eine korrekte Implementierung annimmt, war zulässig. Erreichbar im Sinn
der Spezifikation sind also genau die Zustände, die wirklich auftreten können. -/
theorem reachable_of_post {C : Chart} {I : Impl} (hc : Correct C I) {s s' : I.State}
    {j : Journal} {r : Request} (hr : Reachable C I s j) (hp : I.post s r = some s') :
    ∃ e, Accepts C j r e ∧ Reachable C I s' (j ++ [e]) := by
  refine Classical.byContradiction fun hn => ?_
  have hno : ∀ e, ¬ Accepts C j r e := fun e he => hn ⟨e, he, Reachable.step hr hp he⟩
  have := hc.rejects r hr hno
  simp [this] at hp

/-- Ein erreichbares Journal enthält nur ausgeglichene Buchungen auf bekannten
Konten, und seine Salden halten alle Untergrenzen ein. -/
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

/-- Summe der Journal-Salden über alle beteiligten Konten ist 0. -/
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

/-- **Bilanzerhaltung.** In jedem erreichbaren Zustand einer korrekten
Implementierung ist die Summe der Salden aller Konten des Kontenplans 0.
Geld entsteht nicht und verschwindet nicht. -/
theorem conservation {C : Chart} {I : Impl} (hc : Correct C I) {s : I.State} {j : Journal}
    (hr : Reachable C I s j) : (C.accounts.map (I.balance s)).sum = 0 := by
  have : I.balance s = balanceOf j := by funext a; exact hc.balance_eq hr a
  rw [this]
  have hv := (journal_valid hr).1
  exact balanceOf_sum_zero C.accounts C.nodup j (fun e he => (hv e he).1)
    (fun e he => (hv e he).2)

/-- **Untergrenzen halten.** In jedem erreichbaren Zustand einer korrekten
Implementierung liegt kein Konto unter seiner Untergrenze. -/
theorem floors_respected {C : Chart} {I : Impl} (hc : Correct C I) {s : I.State}
    {j : Journal} (hr : Reachable C I s j) : FloorsOk C (I.balance s) := by
  intro a ha m hm
  rw [hc.balance_eq hr a]
  exact (journal_valid hr).2 a ha m hm

/-- **Unbeteiligte Konten bleiben unverändert.** -/
theorem untouched {C : Chart} {I : Impl} (hc : Correct C I) {s s' : I.State} {j : Journal}
    {r : Request} {e : Entry} (hr : Reachable C I s j) (hp : I.post s r = some s')
    (he : Accepts C j r e) (a : Account) (ha : ∀ p ∈ e.txn.postings, p.account ≠ a) :
    I.balance s' a = I.balance s a := by
  have hz : e.txn.delta a = 0 := sumFor_eq_zero _ _ ha
  rw [hc.balance_eq (Reachable.step hr hp he) a, hc.balance_eq hr a, balanceOf_append, hz]
  simp

/-! ## Storno -/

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

/-- Die Stornobuchung einer ausgeglichenen Buchung ist ausgeglichen. -/
theorem reverse_balanced (t : Txn) (h : t.Balanced) : t.reverse.Balanced := by
  simp only [Txn.Balanced] at *
  rw [total_reverse, h]; rfl

/-- **Storno hebt die Buchung auf.** Steht zu einem Eintrag später seine
Umkehrbuchung im Journal, stehen alle Salden so, als hätte es beide nie gegeben,
egal was dazwischen gebucht wurde. -/
theorem storno_cancels (j₁ j₂ : Journal) (t : Txn) (x y : Option Nat) (a : Account) :
    balanceOf (j₁ ++ [⟨t, x⟩] ++ j₂ ++ [⟨t.reverse, y⟩]) a = balanceOf (j₁ ++ j₂) a := by
  simp [balanceOf, delta_reverse]
  omega

/-- **Nur einmal.** In einem erreichbaren Journal gibt es zu jedem Eintrag
höchstens eine Stornobuchung. -/
theorem storno_einmal {C : Chart} {I : Impl} {s : I.State} {j : Journal}
    (hr : Reachable C I s j) (i : Nat) :
    (j.filter (fun e => e.stornoVon = some i)).length ≤ 1 := by
  induction hr with
  | empty => simp
  | @step s s' j r e hr hp he ih =>
    rw [List.filter_append, List.length_append]
    cases he with
    | buchung t h => simpa using ih
    | storno k o hget hnone hfresh hadm =>
      by_cases hk : k = i
      · subst hk
        have : j.filter (fun e => e.stornoVon = some k) = [] := by
          simpa [List.filter_eq_nil_iff] using hfresh
        simp [this]
      · simpa [hk] using ih

/-- **An das Original gebunden.** Jede Stornobuchung in einem erreichbaren Journal
verweist auf einen früheren Eintrag, der selbst keine Stornobuchung ist, und
enthält genau dessen Umkehrbuchung. -/
theorem storno_gebunden {C : Chart} {I : Impl} {s : I.State} {j : Journal}
    (hr : Reachable C I s j) :
    ∀ (k : Nat) (e : Entry) (i : Nat), j[k]? = some e → e.stornoVon = some i →
      i < k ∧ ∃ o, j[i]? = some o ∧ o.stornoVon = none ∧ e.txn = o.txn.reverse := by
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
      | buchung t h => simp at hu
      | storno n o hget hnone hfresh hadm =>
        have hni : n = i := by simpa using hu
        subst hni
        have hlt' : n < j.length := (List.getElem?_eq_some_iff.mp hget).1
        exact ⟨hlt', o, by rw [List.getElem?_append_left hlt']; exact hget, hnone, rfl⟩

end SoftLean.Ledger
