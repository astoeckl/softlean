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

theorem balanceOf_append (j : Journal) (t : Txn) (a : Account) :
    balanceOf (j ++ [t]) a = balanceOf j a + t.delta a := by
  simp [balanceOf]

theorem sumFor_eq_zero (ps : List Posting) (a : Account) (h : ∀ p ∈ ps, p.account ≠ a) :
    sumFor ps a = 0 := by
  have : ps.filter (fun p => p.account = a) = [] := by
    simpa [List.filter_eq_nil_iff] using h
  simp [sumFor, this]

/-- Was eine korrekte Implementierung annimmt, war zulässig. -/
theorem admissible_of_post {C : Chart} {I : Impl} (hc : Correct C I) {s s' : I.State}
    {j : Journal} {t : Txn} (hr : Reachable I s j) (hp : I.post s t = some s') :
    Admissible C j t := by
  refine Classical.byContradiction fun hn => ?_
  have := hc.rejects t hr hn
  simp [this] at hp

/-- Das Journal einer korrekten Implementierung enthält nur ausgeglichene Buchungen
auf bekannten Konten, und seine Salden halten alle Untergrenzen ein. -/
theorem journal_valid {C : Chart} {I : Impl} (hc : Correct C I) {s : I.State} {j : Journal}
    (hr : Reachable I s j) :
    (∀ t ∈ j, t.Balanced ∧ ∀ p ∈ t.postings, p.account ∈ C.accounts) ∧
      FloorsOk C (balanceOf j) := by
  induction hr with
  | empty =>
    refine ⟨by simp, ?_⟩
    intro a _ m hm
    simpa [balanceOf] using C.floor_nonpos a m hm
  | @post s s' j t hr hp ih =>
    have ha := admissible_of_post hc hr hp
    refine ⟨?_, ha.floors⟩
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact ih.1 u hu
    · have hut : u = t := by simpa using hu
      subst hut
      exact ⟨ha.balanced, ha.known⟩

/-- Summe der Journal-Salden über alle beteiligten Konten ist 0. -/
theorem balanceOf_sum_zero (accts : List Account) (hnd : accts.Nodup) (j : Journal)
    (hbal : ∀ t ∈ j, t.Balanced)
    (hcov : ∀ t ∈ j, ∀ p ∈ t.postings, p.account ∈ accts) :
    (accts.map (balanceOf j)).sum = 0 := by
  induction j with
  | nil =>
    have : balanceOf [] = fun _ => (0 : Int) := by funext a; simp [balanceOf]
    simp [this, sum_map_zero]
  | cons t j ih =>
    have hf : balanceOf (t :: j) = fun a => sumFor t.postings a + balanceOf j a := by
      funext a; simp [balanceOf, Txn.delta]
    have ht : t.total = 0 := hbal t (by simp)
    rw [hf, sum_map_add, sum_sumFor accts _ hnd (hcov t (by simp)),
      ih (fun u hu => hbal u (by simp [hu])) (fun u hu => hcov u (by simp [hu]))]
    simpa [Txn.total] using ht

/-- **Bilanzerhaltung.** In jedem erreichbaren Zustand einer korrekten
Implementierung ist die Summe der Salden aller Konten des Kontenplans 0.
Geld entsteht nicht und verschwindet nicht. -/
theorem conservation {C : Chart} {I : Impl} (hc : Correct C I) {s : I.State} {j : Journal}
    (hr : Reachable I s j) : (C.accounts.map (I.balance s)).sum = 0 := by
  have : I.balance s = balanceOf j := by funext a; exact hc.balance_eq hr a
  rw [this]
  have hv := (journal_valid hc hr).1
  exact balanceOf_sum_zero C.accounts C.nodup j (fun t ht => (hv t ht).1)
    (fun t ht => (hv t ht).2)

/-- **Untergrenzen halten.** In jedem erreichbaren Zustand einer korrekten
Implementierung liegt kein Konto unter seiner Untergrenze. -/
theorem floors_respected {C : Chart} {I : Impl} (hc : Correct C I) {s : I.State}
    {j : Journal} (hr : Reachable I s j) : FloorsOk C (I.balance s) := by
  intro a ha m hm
  rw [hc.balance_eq hr a]
  exact (journal_valid hc hr).2 a ha m hm

/-- **Unbeteiligte Konten bleiben unverändert.** -/
theorem untouched {C : Chart} {I : Impl} (hc : Correct C I) {s s' : I.State} {j : Journal}
    {t : Txn} (hr : Reachable I s j) (hp : I.post s t = some s') (a : Account)
    (ha : ∀ p ∈ t.postings, p.account ≠ a) :
    I.balance s' a = I.balance s a := by
  have hz : t.delta a = 0 := sumFor_eq_zero _ _ ha
  rw [hc.balance_eq (Reachable.post hr hp) a, hc.balance_eq hr a, balanceOf_append, hz]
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

/-- **Storno hebt die Buchung auf.** Wird zu einer Buchung `t` später ihre
Stornobuchung verbucht, stehen alle Salden so, als hätte es `t` nie gegeben,
egal was dazwischen gebucht wurde. -/
theorem storno_cancels (j₁ j₂ : Journal) (t : Txn) (a : Account) :
    balanceOf (j₁ ++ [t] ++ j₂ ++ [t.reverse]) a = balanceOf (j₁ ++ j₂) a := by
  simp [balanceOf, delta_reverse]
  omega

end SoftLean.Ledger
