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
      = balanceOf (j ++ [t]) a := by
    intro a
    rw [foldl_applyPosting, balanceOf_append, ← hbal a]
    rfl
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, floorOk_iff, hnew]
  constructor
  · intro ⟨htot, hall⟩
    refine ⟨htot, fun p hp => (hall p hp).1, ?_⟩
    intro a ha m hm
    by_cases hex : ∃ p ∈ t.postings, p.account = a
    · obtain ⟨p, hp, rfl⟩ := hex
      exact (hall p hp).2 m hm
    · have hz : t.delta a = 0 :=
        sumFor_eq_zero _ _ (fun p hp e => hex ⟨p, hp, e⟩)
      rw [balanceOf_append, hz, Int.add_zero]
      exact hfl a ha m hm
  · intro ⟨hb, hk, hf⟩
    exact ⟨hb, fun p hp => ⟨hk p hp, fun m hm => hf _ (hk p hp) m hm⟩⟩

/-- Invariante: der Zustand passt zum Journal, und die Untergrenzen sind eingehalten. -/
theorem impl_inv {C : Chart} {s : (impl C).State} {j : Journal}
    (hr : Reachable (impl C) s j) :
    (∀ a, balance s a = balanceOf j a) ∧ FloorsOk C (balanceOf j) := by
  induction hr with
  | empty =>
    refine ⟨by intro a; simp [impl, balance, balanceOf], ?_⟩
    intro a _ m hm
    simpa [balanceOf] using C.floor_nonpos a m hm
  | @post s s' j t hr hp ih =>
    simp only [impl, post] at hp
    split at hp
    · rename_i hchk
      cases hp
      have ha := (check_iff C s j t ih.1 ih.2).mp hchk
      refine ⟨?_, ha.floors⟩
      intro a
      rw [balanceOf_append, ← ih.1 a]
      simp [balance, foldl_applyPosting, Txn.delta]
    · cases hp

/-- **Hauptsatz:** die Implementierung erfüllt die Spezifikation, für jeden Kontenplan. -/
theorem correct (C : Chart) : Correct C (impl C) where
  accepts := by
    intro s j t hr ha
    have hi := impl_inv hr
    have : check C s t = true := (check_iff C s j t hi.1 hi.2).mpr ha
    simp [impl, post, this]
  rejects := by
    intro s j t hr hn
    have hi := impl_inv hr
    have : check C s t = false := by
      cases h : check C s t with
      | false => rfl
      | true => exact absurd ((check_iff C s j t hi.1 hi.2).mp h) hn
    simp [impl, post, this]
  balance_eq := fun hr a => (impl_inv hr).1 a

end SoftLean.Ledger
