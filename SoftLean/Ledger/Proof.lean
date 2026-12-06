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

theorem impl_balance_eq {s : impl.State} {j : Journal} (hr : Reachable impl s j) (a : Account) :
    impl.balance s a = balanceOf j a := by
  induction hr with
  | empty => simp [impl, balance, balanceOf]
  | @post s s' j t hr hp ih =>
    rw [balanceOf_append, ← ih]
    simp only [impl, post] at hp
    split at hp
    · cases hp
      simp [impl, balance, foldl_applyPosting, Txn.delta]
    · cases hp

/-- **Hauptsatz:** die Implementierung erfüllt die Spezifikation. -/
theorem correct : Correct impl where
  accepts_balanced := by
    intro s j t _ hb
    have : t.total = 0 := hb
    simp [impl, post, this]
  rejects_unbalanced := by
    intro s j t _ hb
    have : ¬ t.total = 0 := hb
    simp [impl, post, this]
  balance_eq := impl_balance_eq

end SoftLean.Ledger
