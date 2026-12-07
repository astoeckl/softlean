import SoftLean.Ledger.Proof
import SoftLean.Ledger.Store
/-!
# Ledger core – the interface for programs around the core

A `Book C` is a state of the implementation together with a proof that it is
reachable. Code that holds a `Book` and stays within the gate cannot hold a
state that violates the rules of the ledger: the only ways to obtain a `Book`
are `Book.empty`, `Book.post` and `Book.load`, and each of them carries the
proof along. The proof is erased at run time.

`Chart.build` constructs a chart of accounts from data read at run time and
checks the two conditions a chart has to satisfy.
-/
namespace SoftLean.Ledger

/-- A ledger that is known to be reachable. -/
structure Book (C : Chart) where
  state : State
  valid : ∃ j, Reachable C (impl C) state j

namespace Book
variable {C : Chart}

def empty : Book C := ⟨{}, [], .empty⟩

/-- Execute a request. -/
def post (b : Book C) (r : Request) : Except Reason (Book C) :=
  match h : (impl C).post b.state r with
  | .ok s' =>
    .ok ⟨s', by
      obtain ⟨j, hr⟩ := b.valid
      obtain ⟨e, _, hr'⟩ := reachable_of_post (correct C) hr h
      exact ⟨_, hr'⟩⟩
  | .error ρ => .error ρ

/-- Rebuild a ledger from its stored form. -/
def load (st : Stored) : Except LoadError (Book C) :=
  match h : SoftLean.Ledger.load (impl C) st with
  | .ok s => .ok ⟨s, load_reachable (correct C) h⟩
  | .error e => .error e

def balance (b : Book C) (a : Account) : Int := SoftLean.Ledger.balance b.state a

def size (b : Book C) : Nat := SoftLean.Ledger.size b.state

def entry (b : Book C) (i : Nat) : Option Entry := SoftLean.Ledger.entry b.state i

/-- The stored form of the ledger. -/
def save (b : Book C) : Stored := SoftLean.Ledger.save (impl C) b.state

/-- In every `Book`, the balances of all accounts in the chart sum to 0. -/
theorem conservation (b : Book C) : (C.accounts.map b.balance).sum = 0 := by
  obtain ⟨j, hr⟩ := b.valid
  exact SoftLean.Ledger.conservation (correct C) hr

/-- In every `Book`, no account is below its floor. -/
theorem floors (b : Book C) : FloorsOk C b.balance := by
  obtain ⟨j, hr⟩ := b.valid
  exact floors_respected (correct C) hr

/-- Loading what was saved from a `Book` succeeds, and everything reads the same. -/
theorem load_save (b : Book C) :
    ∃ b' : Book C, load b.save = .ok b' ∧
      (∀ a, b'.balance a = b.balance a) ∧ b'.size = b.size ∧
      (∀ i, b'.entry i = b.entry i) := by
  obtain ⟨j, hr⟩ := b.valid
  obtain ⟨s', h, hb, hs, he⟩ := load_save_same (correct C) hr
  refine ⟨⟨s', load_reachable (correct C) h⟩, ?_, hb, hs, he⟩
  unfold load
  split
  · rename_i s'' h''
    have : s'' = s' := by
      have := h''.symm.trans h
      cases this
      rfl
    subst this
    rfl
  · rename_i e h''
    have := h''.symm.trans h
    cases this

end Book

/-! ## Building a chart of accounts at run time -/

/-- The floor of account `a` according to a list of accounts with their floors. -/
def floorIn : List (Account × Option Int) → Account → Option Int
  | [], _ => none
  | (b, f) :: rest, a => if a = b then f else floorIn rest a

def floorsNonpos (rows : List (Account × Option Int)) : Bool :=
  rows.all (fun p => match p.2 with
    | some m => decide (m ≤ 0)
    | none => true)

theorem floorIn_nonpos (rows : List (Account × Option Int)) (h : floorsNonpos rows = true) :
    ∀ a m, floorIn rows a = some m → m ≤ 0 := by
  induction rows with
  | nil => intro a m hm; simp [floorIn] at hm
  | cons p rest ih =>
    obtain ⟨b, f⟩ := p
    simp only [floorsNonpos, List.all_cons, Bool.and_eq_true] at h
    intro a m hm
    simp only [floorIn] at hm
    split at hm
    · subst hm
      simpa using h.1
    · exact ih h.2 a m hm

/-- Why a list of accounts is not a chart. -/
inductive ChartError where
  /-- an account number occurs twice -/
  | duplicateAccount
  /-- a floor is above 0 -/
  | positiveFloor
  deriving Repr, DecidableEq

/-- Build a chart from a list of accounts with their floors. Fails if an
account occurs twice or a floor is above 0. -/
def Chart.build (rows : List (Account × Option Int)) : Except ChartError Chart :=
  if hn : (rows.map (·.1)).Nodup then
    if hf : floorsNonpos rows = true then
      .ok { accounts := rows.map (·.1), nodup := hn, floor := floorIn rows,
            floor_nonpos := floorIn_nonpos rows hf }
    else .error .positiveFloor
  else .error .duplicateAccount

end SoftLean.Ledger
