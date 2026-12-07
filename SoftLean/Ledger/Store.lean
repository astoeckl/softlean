import Std.Data.String.ToInt
import SoftLean.Ledger.Theory
/-!
# Ledger core – persistence (NOT trusted, checked by the kernel)

A ledger is stored as the list of its requests, one line per request, each line
a list of decimal integers:

* transaction: `0 a₁ m₁ a₂ m₂ …` (account and amount of each posting)
* reversal of entry `i`: `1 i`

Loading decodes the lines and replays the requests through `post`. So the
checked core validates everything that is loaded.

This file works on lines that are already split into tokens. Joining tokens
with spaces and lines with newlines, and reading and writing the file, is left
to the caller.
-/
namespace SoftLean.Ledger

/-! ## Requests as lists of integers -/

def encodePostings : List Posting → List Int
  | [] => []
  | p :: ps => (p.account : Int) :: p.amount :: encodePostings ps

def decodePostings : List Int → Option (List Posting)
  | [] => some []
  | [_] => none
  | a :: m :: ts =>
    if 0 ≤ a then (decodePostings ts).map (fun ps => ⟨a.toNat, m⟩ :: ps) else none

def encodeRequest : Request → List Int
  | .txn t => 0 :: encodePostings t.postings
  | .reversal i => [1, (i : Int)]

def decodeRequest : List Int → Option Request
  | [] => none
  | k :: ts =>
    if k = 0 then (decodePostings ts).map (fun ps => .txn ⟨ps⟩)
    else if k = 1 then
      match ts with
      | [i] => if 0 ≤ i then some (.reversal i.toNat) else none
      | _ => none
    else none

theorem decodePostings_encode (ps : List Posting) :
    decodePostings (encodePostings ps) = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h : (0 : Int) ≤ (p.account : Int) := Int.natCast_nonneg _
    simp [encodePostings, decodePostings, ih, h]

theorem decodeRequest_encode (r : Request) : decodeRequest (encodeRequest r) = some r := by
  cases r with
  | txn t => simp [encodeRequest, decodeRequest, decodePostings_encode]
  | reversal i =>
    have h : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg _
    simp [encodeRequest, decodeRequest, h]

/-! ## Integers as decimal text -/

def renderLine (ts : List Int) : List String := ts.map Int.repr

def parseLine : List String → Option (List Int)
  | [] => some []
  | w :: ws =>
    match w.toInt?, parseLine ws with
    | some a, some as => some (a :: as)
    | _, _ => none

theorem parseLine_render (ts : List Int) : parseLine (renderLine ts) = some ts := by
  induction ts with
  | nil => rfl
  | cons a as ih =>
    have ih' : parseLine (List.map Int.repr as) = some as := ih
    simp [renderLine, parseLine, ih']

/-! ## The stored form -/

/-- A stored ledger: one line per request, each line a list of tokens. -/
abbrev Stored := List (List String)

def encode (rs : List Request) : Stored := rs.map (fun r => renderLine (encodeRequest r))

def decode : Stored → Option (List Request)
  | [] => some []
  | l :: ls =>
    match (parseLine l).bind decodeRequest, decode ls with
    | some r, some rs => some (r :: rs)
    | _, _ => none

/-- **Round trip.** Decoding what was encoded returns the same requests. -/
theorem decode_encode (rs : List Request) : decode (encode rs) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have ih' : decode (List.map (fun r => renderLine (encodeRequest r)) rs) = some rs := ih
    simp [encode, decode, parseLine_render, decodeRequest_encode, ih']

/-! ## Saving and loading -/

/-- Why loading failed. -/
inductive LoadError where
  /-- the stored form is not a list of requests -/
  | malformed
  /-- a stored request was rejected by the core for reason `ρ` -/
  | rejected (ρ : Reason)
  deriving Repr, DecidableEq

/-- The stored form of the ledger in state `s`. -/
def save (I : Impl) (s : I.State) : Stored :=
  encode ((journalOf I s).map Entry.request)

/-- Rebuild a ledger from its stored form by replaying every request. -/
def load (I : Impl) (st : Stored) : Except LoadError I.State :=
  match decode st with
  | none => .error .malformed
  | some rs =>
    match replay I rs with
    | .ok s => .ok s
    | .error ρ => .error (.rejected ρ)

/-- **Recovery.** Loading what was saved from a reachable state succeeds and
leads to a state with exactly the same journal. -/
theorem load_save {C : Chart} {I : Impl} (hc : Correct C I) {s : I.State} {j : Journal}
    (hr : Reachable C I s j) : ∃ s', load I (save I s) = .ok s' ∧ Reachable C I s' j := by
  obtain ⟨s', h, hr'⟩ := replay_journal hc hr
  refine ⟨s', ?_, hr'⟩
  simp [load, save, journalOf_eq hc hr, decode_encode, h]

/-- **After recovery, everything reads the same.** Balances, size and journal
entries of the loaded state are those of the saved state. -/
theorem load_save_same {C : Chart} {I : Impl} (hc : Correct C I) {s : I.State}
    {j : Journal} (hr : Reachable C I s j) :
    ∃ s', load I (save I s) = .ok s' ∧
      (∀ a, I.balance s' a = I.balance s a) ∧
      I.size s' = I.size s ∧
      (∀ i, I.entry s' i = I.entry s i) := by
  obtain ⟨s', h, hr'⟩ := load_save hc hr
  refine ⟨s', h, ?_, ?_, ?_⟩
  · intro a
    rw [hc.balance_eq hr' a, hc.balance_eq hr a]
  · rw [hc.size_eq hr', hc.size_eq hr]
  · intro i
    rw [hc.entry_eq hr' i, hc.entry_eq hr i]

/-- **Whatever loads is valid.** If loading succeeds, the resulting state is
reachable. A damaged or manipulated stored form cannot produce a state that
violates the rules of the ledger. -/
theorem load_reachable {C : Chart} {I : Impl} (hc : Correct C I) {st : Stored}
    {s : I.State} (h : load I st = .ok s) : ∃ j, Reachable C I s j := by
  unfold load at h
  split at h
  · cases h
  · split at h
    · rename_i hrep
      cases h
      obtain ⟨j, hr, _⟩ := replay_reachable hc hrep
      exact ⟨j, hr⟩
    · cases h

end SoftLean.Ledger
