import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Cycle.Concrete

open Equiv Equiv.Perm

/-- A cycle representative is the largest element in its cycle. -/
def MaoRowFour.IsCycleMax {n : ℕ} (p : Perm (Fin (n + 1))) (x : Fin (n + 1)) : Prop :=
  ∀ y, p.SameCycle x y → y ≤ x

instance {n : ℕ} (p : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    Decidable (MaoRowFour.IsCycleMax p x) := by
  unfold MaoRowFour.IsCycleMax
  infer_instance

/-- Read the cycle starting at its representative, including singleton cycles. -/
def MaoRowFour.cycleWord {n : ℕ} (p : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    List (Fin (n + 1)) :=
  if p x = x then [x] else p.toList x

/-- The Foata word, with cycles read in increasing order of their maxima. -/
def MaoRowFour.foataWord {n : ℕ} (p : Perm (Fin (n + 1))) : List (Fin (n + 1)) :=
  ((Finset.univ.filter (MaoRowFour.IsCycleMax p)).sort (· ≤ ·)).flatMap
    (MaoRowFour.cycleWord p)

/-- Reverse and complement the Foata word, take its inverse Foata image,
then reverse the positions of that permutation. -/
noncomputable def MaoRowFour.rotationReversal {n : ℕ} (p : Perm (Fin (n + 1))) :
    Perm (Fin (n + 1)) :=
  let rotated := (MaoRowFour.foataWord p).reverse.map Fin.rev
  let inverseImage := Function.invFun (@MaoRowFour.foataWord n) rotated
  Fin.revPerm.trans inverseImage

/-- The integer indicator that the given position is fixed. -/
def MaoRowFour.fix {n : ℕ} (p : Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  if p i = i then 1 else 0

/-- The function specified in Table 4, row 4. -/
def MaoRowFour.f {n : ℕ} (p : Perm (Fin (n + 1))) : ℤ :=
  MaoRowFour.fix p 0 + (if p (Fin.last n) = 0 then 1 else 0)

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p : Perm (Fin (n + 1))),
    MaoRowFour.fix p 0 - MaoRowFour.fix p (Fin.last n) =
      MaoRowFour.f p - MaoRowFour.f (MaoRowFour.rotationReversal p)
