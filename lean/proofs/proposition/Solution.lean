-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour

open Equiv D5.S3.Combinatorics.FundamentalBijection

private theorem foataWord_eq_ofFn {n : ℕ} (p : Perm (Fin (n + 1))) :
    MaoRowFour.foataWord p = List.ofFn (fun i => MaoFoatic.foataForward p i) := by
  have hmax : Finset.univ.filter (MaoRowFour.IsCycleMax p) =
      Finset.univ.filter (MaoFoatic.IsCycleMax p) := by
    ext x
    simp [MaoRowFour.IsCycleMax, MaoFoatic.IsCycleMax]
  unfold MaoRowFour.foataWord
  rw [hmax]
  change MaoFoatic.canonicalWord p = _
  apply List.ext_getElem
  · simp [MaoFoatic.length_canonicalWord]
  · intro i hword hofFn
    rw [List.getElem_ofFn]
    rfl

private theorem foataWord_injective {n : ℕ} :
    Function.Injective (@MaoRowFour.foataWord n) := by
  intro p q h
  rw [foataWord_eq_ofFn, foataWord_eq_ofFn, List.ofFn_inj] at h
  exact MaoFoatic.foata.injective (Equiv.ext (congrFun h))

private theorem rotatedWord_eq {n : ℕ} (w : Perm (Fin (n + 1))) :
    (List.ofFn (fun i => w i)).reverse.map Fin.rev =
      List.ofFn (fun i => MaoFoaticTableFour.rotation w i) := by
  apply List.ext_getElem
  · simp
  · intro i hrot hw
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    change _ = (w (Fin.rev ⟨i, by simpa using hw⟩)).rev
    apply congrArg (fun j : Fin (n + 1) => (w j).rev)
    apply Fin.ext
    simp [Fin.rev]

private theorem rotationReversal_eq {n : ℕ} (p : Perm (Fin (n + 1))) :
    MaoRowFour.rotationReversal p =
      MaoFoaticTableFour.foatic MaoFoaticTableFour.rotation MaoFoatic.reversal p := by
  let rotated := MaoFoaticTableFour.rotation (MaoFoatic.foataForward p)
  have hword : MaoRowFour.foataWord (MaoFoatic.foataInverse rotated) =
      (MaoRowFour.foataWord p).reverse.map Fin.rev := by
    rw [foataWord_eq_ofFn, MaoFoatic.foataForward_foataInverse, foataWord_eq_ofFn,
      rotatedWord_eq]
  change Fin.revPerm.trans
    (Function.invFun (@MaoRowFour.foataWord n) ((MaoRowFour.foataWord p).reverse.map Fin.rev)) =
    Fin.revPerm.trans (MaoFoatic.foataInverse rotated)
  rw [← hword, Function.leftInverse_invFun foataWord_injective]

theorem wishpool_solution : wishpool_target_prop := by
  intro n p
  rw [rotationReversal_eq]
  exact MaoFoaticTableFour.table4_row4 p
