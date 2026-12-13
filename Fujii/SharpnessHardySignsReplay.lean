import Fujii.SharpnessHardySignsEval

/-! Exact replay of an endpoint numerator in consecutive blocks of odd bases.
The block sums are integer witnesses. The equality for each block uses the original
rounded power recurrence and the original parity at its first index. -/
namespace Fujii.SharpnessHardySigns.Replay

structure Block where
  nodes : List Node
  value : Gaussian

def blockSum (c : Params) (p d : ℤ) (start : ℕ) (nodes : List Node) : Gaussian :=
  sweep (fun n v ↦ scaleGaussian v.weight (signedAt c p d n v)) start nodes

def summed : List Block → Gaussian
  | [] => (0, 0)
  | b :: bs => plus b.value (summed bs)

def verified (c : Params) (p d : ℤ) : ℕ → List Block → Prop
  | _, [] => True
  | start, b :: bs => blockSum c p d start b.nodes = b.value ∧
                        verified c p d (start + b.nodes.length) bs

private theorem blockSum_append (c : Params) (p d : ℤ) (start : ℕ) (xs ys : List Node) :
    blockSum c p d start (xs ++ ys) = plus (blockSum c p d start xs)
      (blockSum c p d (start + xs.length) ys) := by
  induction xs generalizing start with
  | nil => simp [blockSum, sweep, plus]
  | cons x xs ih =>
    simp only [List.cons_append, blockSum, sweep] at ih ⊢
    rw [ih]
    simp only [List.length_cons, plus]
    rw [show start+1+xs.length = start+(xs.length+1) by omega]
    simp only [add_assoc]

private theorem sum_eq (c : Params) (p d : ℤ) (start : ℕ) (bs : List Block)
    (hv : verified c p d start bs) : blockSum c p d start (bs.map Block.nodes).flatten = summed bs := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hb, hs⟩ := hv
    simp only [List.map_cons, List.flatten_cons, summed]
    rw [blockSum_append, hb, ih _ hs]

/-- Every accepted block sum refers to its consecutive part of the same node list. -/
theorem endpoint_of_blocks (c : Params) (p d : ℤ) (center : Gaussian) (nodes : List Node)
    (bs : List Block) (hn : nodes = (bs.map Block.nodes).flatten) (hv : verified c p d 0 bs)
    (hi : inside (256*d) (totalDen c) (summed bs) center = true) :
    endpointCheck c nodes p d center = true := by
  unfold endpointCheck numerator
  rw [hn, ← blockSum, sum_eq _ _ _ _ _ hv]
  exact hi

end Fujii.SharpnessHardySigns.Replay
