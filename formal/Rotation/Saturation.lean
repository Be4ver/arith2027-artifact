import Rotation.GridBound
import Rotation.BinaryGrid

noncomputable section
namespace Rotation.Gemm

variable {a b k : ℕ} {G : ℝ}

/-- Saturation means that even an unrestricted signed scheme cannot give
a smaller worst relative error than the zero decoder. This uses a sufficient
condition, without any asserted optimality of the cutoff. -/
theorem saturated (ha : 0 < a) (hb : 0 < b) (hk : 3 ≤ k) (hg : 3 ≤ G)
    (cut : 1 ≤ refined k G (1/8388608)*(2865/1000000000)) :
    atLength 1024 binaryInputs a b G k = 1 := by
  have v := grid_fixed (m:=1024) ha hb hk input_basic input_brackets (by norm_num) hg
  have t : 1 ≤ refined k G (1/8388608)*optimum 1024 binaryInputs :=
    cut.trans (mul_le_mul_of_nonneg_left scalar_floor (by linarith only [cut]))
  exact le_antisymm (v.2.trans (min_le_left _ _)) ((le_min le_rfl t).trans v.1)

/-- Two concrete consequences with full binary32 inputs in the unit binade
and its negative, and channels of eleven bits with unbounded exponents. -/
theorem binary_saturation (ha : 0 < a) (hb : 0 < b) :
    atLength 1024 binaryInputs a b (2^19) 64 = 1 ∧
      atLength 1024 binaryInputs a b 350000 8192 = 1 := by
  constructor
  · exact saturated ha hb (by norm_num) (by norm_num) (by norm_num [refined,budget])
  · exact saturated ha hb (by norm_num) (by norm_num) (by norm_num [refined,budget])

end Rotation.Gemm
