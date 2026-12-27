import Rotation.FiniteDot

noncomputable section
namespace Rotation.Finite
open Local Gemm

variable {k : ℕ} {K : ℝ → ℝ → ℝ}

theorem seventeen_ppm (hk : 16 ≤ k) (hu : k ≤ 2^100)
    (scheme : usesHalf (signed binaryInputs) K) :
    ∃ x y : Fin k → ℝ, (∀ i, x i ∈ signed binaryInputs) ∧ (∀ i, y i ∈ signed binaryInputs) ∧
      0 < |∑ i, x i*y i| ∧ (∑ i, |x i*y i|) ≤ 4*|∑ i, x i*y i| ∧
      ∀ D, Nearest (∑ i, K (x i) (y i)) D →
         1782839/100000000000 * |∑ i, x i*y i| < |D-∑ i, x i*y i| := by
  have bad : ¬ signedBound binaryInputs K 1 1 k 4 (1788800/100000000000) := by
    intro safe
    apply (ppm16 (by norm_num : 0 < 1) (by norm_num : 0 < 1) hk).not_ge
    apply csInf_le values_low
    refine ⟨by norm_num,K,scheme.legal_code,?_⟩
    rintro i hi
    have eq : i=k := hi
    exact eq.symm ▸ safe
  unfold signedBound at bad
  push Not at bad
  obtain ⟨A,B,ia,ib,p,cap,loss⟩ := bad
  unfold Gemm.err at loss
  rw [one] at p
  rw [one,one] at cap loss
  let x := A 0
  let y := fun i => B i 0
  obtain ⟨low,up⟩ := range_sum hu x y (ia 0) (fun i => ib i 0)
  have step : (∑ i, |x i*y i|) ≤ 4*|∑ i, x i*y i| :=
    (le_abs_self _).trans cap
  refine ⟨x,y,ia 0,fun i => ib i 0,p,step,?_⟩
  intro D rd
  have l : 1/2 ≤ |∑ i, x i*y i| := by
    have k' : (16:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [low,step,k']
  have f : 1788800/100000000000*|∑ i, x i*y i| ≤
      |(∑ i, K (x i) (y i))-∑ i, x i*y i| := by
    exact loss.le
  have q := project l up (by norm_num) (by norm_num) f rd
  linarith only [q,l]

end Rotation.Finite
