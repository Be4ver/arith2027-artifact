import Rotation.FiniteRound
import Rotation.ShortRound

noncomputable section
namespace Rotation.Finite
open Local Gemm

variable {k : ℕ} {K : ℝ → ℝ → ℝ}

def usesHalf (X : Set ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∃ f g h j : ℝ → ℝ, ∃ w z : ℝ,
    (∀ x ∈ X, F16 (f x)) ∧ (∀ x ∈ X, F16 (g x)) ∧
    (∀ x ∈ X, F16 (h x)) ∧ (∀ x ∈ X, F16 (j x)) ∧
    ∀ x ∈ X, ∀ y ∈ X, K x y = w*f x*h y+z*g x*j y

theorem usesHalf.legal_code {X : Set ℝ} (c : usesHalf X K) : legal 1024 X K := by
  obtain ⟨f,g,h,j,w,z,hf,hg,hh,hj,v⟩ := c
  exact ⟨f,g,h,j,w,z,fun _ a => subformat (hf _ a),fun _ a => subformat (hg _ a),
    fun _ a => subformat (hh _ a),fun _ a => subformat (hj _ a),v⟩

theorem one (M : Mat 1 1) : fro M = |M 0 0| := by
  simp [fro,Real.sqrt_sq_eq_abs]

theorem range_sum (hk : k ≤ 2^100) (x y : Fin k → ℝ)
    (hx : ∀ i, x i ∈ signed binaryInputs) (hy : ∀ i, y i ∈ signed binaryInputs) :
    (k:ℝ) ≤ ∑ i, |x i*y i| ∧ |∑ i, x i*y i| ≤ 2^109 := by
  have test (i : Fin k) : 1 ≤ |x i*y i| ∧ |x i*y i| ≤ 4 := by
    rw [abs_mul]
    exact input_basic.pair (hx i) (hy i)
  have m : (∑ i, (1:ℝ)) ≤ ∑ i, |x i*y i| := Finset.sum_le_sum (fun i _ => (test i).1)
  have u : (∑ i, |x i*y i|) ≤ ∑ _ : Fin k, (4:ℝ) :=
    Finset.sum_le_sum (fun i _ => (test i).2)
  have k' : (k:ℝ) ≤ 2^100 := by exact_mod_cast hk
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at u m
  exact ⟨m,(Finset.abs_sum_le_sum_abs _ _).trans (by linarith only [u,k'])⟩

/-- One input defeats all nearest-to-finite binary32 outputs, ties allowed.
The sign and magnitude maps on the two sides need not agree. -/
theorem ten_ppm (hk : 11 ≤ k) (hu : k ≤ 2^100)
    (scheme : usesHalf (signed binaryInputs) K) :
    ∃ x y : Fin k → ℝ, (∀ i, x i ∈ signed binaryInputs) ∧ (∀ i, y i ∈ signed binaryInputs) ∧
      0 < |∑ i, x i*y i| ∧ (∑ i, |x i*y i|) ≤ 4*|∑ i, x i*y i| ∧
      ∀ D, Nearest (∑ i, K (x i) (y i)) D →
         1072997/100000000000 * |∑ i, x i*y i| < |D-∑ i, x i*y i| := by
  obtain ⟨A,B,ia,ib,p,cap,bad⟩ := short_failure (a:=1) (b:=1)
    (by norm_num) (by norm_num) hk scheme.legal_code (by norm_num) ppm11.1
    (h:=0) le_rfl (by norm_num)
  have loss := bad (prod K A B) (by intro i j;simp)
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
    have k' : (11:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [low,step,k']
  have f : 1078958/100000000000*|∑ i, x i*y i| ≤
      |(∑ i, K (x i) (y i))-∑ i, x i*y i| := by
    simpa only [sub_zero,zero_mul,one_mul] using loss
  have q := project l up (by norm_num) (by norm_num) f rd
  linarith only [q,l]

theorem nine_ppm (hk : 0 < k) (hu : k ≤ 2^100)
    (scheme : usesHalf binaryInputs K) :
    ∃ x y : Fin k → ℝ, (∀ i, x i ∈ binaryInputs) ∧ (∀ i, y i ∈ binaryInputs) ∧
      0 < |∑ i, x i*y i| ∧
      ∀ D, Nearest (∑ i, K (x i) (y i)) D →
         938127/100000000000 * |∑ i, x i*y i| < |D-∑ i, x i*y i| := by
  have bad : ¬ ∀ x ∈ binaryInputs, ∀ y ∈ binaryInputs,
      |K x y-x*y| ≤ 944088/100000000000*|x*y| := by
    intro good
    have cut : optimum 1024 binaryInputs ≤ 944088/100000000000 :=
      csInf_le ⟨0,fun _ h => scalar_nn input_basic h⟩ (scalar_iff.mpr ⟨K,scheme.legal_code,good⟩)
    linarith only [cut,Chase.binary_floor]
  push Not at bad
  obtain ⟨r,rr,t,tt,lt⟩ := bad
  let A : Mat 1 k := fun _ _ => r
  let B : Mat k 1 := fun _ _ => t
  have ia : inside A binaryInputs := fun _ _ => rr
  have ib : inside B binaryInputs := fun _ _ => tt
  have loss : 944088/100000000000*fro (ref A B) < fro (err K A B) :=
    lt_of_not_ge fun v => lt.not_ge (cancel_repeat (by norm_num) (by norm_num) hk v)
  rw [one,one] at loss
  let x := A 0
  let y := fun i => B i 0
  obtain ⟨low,up⟩ := range_sum hu x y (fun i => input_basic.first (ia 0 i))
    (fun i => input_basic.first (ib i 0))
  have l : 1/2 ≤ |∑ i, x i*y i| := by
    have k' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have t (i) : |x i*y i|=x i*y i :=
      abs_of_pos (mul_pos (input_basic.pos (ia 0 i)) (input_basic.pos (ib i 0)))
    simp only [t] at low
    linarith only [k',low,le_abs_self (∑ i, x i*y i)]
  have ideal : 944088/100000000000*|∑ i, x i*y i| ≤
      |(∑ i, K (x i) (y i))-∑ i, x i*y i| := by
    change 944088/100000000000*|∑ i, x i*y i| <
      |(∑ i, K (x i) (y i))-∑ i, x i*y i| at loss
    exact loss.le
  refine ⟨x,y,ia 0,fun i => ib i 0,by linarith only [l],?_⟩
  intro D rd
  have q := project l up (by norm_num) (by norm_num) ideal rd
  linarith only [q,l]

end Rotation.Finite
