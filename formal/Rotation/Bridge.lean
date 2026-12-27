import Rotation.Copies
noncomputable section
namespace Rotation.Align
open Local Dual Gemm

/-- A single pair defeats all four lengths and all allowed group exponents.
The groups in each of the two channels start from zero and are reduced
separately. The two real coefficients are applied only after those reductions. -/
theorem uniform_failure (f g h l : ℝ → ℝ) (w v : ℝ)
    (hf : ∀ x ∈ binaryInputs, F16 (f x)) (hg : ∀ x ∈ binaryInputs, F16 (g x))
    (hh : ∀ x ∈ binaryInputs, F16 (h x)) (hl : ∀ x ∈ binaryInputs, F16 (l x)) :
    ∃ x ∈ binaryInputs, ∃ y ∈ binaryInputs,
      ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ G : ℝ → ℝ, Closest F32 G →
      ∀ e j s t : ℕ → ℝ → ℤ, Permitted e j (f x*h y) → Permitted s t (g x*l y) →
      ∀ D : ℝ, Nearest (w*copies G e j (f x*h y) i+v*copies G s t (g x*l y) i) D →
      938127/100000000000*|16*(i:ℝ)*(x*y)| < |D-16*(i:ℝ)*(x*y)| := by
  let K (x y : ℝ) := w*f x*h y+v*g x*l y
  have legal : Rotation.Finite.usesHalf binaryInputs K := ⟨f,g,h,l,w,v,hf,hg,hh,hl,fun _ _ _ _ => rfl⟩
  have bad : ¬ ∀ x ∈ binaryInputs, ∀ y ∈ binaryInputs,
      |K x y-x*y| ≤ 944088/100000000000*|x*y| := by
    intro good
    have cut : optimum 1024 binaryInputs ≤ 944088/100000000000 :=
      csInf_le ⟨0,fun _ a => scalar_nn input_basic a⟩ (scalar_iff.mpr ⟨K,legal.legal_code,good⟩)
    linarith only [cut,Chase.binary_floor]
  push Not at bad
  obtain ⟨x,hx,y,hy,fail⟩ := bad
  refine ⟨x,hx,y,hy,?_⟩
  intro i il ih G c e j s t p q D near
  rw [four_groups c (product (hf x hx) (hh y hy)) p ih,
      four_groups c (product (hg x hx) (hl y hy)) q ih,
      show w*(16*(i:ℝ)*(f x*h y))+v*(16*(i:ℝ)*(g x*l y))=16*i*K x y by unfold K; ring] at near
  have k1 : 1 ≤ (i:ℝ) := by exact_mod_cast il
  have k4 : (i:ℝ) ≤ 4 := by exact_mod_cast ih
  have ip : 0 < 16*(i:ℝ) := by linarith only [k1]
  obtain ⟨a,b⟩ := input_basic.pair hx hy
  have lo : 1/2 ≤ |16*(i:ℝ)*(x*y)| := by
    rw [abs_of_pos (mul_pos ip (zero_lt_one.trans_le a))]
    linarith only [mul_le_mul k1 a (by norm_num) (by positivity)]
  have up : |16*(i:ℝ)*(x*y)| ≤ 2^109 := by
    rw [abs_of_pos (mul_pos ip (zero_lt_one.trans_le a))]
    linarith only [mul_le_mul k4 b (by linarith only [a]) (by norm_num)]
  have large : 944088/100000000000*|16*(i:ℝ)*(x*y)| ≤ |16*i*K x y-16*i*(x*y)| := by
    rw [← mul_sub,abs_mul (16*(i:ℝ)) (x*y),abs_mul (16*(i:ℝ)) (K x y-x*y),abs_of_pos ip]
    linarith only [mul_lt_mul_of_pos_left fail ip]
  have h' := Rotation.Finite.project lo up (by norm_num) (by norm_num) large near
  linarith only [lo,h']
end Rotation.Align
