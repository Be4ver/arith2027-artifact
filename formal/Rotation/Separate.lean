import Rotation.Feedback

noncomputable section
namespace Rotation.Align

variable {G : ℝ → ℝ} {h s t M N a b z c W p q : ℝ} {m n d : ℕ}

theorem weighted_loss (hp : 0 ≤ h) (tr : Trace G h n s M a) (le : n ≤ d) (p : ℝ) :
    |p*a-p*s| ≤ ((1+γ h)^d-1)*(|p| * M) := by
  have nn : 0 ≤ M := (abs_nonneg _).trans (accumulate hp tr).1
  have ge : 1 ≤ 1+γ h := le_add_of_nonneg_right (gamma_nonneg hp)
  have hpow := pow_le_pow_right₀ ge le
  rw [← mul_sub,abs_mul,mul_left_comm _ |p|]
  exact mul_le_mul_of_nonneg_left
    ((accumulate hp tr).2.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hpow 1) nn))
    (abs_nonneg _)

/-- The two channels start at zero and have separate rounding histories.
No exact intermediate fusion of the two panels is assumed. The final
real weighted decoding in this statement has no extra rounding. -/
theorem separate (hp : 0 ≤ h) (l : Trace G h n s M a) (r : Trace G h m t N b)
    (ln : n ≤ d) (lm : m ≤ d)
    (ideal : |p*s+q*t-z| ≤ c*W) (mass_bound : |p| * M+|q| * N ≤ (1+c)*W) :
    |p*a+q*b-z| ≤ ((1+c)*(1+γ h)^d-1)*W := by
  have x := weighted_loss hp l ln p
  have y := weighted_loss hp r lm q
  have ge := one_le_pow₀ (le_add_of_nonneg_right (gamma_nonneg hp)) (n:=d)
  have hmass := mul_le_mul_of_nonneg_left mass_bound (sub_nonneg.mpr ge)
  have u := (abs_add_le (p*a-p*s) (q*b-q*t)).trans (add_le_add x y)
  have v := (abs_add_le (p*a-p*s+(q*b-q*t)) (p*s+q*t-z)).trans (add_le_add u ideal)
  rw [show p*a-p*s+(q*b-q*t)+(p*s+q*t-z)=p*a+q*b-z by ring] at v
  linarith only [v,hmass]

end Rotation.Align
