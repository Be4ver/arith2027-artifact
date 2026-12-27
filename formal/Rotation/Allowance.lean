import Rotation.Reserve

noncomputable section
namespace Rotation.Gemm

theorem interpolate_allowance {P Q H L e g V : ℝ}
    (gap : 0 < P-Q) (hg : 1 ≤ g) (lo : g*(P-Q) ≤ P+Q) (nv : 0 ≤ V)
    (base : |H-1| ≤ e) (mix : |P*H-Q*L-(P-Q)| ≤ e*(P-Q)+4*(P+Q)*V) :
    |(g+1)*H-(g-1)*L-2| ≤ 2*e+8*g*V := by
  obtain ⟨ml,mh⟩ := abs_le.mp mix
  obtain ⟨hl,hh⟩ := abs_le.mp base
  apply abs_le.mpr
  constructor
  · rcases le_total (L-H) (8*V) with h|h
    · linarith only [hl,nv,mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h)]
    · apply (mul_le_mul_iff_left₀ gap).mp
      linarith only [ml,mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr h)]
  · rcases le_total (H-L) (8*V) with h|h
    · linarith only [hh,nv,mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h)]
    · apply (mul_le_mul_iff_left₀ gap).mp
      linarith only [mh,mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr h)]

/-- Eliminate the discrepancy due to the two free slots. -/
theorem slot_cost {k W U P Q T Z H L e : ℝ}
    (pk : 0 < k) (mass : k ≤ P+Q) (nw : 0 ≤ W) (nu : 0 ≤ U)
    (h : |T-(P-Q)| ≤ e*(P-Q))
    (diff : |T-(P*H-Q*L)| ≤ Z) (cost : Z ≤ 4*W+4*U) :
    |P*H-Q*L-(P-Q)| ≤ e*(P-Q)+4*(P+Q)*((W+U)/k) := by
  have add : Z ≤ 4*(P+Q)*((W+U)/k) := by
    rw [← mul_div_assoc,le_div_iff₀ pk]
    linarith only [mul_le_mul_of_nonneg_right cost pk.le,
      mul_le_mul_of_nonneg_right mass (add_nonneg nw nu)]
  obtain ⟨d₁,d₂⟩ := abs_le.mp (diff.trans add)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith only [d₂,h₁],by linarith only [d₁,h₂]⟩

end Rotation.Gemm
