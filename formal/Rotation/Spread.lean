import Rotation.Mixture

noncomputable section
namespace Rotation.Gemm

variable {e g : ℝ}

/-- If a sign class cannot be rescaled to relative error e/g, it contains
a pair whose multiplicative spread is strictly too large. -/
theorem spread {S : Set ℝ} (ne : S.Nonempty) (he : 0 ≤ e) (e1 : e < 1)
    (hg : 1 ≤ g) (pos : ∀ z ∈ S, 1-e ≤ z)
    (no : ∀ c : ℝ, (∀ z ∈ S, |c*z-1| ≤ e/g) → False) :
    ∃ H ∈ S, ∃ L ∈ S, e*(H+L) < g*(H-L) := by
  by_contra! hn
  have pg : 0 < g := by linarith
  have low : 1-e ≤ sInf S := le_csInf ne pos
  have pm : 0 < sInf S := by linarith
  apply no ((g-e)/(g*sInf S))
  intro z hz
  have zl := csInf_le (show BddBelow S from ⟨_,pos⟩) hz
  have zh : (g-e)*z/(g+e) ≤ sInf S := by
    apply le_csInf ne
    intro t ht
    apply (div_le_iff₀ (by linarith : 0 < g+e)).mpr
    linarith only [hn z hz t ht]
  apply abs_le.mpr
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left zl (show 0 ≤ g-e by linarith)]
  · field_simp
    linarith only [(div_le_iff₀ (by linarith : 0 < g+e)).mp zh]

/-- Interpolate linearly between the all-dominant test and a feasible mixture. -/
theorem interpolate {P Q H L : ℝ}
    (gap : 0 < P-Q) (hg : 1 ≤ g) (lo : g*(P-Q) ≤ P+Q)
    (base : |H-1| ≤ e) (mix : |P*H-Q*L-(P-Q)| ≤ e*(P-Q)) :
    |(g+1)*H-(g-1)*L-2| ≤ 2*e := by
  obtain ⟨ml,mh⟩ := abs_le.mp mix
  obtain ⟨hl,hh⟩ := abs_le.mp base
  apply abs_le.mpr
  rcases le_total H L with h|h
  · constructor
    · apply (mul_le_mul_iff_left₀ gap).mp
      linarith only [ml,mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr h)]
    · linarith only [hh,mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h)]
  · constructor
    · linarith only [hl,mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h)]
    · apply (mul_le_mul_iff_left₀ gap).mp
      linarith only [mh,mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr h)]

/-- The two signs cannot both have excessive spread. No symmetry is needed. -/
theorem combine_signs {S T : Set ℝ} (he : 0 ≤ e) (e1 : e < 1)
    (s : ∃ H ∈ S, ∃ L ∈ S, e*(H+L) < g*(H-L))
    (t : ∃ H ∈ T, ∃ L ∈ T, e*(H+L) < g*(H-L))
    (st : ∀ h ∈ S, ∀ l ∈ T, |(g+1)*h-(g-1)*l-2| ≤ 2*e)
    (ts : ∀ h ∈ T, ∀ l ∈ S, |(g+1)*h-(g-1)*l-2| ≤ 2*e) : False := by
  obtain ⟨H,p,L,q,x⟩ := s
  obtain ⟨H',p',L',q',y⟩ := t
  have a := add_le_add (abs_le.mp (st _ p _ q')).2 (abs_le.mp (ts _ p' _ q)).2
  have b := add_le_add (abs_le.mp (st _ q _ p')).1 (abs_le.mp (ts _ q' _ p)).1
  linarith only [x,y,mul_le_mul_of_nonneg_left a (show 0 ≤ 1-e by linarith),
    mul_le_mul_of_nonneg_left b (show 0 ≤ 1+e by linarith)]

end Rotation.Gemm
