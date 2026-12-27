import Rotation.SlotTest

noncomputable section
namespace Rotation.Gemm

variable {S T : Set ℝ} {u l v d A B R g e : ℝ}

def ends (S : Set ℝ) (u l : ℝ) := S.Nonempty ∧ IsLUB S u ∧ IsGLB S l

theorem make_ends (ne : S.Nonempty) (bound : ∀ z ∈ S, |z-1| ≤ e) :
    ∃ u l, ends S u l := by
  have hi : BddAbove S := ⟨1+e,fun x p => by linarith only [(abs_le.mp (bound x p)).2]⟩
  have lo : BddBelow S := ⟨1-e,fun x p => by linarith only [(abs_le.mp (bound x p)).1]⟩
  exact ⟨_,_,ne,isLUB_csSup ne hi,isGLB_csInf ne lo⟩

theorem ends.width (p : ends S u l) : Gemm.width S (u-l) := by
  intro x hx y hy
  exact abs_le.mpr ⟨by linarith only [p.2.1.1 hy,p.2.2.1 hx],
    by linarith only [p.2.1.1 hx,p.2.2.1 hy]⟩

theorem ends.nn (p : ends S u l) : 0 ≤ u-l := by
  obtain ⟨x,h⟩ := p.1
  exact (abs_nonneg _).trans (p.width _ h _ h)

theorem ends.compare (p : ends S u l) (q : ends T v d)
    (na : 0 ≤ A) (nb : 0 ≤ B)
    (h : ∀ x ∈ S, ∀ y ∈ T, A*x-B*y ≤ R) : A*u-B*d ≤ R := by
  obtain ⟨z,z'⟩ := p.1
  obtain ⟨w,w'⟩ := q.1
  have left (y : ℝ) (hy : y ∈ T) : A*u-B*y ≤ R := by
    rcases na.eq_or_lt with eq|pos
    · simpa only [← eq,zero_mul] using h z z' y hy
    have t : u ≤ (R+B*y)/A := by
      apply p.2.1.2
      intro x hx
      rw [le_div_iff₀ pos]
      linarith only [h x hx y hy]
    linarith only [(le_div_iff₀ pos).mp t]
  rcases nb.eq_or_lt with eq|pos
  · simpa only [← eq,zero_mul] using left w w'
  have t : (A*u-R)/B ≤ d := by
    apply q.2.2.2
    intro y hy
    rw [div_le_iff₀ pos]
    linarith only [left y hy]
  linarith only [(div_le_iff₀ pos).mp t]

theorem ends.bound (p : ends S u l) (q : ends T v d) (hg : 1 ≤ g)
    (h : ∀ x ∈ S, ∀ y ∈ T, |(g+1)*x-(g-1)*y-2| ≤ R) :
    (g+1)*u-(g-1)*d ≤ R+2 ∧ (g-1)*v-(g+1)*l ≤ R-2 := by
  have a : 0 ≤ g+1 := by linarith
  have b := sub_nonneg.mpr hg
  exact ⟨p.compare q a b (fun x f y w => by linarith only [(abs_le.mp (h x f y w)).2]),
    q.compare p b a (fun y w x f => by linarith only [(abs_le.mp (h x f y w)).1])⟩

theorem ends.strict (p : ends S u l) (he : 0 ≤ e) (e1 : e < 1) (hg : 1 ≤ g)
    (h : ∃ x ∈ S, ∃ y ∈ S, e*(x+y) < g*(x-y)) :
    e*(u+l) < g*(u-l) := by
  obtain ⟨x,xx,y,yy,eq⟩ := h
  linarith only [eq,mul_le_mul_of_nonneg_left (p.2.1.1 xx) (show 0 ≤ g-e by linarith),
    mul_le_mul_of_nonneg_left (p.2.2.1 yy) (show 0 ≤ g+e by linarith)]

end Rotation.Gemm
