import Rotation.Matrix

noncomputable section
namespace Rotation.Gemm

variable {X : Set ℝ} {η r R t : ℝ}

/-- Interior grid gaps are at most η, and the endpoints are present. -/
def brackets (X : Set ℝ) (η : ℝ) : Prop :=
  1 ∈ X ∧ 2 ∈ X ∧ ∀ t : ℝ, 1 ≤ t → t ≤ 2 →
    ∃ x ∈ X, ∃ y ∈ X, t-η ≤ x ∧ x ≤ t ∧ t ≤ y ∧ y ≤ t+η

theorem brackets.product (b : brackets X η) (hη : 0 ≤ η) (l : 1 ≤ t) (h : t ≤ 4) :
    ∃ a ∈ X, ∃ x ∈ X, ∃ y ∈ X, t-2*η ≤ a*x ∧ a*x ≤ t ∧ t ≤ a*y ∧ a*y ≤ t+2*η := by
  rcases le_total t 2 with lt|ht
  · obtain ⟨x,hx,y,hy,l₁,h₁,l₂,h₂⟩ := b.2.2 t l lt
    exact ⟨1,b.1,x,hx,y,hy,by linarith,by linarith,by linarith,by linarith⟩
  · obtain ⟨x,hx,y,hy,l₁,h₁,l₂,h₂⟩ := b.2.2 (t/2) (by linarith) (by linarith)
    exact ⟨2,b.2.1,x,hx,y,hy,by linarith,by linarith,by linarith,by linarith⟩

/-- A slot contains one product with either sign. -/
def slot (X : Set ℝ) (p q : ℝ) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, (p = x*y ∧ q = 0) ∨ (p = 0 ∧ q = x*y)

theorem slot.main {x y : ℝ} (xx : x ∈ X) (yy : y ∈ X) : slot X (x*y) 0 :=
  ⟨x,xx,y,yy,Or.inl ⟨rfl,rfl⟩⟩

theorem slot.opp {x y : ℝ} (xx : x ∈ X) (yy : y ∈ X) : slot X 0 (x*y) :=
  ⟨x,xx,y,yy,Or.inr ⟨rfl,rfl⟩⟩

theorem slot.lower {p q : ℝ} (z : slot X p q) (hx : band X) : 1 ≤ p+q := by
  obtain ⟨x,xx,y,yy,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := z <;> simpa using (hx.pair xx yy).1

theorem slot.nonneg {p q : ℝ} (z : slot X p q) (hx : band X) : 0 ≤ p ∧ 0 ≤ q := by
  obtain ⟨x,xx,y,yy,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := z <;>
    simp [le_trans zero_le_one (hx.pair xx yy).1]

/-- Each sign receives at most four units of extra mass.  Jointly the
two slots receive at most six, even after directed rounding. -/
theorem tune_two_mass (hx : band X) (b : brackets X η) (hη : 0 ≤ η)
    (hr : 1/2 ≤ r) (hr' : r ≤ 1) (l : -4*r ≤ R) (h : R ≤ 4) :
    ∃ p q v w : ℝ, slot X p q ∧ slot X v w ∧ p+v ≤ 4 ∧ q+w ≤ 4 ∧
      p+v+(q+w) ≤ 6 ∧ 0 ≤ R + r*(p+v) - (q+w) ∧ R + r*(p+v) - (q+w) ≤ 2*η := by
  have pr : 0 < r := by linarith
  have rη : r*η ≤ η := mul_le_of_le_one_left hη hr'
  rcases le_total 2 R with hi|lo
  · obtain ⟨x,xx,_,_,x₁,x₂,_,_⟩ := b.2.2 (R/2) (by linarith) (by linarith)
    have t := slot.opp b.1 xx
    exact ⟨_,_,_,_,t,t,by norm_num,by linarith,by linarith,by linarith,by linarith⟩
  rcases le_total 0 R with pos|neg
  · obtain ⟨a,aa,x,xx,_,_,x₁,x₂,_,_⟩ := b.product hη (t:=R+2*r) (by linarith) (by linarith)
    exact ⟨_,_,_,_,slot.main b.1 b.2.1,slot.opp aa xx,by norm_num,
      by linarith,by linarith,by linarith,by linarith⟩
  rcases le_total R (-2*r) with low|mid
  · obtain ⟨_,_,y,yy,_,_,y₁,y₂⟩ := b.2.2 (-R/(2*r))
      ((le_div_iff₀ (by positivity : 0 < 2*r)).mpr (by linarith))
      ((div_le_iff₀ (by positivity : 0 < 2*r)).mpr (by linarith))
    have t := slot.main b.1 yy
    have y₃ := (div_le_iff₀ (by positivity : 0 < 2*r)).mp y₁
    have y₄ := (le_div_iff₀ (by positivity : 0 < 2*r)).mp (sub_le_iff_le_add.mpr y₂)
    exact ⟨_,_,_,_,t,t,by linarith only [(hx.2 y yy).2],by norm_num,
      by linarith only [(hx.2 y yy).2],by linarith only [y₃],by linarith only [y₄,rη]⟩
  · obtain ⟨a,aa,_,_,y,yy,_,_,y₁,y₂⟩ := b.product hη (t:=(1-R)/r)
      ((le_div_iff₀ pr).mpr (by linarith)) ((div_le_iff₀ pr).mpr (by linarith))
    have y₃ := (div_le_iff₀ pr).mp y₁
    have y₄ := (le_div_iff₀ pr).mp (sub_le_iff_le_add.mpr y₂)
    exact ⟨_,_,_,_,slot.main aa yy,slot.opp b.1 b.1,
      by linarith only [(hx.pair aa yy).2],by norm_num,
      by linarith only [(hx.pair aa yy).2],by linarith only [y₃],by linarith only [y₄,rη]⟩

/-- Projection used by the earlier, width-based bound. -/
theorem tune_two (hx : band X) (b : brackets X η) (hη : 0 ≤ η)
    (hr : 1/2 ≤ r) (hr' : r ≤ 1) (l : -4*r ≤ R) (h : R ≤ 4) :
    ∃ p q v w : ℝ, slot X p q ∧ slot X v w ∧ p+v ≤ 4 ∧ q+w ≤ 4 ∧
      0 ≤ R + r*(p+v) - (q+w) ∧ R + r*(p+v) - (q+w) ≤ 2*η := by
  obtain ⟨p,q,v,w,u,t,hp,hq,_,bounds⟩ := tune_two_mass hx b hη hr hr' l h
  exact ⟨p,q,v,w,u,t,hp,hq,bounds⟩

end Rotation.Gemm
