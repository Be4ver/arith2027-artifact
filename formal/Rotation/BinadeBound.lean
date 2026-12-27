import Rotation.BinadeSide
import Rotation.BinaryGrid
noncomputable section
namespace Rotation.Phase
open Gemm

variable {m : ℕ} {X : Set ℝ} {q : Table} {u r T : ℝ}

theorem ordered (h : Budget q u r T) (mp : 0 < m) (mu : u*(2*m)=1)
    (mesh : Samples X (T/32))
    (f g l j : ℝ → ℝ) (w z : ℝ)
    (hf : ∀ x ∈ X, Word m (f x)) (hg : ∀ x ∈ X, Word m (g x))
    (hl : ∀ x ∈ X, Word m (l x)) (hj : ∀ x ∈ X, Word m (j x))
    (o : |z*g 1*j 1| ≤ |w*f 1*l 1|)
    (ok : ∀ x ∈ X, ∀ y ∈ X, |w*f x*l y+z*g x*j y-x*y| ≤ (q.c*T)*(x*y)) :
    False := by
  let a := w*f 1*l 1
  let b := z*g 1*j 1
  have s : |a+b-1| ≤ q.c*T := by simpa only [one_mul,mul_one] using ok 1 mesh.anchor 1 mesh.anchor
  change |b| ≤ |a| at o
  have lo := (abs_le.mp s).1
  have ha : 1/3 ≤ a := by
    rcases le_total 0 a with p|p
    · rw [abs_of_nonneg p] at o; linarith only [lo,o,h.tiny,le_abs_self b]
    rw [abs_of_nonpos p] at o; linarith only [lo,o,h.tiny,le_abs_self b]
  have pos : 0 < a := by linarith
  rw [abs_of_pos pos] at o
  let R := Real.sqrt (|b| * (4*(q.c*T))/a)
  have rn : 0 ≤ R := Real.sqrt_nonneg _
  have eq : a*R^2=|b| * (4*(q.c*T)) := by
    have c := h.cp
    have t := h.tp
    unfold R
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ pos.ne']
  rcases either_side mesh f g l j w z (by linarith only [h.tiny]) pos rn rfl rfl eq ok with left|right
  · apply no_side h mp mu mesh s ha o rn eq f g (w*l 1) (z*j 1) hf hg
    · unfold a;ring
    · unfold b;ring
    · intro x hx
      simpa only [mul_one,mul_assoc,mul_left_comm,mul_comm] using ok x hx 1 mesh.anchor
    · simpa only [Slender,mul_assoc,mul_left_comm,mul_comm] using left
  · apply no_side h mp mu mesh s ha o rn eq l j (w*f 1) (z*g 1) hl hj rfl rfl _ right
    intro x hx
    simpa using ok 1 mesh.anchor x hx

theorem obstruction (h : Budget q u r T) (mp : 0 < m) (mu : u*(2*m)=1)
    (mesh : Samples X (T/32)) (f g l j : ℝ → ℝ) (w z : ℝ)
    (hf : ∀ x ∈ X, Word m (f x)) (hg : ∀ x ∈ X, Word m (g x))
    (hl : ∀ x ∈ X, Word m (l x)) (hj : ∀ x ∈ X, Word m (j x)) :
    ∃ x ∈ X, ∃ y ∈ X, (q.c*T)*(x*y) < |w*f x*l y+z*g x*j y-x*y| := by
  by_contra bad
  push Not at bad
  rcases le_total |z*g 1*j 1| |w*f 1*l 1| with hi|hi
  · exact ordered h mp mu mesh f g l j w z hf hg hl hj hi bad
  apply ordered h mp mu mesh g f j l z w hg hf hj hl hi
  intro x hx y hy
  rw [add_comm (z*g x*j y)]
  exact bad x hx y hy

theorem lower (h : Budget q u r T) (mp : 0 < m) (mu : u*(2*m)=1)
    (mesh : Samples X (T/32)) : q.c*T ≤ optimum m X := by
  apply le_csInf ⟨_,scalar_one⟩
  rintro e ⟨f,g,l,j,w,z,hf,hg,hl,hj,bound⟩
  obtain ⟨x,hx,y,hy,hit⟩ := obstruction h mp mu mesh f g l j w z hf hg hl hj
  have pp := mul_pos (zero_lt_one.trans_le (mesh.bounds _ hx).1)
    (zero_lt_one.trans_le (mesh.bounds _ hy).1)
  have u₁ := hit.trans_le (bound x hx y hy)
  simp only [abs_of_pos pp] at u₁
  exact (lt_of_mul_lt_mul_right u₁ pp.le).le

theorem relative_half (mp : 0 < m) (mu : u*(2*m)=1)
    (up : 0 < u) (us : u ≤ 1/2048) (rp : 0 < r) (sq : u=r^2)
    (mesh : Samples X (u*r/32)) : 1/2*(u*r) ≤ optimum m X :=
  lower (wide_budget up us rp sq) mp mu mesh

theorem relative_third (mp : 0 < m) (mu : u*(2*m)=1)
    (up : 0 < u) (us : u ≤ 1/256) (rp : 0 < r) (sq : u=r^2)
    (mesh : Samples X (u*r/32)) : 1/3*(u*r) ≤ optimum m X :=
  lower (coarse_budget up us rp sq) mp mu mesh

theorem binary_dense (eps : ℝ) (h : 1/16777216 ≤ eps/4) : Samples binaryInputs eps := by
  refine ⟨input_brackets.1,input_basic.2,?_⟩
  intro x xl xu
  obtain ⟨n,a,b,c⟩ := Local.mesh (s:=8388608) (x:=x) (l:=8388608) (h:=16777216)
    (by norm_num) (by norm_num;linarith only [xl]) (by norm_num;linarith only [xu])
  exact ⟨_,grid_point a b,c.trans (by linarith only [h])⟩

theorem binary_floor : (53947:ℝ)/10000000000 ≤ optimum 1024 binaryInputs := by
  let r := Real.sqrt (1/2048)
  have rp : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have sq : (1:ℝ)/2048=r^2 := (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2048)).symm
  apply le_trans _ (relative_half (m:=1024) (u:=1/2048) (by norm_num) (by norm_num)
    (by norm_num) le_rfl rp sq (binary_dense _ (by nlinarith only [sq,rp])))
  nlinarith only [sq,rp]

theorem bfloat_floor : (1:ℝ)/12288 ≤ optimum 128 binaryInputs := by
  exact le_trans (by norm_num : (1:ℝ)/12288 ≤ 1/3*(1/256*(1/16))) <|
    relative_third (m:=128) (u:=1/256) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (binary_dense _ (by norm_num))

end Rotation.Phase
