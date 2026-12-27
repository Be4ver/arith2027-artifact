import Rotation.TwoUpper

noncomputable section
namespace Rotation.HalfSource
open Gemm

def source : Set ℝ := {x | ∃ n : ℕ, 1024 ≤ n ∧ n ≤ 2048 ∧ x=(n:ℝ)/1024}

/-- On a tie, choose the even primary index before the upper-range repair. -/
def primary (n : ℕ) :=
  let i := (n+4)/8 - (if n%16=4 then 1 else 0)
  if 8*n>2048+56*i then (n+7)/8 else i

theorem select (n : ℕ) (lo : 1024 ≤ n) (hi : n ≤ 2048) :
    ∃ i j : ℕ, 128 ≤ i ∧ i ≤ 256 ∧ 64 ≤ j ∧ j ≤ 256 ∧
      7*i+j=n ∧ 256*(8*i) ≤ 257*n ∧ 255*n ≤ 256*(8*i) := by
  refine ⟨primary n,n-7*primary n,?_⟩
  unfold primary
  simp only
  split_ifs <;> omega

theorem legal {i : ℕ} (lo : 64 ≤ i) (hi : i ≤ 256) :
    Word 128 ((i:ℝ)/128) := by
  rcases le_or_gt 128 i with big|small
  · have w := Two.grid_word (m:=128) (p:=7) (u:=1/256) (by norm_num)
      (by norm_num) (by norm_num) big hi
    rwa [show (i:ℝ)/128=i*(2*(1/256:ℝ)) by ring]
  right
  refine ⟨2*i,-8,by omega,by omega,?_⟩
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ i/128)]
  norm_num;ring

theorem choose {x : ℝ} (h : x ∈ source) :
    ∃ p q, Word 128 p ∧ Word 128 q ∧ 7*p+q=8*x ∧ |p-x| ≤ x/256 := by
  obtain ⟨n,lo,hi,eq⟩ := h
  obtain ⟨i,j,il,ih,jl,jh,e,u,l⟩ := select n lo hi
  have e' : 7*(i:ℝ)+j=n := by exact_mod_cast e
  have u' : 256*(8*(i:ℝ)) ≤ 257*n := by exact_mod_cast u
  have l' : 255*(n:ℝ) ≤ 256*(8*i) := by exact_mod_cast l
  exact ⟨_,_,legal (by omega : 64 ≤ i) ih,legal jl jh,by linarith only [e',eq],
    abs_le.mpr ⟨by linarith only [l',eq],by linarith only [u',eq]⟩⟩

theorem upper : optimum 128 source ≤ 7*(1/256)^2 := by
  have sub : band source := by
    refine ⟨⟨1,1024,by norm_num,by norm_num,by norm_num⟩,?_⟩
    rintro x ⟨n,l,r,e⟩
    have a : (1024:ℝ) ≤ n := by exact_mod_cast l
    have b : (n:ℝ) ≤ 2048 := by exact_mod_cast r
    constructor <;> linarith only [a,b,e]
  have full (x : ℝ) : ∃ p q, Word 128 p ∧ Word 128 q ∧ (x ∈ source →
      7*p+q=8*x ∧ |p-x| ≤ x/256) := by
    by_cases h : x ∈ source
    · obtain ⟨p,q,v,w,d⟩ := choose h
      exact ⟨p,q,v,w,fun _ => d⟩
    exact ⟨0,0,.inl rfl,.inl rfl,fun e => (h e).elim⟩
  choose P Q ph qh ok using full
  apply csInf_le ⟨0,fun _ h => scalar_nn sub h⟩
  refine ⟨P,Q,P,Q,7/8,1/8,fun _ _ => ph _,fun _ _ => qh _,fun _ _ => ph _,fun _ _ => qh _,?_⟩
  intro x hx y hy
  have u := ok x hx
  have v := ok y hy
  have ident : 7/8*P x*P y+1/8*Q x*Q y-x*y=7*((P x-x)*(P y-y)) := by
    rw [show Q x=8*x-7*P x by linarith only [u.1],show Q y=8*y-7*P y by linarith only [v.1]]
    ring
  simp only
  rw [ident,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7),
    abs_of_pos (mul_pos (sub.pos hx) (sub.pos hy))]
  linarith only [mulAbs u.2 v.2]

end Rotation.HalfSource
