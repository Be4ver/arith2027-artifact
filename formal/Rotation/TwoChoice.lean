import Rotation.TwoLattice
noncomputable section
namespace Rotation.Two

variable {u x y : ℝ} {g n i j : ℕ}

/-- The individual errors are at most g*u. Their sum saves u because
the two targets differ by an odd number of half grid units. -/
theorem opposed (up : 0 < u) (gh : g=1 ∨ g=2)
    (gap : x-y=(2*(n:ℝ)+1)*u)
    (a : |(i:ℝ)*(2*u*g)-x| ≤ g*u) (b : |(j:ℝ)*(2*u*g)-y| ≤ g*u) :
    |(i:ℝ)*(2*u*g)-x|+|(j:ℝ)*(2*u*g)-y| ≤ (2*(g:ℝ)-1)*u := by
  let p := (i:ℝ)*(2*u*g)-x
  let q := (j:ℝ)*(2*u*g)-y
  let k : ℤ := 2*(i:ℤ)*g-2*(j:ℤ)*g-2*n-1
  have eq : p-q=(k:ℝ)*u := by
    unfold p q k
    push_cast
    linarith only [gap]
  change |p| ≤ g*u at a
  change |q| ≤ g*u at b
  obtain ⟨al,ah⟩ := abs_le.mp a
  obtain ⟨bl,bh⟩ := abs_le.mp b
  have kl : -2*(g:ℤ) < k := by
    have v : -2*(g:ℤ) ≤ k := by
      have w : -2*(g:ℝ) ≤ k := le_of_mul_le_mul_right
        (by linarith only [al,bh,eq]) up
      exact_mod_cast w
    unfold k at v ⊢
    rcases gh with g'|g' <;> subst g <;> omega
  have kh : k < 2*(g:ℤ) := by
    have v : k ≤ 2*(g:ℤ) := by
      have w : (k:ℝ) ≤ 2*g := le_of_mul_le_mul_right
        (by linarith only [ah,bl,eq]) up
      exact_mod_cast w
    unfold k at v ⊢
    rcases gh with g'|g' <;> subst g <;> omega
  have kl' : -2*(g:ℝ)+1 ≤ k := by exact_mod_cast (show -2*(g:ℤ)+1 ≤ k by omega)
  have kh' : (k:ℝ)+1 ≤ 2*g := by exact_mod_cast (show k+1 ≤ 2*(g:ℤ) by omega)
  have neq : (k:ℝ) ≤ -1 ∨ 1 ≤ (k:ℝ) := by
    have v : k ≤ -1 ∨ 1 ≤ k := by unfold k;rcases gh with g'|g' <;> subst g <;> omega
    exact_mod_cast v
  change |p|+|q| ≤ (2*(g:ℝ)-1)*u
  rcases neq with v|v <;>
    have vk := mul_le_mul_of_nonneg_right v up.le <;>
    rcases le_total p 0 with hp|hp <;> rcases le_total q 0 with hq|hq <;>
    simp only [abs_of_nonpos,abs_of_nonneg,hp,hq] <;>
    linarith only [al,ah,bl,bh,eq,vk,mul_le_mul_of_nonneg_right kl' up.le,
      mul_le_mul_of_nonneg_right kh' up.le]

/-- Select one of two scores without optimizing over continuous variables. -/
theorem choose_score {C A B c S a b d e : ℝ}
    (pa : 0 ≤ A) (pb : 0 ≤ B)
    (near : A*(1-c)^2+B ≤ C) (both : A*(1+c^2)+B*S/2 ≤ C)
    (al : 0 ≤ a) (bl : 0 ≤ b) (add : a+b=2)
    (d1 : d ≤ 1) (e1 : e ≤ 1) (de : d+e ≤ S) :
    A*a^2+B*d ≤ C ∨ A*b^2+B*e ≤ C := by
  rcases le_total a (1-c) with lo|lo
  · left
    have v : a^2 ≤ (1-c)^2 := by nlinarith only [lo,al]
    linarith only [near,mul_le_mul_of_nonneg_left v pa,mul_le_mul_of_nonneg_left d1 pb]
  rcases le_total b (1-c) with hi|hi
  · right
    have v : b^2 ≤ (1-c)^2 := by nlinarith only [hi,bl]
    linarith only [near,mul_le_mul_of_nonneg_left v pa,mul_le_mul_of_nonneg_left e1 pb]
  have sq : a^2+b^2 ≤ 2*(1+c^2) := by
    rw [show b=2-a by linarith only [add]]
    linarith only [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 1+c-a by linarith only [hi,add])]
  by_contra! bad
  linarith only [bad.1,bad.2,both,mul_le_mul_of_nonneg_left sq pa,mul_le_mul_of_nonneg_left de pb]

end Rotation.Two
