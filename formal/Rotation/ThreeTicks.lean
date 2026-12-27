import Rotation.Lattice
noncomputable section
namespace Rotation.Ticks
open Lattice

structure Grid (m : ℕ) (u : ℝ) : Prop where
  positive : 0 < m
  even : 2 ∣ m
  up : 0 < u
  small : u ≤ 1/128
  unit : u*(2*m) = 1
  power : ∃ k : ℤ, u=(2:ℝ)^k

structure Anchor (u a b : ℝ) : Prop where
  lo : 7/10 ≤ a
  hi : a ≤ 1
  bp : 0 ≤ b
  bh : b ≤ 71/100
  sum : a+b ≤ 142/100
  norm : |a^2+b^2-1| ≤ u^2/4
  on : On u (1-a)

structure Test (u a b x p q : ℝ) : Prop where
  linear : |a*p+b*q-x| ≤ x*u^2/4
  square : |p^2+q^2-x^2| ≤ x^2*u^2/4

structure Box (u a b x p q : ℝ) : Prop where
  first : |p-a*x| ≤ (16/10*b+1/100)*u
  second : |q-b*x| ≤ 155/100*u
  on : On (2*u) p
  linear : |a*p+b*q-x| ≤ 39/100*u^2

variable {m : ℕ} {u a b p q x : ℝ}

theorem Grid.one (g : Grid m u) : On u 1 := by
  exact ⟨2*(m:ℤ),by simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,mul_comm _ u,g.unit]⟩

theorem Grid.middle (g : Grid m u) : On (2*u) (3/2) := by
  obtain ⟨n,hn⟩ := g.even
  have mu := g.unit
  rw [hn,Nat.cast_mul,Nat.cast_ofNat] at mu
  exact ⟨3*(n:ℤ),by rw [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast];linarith only [mu]⟩

theorem Grid.big (g : Grid m u) (w : Word m p) (h : 1 ≤ p) : On (2*u) p := by
  obtain ⟨k,t⟩ := g.power
  have eq : 2*u=(2:ℝ)^(k+1) := by
    rw [zpow_add_one₀ (by norm_num : (2:ℝ)≠0),← t,mul_comm]
  exact grid eq g.positive (by linarith only [g.unit,h]) w

theorem anchor (g : Grid m u) (w : Word m a) (ord : b ≤ a) (bp : 0 ≤ b)
    (norm : |a^2+b^2-1| ≤ u^2/4) : Anchor u a b := by
  have v := abs_le.mp norm
  have sq := pow_le_pow_left₀ g.up.le g.small 2
  have lo : 7/10 ≤ a := by nlinarith only [v.1,sq,ord,bp,pow_le_pow_left₀ bp ord 2]
  have bh : b ≤ 71/100 := by nlinarith only [v.2,sq,bp,pow_le_pow_left₀ bp ord 2]
  have s : a+b ≤ 142/100 := by nlinarith only [v.2,sq,sq_nonneg (a-b)]
  obtain ⟨k,t⟩ := g.power
  have on := grid t g.positive (show (m:ℝ)*u ≤ a by linarith only [g.unit,lo]) w
  have hi : a ≤ 1 := by
    by_contra! bad
    have l : |a-1| < u := by
      rw [abs_of_pos (sub_pos.mpr bad)]
      nlinarith only [v.2,bad,g.small,g.up,sq_nonneg b,sq_nonneg (a-1)]
    exact bad.ne' (sub_eq_zero.mp ((on.sub g.one).zero l))
  exact ⟨lo,hi,bp,bh,s,norm,g.one.sub on⟩

theorem close (h : Anchor u a b) (l : 3/2 ≤ x) (r : x ≤ 155/100)
    (ok : Test u a b x p q) :
    (p-a*x)^2+(q-b*x)^2 ≤ (155/100*u)^2 ∧
    |a*(p-a*x)+b*(q-b*x)| ≤ 78/100*u^2 := by
  have xp : 0 ≤ x := by linarith only [l]
  have a₀ := abs_le.mp h.norm
  have c := abs_le.mp ok.linear
  have e := abs_le.mp ok.square
  have x₁ := mul_le_mul_of_nonneg_left a₀.2 (sq_nonneg x)
  have x₂ := mul_le_mul_of_nonneg_left c.1 xp
  have x₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ xp r 2) (sq_nonneg u)
  have xu := mul_le_mul_of_nonneg_right r (sq_nonneg u)
  constructor
  · linarith only [x₁,x₂,e.2,x₃]
  exact abs_le.mpr
    ⟨by linarith only [mul_le_mul_of_nonneg_left a₀.2 xp,c.1,xu,sq_nonneg u],
     by linarith only [mul_le_mul_of_nonneg_left a₀.1 xp,c.2,xu,sq_nonneg u]⟩

end Rotation.Ticks
