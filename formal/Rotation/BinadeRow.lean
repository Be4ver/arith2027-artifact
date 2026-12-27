import Rotation.BinadeCount
noncomputable section
namespace Rotation.Phase

variable {q : Table} {u r T a b R P L Q x y z : ℝ}

theorem radius (h : Budget q u r T) (pos : 0 < a)
    (order : |b| ≤ a) (eq : a*R^2=|b| * (4*(q.c*T))) :
    R ≤ q.Rmax := by
  have m := mul_pos h.cp h.tp
  have le : R^2 ≤ q.Rmax^2 := by
    apply le_of_mul_le_mul_left _ pos
    rw [eq]
    exact mul_le_mul order h.radius (by linarith only [m]) pos.le
  nlinarith only [le,h.maxpos]

theorem estimate (h : Budget q u r T) (th : y ≤ q.l+q.w)
    (vp : 0 < z) (folded : |z*x-y| ≤ q.H*T/128)
    (approx : |L-x| ≤ (q.c*T)*x) :
    z*x ≤ q.H ∧ |z*L-y| ≤ q.v*T := by
  have high : z*x ≤ q.H := by linarith only [(abs_le.mp folded).2,h.band,th]
  have ok := mul_le_mul_of_nonneg_left approx vp.le
  rw [← abs_of_pos vp,← abs_mul,abs_of_pos vp,mul_sub] at ok
  have b := triangle (by ring : z*L-y=(z*L-z*x)+(z*x-y)) ok folded
  exact ⟨high,by linarith only [b,mul_le_mul_of_nonneg_left high (mul_pos h.cp h.tp).le,
    mul_le_mul_of_nonneg_right h.near h.tp.le]⟩

theorem bounds (h : Budget q u r T) (s : |a+b-1| ≤ q.c*T)
    (cap : R ≤ q.Rmax) (tl : q.l ≤ y) (th : y ≤ q.l+q.w)
    (near : |L-y| ≤ q.v*T) (line : |P*(a+b)-L| ≤ R*q.H) :
    1 ≤ P ∧ P ≤ q.M := by
  have pos : 0 < a+b := by linarith only [(abs_le.mp s).1,h.tiny]
  have ub := mul_le_mul_of_nonneg_right cap h.Hpos.le
  constructor
  · apply le_of_mul_le_mul_right _ pos
    linarith only [h.bot,h.lower,ub,tl,(abs_le.mp near).1,(abs_le.mp line).1,(abs_le.mp s).2]
  · apply le_of_mul_le_mul_right _ pos
    have aux := mul_le_mul_of_nonneg_right
      (show 1-q.c*T ≤ a+b by linarith only [(abs_le.mp s).1]) (zero_le_one.trans h.mlo)
    linarith only [h.top,ub,th,(abs_le.mp near).2,(abs_le.mp line).2,aux]

theorem second (h : Budget q u r T) (rp : 0 < R)
    (bsize : q.d*R ≤ |b| * r) (first : 1 ≤ P)
    (line : |P*(a+b)-(a*P+Q)| ≤ R*q.H) :
    q.z*r*R ≤ u*|Q| := by
  have u1 := mul_le_mul_of_nonneg_right h.margin rp.le
  have b1 : |b| ≤ |Q| + R*q.H := by
    rw [show P*(a+b)-(a*P+Q)=P*b-Q by ring] at line
    have b2 := absErr line
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le first)] at b2
    exact (le_mul_of_one_le_left (abs_nonneg _) first).trans b2
  have b3 : q.z*R ≤ |Q| *r := by
    linarith only [u1,bsize,mul_le_mul_of_nonneg_right b1 h.rp.le]
  rw [h.sq]
  linarith only [mul_le_mul_of_nonneg_right b3 h.rp.le]

theorem width_of_eq {v w : ℝ} (h : 1 ≤ P)
    (near : |P*(a*P+w)-P*(a*P+v)| ≤ R) : v-w ≤ R := by
  have s := le_mul_of_one_le_left (abs_nonneg (v-w)) h
  rw [show P*(a*P+w)-P*(a*P+v) = -(P*(v-w)) by ring,abs_neg,abs_mul,
    abs_of_pos (zero_lt_one.trans_le h)] at near
  exact (le_abs_self _).trans (s.trans near)

end Rotation.Phase
