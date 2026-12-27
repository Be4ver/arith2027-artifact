import Rotation.Budget
noncomputable section
namespace Rotation.Phase

variable {q : Table} {u r T a b R : ℝ}

def num (q : Table) (T : ℝ) := size q.w (q.h*T)
def point (q : Table) (T : ℝ) (i : ℕ) := q.l+i*(q.h*T)

theorem Budget.hp (h : Budget q u r T) : 0 < q.h :=
  (show 0 < 2*q.v by linarith only [h.vp]).trans h.sep

theorem point_in (h : Budget q u r T) (i : Fin (num q T)) :
    q.l ≤ point q T i.val ∧ point q T i.val ≤ q.l+q.w := by
  have p := mul_pos h.hp h.tp
  have b : i.val ≤ ⌊q.w/(q.h*T)⌋₊ := Nat.le_of_lt_succ i.isLt
  have d := (le_div_iff₀ p).mp ((Nat.cast_le.mpr b).trans (Nat.floor_le (div_nonneg h.wpos.le p.le)))
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) p.le),add_le_add_left d _⟩

theorem point_inj (h : Budget q u r T) (L : Fin (num q T) → ℝ)
    (near : ∀ i, |L i-point q T i.val| ≤ q.v*T) : Function.Injective L := by
  have strict (i j : Fin (num q T)) (lt : i.val < j.val) : L i < L j := by
    have st : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt lt
    have a := (abs_le.mp (near i)).2
    have b := (abs_le.mp (near j)).1
    unfold point at a b
    linarith only [a,b,mul_le_mul_of_nonneg_right st (mul_pos h.hp h.tp).le,
      mul_lt_mul_of_pos_right h.sep h.tp]
  intro i j e
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · exact ((strict i j lt).ne e).elim
  · exact eq
  exact ((strict j i gt).ne e.symm).elim

theorem change (h : Budget q u r T)
    (P L : Fin (num q T) → ℝ) (ub : R ≤ q.Rmax)
    (near : ∀ i, |L i-point q T i.val| ≤ q.v*T)
    (pb : ∀ i, 1 ≤ P i ∧ P i ≤ q.M)
    (sep : ∀ i j, P i=P j ∨ 2*u ≤ |P i-P j|)
    (wed : ∀ i j, |P i*L j-P j*L i| ≤ R*q.H^2) :
    q.j*u ≤ R := by
  by_contra! bad
  let z : Fin (num q T) := ⟨0,Nat.succ_pos _⟩
  have next (i j : Fin (num q T)) (same : j.val=i.val+1) : P i=P j := by
    rcases sep i j with eq|gap
    · exact eq
    have v := abs_le.mp (near i)
    have w := abs_le.mp (near j)
    have low : q.L ≤ L i := by linarith only [v.1,(point_in h i).1,h.lower]
    have step : |L i-L j| ≤ (q.h+2*q.v)*T := by
      simp only [point,same,Nat.cast_succ] at v w
      exact abs_le.mpr ⟨by linarith only [v.1,w.2],
        by linarith only [v.2,w.1,mul_pos h.hp h.tp]⟩
    have pa : |P i| ≤ q.M := by
      rw [abs_of_pos (zero_lt_one.trans_le (pb i).1)]
      exact (pb i).2
    have test := triangle (by ring :
      (P i-P j)*L i=P i*L j-P j*L i+P i*(L i-L j)) (wed i j) (mulAbs pa step)
    rw [abs_mul,abs_of_pos (h.Lpos.trans_le low),h.prod] at test
    have u0 := h.up
    have g := mul_le_mul gap low h.Lpos.le (abs_nonneg _)
    have hz := mul_lt_mul_of_pos_right bad (sq_pos_of_pos h.Hpos)
    exfalso
    linarith only [g,test,hz,mul_le_mul_of_nonneg_right h.jump u0.le]
  have fixed : ∀ n, ∀ hn : n < num q T, P ⟨n,hn⟩=P z := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      let i : Fin (num q T) := ⟨n,Nat.lt_of_succ_lt hn⟩
      exact (next i ⟨n+1,hn⟩ rfl).symm.trans (ih i.isLt)
  let n := ⌊q.w/(q.h*T)⌋₊
  let i : Fin (num q T) := ⟨n,Nat.lt_succ_self n⟩
  have w := wed z i
  rw [fixed n i.isLt,← mul_sub,abs_mul,abs_of_pos (zero_lt_one.trans_le (pb z).1)] at w
  have b := le_trans (le_mul_of_one_le_left (abs_nonneg _) (pb z).1) w
  have l := (abs_le.mp (near i)).1
  have t := (abs_le.mp (near z)).2
  have v := (div_lt_iff₀ (mul_pos h.hp h.tp)).mp (Nat.lt_floor_add_one (q.w/(q.h*T)))
  simp only [point,i,n,z,Nat.cast_zero] at l t
  linarith only [b,l,t,v,h.wide,le_abs_self (L i-L z),mul_le_mul_of_nonneg_right ub (sq_nonneg q.H)]

theorem overflow (h : Budget q u r T) (rp : 0 < R)
    (card : num q T ≤ size (q.M-1) (2*u) * size (R*q.H^2) (q.z*r*R)) :
    False := by
  let P := size (q.M-1) (2*u)
  let Q := size (R*q.H^2) (q.z*r*R)
  have hp := h.up
  have hz := h.zp
  have hr := h.rp
  have ph : (P:ℝ)*u ≤ (q.M-1)/2+u := by
    have d : (P:ℝ)*(2*u) ≤ (q.M-1)+2*u := size_bound (sub_nonneg.mpr h.mlo) (by positivity)
    linarith only [d]
  have qh : (Q:ℝ)*r*q.z ≤ q.H^2+q.z*r := by
    have d : (Q:ℝ)*(q.z*r*R) ≤ R*q.H^2+q.z*r*R := size_bound (by positivity) (by positivity)
    apply le_of_mul_le_mul_right _ rp
    linarith only [d]
  have n : (num q T:ℝ) ≤ (P:ℝ)*Q := by
    change num q T ≤ P*Q at card
    exact_mod_cast card
  have t : q.w/(q.h*T) < num q T := by
    simpa only [num,size,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (q.w/(q.h*T))
  have l := (div_lt_iff₀ (mul_pos h.hp h.tp)).mp (t.trans_le n)
  have b := mul_le_mul ph qh (by positivity) (le_trans (by positivity) ph)
  rw [h.prod] at l
  linarith only [mul_lt_mul_of_pos_right l hz,
    mul_le_mul_of_nonneg_right b h.hp.le,h.volume]

end Rotation.Phase
