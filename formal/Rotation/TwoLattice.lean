import Rotation.BinadeBound
noncomputable section
namespace Rotation.Two

variable {u r m₀ x : ℝ} {m p i : ℕ}

theorem set_scale (rp : 0 < r) (rs : r ≤ 1/45) :
    ∃ s : ℝ, ∃ n : ℕ, 0 < s ∧ 4/3*s=(n:ℝ)+1/2 ∧ 124/100 ≤ s*r ∧ s*r ≤ 126/100 := by
  let n := ⌊(5:ℝ)/(3*r)⌋₊
  have a : (n:ℝ) ≤ 5/(3*r) := Nat.floor_le (by positivity)
  have b : (5:ℝ)/(3*r) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have h := (le_div_iff₀ (by positivity : 0 < 3*r)).mp a
  have j := (div_lt_iff₀ (by positivity : 0 < 3*r)).mp b
  refine ⟨3/4*((n:ℝ)+1/2),n,by positivity,by ring,?_,?_⟩ <;> linarith only [h,j,rs]

theorem grid_word (mp : 0 < m) (bits : m = 2^p) (mu : u*(2*m)=1)
    (lo : m ≤ i) (hi : i ≤ 2*m) : Word m ((i:ℝ)*(2*u)) := by
  have e : 2*u= (2:ℝ)^(-(p:ℤ)) := by
    have nz : (m:ℝ) ≠ 0 := by exact_mod_cast mp.ne'
    rw [zpow_neg,zpow_natCast,← show (m:ℝ)=2^p by exact_mod_cast bits]
    apply mul_right_cancel₀ nz
    rw [inv_mul_cancel₀ nz]
    linarith only [mu]
  rw [e]
  right
  have v := zpow_pos (by norm_num : (0:ℝ)<2) (-(p:ℤ))
  rw [abs_of_nonneg (by positivity : (0:ℝ)≤ i*2^(-(p:ℤ)))]
  rcases hi.eq_or_lt with eq|lt
  · refine ⟨m,-(p:ℤ)+1,le_rfl,by omega,?_⟩
    rw [eq,Nat.cast_mul,Nat.cast_ofNat,zpow_add_one₀ (by norm_num : (2:ℝ)≠0)]
    ring
  exact ⟨i,-(p:ℤ),lo,lt,rfl⟩

theorem bracket (mp : 0 < m) (bits : m = 2^p) (up : 0 < u) (mu : u*(2*m)=1)
    (xl : 1 ≤ x) (xh : x ≤ 2) :
    ∃ P, Word m P ∧ Word m (P+2*u) ∧ P ≤ x ∧ x ≤ P+2*u := by
  have mpos : (0:ℝ)<m := by exact_mod_cast mp
  obtain ⟨i,a,b,c,d⟩ : ∃ i : ℕ, m ≤ i ∧ i+1 ≤ 2*m ∧
      (i:ℝ) ≤ x*m ∧ x*m ≤ (i:ℝ)+1 := by
    rcases xh.eq_or_lt with he|hl
    · refine ⟨2*m-1,by omega,by omega,?_,?_⟩ <;>
        rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,he] <;> linarith
    have lo : (m:ℝ) ≤ x*m := le_mul_of_one_le_left mpos.le xl
    have hi : x*m < 2*m := mul_lt_mul_of_pos_right hl mpos
    have h := Nat.floor_le ((Nat.cast_nonneg (α:=ℝ) m).trans lo)
    have j : ⌊x*m⌋₊ < 2*m := by exact_mod_cast (h.trans_lt hi)
    exact ⟨⌊x*m⌋₊,Nat.le_floor lo,j,h,(Nat.lt_floor_add_one _).le⟩
  refine ⟨(i:ℝ)*(2*u),grid_word mp bits mu a (by omega),?_,?_,?_⟩
  · have e := grid_word (i:=i+1) mp bits mu (by omega) b
    rwa [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at e
  · linarith only [mul_le_mul_of_nonneg_right c up.le,congrArg (fun t : ℝ => x*t) mu]
  · linarith only [mul_le_mul_of_nonneg_right d up.le,congrArg (fun t : ℝ => x*t) mu]

theorem uniform (mp : 0 < m) (bits : m = 2^p) (up : 0 < u) (mu : u*(2*m)=1)
    {g : ℕ} (gh : g=1 ∨ g=2) (xl : 1 ≤ x) (xh : x ≤ 2*g) :
    ∃ i : ℕ, Word m ((i:ℝ)*(2*u*g)) ∧ |(i:ℝ)*(2*u*g)-x| ≤ g*u := by
  have gp : 0 < g := by omega
  have vp : 0 < 2*u*g := by positivity
  let i := ⌊x/(2*u*g)+1/2⌋₊
  have xp := zero_lt_one.trans_le xl
  have a : (i:ℝ) ≤ x/(2*u*g)+1/2 := Nat.floor_le (by positivity)
  have b : x/(2*u*g)+1/2 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have l := (div_lt_iff₀ vp).mp (show x/(2*u*g)<(i:ℝ)+1/2 by linarith)
  have h := (le_div_iff₀ vp).mp (show (i:ℝ)-1/2 ≤ x/(2*u*g) by linarith)
  have scale : (m:ℝ)*(2*u*g)=g := by
    rw [show (m:ℝ)*(2*u*g)=(u*(2*m))*g by ring,mu,one_mul]
  have ih : i ≤ 2*m := by
    by_contra bad
    have v : 2*(m:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge bad)
    linarith only [mul_le_mul_of_nonneg_right v vp.le,scale,xh,h,vp]
  refine ⟨i,?_,abs_le.mpr ⟨by linarith only [l],by linarith only [h]⟩⟩
  rcases gh with hg|hg
  · subst g
    simp only [Nat.cast_one,mul_one] at l scale ⊢
    apply grid_word mp bits mu _ ih
    by_contra bad
    have v : (i:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge bad)
    linarith only [mul_le_mul_of_nonneg_right v up.le,scale,xl,l,up]
  · subst g
    simp only [Nat.cast_ofNat] at l scale ⊢
    rcases le_total m i with hi|hi
    · simpa only [zpow_one,mul_assoc] using Phase.shift (grid_word mp bits mu hi ih) (1:ℤ)
    have il : m ≤ 2*i := by
      by_contra bad
      have v : 2*(i:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge bad)
      linarith only [mul_le_mul_of_nonneg_right v up.le,scale,xl,l]
    rw [show (i:ℝ)*(2*u*2)=((2*i:ℕ):ℝ)*(2*u) by push_cast;ring]
    exact grid_word mp bits mu il (by omega)

end Rotation.Two
