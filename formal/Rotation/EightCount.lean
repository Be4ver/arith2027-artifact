import Rotation.ShortSlots

noncomputable section
namespace Rotation.Gemm.Eight

def rho : ℝ := 524287/524289
def mesh : ℝ := 1/8388608

theorem floor_count {r : ℝ} {n : ℕ} {p q : ℝ} (hn : 6 ≤ n)
    (hr : 99/100 ≤ r) (hr' : r ≤ 1) (hp : 1 ≤ p ∧ p ≤ 4) (hq : 1 ≤ q ∧ q ≤ 4) :
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧
      let R := r*(((n:ℝ)-j)*p)-(j:ℝ)*q
      (-r)*p ≤ R ∧ R ≤ q := by
  have k : 6 ≤ (n:ℝ) := by exact_mod_cast hn
  have pr : 0 < r := by linarith
  have low : 99/100 ≤ r*p := by linarith only [hr,mul_le_mul_of_nonneg_left hp.1 pr.le]
  have high : r*p ≤ 4*r := by linarith only [mul_le_mul_of_nonneg_left hp.2 pr.le]
  let D := r*p+q
  have dp : 0 < D := by unfold D; linarith
  let y := ((n:ℝ)+1)*r*p/D
  have y1 : 1 ≤ y := by
    apply (le_div_iff₀ dp).mpr
    unfold D
    linarith only [hq.2,mul_le_mul k low (by norm_num) (by linarith only [k])]
  have yn : y < n := by
    apply (div_lt_iff₀ dp).mpr
    unfold D
    linarith only [hr',high,mul_le_mul k hq.1 (by norm_num) (by linarith only [k])]
  let j := ⌊y⌋₊
  have jy : (j:ℝ) ≤ y := Nat.floor_le (by linarith only [y1])
  have j₁ : 1 ≤ j := Nat.le_floor (by simpa using y1)
  have j₂ : j < n := by exact_mod_cast (jy.trans_lt yn)
  have l := (le_div_iff₀ dp).mp jy
  have u := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one y)
  unfold D at l u
  exact ⟨j,j₁,j₂,by linarith only [l],by linarith only [u]⟩


/-- P and Q are the masses *before* the two correcting slots. -/
structure Ready (P Q D : ℝ) : Prop where
  top : D = rho*P-Q
  lo : -4*rho ≤ D
  hi : D ≤ 4
  pos : 2 ≤ P
  opp : 1 ≤ Q
  mass : 6 ≤ P+Q
  left : D ≤ -2*rho → 4 ≤ P
  left' : -2*rho ≤ D → 101/100-D ≤ rho*P
  right : 2 ≤ D → D ≤ Q
  right' : D ≤ 2 → D+rho ≤ Q
  small : 63/10 ≤ P+Q ∨ (-13/10 ≤ D ∧ D ≤ 13/10)

variable {p q P Q D : ℝ}

theorem keep (hp : 1 ≤ p ∧ p ≤ 4) (hq : 1 ≤ q ∧ q ≤ 4)
    (low : -rho*p ≤ D) (hi : D ≤ q) (eq : D = rho*P-Q)
    (w : 2*p ≤ P) (x : p+4/3 ≤ P)
    (v : q ≤ Q) (z : 2*q ≤ Q ∨ 3 ≤ Q)
    (u : p+5 ≤ P+Q) (t : q+5 ≤ P+Q) :
    Ready P Q D := by
  unfold rho at low eq
  refine ⟨eq,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold rho; linarith only [hp.2,low]
  · exact hi.trans hq.2
  · linarith only [w,hp.1]
  · exact hq.1.trans v
  · linarith only [u,hp.1]
  · intro dd; unfold rho at dd; linarith only [low,dd,w]
  · intro _; unfold rho; linarith only [low,x]
  · exact fun _ => hi.trans v
  · intro dd; unfold rho; rcases z with zz|zz <;> linarith only [zz,hq.1,hi,dd]
  · rcases le_total (63/10) (P+Q) with b|b
    · exact Or.inl b
    exact Or.inr ⟨by linarith only [b,u,low],by linarith only [b,t,hi]⟩

theorem adjust_left (hp : 4 ≤ P) (hq : 2 ≤ Q) (eq : D=rho*P-Q)
    (l : -4*rho ≤ D) (h : D ≤ 0) : Ready P Q D := by
  refine ⟨eq,l,by linarith,by linarith,by linarith,by linarith,fun _ => hp,?_,?_,?_,?_⟩
  · intro a; unfold rho at *; linarith only [a,hp]
  · intro a; linarith only [a,h]
  · intro _; unfold rho; linarith only [hq,h]
  · left; unfold rho at eq; linarith only [hp,h,eq]

theorem adjust_right (hp : 2 ≤ P) (hq : 4 ≤ Q) (eq : D=rho*P-Q)
    (l : 1 ≤ D) (h : D ≤ 4) : Ready P Q D := by
  refine ⟨eq,by unfold rho;linarith,h,hp,by linarith,by linarith,?_,?_,?_,?_,?_⟩
  · intro a; unfold rho at a; linarith only [a,l]
  · intro _; unfold rho; linarith only [l,hp]
  · exact fun _ => h.trans hq
  · intro a; unfold rho; linarith only [a,hq]
  · left; unfold rho at eq; linarith only [hq,l,eq]

/-- The right clamp is unconditional. The left clamp is only needed for q<3. -/
theorem reserve {n : ℕ} (hn : 6 ≤ n)
    (hp : 1 ≤ p ∧ p ≤ 4) (hq : 1 ≤ q ∧ q ≤ 4) :
    ∃ j : ℕ, j < n ∧ Ready (((n:ℝ)-j)*p) (j*q) (rho*(((n:ℝ)-j)*p)-j*q) := by
  obtain ⟨i,i1,il,low,hi⟩ := floor_count hn
    (show 99/100 ≤ rho by norm_num [rho]) (by norm_num [rho]) hp hq
  have ni : 6 ≤ (n:ℝ) := by exact_mod_cast hn
  have nop : 0 ≤ p := by linarith only [hp.1]
  have noq : 0 ≤ q := by linarith only [hq.1]
  have f₁ : 1 ≤ (i:ℝ) := by exact_mod_cast i1
  have f₂ : (i:ℝ)+1 ≤ n := by exact_mod_cast il
  have pp := mul_le_mul_of_nonneg_left hp.1
    (show 0 ≤ (n:ℝ)-i from by linarith only [f₂])
  have qq := mul_le_mul_of_nonneg_left hq.1 (Nat.cast_nonneg (α:=ℝ) i)
  have p₄ := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ n-2 by linarith only [ni]) nop
  have q₄ := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ n-2 by linarith only [ni]) noq
  by_cases one : n=i+1
  · refine ⟨n-2,by omega,?_⟩
    rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat]
    have ni' : (n:ℝ) = i+1 := by exact_mod_cast one
    have change' := congrArg (fun x : ℝ => x*p) ni'
    have change'' := congrArg (fun x : ℝ => x*q) ni'
    refine adjust_right ?_ ?_ rfl ?_ ?_
    · linarith only [hp.1]
    · linarith only [q₄,hq.1]
    · unfold rho at *
      linarith only [low,change',change'',hq.1]
    · unfold rho
      linarith only [hp.2,hq.1,q₄]
  by_cases few : i=1 ∧ q<3
  · obtain ⟨rfl,sm⟩ := few
    norm_num at hi
    refine ⟨2,by omega,?_⟩
    rw [Nat.cast_ofNat]
    refine adjust_left ?_ ?_ rfl ?_ ?_
    · linarith only [p₄,hp.1]
    · linarith only [hq.1]
    · unfold rho; linarith only [p₄,hp.1,sm]
    · unfold rho at hi ⊢; linarith only [hi,hp.1]
  have w : 2*p ≤ ((n:ℝ)-i)*p := by
    have a : (i:ℝ)+2 ≤ n := by exact_mod_cast (show i+2 ≤ n by omega)
    exact mul_le_mul_of_nonneg_right (by linarith only [a]) nop
  refine ⟨i,il,keep hp hq low hi rfl w ?_ ?_ ?_ ?_ ?_⟩
  · by_cases last : n=i+2
    · have i4 : 4 ≤ (i:ℝ) := by exact_mod_cast (show 4 ≤ i by omega)
      unfold rho at low
      linarith only [i4,w,low,qq]
    have u : (i:ℝ)+3 ≤ n := by exact_mod_cast (show i+3 ≤ n by omega)
    have g := mul_le_mul_of_nonneg_right
      (show 3 ≤ (n:ℝ)-i by linarith only [u]) nop
    linarith only [g,hp.1]
  · exact le_mul_of_one_le_left noq f₁
  · by_cases i2 : 2 ≤ i
    · left; exact mul_le_mul_of_nonneg_right (by exact_mod_cast i2) noq
    have le : 3 ≤ q := le_of_not_gt (fun t => few ⟨by omega,t⟩)
    exact Or.inr (le.trans (le_mul_of_one_le_left noq f₁))
  · have t := mul_le_mul_of_nonneg_left hp.1
      (show 0 ≤ (n:ℝ)-i-1 by linarith only [f₂])
    linarith only [ni,t,qq]
  · have t := mul_le_mul_of_nonneg_left hq.1
      (show 0 ≤ (i:ℝ)-1 by linarith only [f₁])
    linarith only [ni,t,pp]
end Rotation.Gemm.Eight
