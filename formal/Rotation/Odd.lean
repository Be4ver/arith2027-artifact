import Rotation.SignedCode

noncomputable section
namespace Rotation.Gemm

variable {a b k : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {c d e G s : ℝ}

/-- Closed hull of the relative output ratios. No attainment is required. -/
def endpoints (X : Set ℝ) (K : ℝ → ℝ → ℝ) (c d : ℝ) : Prop :=
  IsLUB (ratios X K 1) (1+c+d) ∧ IsGLB (ratios X K 1) (1+c-d)

theorem band.ratios_ne (hx : band X) : (ratios X K 1).Nonempty := by
  obtain ⟨x,h⟩ := hx.1
  exact ⟨_,ratio_mem hx abs_one h h⟩

theorem endpoints.nn (hc : endpoints X K c d) (hx : band X) : 0 ≤ d := by
  obtain ⟨v,hv⟩ := hx.ratios_ne (K:=K)
  linarith only [hc.1.1 hv,hc.2.1 hv]

theorem extend_ratios (hx : band X) (hs : |s| = 1) :
    ratios X (extend K) s = ratios X K 1 := by
  have eq (x : ℝ) (h : x ∈ X) (y : ℝ) (t : y ∈ X) : extend K x (s*y) = s*K x y := by
    have p := hx.pos h
    have q := hx.pos t
    have a : |s*y| = y := by rw [abs_mul,hs,one_mul,abs_of_pos q]
    have f : sgn (s*y) = s := by
      apply mul_right_cancel₀ q.ne'
      simpa only [a] using sgn_abs (s*y)
    have m : sgn x = 1 := if_pos p.le
    rw [extend,m,one_mul,f,a,abs_of_pos p]
  have sn : s ≠ 0 := abs_ne_zero.mp (by rw [hs];norm_num)
  ext z
  constructor
  · rintro ⟨x,h,y,t,w⟩
    refine ⟨x,h,y,t,?_⟩
    rw [one_mul,one_mul]
    rw [eq x h y t,mul_assoc s] at w
    exact mul_left_cancel₀ sn w
  · rintro ⟨x,h,y,t,w⟩
    rw [one_mul,one_mul] at w
    exact ⟨x,h,y,t,by rw [eq x h y t,w,mul_assoc s]⟩

theorem centered (hx : band X) (hc : endpoints X K c d) :
    ∀ x ∈ signed X, ∀ y ∈ signed X,
       |extend K x y - (1+c)*(x*y)| ≤ d * |x*y| := by
  intro x xx y yy
  have pt : 0 < |x| * |y| := mul_pos (hx.pos xx) (hx.pos yy)
  have h := ratio_mem (K:=K) hx abs_one xx yy
  have hl := hc.2.1 h
  have hh := hc.1.1 h
  rw [one_mul,one_mul] at hl hh
  have ident : extend K x y - (1+c)*(x*y) =
      sgn x*sgn y*(K |x| |y| - (1+c)*(|x| * |y|)) := by
    unfold extend
    rw [mul_sub,show sgn x*sgn y*((1+c)*(|x| * |y|)) =
      (1+c)*(sgn x*|x| * (sgn y*|y|)) by ring,sgn_abs,sgn_abs]
  rw [ident,abs_mul,abs_mul,abs_sgn,abs_sgn,one_mul,one_mul,abs_mul x y]
  apply abs_le.mpr
  constructor
  · linarith only [(le_div_iff₀ pt).mp hl]
  · linarith only [(div_le_iff₀ pt).mp hh]

/-- A quadratic inequality suffices for a weighted Frobenius estimate. -/
theorem fro_mix {A B C : Mat a b} {p q : ℝ} (pp : 0 ≤ p) (pq : 0 ≤ q)
    (pg : 0 < G) (h : ∀ i j, |C i j| ≤ p*|A i j|+q*|B i j|)
    (cap : fro B ≤ G*fro A) : fro C ≤ (p+G*q)*fro A := by
  have sq (A : Mat a b) : fro A ^ 2 = ∑ i, ∑ j, (A i j)^2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have cap2 := pow_le_pow_left₀ (show 0 ≤ fro B from Real.sqrt_nonneg _) cap 2
  rw [mul_pow,sq,sq] at cap2
  have non : 0 ≤ p+G*q := by positivity
  have entry (i : Fin a) (j : Fin b) :
      G*(C i j)^2 ≤ (p+G*q)*(G*p*(A i j)^2+q*(B i j)^2) := by
    have z := pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    rw [sq_abs] at z
    have id : G*(p*|A i j|+q*|B i j|)^2 + p*q*(G*|A i j|-|B i j|)^2 =
        (p+G*q)*(G*p*(A i j)^2+q*(B i j)^2) := by
      conv_rhs => rw [← sq_abs (A i j),← sq_abs (B i j)]
      ring
    rw [← id]
    exact (mul_le_mul_of_nonneg_left z pg.le).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg pp pq) (sq_nonneg _)))
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => entry i j))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at total
  have g2 : (fro C)^2 ≤ ((p+G*q)*fro A)^2 := by
    rw [mul_pow,sq,sq]
    apply (mul_le_mul_iff_right₀ pg).mp
    linarith only [total,mul_le_mul_of_nonneg_left cap2 (mul_nonneg non pq)]
  have rhs : 0 ≤ (p+G*q)*fro A := mul_nonneg non (Real.sqrt_nonneg _)
  nlinarith only [g2,rhs]

theorem odd_upper (hx : band X) (hg : 1 ≤ G) (hc : endpoints X K c d) :
    signedBound X (extend K) a b k G (|c|+G*d) := by
  intro A B hA hB _ cap
  have h := centered hx hc
  apply fro_mix (abs_nonneg c) (hc.nn hx) (by linarith : 0 < G) _ cap
  intro i j
  have step : |prod (extend K) A B i j - (1+c) * ref A B i j| ≤ d * mass A B i j := by
    unfold ref mass prod
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun l _ => h _ (hA i l) _ (hB l j)))
  have eq : err (extend K) A B i j = c*ref A B i j +
      (prod (extend K) A B i j - (1+c)*ref A B i j) := by unfold err;ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add le_rfl (step.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (hc.nn hx)))

end Rotation.Gemm
