import Rotation.Calibration

noncomputable section
namespace Rotation.Gemm

variable {a b : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {c d e G : ℝ}

theorem scaled_image (hx : band X) (t : ℝ) :
    ratios X (fun x y => t*K x y) 1 = (fun z => t*z) '' ratios X K 1 := by
  ext z
  constructor
  · rintro ⟨x,p,y,q,h⟩
    rw [one_mul,one_mul] at h
    have m := ratio_mem (K:=K) hx abs_one p q
    rw [one_mul,one_mul] at m
    refine ⟨_,m,?_⟩
    change t*K x y = x*y*z at h
    change t*(K x y/(x*y)) = z
    rw [← mul_div_assoc,h,mul_comm (x*y),mul_div_cancel_right₀ _ (mul_pos (hx.pos p) (hx.pos q)).ne']
  · rintro ⟨u,⟨x,p,y,q,h⟩,rfl⟩
    refine ⟨x,p,y,q,?_⟩
    change t*K x (1*y)=1*(x*y)*(t*u)
    rw [h]
    ring

theorem scaled_endpoints (hx : band X) (hc : endpoints X K c d) (t : ℝ) :
    endpoints X (fun x y => t*K x y) (t*(1+c)-1) (|t| * d) := by
  have ne := hx.ratios_ne (K:=K)
  have edge (v r : ℝ) (valid : ∀ x ∈ ratios X K 1, v*x ≤ r) :
      v*(1+c)+|v| * d ≤ r := by
    rcases le_total 0 v with p|p
    · have hi := pass_to_edges ne hc.1 hc.2 p (le_refl 0) (R:=r)
        (fun x h _ _ => by simpa only [zero_mul,sub_zero] using valid x h)
      rw [abs_of_nonneg p]
      linarith only [hi]
    · have hi := pass_to_edges ne hc.1 hc.2 (le_refl 0) (neg_nonneg.mpr p) (R:=r)
        (fun _ _ y h => by linarith only [valid y h])
      rw [abs_of_nonpos p]
      linarith only [hi]
  have close (x : ℝ) (p : x ∈ ratios X K 1) : |t*x-t*(1+c)| ≤ |t| * d := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith only [hc.2.1 p],by linarith only [hc.1.1 p]⟩) (abs_nonneg _)
  unfold endpoints
  rw [scaled_image hx t]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨x,p,rfl⟩
    linarith only [(abs_le.mp (close x p)).2]
  · intro z hz
    have l := edge t z (fun x p => hz (Set.mem_image_of_mem _ p))
    linarith only [l]
  · rintro _ ⟨x,p,rfl⟩
    linarith only [(abs_le.mp (close x p)).1]
  · intro z hz
    have l := edge (-t) (-z) (fun x p => by
      have l : z ≤ t*x := hz (Set.mem_image_of_mem _ p)
      linarith only [l])
    rw [abs_neg] at l
    linarith only [l]

/-- Full risk formula for any signed real rescaling of both decoder weights. -/
theorem scaled_risk (ha : 0 < a) (hb : 0 < b) (hx : band X) (hg : 1 ≤ G)
    (hc : endpoints X K c d) (t : ℝ) :
    (∀ k : ℕ, 0 < k → signedBound X (extend (fun x y => t*K x y)) a b k G e) ↔
       |t*(1+c)-1|+G*|t| * d ≤ e := by
  rw [odd_risk ha hb hx hg (scaled_endpoints hx hc t),mul_assoc G]

end Rotation.Gemm
