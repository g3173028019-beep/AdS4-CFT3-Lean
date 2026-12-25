import AdS4CFT3.DiskQESCovariantPoissonRim

/-!
# Quantitative angular tails for general Lipschitz null cuts

Two vacuum regions with smooth radii can have a transverse crossing.
The union and intersection then have merely Lipschitz radii, so the
uniform quadratic trace need not hold there. The normalized squared-
pole kernel has second absolute moment O(t²) and first moment O(t).
The estimates below retain this distinction rather than extending the
smooth estimate to a corner by assumption.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel

def moment (q : ℝ) (w : ℝ→ℝ) := (∫θ in -π..π,K q θ*w θ)/(2*π)
def secondConst := π^2/2
def firstConst := (1+secondConst)/2

theorem moment_one {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) : moment q (fun _=>1)=1 := by
  unfold moment; simp only [mul_one,(probability Q).1,div_self (mul_pos two_pos pi_pos).ne']
theorem moment_gap {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) : moment q (fun x=>1-cos x)=1-latitude q := by
  unfold moment; rw [(probability Q).2]; field_simp [pi_pos.ne']
theorem moment_const (q c : ℝ) {f : ℝ→ℝ} :
    moment q (fun θ=>c*f θ)=c*moment q f := by
  unfold moment; simp_rw [show ∀θ,K q θ*(c*f θ)=c*(K q θ*f θ) by intro θ; ring]
  rw [intervalIntegral.integral_const_mul]; ring

theorem moment_add {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) {f g : ℝ→ℝ} (F : Continuous f) (G : Continuous g) :
    moment q (fun θ=>f θ+g θ)=moment q f+moment q g := by
  unfold moment; simp_rw [mul_add]
  rw [intervalIntegral.integral_add (f:=fun θ=>K q θ*f θ) (g:=fun θ=>K q θ*g θ)
    (((kernel_cont Q).mul F).intervalIntegrable _ _) (((kernel_cont Q).mul G).intervalIntegrable _ _)]; ring

theorem moment_le {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) {f g : ℝ→ℝ} (F : Continuous f) (G : Continuous g)
    (h : ∀x∈Icc (-π) π,f x≤g x) : moment q f≤moment q g := by
  unfold moment; apply div_le_div_of_nonneg_right _ (mul_pos two_pos pi_pos).le
  exact intervalIntegral.integral_mono_on (by linarith only [pi_pos]) (((kernel_cont Q).mul F).intervalIntegrable ..)
    (((kernel_cont Q).mul G).intervalIntegrable ..) (fun x X=>mul_le_mul_of_nonneg_left (h x X) (kernel_pos Q x).le)

theorem moment_abs {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) (f : ℝ→ℝ) :
    |moment q f|≤moment q (fun x=>|f x|) := by
  unfold moment; rw [abs_div,abs_of_pos (mul_pos two_pos pi_pos)]
  apply div_le_div_of_nonneg_right _ (mul_pos two_pos pi_pos).le
  have H:=intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (a:= -π) (b:=π) (f:=fun x=>K q x*f x) (by linarith only [pi_pos])
  simpa only [abs_mul,abs_of_pos (kernel_pos Q _)] using H

theorem depth_gap {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) : 1-latitude q≤depth q^2 := by
  have J:=foliation Q
  nlinarith only [J.2.2.2,mul_nonneg J.1 (sub_nonneg.mpr J.2.1.le)]

theorem moment_square {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) :
    moment q (fun θ=>θ^2)≤secondConst*depth q^2 := by
  have c : 0≤secondConst := by unfold secondConst; positivity
  have J:=moment_le Q (f:=fun x:ℝ=>x^2) (g:=fun x=>secondConst*(1-cos x))
    (by fun_prop) (by fun_prop) (fun x X=>by
       have j:=cos_le_one_sub_mul_cos_sq (abs_le.mpr X)
       field_simp [pi_pos.ne'] at j
       unfold secondConst; nlinarith only [j])
  rw [moment_const,moment_gap Q] at J
  exact J.trans (mul_le_mul_of_nonneg_left (depth_gap Q) c)

theorem moment_linear {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) :
    moment q abs≤firstConst*depth q := by
  let t:=depth q; have T : 0<t:=(foliation Q).2.2.1
  have J:=moment_le Q (f:=abs) (g:=fun x:ℝ=>(t/2)*1+(1/(2*t))*x^2)
    continuous_abs (by fun_prop) (fun x _=>by
      have et:=sq_nonneg (|x|-t); rw [sub_sq,sq_abs] at et
      field_simp [T.ne']; linarith only [et])
  rw [moment_add Q (f:=fun _=>(t/2)*1) (g:=fun x:ℝ=>(1/(2*t))*x^2)
    continuous_const (by fun_prop),moment_const,moment_const,moment_one Q,mul_one] at J
  have S:=mul_le_mul_of_nonneg_left (moment_square Q) (show 0≤1/(2*t) by positivity)
  have E : t/2+1/(2*t)*(secondConst*t^2)=firstConst*t := by unfold firstConst; field_simp [T.ne'] <;> ring
  exact J.trans ((add_le_add (le_rfl : t/2≤t/2) S).trans_eq E)

theorem sym_mean {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) {b : ℝ→ℝ} (C : Continuous b) (φ : ℝ) :
    moment q (symDiff b φ)=extend q b φ-b φ := by
  unfold moment extend; rw [cancel_odd Q C φ]; field_simp [pi_pos.ne']

theorem modulus_trace {q η A : ℝ} (Q : q∈Ioc (0:ℝ) 1) (e : 0≤η) (a : 0≤A)
    {b : ℝ→ℝ} (C : Continuous b) (φ : ℝ) (B : ∀θ∈Icc (-π) π,|symDiff b φ θ| ≤ η*|θ|+A*θ^2) :
    |extend q b φ-b φ|≤η*(firstConst*depth q)+A*(secondConst*depth q^2) := by
  have J:=moment_le Q (f:=fun θ=>|symDiff b φ θ|) (g:=fun θ=>η*|θ|+A*θ^2)
    (by unfold symDiff; fun_prop) (by fun_prop) B
  rw [moment_add Q (f:=fun θ=>η*|θ|) (g:=fun θ:ℝ=>A*θ^2) (by fun_prop) (by fun_prop),moment_const,moment_const] at J
  rw [←sym_mean Q C φ]
  exact ((moment_abs Q _).trans J).trans (add_le_add (mul_le_mul_of_nonneg_left (moment_linear Q) e)
    (mul_le_mul_of_nonneg_left (moment_square Q) a))

#print axioms moment_linear
#print axioms modulus_trace
end AdS4CFT3.DiskQES.ConeKernel
