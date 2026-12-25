import AdS4CFT3.HydroElectricRNFluidGravityTensor
/-!
# Identification of the homogeneous CFT₃ shear Kubo coefficient

For a time-dependent traceless metric source at rest, σⁱⱼ is the trace-free
part of g⁻¹ ĝ/2 (dot in time). The relaxation term uses its *material*
derivative. A second-order shear diffusion pole is not used to identify
this coefficient: the transverse pole at order k⁴ can mix with higher
gradients. This is the stress-source measurement instead.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Kubo

def xExpansion (l h:ℝ):ℝ:=l*h/(2*(1+h))
def yExpansion (l h:ℝ):ℝ:= -l*h/(2*(1-h))
def tracefree (l h:ℝ):ℝ:=xExpansion l h-(xExpansion l h+yExpansion l h)/2
def shear (l h:ℝ):ℝ:=l*h/(2*(1-h^2))
def material (l h:ℝ):ℝ:=l^2*h*(1+h^2)/(2*(1-h^2)^2)

theorem shear_of_metric {h:ℝ} (plus:1+h≠0) (minus:1-h≠0) (l:ℝ):
    tracefree l h=shear l h := by
  have nz:1-h^2≠0:=by rw [show 1-h^2=(1+h)*(1-h) by ring];exact mul_ne_zero plus minus
  unfold tracefree xExpansion yExpansion shear;field_simp [plus,minus,nz];ring

theorem material_derivative {h:ℝ→ℝ} {t l:ℝ} (D:HasDerivAt h (l*h t) t) (nz:1-(h t)^2≠0) :
    HasDerivAt (fun s=>shear l (h s)) (material l (h t)) t := by
  have dv:=(((D.fun_pow 2).const_sub 1).const_mul 2)
  apply ((D.const_mul l).fun_div dv (mul_ne_zero (by norm_num) nz)).congr_deriv
  unfold material;field_simp [nz];ring

theorem shear_metric_response (l F:ℝ):
    HasDerivAt (fun e:ℝ=>shear l (e*F)) (l*F/2) 0 ∧
    HasDerivAt (fun e:ℝ=>material l (e*F)) (l^2*F/2) 0 := by
  have X:= (hasDerivAt_id' (0:ℝ)).mul_const F
  have L:=((X.fun_pow 2).const_sub 1)
  constructor
  · apply ((X.const_mul l).fun_div (L.const_mul 2) (by norm_num)).congr_deriv
    simp;ring
  · apply (((X.const_mul (l^2)).fun_mul ((X.fun_pow 2).const_add 1)).fun_div
      ((L.fun_pow 2).const_mul 2) (by norm_num)).congr_deriv;simp;ring

/-- Upper-index stress is the mixed stress divided by the source metric.
This is the equilibrium pressure contact in G_R=-δT^xx/δh_xx. -/
def upperStress (p η τ l:ℝ) (h:ℝ) :=
  (p-2*η*shear l h+2*η*τ*material l h)/(1+h)

theorem stress_response (p η τ l F:ℝ) :
    HasDerivAt (fun e:ℝ=>upperStress p η τ l (e*F)) (-F*(p+η*l-η*τ*l^2)) 0 := by
  have H:=shear_metric_response l F
  have N:=((H.1.const_mul (2*η)).const_sub p).fun_add (H.2.const_mul (2*η*τ))
  apply (N.fun_div (((hasDerivAt_id' (0:ℝ)).mul_const F).const_add 1) (by norm_num)).congr_deriv
  simp [shear,material];ring

/-- The parity-even nonlinear shear and vorticity products have no term
linear in the source amplitude regardless of their transport coefficients. -/
theorem quadratic_sources {a b:ℝ→ℝ} (A:DifferentiableAt ℝ a 0) (B:DifferentiableAt ℝ b 0)
    (az:a 0=0) (bz:b 0=0) :
    HasDerivAt (fun e:ℝ=>a e*b e) 0 0 := by
  apply (A.hasDerivAt.fun_mul B.hasDerivAt).congr_deriv;rw [az,bz];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Kubo
