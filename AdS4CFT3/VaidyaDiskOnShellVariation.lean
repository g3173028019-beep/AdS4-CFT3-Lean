import AdS4CFT3.VaidyaDiskMeridianAction
import AdS4CFT3.VaidyaDiskRetardedResponse

/-!
# First variation of the AdS₄ disk extremal embedding

In the regular polar parameter s, the unperturbed hemisphere is
(r,z,T)=(R cos s, R sin s, t). Its entire spatial shape contribution
is the derivative of P_r δr+P_z δz. The time variation drops out at
linear order, whatever δT and its derivative are. At the smooth tip
both momenta vanish; endpoint conditions are imposed only on the UV
rim. The remaining term is exactly the retarded Vaidya kernel with the
Jacobian dz/ds. We use no field equation for the perturbed disk here.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.VaidyaDisk

def signedCot (s : ℝ) := -(cos s/sin s)
def momentumR (R s : ℝ) := signedCot s/R
def momentumZ (R s : ℝ) := signedCot s^2/R
def boundaryCurrent (R : ℝ) (ξ ζ : ℝ→ℝ) (s : ℝ) := momentumR R s*ξ s+momentumZ R s*ζ s
def shapeRate (R s dr dz du dv : ℝ) :=
  kineticVariation (R*cos s) (R*sin s) (-R*sin s) (R*cos s) R dr dz du dv
def fieldRate (R t : ℝ) (M : ℝ→ℝ) (s : ℝ) :=
  metricVariation (R*cos s) (R*sin s) (R*cos s) R (M (t-R*sin s))

theorem signed_cot_derivative {s : ℝ} (S : sin s≠0) :
    HasDerivAt signedCot (1/sin s^2) s := by
  apply (((hasDerivAt_cos s).fun_div (hasDerivAt_sin s) S).neg).congr_deriv
  field_simp [S]; nlinarith only [sin_sq_add_cos_sq s]

theorem radial_momentum_derivative (R : ℝ) {s : ℝ} (S : sin s≠0) :
    HasDerivAt (momentumR R) (1/(R*sin s^2)) s := by
  apply ((signed_cot_derivative S).div_const R).congr_deriv; ring

theorem depth_momentum_derivative (R : ℝ) {s : ℝ} (S : sin s≠0) :
    HasDerivAt (momentumZ R) (-(2*cos s)/(R*sin s^3)) s := by
  apply (((signed_cot_derivative S).pow 2).div_const R).congr_deriv
  unfold signedCot; ring

theorem tip_has_no_current (R : ℝ) (ξ ζ : ℝ→ℝ) : boundaryCurrent R ξ ζ (π/2)=0 := by
  simp [boundaryCurrent,momentumR,momentumZ,signedCot]

theorem spatial_rate_is_boundary {R s : ℝ} (P : 0<R) (S : sin s≠0)
    {ξ ζ : ℝ→ℝ} {du dv : ℝ} (D : HasDerivAt ξ du s) (F : HasDerivAt ζ dv s) :
    HasDerivAt (boundaryCurrent R ξ ζ) (shapeRate R s (ξ s) (ζ s) du dv) s := by
  apply (((radial_momentum_derivative R S).fun_mul D).fun_add ((depth_momentum_derivative R S).fun_mul F)).congr_deriv
  unfold shapeRate kineticVariation momentumR momentumZ signedCot
  field_simp [P.ne',S]; ring

theorem angular_source_is_kernel {R : ℝ} (P : 0<R) (t : ℝ) (M : ℝ→ℝ) (s : ℝ) :
    fieldRate R t M s=(M (t-R*sin s)*weight R (R*sin s))*(R*cos s) := by
  unfold fieldRate metricVariation weight
  field_simp [P.ne']
  linear_combination (norm:=ring_nf) sin s * cos s * M (t-R*sin s) * (sin_sq_add_cos_sq s)

theorem hemisphere_jet_norm (R s : ℝ) : (-R*sin s)^2+(R*cos s)^2=R^2 := by
  linear_combination (norm:=ring_nf) R^2*(sin_sq_add_cos_sq s)

theorem full_hemisphere_derivative {R s t : ℝ} (P : 0<R) (S : 0<sin s) (M : ℝ→ℝ)
    {r z u v w b : ℝ→ℝ} {dr dz du dv dw : ℝ}
    (R1 : HasDerivAt r dr 0) (Z1 : HasDerivAt z dz 0) (U1 : HasDerivAt u du 0)
    (V1 : HasDerivAt v dv 0) (W1 : HasDerivAt w dw 0) (B1 : HasDerivAt b (M (t-R*sin s)) 0)
    (r0 : r 0=R*cos s) (z0 : z 0=R*sin s) (u0 : u 0= -R*sin s) (v0 : v 0=R*cos s)
    (w0 : w 0=0) (b0 : b 0=0) :
    HasDerivAt (fun η=>curveDensity (r η) (z η) (u η) (v η) (w η) (b η))
      (shapeRate R s dr dz du dv+fieldRate R t M s) 0 := by
  have Z : 0<z 0 := z0 ▸ mul_pos P S
  have norm : u 0^2+v 0^2=R^2 := by rw [u0,v0]; exact hemisphere_jet_norm R s
  simpa only [r0,z0,u0,v0,shapeRate,fieldRate] using varying_meridian_derivative R1 Z1 U1 V1 W1 B1 Z P norm w0 b0

theorem angular_source_integral {R a : ℝ} (P : 0<R) (A : a∈Icc (0:ℝ) (π/2)) (t : ℝ) (M : ℝ→ℝ) :
    (∫s in a..π/2,fieldRate R t M s)=∫z in R*sin a..R,M (t-z)*weight R z := by
  let f := fun s:ℝ=>R*sin s
  let df := fun s:ℝ=>R*cos s
  let g := fun z:ℝ=>M (t-z)*weight R z
  have X := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a:=a) (b:=π/2) (f:=f) (f':=df) (g:=g)
    (show Continuous f by unfold f; fun_prop).continuousOn
    (fun s _=>((hasDerivAt_sin s).const_mul R))
    (fun s Q=>by
      rw [min_eq_left A.2,max_eq_right A.2] at Q
      exact mul_nonneg P.le (cos_nonneg_of_mem_Icc ⟨by linarith only [Q.1,A.1,pi_pos],Q.2.le⟩))
  simp only [f,df,g,Function.comp_apply,sin_pi_div_two,mul_one] at X
  rw [←X]
  exact intervalIntegral.integral_congr (fun s _=>angular_source_is_kernel P t M s)

#print axioms spatial_rate_is_boundary
#print axioms full_hemisphere_derivative
#print axioms angular_source_integral
end AdS4CFT3.VaidyaDisk
