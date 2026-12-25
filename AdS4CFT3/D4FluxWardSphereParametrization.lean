import AdS4CFT3.D4FluxFiniteSphereCurrentWard
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The actual oriented surface chart in the charged KK Ward measurement

The polar angle itself is singular at the poles. On the regular cylinder
(φ,u), with u=cos θ, calculate both tangents in ordinary Cartesian space
and their outward area cross product. The chart density is integrated as
a genuine iterated interval integral; the two omitted polar coordinate
singularities have zero area. Nothing relies on treating a representative
ray as an angular average. -/
noncomputable section
namespace AdS4CFT3.D4FluxWardSphereParametrization
open D4FluxChargedScalarWardGeometry (V pos rel unit current dot)
open D4FluxFiniteSphereCurrentWard (flux)
open scoped Matrix
def ρ (u:ℝ):ℝ:=Real.sqrt (1-u^2)
def du (r u φ:ℝ):V:=![r*((-u/ρ u)*Real.cos φ),r*((-u/ρ u)*Real.sin φ),r]
def dφ (r u φ:ℝ):V:=![r*(ρ u*(-Real.sin φ)),r*(ρ u*Real.cos φ),0]
theorem positive {u:ℝ} (H:|u|<1):0<ρ u:=by
  apply Real.sqrt_pos.mpr
  have h:=abs_lt.mp H;nlinarith [mul_pos (by linarith : 0<1-u) (by linarith : 0<1+u)]
theorem rho_deriv {u:ℝ} (H:|u|<1):HasDerivAt ρ (-u/ρ u) u:=by
  have p:=positive H
  have A:0<1-u^2:=(Real.sqrt_pos.mp p)
  have E:HasDerivAt (fun t:ℝ=>1-t^2) (-2*u) u:=by convert ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u)) using 1 <;>first | (funext t <;>rfl) | (norm_num <;>ring)
  convert E.sqrt A.ne' using 1 <;>first | (funext t <;>rfl) | (unfold ρ;ring)
theorem tangent_u (r u φ:ℝ) (H:|u|<1):HasDerivAt (fun v=>pos r v φ) (du r u φ) u:=by
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · exact ((rho_deriv H).mul_const (Real.cos φ)).const_mul r
  · exact ((rho_deriv H).mul_const (Real.sin φ)).const_mul r
  · simpa [pos,unit,du,Matrix.cons_val_succ] using (hasDerivAt_id u).const_mul r
theorem tangent_phi (r u φ:ℝ):HasDerivAt (pos r u) (dφ r u φ) φ:=by
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · exact ((Real.hasDerivAt_cos φ).const_mul (ρ u)).const_mul r
  · exact ((Real.hasDerivAt_sin φ).const_mul (ρ u)).const_mul r
  · exact hasDerivAt_const φ (r*u)
theorem outward (r u φ:ℝ) (H:|u|<1):dφ r u φ ⨯₃ du r u φ=fun i=>r^2*unit u φ i := by
  have P:ρ u≠0:=(positive H).ne'
  have Q:=Real.sin_sq_add_cos_sq φ
  funext i;fin_cases i <;>simp [cross_apply,dφ,du,unit,Matrix.cons_val_succ,←show ρ u=Real.sqrt (1-u^2) by rfl]
    <;>field_simp [P] <;>nlinarith only [congrArg (fun v:ℝ=>r^2*u*v) Q,
      congrArg (fun v:ℝ=>r^2*u*ρ u*v) Q]
def integrand (R r φ u:ℝ):ℝ:=dot (dφ r u φ ⨯₃ du r u φ) (current (pos r u φ) (rel R r u φ))
theorem angular (R r φ u:ℝ) (H:0<R) (P:0<r) (N:r≠R) (U:|u|<1):
    integrand R r φ u=D4FluxChargedScalarWardGeometry.surfaceFlux R r u := by
  rw [integrand,outward r u φ U,←D4FluxChargedScalarWardGeometry.radial R r H P N u φ U.le]
  simp only [dot,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
def integrated (R r:ℝ):ℝ:=∫φ in 0..2*Real.pi, ∫u in (-1:ℝ)..1,integrand R r φ u
theorem chart_flux (R r:ℝ) (H:0<R) (P:0<r) (N:r≠R):integrated R r=flux R r := by
  have I (φ:ℝ):(∫u in (-1:ℝ)..1,integrand R r φ u)=
      ∫u in (-1:ℝ)..1,D4FluxChargedScalarWardGeometry.surfaceFlux R r u:=by
    apply intervalIntegral.integral_congr_uIoo;intro u U
    rw [Set.uIoo_of_le (by norm_num : (-1:ℝ)≤1)] at U
    exact angular R r φ u H P N (abs_lt.mpr U)
  simp_rw [integrated,I]
  simp [flux,intervalIntegral.integral_const]
theorem encloses_one (R r:ℝ) (P:0<r) (small:r<R):integrated R r=4*Real.pi/R := by
  rw [chart_flux R r (P.trans small) P small.ne,D4FluxFiniteSphereCurrentWard.inside R r P small]
theorem encloses_both (R r:ℝ) (H:0<R) (large:R<r):integrated R r=0 := by
  rw [chart_flux R r H (H.trans large) large.ne',D4FluxFiniteSphereCurrentWard.outside R r H large]
end AdS4CFT3.D4FluxWardSphereParametrization
#print axioms AdS4CFT3.D4FluxWardSphereParametrization.chart_flux
