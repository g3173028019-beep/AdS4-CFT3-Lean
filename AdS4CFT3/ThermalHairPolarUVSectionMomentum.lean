import AdS4CFT3.ThermalHairPolarUVSectionCurvature
import AdS4CFT3.ThermalHairPolarHyperbolicHessian

/-!
# The intrinsic mixed time-angular curvature counterterm

On the 2+1 cutoff product the spatial-time connection has no shift
Hessian contribution, since the shift is an exact covector. The
curvature shift −k/n in Rᵗᵢ comes instead from raising the time index
against the nonzero background Ricci of the compact K=−1 surface.
The coefficient of the anisotropic metric perturbation uses the checked
hyperbolic divergence of the trace-free Hessian, not a planar rule.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV.Section
open HorizonVector

def spatialTimeConnection (r : ℂ) (d : S→S→S→ℂ) (j i : I) :=
  (d (some i) none (some j)+d none (some i) (some j)-d (some j) (some i) none)/(2*r^2)

theorem spatial_time_connection {r : ℂ} (rn : r≠0) (n z p k c e lam Y : ℂ) (dy : I→ℂ) (H : Tensor)
    (sym : ∀i j,H i j=H j i) (i j : I) :
    spatialTimeConnection r (derivative n r z p k c e lam Y dy H) j i=
      z*(c*Y*δ i j+e*shape lam Y H i j) := by
  dsimp [spatialTimeConnection,derivative];rw [sym j i];field_simp [rn] <;> ring

theorem spatial_time_trace {r : ℂ} (rn : r≠0) (n z p k c e lam Y : ℂ) (dy : I→ℂ) (H : Tensor)
    (sym : ∀i j,H i j=H j i) (harmonic : H 0 0+H 1 1= -lam*Y) :
    (∑ i:I,spatialTimeConnection r (derivative n r z p k c e lam Y dy H) i i)=2*z*c*Y := by
  simp only [Fin.sum_univ_two,spatial_time_connection rn n z p k c e lam Y dy H sym,shape,δ,if_pos]
  linear_combination (norm:=ring) z*e*harmonic

/-- The mixed spatial Ricci is the divergence minus the differential
of the trace of δΓʲᵢₜ, with −1/n for raising the time index and the
background Ricci term −k/n. Terms containing the perturbed time lapse
cancel between the two time derivatives. -/
def mixedRicci (n z c e k grad divZ : ℂ) := -(z*(c*grad+e*divZ)-2*z*c*grad)/n-k*grad/n
def momentumCurvature (n z c e k lam : ℂ) := (z*c+z*(1+lam/2)*e-k)/n

theorem compact_ricci_component (n z c e k lam a b : ℂ) (H : b= -(1+lam/2)*a) :
    mixedRicci n z c e k a b=momentumCurvature n z c e k lam*a := by
  rw [H];unfold mixedRicci momentumCurvature;ring

theorem hyperbolic_momentum_counterterm {lam : ℝ} {P : ScalarPotential} (E : P.eigen lam) (y x : ℝ)
    (n z c e k : ℂ) :
    let g:=P.grad y x
    let v:=divSym (Real.exp y) (hessianTF P lam y x) (hessianTFy P lam y x) (hessianTFx P lam y x)
    mixedRicci n z c e k g.1 v.1=momentumCurvature n z c e k lam*g.1 ∧
    mixedRicci n z c e k g.2 v.2=momentumCurvature n z c e k lam*g.2 := by
  dsimp only
  rw [hessian_tf_divergence E y x]
  constructor <;> apply compact_ricci_component <;> simp [mulPair]

/-- At fixed radius Kᵗᵢ has two terms. The derivative of h_ti and
the offdiagonal inverse-metric variation cancel the algebraic 2r k
contribution, leaving only the radial derivative of the boundary shift. -/
def outsideMomentum (rho n r k kp : ℂ) := ((-1/n)*(2*r*k+r^2*kp)+(k/n)*2*r)/(2*rho)
theorem outside_momentum_derivative (rho n r k kp : ℂ) :
    outsideMomentum rho n r k kp= -r^2*kp/(2*rho*n) := by
  unfold outsideMomentum;ring

#print axioms hyperbolic_momentum_counterterm
#print axioms outside_momentum_derivative
end AdS4CFT3.Scalar.Thermal.Polar.UV.Section
