import AdS4CFT3.ThermalHairPolarUVSectionMomentum
import AdS4CFT3.ThermalHairPolarUVStressProjection
import AdS4CFT3.ThermalHairPolarUVCodazziAlgebra

/-!
# Intrinsic and extrinsic trace projections defining energy and pressure

The angular mean of the three-dimensional mixed Einstein tensor is
−Rᵗₜ/2, whereas its time-time component is minus the time-slice scalar
curvature divided by two at first order around a static product. The
corresponding R₂ variation is computed from the compact, curved harmonic,
not from a planar Laplacian. These local identities fix the finite-cutoff
expressions used in the two Codazzi equations.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV.Section

def spatialTTConnection (r : ℂ) (jet : S→S→S→ℂ) (i : I) :=
  (2*jet none none (some i)-jet (some i) none none)/(2*r^2)

theorem spatial_tt_connection {r : ℂ} (rn : r≠0) (n z p k c e lam Y : ℂ) (dy : I→ℂ) (H : Tensor) (i : I) :
    spatialTTConnection r (derivative n r z p k c e lam Y dy H) i=(z*k-n*p/(2*r^2))*dy i := by
  dsimp [spatialTTConnection,derivative];field_simp [rn] <;> ring

def ricciTime (n r z p k c lam : ℂ) :=
  -((-lam)*(z*k-n*p/(2*r^2))-2*z^2*c)/n

theorem spatial_Einstein_mean (time space₀ space₁ : ℂ) :
    ((space₀-(time+space₀+space₁)/2)+(space₁-(time+space₀+space₁)/2))/2= -time/2 := by ring

theorem intrinsic_pressure {n : ℂ} (nn : n≠0) (r z p k c lam : ℂ) :
    -ricciTime n r z p k c lam/2= -lam*z*k/(2*n)+lam*p/(4*r^2)-z^2*c/n := by
  unfold ricciTime;field_simp [nn] <;> ring

/-- Linearization of R₂: −hⁱʲ Ricᵢⱼ + div div h − Δ tr h. The Ricci
contraction uses K=−1. The coefficient for div Z is furnished by the
actual `hessian_tf_divergence` on this same compact branch. -/
def scalarCurvatureTwo (r lam c e Y divZ : ℂ) :=
  (4*c*Y+(2*c+2*e*divZ)*(-lam*Y)-4*c*(-lam*Y))/r^2

theorem intrinsic_energy (r lam c e Y : ℂ) :
    scalarCurvatureTwo r lam c e Y (-(1+lam/2))/2=(lam+2)*(c+lam*e/2)/r^2*Y := by
  dsimp [scalarCurvatureTwo];ring

def timeExtrinsic (rho n np p pp : ℂ) :=
  ((-p/n)*(-np)+(-1/n)*(np*p+n*pp))/(2*rho)

theorem extrinsic_time_slot {n : ℂ} (nn : n≠0) (rho np p pp : ℂ) :
    timeExtrinsic rho n np p pp= -pp/(2*rho) := by
  dsimp [timeExtrinsic];field_simp [nn] <;> ring

theorem extrinsic_spatial_trace {rho r : ℂ} (wp : rho≠0) (rp : r≠0) (c cp e ep lam Y : ℂ)
    (H : Tensor) (harmonic : H 0 0+H 1 1= -lam*Y) :
    (∑ i:I,extrinsicVariation rho r c cp e ep lam Y H i i)=2*cp/rho*Y := by
  simp only [Fin.sum_univ_two,mixed_extrinsic wp rp,spatialBlock,shape,δ,if_pos]
  field_simp [wp]
  linear_combination (norm:=ring) 2*ep*harmonic

/-- The energy sign is minus the mixed time component. The Brown--York
combination tr K·1−K cancels the entire time variation in this component. -/
theorem extrinsic_two_projections (kt k₀ k₁ : ℂ) :
    -((kt+k₀+k₁)-kt)= -(k₀+k₁) ∧
    (((kt+k₀+k₁)-k₀)+((kt+k₀+k₁)-k₁))/2=kt+(k₀+k₁)/2 := by constructor <;> ring

#print axioms intrinsic_energy
#print axioms extrinsic_spatial_trace
end AdS4CFT3.Scalar.Thermal.Polar.UV.Section
