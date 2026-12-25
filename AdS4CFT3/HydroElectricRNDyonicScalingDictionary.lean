import AdS4CFT3.HydroElectricRNDyonicCircularOptics
import AdS4CFT3.HydroElectricRNDyonicEFBoundarySolution
/-!
# Restoring the CFT3 horizon scale in electrical and heat measurements

The optical master uses h=1. The charged family is homogeneous only
if both n and B scale as area densities. Rescaling one without the
other changes the angular duality parameter. This chart compares the
exact compact radial coefficients, source units and uncorrected Kubo
Ward expressions, not just the dimensions of the final DC matrix.
-/
noncomputable section
set_option maxHeartbeats 345000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ScaleDC
open Flow Stationary Membrane CompactDC

theorem equilibrium {d h:ℝ} (dp:0<d) (hp:0<h) (n b:ℝ):
    mass (d*h) (d^2*n) (d^2*b)=d^3*mass h n b ∧
    temperature (d*h) (d^2*n) (d^2*b)=d*temperature h n b ∧ entropy (d*h)=d^2*entropy h ∧
    chemical (d*h) (d^2*n)=d*chemical h n ∧ magnetization (d*h) (d^2*b)=d*magnetization h b ∧
    thermalM (d*h) (d^2*n) (d^2*b)=d^2*thermalM h n b:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>simp only [mass,temperature,entropy,chemical,magnetization,thermalM] <;>
    field_simp [dp.ne',hp.ne',Real.pi_ne_zero] <;>ring

theorem radial_coefficients {d h:ℝ} (dp:0<d) (hp:0<h) (n b r u:ℝ):
    distance (d*h) (d*r)=distance h r/d ∧ x (d*h) (u/d)=x h u/d ∧
    ell (d*h) (d^2*n) (d^2*b) (u/d)=d*ell h n b u ∧
    f (d*h) (d^2*n) (d^2*b) (u/d)=f h n b u:=by
  have X:x (d*h) (u/d)=x h u/d:=by unfold x;field_simp [dp.ne',hp.ne'] <;>ring
  have L:ell (d*h) (d^2*n) (d^2*b) (u/d)=d*ell h n b u:=by
    unfold ell;rw [X];field_simp [dp.ne'] <;>ring
  exact ⟨by unfold distance;rw [mul_inv_rev,mul_inv_rev];ring,X,L,by unfold f;rw [L];field_simp [dp.ne']⟩

theorem drive_units {d:ℝ} (dp:0<d) (n b:ℝ) (j E v:ℂ):
    ohm (d^2*n) (d^2*b) ((d:ℂ)^2*E) v=(d:ℂ)^2*ohm n b E v ∧
    drive (d^2*n) (d^2*b) ((d:ℂ)^2*j) ((d:ℂ)^2*E)=(d:ℂ)^4*drive n b j E:=by
  unfold ohm lorentz drive rot;push_cast;constructor <;>ring

theorem same_velocity {d b:ℝ} (dp:0<d) (bn:b≠0) (s T n:ℝ) (E Z:ℂ):
    velocity (d^2*s) (d*T) (d^2*n) (d^2*b) ((d:ℂ)^2*E) ((d:ℂ)*Z)=velocity s T n b E Z:=by
  have B:=Complex.ofReal_ne_zero.mpr bn;have D:=Complex.ofReal_ne_zero.mpr dp.ne'
  have N:=Complex.ofReal_ne_zero.mpr (positive_resistance bn n).ne'
  have M:resistance (d^2*n) (d^2*b)=d^4*resistance n b:=by unfold resistance;ring
  unfold velocity;rw [M];unfold rot;push_cast;field_simp [B,D,N] <;>ring

theorem actual_forcing {d h:ℝ} (dp:0<d) (hp:0<h) (n b:ℝ) (v j E Z:ℂ) (u:ℝ):
    forcing (d*h) (d^2*n) (d^2*b) v ((d:ℂ)^2*j) ((d:ℂ)^2*E) ((d:ℂ)*Z) (u/d)=
      (d:ℂ)*forcing h n b v j E Z u ∧
    normalized (d*h) (d^2*n) (d^2*b) v ((d:ℂ)^2*j) ((d:ℂ)^2*E) ((d:ℂ)*Z) (u/d)=
      normalized h n b v j E Z u/(d:ℂ):=by
  have D:=Complex.ofReal_ne_zero.mpr dp.ne'
  obtain ⟨_,X,L,F⟩:=radial_coefficients dp hp n b h u
  have T:κ (d*h) (d^2*n) (d^2*b)=d*κ h n b:=by unfold κ;rw [(equilibrium dp hp n b).2.1];ring
  have K:forcing (d*h) (d^2*n) (d^2*b) v ((d:ℂ)^2*j) ((d:ℂ)^2*E) ((d:ℂ)*Z) (u/d)=
      (d:ℂ)*forcing h n b v j E Z u:=by
    unfold forcing komar kinetic;rw [X,F,T,(drive_units dp n b j E v).2];push_cast;field_simp [D] <;>ring
  refine ⟨K,?_⟩;unfold normalized ellC;rw [K,L];push_cast;by_cases e:(ell h n b u:ℂ)=0
  · simp [e]
  · field_simp [D,e] <;>ring

theorem raw_ward_units {d:ℝ} (dp:0<d) (n b w μ z:ℝ) (S:ℝ→ℂ):
    OpticalWard.alpha (fun t=>S (t/d)) (d^2*n) (d^2*b) (d*μ) (d*z)=
      (d:ℂ)*OpticalWard.alpha S n b μ z ∧
    OpticalWard.kappa (fun t=>S (t/d)) (d^2*n) (d^2*b) (d^3*w) (d*μ) (d*z)=
      (d:ℂ)^2*OpticalWard.kappa S n b w μ z:=by
  have D:=Complex.ofReal_ne_zero.mpr dp.ne'
  unfold OpticalWard.alpha OpticalWard.kappa OpticalWard.alpha
  simp only [mul_div_cancel_left₀ z dp.ne'];push_cast
  by_cases t:(z:ℂ)=0
  · simp [t]
  · constructor <;>field_simp [D,t] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ScaleDC
