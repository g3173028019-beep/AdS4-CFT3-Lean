import AdS4CFT3.ThermalHairPolarUVAllFrequencyEnergy
import AdS4CFT3.ThermalHairPolarRobinStressAction

/-!
# Independent temporal and trace constraints on the same stress tensor

Eliminating pressure and energy leaves a consistency relation among true
radial response coefficients. Its kinematic factor can vanish on the
imaginary axis. We retain the undivided identity; a zero of this factor
does not, by itself, constitute a pole of the coupled boundary problem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Real Hamilton
open scoped Topology

theorem tensor_time_identity {g γ R μ lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (P : ∀r,R<r → DifferentiableAt ℝ φ r) (PP : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (μp : 0<μ) {b : QBFTrace} (B : QBFScalarTraceAt μ φ b)
    {z m h J σ p₀ ε α β : ℂ} {H Jraw C v ξ t L : ℝ→ℂ}
    (K : SliceEquations g γ R lam D S φ z H Jraw C v) (X : RadialGauge R D S H ξ h)
    (G : SurfaceGauge R D S z m h ξ Jraw t L)
    (I : InducedNormals z m h (boundaryTime D S z H ξ t) (boundaryMixed D S z t L)
      (boundarySize lam C ξ L) (boundaryShape L))
    (T : FullTensor γ μ lam D S φ z σ J p₀ ε α β H C v ξ t L) :
    z*ε=weightedEnergyLimit γ lam z m J (enthalpyValue D S) b.response α := by
  let c:=boundarySize lam C ξ L;let k:=boundaryMixed D S z t L;let u:=gaugeMatterField φ ξ v
  have src:=physical_scalar_Ward_source A F μp B T.scalar
  have ent:=(enthalpy_limit A F P PP).2
  have rz:=FirstJet.inverseRadius.value
  have ks:=radius_loss (k:=0) (radius_loss (k:=1) I.shift);simp only [pow_zero,one_mul] at ks
  have cl:Tendsto c atTop (𝓝 m):=by
    apply (show Tendsto (fun r : ℝ=>(r:ℂ)*(c r-m)*(r:ℂ)⁻¹+m) atTop (𝓝 m) by
      simpa only [mul_zero,zero_add] using (I.volume.mul rz).add_const m).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn;field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring
  have mix:=(ks.const_mul (lam:ℂ)).add (cl.const_mul (2*z))
  have n:=(redshift_first F).1.value
  apply tendsto_nhds_unique (T.energy.const_mul z)
  apply (show Tendsto (fun r : ℝ=>(lam:ℂ)*normRed D S r*canonicalMomentum D S z lam C ξ t L r-
    ((lam:ℂ)*k r+2*z*c r)*((r:ℂ)^3*cutoffAnisotropy D S r)-z*scalarWardSource γ μ D S φ u r)
    atTop (𝓝 (weightedEnergyLimit γ lam z m J (enthalpyValue D S) b.response α)) by
    simpa only [weightedEnergyLimit,cutoffAnisotropy,mul_one,mul_zero,zero_add] using
      ((((n.const_mul (lam:ℂ)).mul T.current).sub (mix.mul ent)).sub (src.const_mul z))).congr'
  filter_upwards [eventually_gt_atTop R] with r er using (finite_energy_constraint A er K X G μ).symm

def longitudinalLoad (γ lam : ℝ) (m σ e₀ A B α β : ℂ) :=
  ((lam:ℂ)+2)*σ+2*m*e₀+2*(γ:ℂ)*((3/2)*(B*α-A*β)-A*α)

theorem tensor_compatibility {γ lam : ℝ} {z m σ J e₀ A B α β : ℂ}
    (ward : z*energyFromTrace γ (pressureLimit γ lam z σ J B α) A B α β=
      weightedEnergyLimit γ lam z m J e₀ B α) :
    ((lam:ℂ)+2*z^2)*J=z*longitudinalLoad γ lam m σ e₀ A B α β := by
  dsimp [energyFromTrace,pressureLimit,weightedEnergyLimit,anomaly] at ward
  dsimp [longitudinalLoad];linear_combination (norm:=ring) -ward

theorem static_current_vanishes {γ lam : ℝ} {m σ J e₀ A B α β : ℂ} (lp : 0<lam)
    (id : ((lam:ℂ)+2*(0:ℂ)^2)*J=0*longitudinalLoad γ lam m σ e₀ A B α β) : J=0 := by
  simpa only [zero_pow (by decide : 2≠0),mul_zero,add_zero,zero_mul,mul_eq_zero,(Complex.ofReal_ne_zero.mpr lp.ne'),false_or] using id

theorem regular_current {γ lam : ℝ} {z m σ J e₀ A B α β : ℂ}
    (id : ((lam:ℂ)+2*z^2)*J=z*longitudinalLoad γ lam m σ e₀ A B α β) (q : (lam:ℂ)+2*z^2≠0) :
    J=z*longitudinalLoad γ lam m σ e₀ A B α β/((lam:ℂ)+2*z^2) := by
  apply (eq_div_iff q).mpr;simpa [mul_comm] using id

theorem exceptional_load_vanishes {γ lam : ℝ} {z m σ J e₀ A B α β : ℂ}
    (id : ((lam:ℂ)+2*z^2)*J=z*longitudinalLoad γ lam m σ e₀ A B α β) (nz : z≠0)
    (q : (lam:ℂ)+2*z^2=0) : longitudinalLoad γ lam m σ e₀ A B α β=0 := by
  rw [q,zero_mul] at id;exact (mul_eq_zero.mp id.symm).resolve_left nz

theorem load_scheme_independent (γ lam : ℝ) (m σ e₀ A B α β ℓ : ℂ) :
    longitudinalLoad γ lam m σ e₀ A (B+ℓ*A) α (β+ℓ*α)=longitudinalLoad γ lam m σ e₀ A B α β := by
  dsimp [longitudinalLoad];ring

#print axioms tensor_time_identity
#print axioms tensor_compatibility
end AdS4CFT3.Scalar.Thermal.Polar.UV

