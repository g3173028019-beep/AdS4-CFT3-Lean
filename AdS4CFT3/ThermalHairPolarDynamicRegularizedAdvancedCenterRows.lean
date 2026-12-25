import AdS4CFT3.ThermalHairPolarDynamicRegularizedStaticFrequency
import AdS4CFT3.ThermalHairPolarADMFlux

/-!
# Direct actual advanced seed rows determine physical center constraints

These are the two evaluated undivided regular advanced
Einstein rows used by the archived horizon seed solver.
At ordinary radius, their mixed residual reconstructs
the true off-diagonal derivative, and their Hamiltonian
residual plus mixed residual/s reconstructs the true
diagonal residual of the original stationary lift.
At z=0 the mixed row forces the stationary shift to
vanish when the angular coefficient and lapse are
nonzero. This derives the exact center input of the
analytic regularized radial transfer without a
singular frequency substitution or a separate
ad hoc static horizon condition.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency

def advancedMixedResidual (r d s Z p γ l z:ℂ) (a:Advanced):ℂ:=
  (l*d/(2*r^2)+z/r)*a.lapse-2*z*s*a.volumeJet-
    (z*(2*z-Z+2*s/r)*a.size+2*γ*z*s*p*a.matter-l*d*s^2/(2*r^2)*a.shift)

def advancedHamiltonianResidual (r d s Z p b γ l z:ℂ) (a:Advanced):ℂ:=
  (Z+2*z)*a.volumeJet-(1/r^2-γ*p^2)*a.lapse-
    ((d*(l+2)/r^2-2*z/r)*a.size+s*(l*d/(2*r^2)-z/r)*a.shift-
      (2*γ*d*b-4*γ*s*p/r)*a.matter+2*γ*s*p*a.normal)

theorem advanced_mixed_residual_lift {r s z:ℂ} (rn:r≠0) (sn:s≠0) (zn:z≠0)
    (d Z p γ l h:ℂ) (a:Advanced):
    offSlope r d s Z p γ l z (stationary r s z h a)-sizeNormal s z h a=
      h/(2*z*s)*advancedMixedResidual r d s Z p γ l z a:=by
  dsimp [offSlope,stationary,sizeNormal,advancedMixedResidual,pack]
  field_simp [rn,sn,zn] <;> ring

theorem advanced_hamiltonian_residual_lift {r s:ℂ} (rn:r≠0) (sn:s≠0)
    (d Z p b γ l z h:ℂ) (a:Advanced):
    Z*sizeNormal s z h a-hamiltonLoad r d s p b γ l z (stationary r s z h a)=
      h*(advancedHamiltonianResidual r d s Z p b γ l z a+
        advancedMixedResidual r d s Z p γ l z a/s):=by
  dsimp [sizeNormal,hamiltonLoad,stationary,advancedHamiltonianResidual,advancedMixedResidual,pack]
  field_simp [rn,sn] <;> ring

theorem advanced_center_original_constraint {r s z:ℂ} (rn:r≠0) (sn:s≠0) (zn:z≠0)
    (d Z p b γ l h:ℂ) (a:Advanced)
    (mixed:advancedMixedResidual r d s Z p γ l z a=0)
    (ham:advancedHamiltonianResidual r d s Z p b γ l z a=0):
    diagonal r d s Z p b γ l z (stationary r s z h a)=0:=by
  have e:=advanced_mixed_residual_lift rn sn zn d Z p γ l h a
  have f:=advanced_hamiltonian_residual_lift rn sn d Z p b γ l z h a
  rw [mixed,mul_zero] at e
  rw [mixed,ham,zero_div,add_zero,mul_zero] at f
  unfold diagonal
  rw [sub_eq_zero.mp e]
  exact f

theorem advanced_zero_frequency_shift {r s d l:ℂ} (rn:r≠0) (sn:s≠0) (dn:d≠0) (ln:l≠0)
    (Z p γ h:ℂ) (a:Advanced) (mixed:advancedMixedResidual r d s Z p γ l 0 a=0):
    stationary r s 0 h a 1=0:=by
  have eq:l*d/(2*r^2)*(a.lapse+s^2*a.shift)=0:=by
    dsimp [advancedMixedResidual] at mixed
    linear_combination (norm:=ring) mixed
  have ne:l*d/(2*r^2)≠0:=div_ne_zero (mul_ne_zero ln dn) (mul_ne_zero (by norm_num) (pow_ne_zero _ rn))
  have E:= (mul_eq_zero.mp eq).resolve_left ne
  have shift:a.lapse/s+s*a.shift=0:=by field_simp [sn];linear_combination E
  change h*(a.lapse/s+s*a.shift)=0
  rw [shift,mul_zero]

#print axioms advanced_center_original_constraint
#print axioms advanced_zero_frequency_shift
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
