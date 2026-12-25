import AdS4CFT3.HydroNonlinearRNShockCharge
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Actual ideal RN compression with increasing horizon entropy flux

Selecting a composition root alone would not solve the jump problem.
Here a finite pair of boosted black-brane states is constructed with
unsquared energy and charge fluxes and equal longitudinal stresses.
The entropy current carried by the horizon area is strictly larger on
the downstream side. The result concerns an ideal discontinuity, not
an asserted smooth solution of the viscous bulk Einstein equations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def rapidity (x : ℝ) := Real.arsinh (Real.sqrt x)

theorem rapidity_realizes {x : ℝ} (p : 0<x) : 0<Real.sinh (rapidity x) ∧ Real.sinh (rapidity x)^2=x := by
  unfold rapidity; rw [Real.sinh_arsinh]; exact ⟨Real.sqrt_pos.mpr p,Real.sq_sqrt p.le⟩

theorem carriers_from_composition {Q r P R z : ℝ} (qp : 0<Q) (rp : 0<r) (pp : 0<P) (Rp : 0<R) (zp : 0<z)
    (press : RN.pressure P R=z*RN.pressure Q r)
    (frac : horizonComposition P=horizonComposition Q*compositionLoss z) :
    carrierFluxSq (RN.numberDensity Q r) (leftStrain z)=carrierFluxSq (RN.numberDensity P R) (rightStrain z) := by
  let a:=RN.pressure Q r; let n:=RN.numberDensity Q r; let N:=RN.numberDensity P R
  have ap:0<a := by unfold a RN.pressure; positivity
  have nq:0<n := by unfold n RN.numberDensity; positivity
  have Nr:0<N := by unfold N RN.numberDensity; positivity
  have ratio:0<densityRatioSq z := by unfold densityRatioSq; positivity
  have e:N^6/(z*a)^4=n^6/a^4*compositionLoss z := by
    rw [←eos_composition Rp P,←eos_composition rp Q,press] at frac; exact frac
  have k:(N^2)^3=(densityRatioSq z*n^2)^3 := by
    calc (N^2)^3=N^6 := by ring
         _=(n^6/a^4*compositionLoss z)*(z*a)^4 := (div_eq_iff (by positivity)).mp e
         _=(densityRatioSq z*n^2)^3 := by
           unfold compositionLoss densityRatioSq
           field_simp [ap.ne',zp.ne',show z+2≠0 by positivity]
  exact (conserved_carriers zp).mpr ((pow_left_inj₀ (sq_nonneg N) (mul_nonneg ratio.le (sq_nonneg n))
    (by decide : 3≠0)).mp k)

theorem area_flux_step {Q r P R L Y : ℝ} (qp : 0<Q) (rp : 0<r) (pp : 0<P) (Rp : 0<R)
    (Lh : 0<Real.sinh L) (flow : currentLab (RN.numberDensity Q r) L=currentLab (RN.numberDensity P R) Y) :
    currentLab (RN.entropyDensity R) Y-currentLab (RN.entropyDensity r) L=
    currentLab (RN.numberDensity Q r) L*(2*Real.pi)*(Q-P)/(P*Q) := by
  have a:=RN.entropy_per_carrier qp.ne' rp.ne'
  have b:=RN.entropy_per_carrier pp.ne' Rp.ne'
  unfold RN.entropyPerCharge at a b
  have n:RN.numberDensity Q r≠0 := by unfold RN.numberDensity; positivity
  have N:RN.numberDensity P R≠0 := by unfold RN.numberDensity; positivity
  have e:RN.entropyDensity r=2*Real.pi/Q*RN.numberDensity Q r := (div_eq_iff n).mp a
  have f:RN.entropyDensity R=2*Real.pi/P*RN.numberDensity P R := (div_eq_iff N).mp b
  rw [e,f]; unfold currentLab at *
  rw [mul_assoc _ (RN.numberDensity P R),←flow]; field_simp [pp.ne',qp.ne']

structure JumpSolution (Q r z P R : ℝ) : Prop where
  positive_charge : 0<P
  subextremal : P^2<3
  positive_radius : 0<R
  pressure_ratio : RN.pressure P R=z*RN.pressure Q r
  energy_flux : momentumLab (RN.pressure Q r) (rapidity (leftStrain z))=
    momentumLab (RN.pressure P R) (rapidity (rightStrain z))
  normal_stress : stressLab (RN.pressure Q r) (rapidity (leftStrain z))=
    stressLab (RN.pressure P R) (rapidity (rightStrain z))
  carrier_flux : currentLab (RN.numberDensity Q r) (rapidity (leftStrain z))=
    currentLab (RN.numberDensity P R) (rapidity (rightStrain z))
  entropy_growth : currentLab (RN.entropyDensity r) (rapidity (leftStrain z))<
    currentLab (RN.entropyDensity R) (rapidity (rightStrain z))

theorem exact_compression {Q r z : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (p : 1<z) :
    ∃P R:ℝ,P<Q ∧ r<R ∧ JumpSolution Q r z P R := by
  obtain ⟨⟨P,R⟩,⟨pp,lt,Rp,H,D⟩,_⟩:=unique_downstream_state qp rp hot p
  have Z:0<z := zero_lt_one.trans p
  have pp':0<RN.pressure Q r := by unfold RN.pressure; positivity
  have Pp:0<RN.pressure P R := by unfold RN.pressure; positivity
  have sq:P^2<Q^2 := (sq_lt_sq₀ pp.le qp.le).mpr lt
  have rr:r<R := by
    by_contra! le
    have d:RN.pressure P R≤RN.pressure Q r := by unfold RN.pressure; gcongr
    have hi:RN.pressure Q r<z*RN.pressure Q r := lt_mul_of_one_lt_left pp' p
    linarith
  let L:=rapidity (leftStrain z); let Y:=rapidity (rightStrain z)
  obtain ⟨Lp,L2⟩:=rapidity_realizes (show 0<leftStrain z by unfold leftStrain; positivity)
  obtain ⟨Yp,Y2⟩:=rapidity_realizes (show 0<rightStrain z by unfold rightStrain; positivity)
  have A:=physical_front_flux (RN.pressure Q r) (RN.numberDensity Q r) L
  have B:=physical_front_flux (RN.pressure P R) (RN.numberDensity P R) Y
  change Real.sinh L^2=_ at L2; change Real.sinh Y^2=_ at Y2
  rw [L2] at A; rw [Y2] at B
  have n:0<RN.numberDensity Q r := by unfold RN.numberDensity; positivity
  have N:0<RN.numberDensity P R := by unfold RN.numberDensity; positivity
  have c:currentLab (RN.numberDensity Q r) L=currentLab (RN.numberDensity P R) Y := by
    apply restore_flux_sign (mul_nonneg n.le Lp.le) (mul_nonneg N.le Yp.le)
    change currentLab (RN.numberDensity Q r) L^2=currentLab (RN.numberDensity P R) Y^2
    rw [A.2.2,B.2.2]; exact carriers_from_composition qp rp pp Rp Z H D
  obtain ⟨s,e⟩:=stress_jump Z (RN.pressure Q r)
  rw [←H] at s e
  refine ⟨P,R,lt,rr,⟨pp,sq.trans hot,Rp,H,?_,A.1.trans (s.trans B.1.symm),c,?_⟩⟩
  · apply restore_flux_sign (mul_nonneg (mul_nonneg (by positivity) Lp.le) (Real.cosh_pos L).le)
      (mul_nonneg (mul_nonneg (by positivity) Yp.le) (Real.cosh_pos Y).le)
    change momentumLab (RN.pressure Q r) L^2=momentumLab (RN.pressure P R) Y^2
    rw [A.2.1,B.2.1]; exact e
  · apply sub_pos.mp; rw [area_flux_step qp rp pp Rp Lp c]
    have j:0<currentLab (RN.numberDensity Q r) L := mul_pos n Lp
    have d:0<Q-P := sub_pos.mpr lt
    positivity

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
