import AdS4CFT3.DiskQESAngularAreaFenchelDualDensity

/-!
# True normalized physical area current saturates the exact Fenchel identity
The two-component nonlinear current q/sqrt(1+t²|q|²)
is strictly subcritical in the weighted dual disk,
and its complementary dual square-root is exactly
the reciprocal of the induced area root. The primal
and dual exact densities therefore add to the actual
current work. This yields the physically calibrated
dual equality for every finite gradient, not a result
assuming the existence of a particular QES.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_area_current_dual_gap (t r a : ℝ):
    let A:=sqrt (1+t^2*(r^2+a^2))
    let j:=r/A
    let k:=a/A
    1-t^2*(j^2+k^2)=A⁻¹^2 ∧ t^2*(j^2+k^2)<1 := by
  dsimp only
  let A:=sqrt (1+t^2*(r^2+a^2))
  have A0:0<A:=sqrt_pos.mpr (by positivity)
  have A2:A^2=1+t^2*(r^2+a^2):=sq_sqrt (by positivity)
  have E:1-t^2*((r/A)^2+(a/A)^2)=A⁻¹^2:=by
    field_simp [A0.ne']
    nlinarith only [A2]
  exact ⟨E,by linarith only [E,sq_pos_of_pos (inv_pos.mpr A0)]⟩

theorem actual_area_current_fenchel_equality {t : ℝ} (T : 0<t) (r a : ℝ):
    let A:=sqrt (1+t^2*(r^2+a^2))
    let j:=r/A
    let k:=a/A
    exactAreaPrimalDensity t r a+exactAreaDualDensity t j k=j*r+k*a := by
  dsimp only
  let A:=sqrt (1+t^2*(r^2+a^2))
  have A0:0<A:=sqrt_pos.mpr (by positivity)
  have A2:A^2=1+t^2*(r^2+a^2):=sq_sqrt (by positivity)
  have E:= (actual_area_current_dual_gap t r a).1
  change 1-t^2*((r/A)^2+(a/A)^2)=A⁻¹^2 at E
  unfold exactAreaPrimalDensity exactAreaDualDensity
  change (A-1)/t^2+(1-sqrt (1-t^2*((r/A)^2+(a/A)^2)))/t^2=r/A*r+a/A*a
  rw [E,sqrt_sq (inv_nonneg.mpr A0.le)]
  field_simp [A0.ne',T.ne']
  nlinarith only [A2]

theorem exact_area_primal_agrees_weak_density (u : DiskEnergyHilbert):
    (fun x:ℝ×ℝ=>exactAreaPrimalDensity x.1 (u 0 x) (u 1 x))=ᵐ[diskMeasure] weakPhysicalAreaDensity u := by
  filter_upwards [ae_actual_depth] with x X
  unfold exactAreaPrimalDensity weakPhysicalAreaDensity weakJacobiDensity
  rw [physical_damped_one_rationalized X.1 (by positivity)]
  congr 2
  ring

#print axioms actual_area_current_fenchel_equality
end AdS4CFT3.DiskQES.Angular
