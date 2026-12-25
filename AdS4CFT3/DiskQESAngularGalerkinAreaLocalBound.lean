import AdS4CFT3.DiskQESAngularWeakEnergyAreaContinuity

/-!
# Physical area lower bound within a finite scaled-slope ball
The exact nonpolynomial measured area defect cannot
coerce the full H¹ space globally, but on any actual
scaled-slope ball t²|u|²≤1 it has a genuine quadratic
lower bound ‖u‖²/3. This is a local estimate for the
physical gradient vector, suitable for existence of an
exact nonlinear finite Galerkin stationary point without
assuming a full nonradial elliptic regularity theorem.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_weak_area_local_scaled_slope_density_lower {u : DiskEnergyHilbert} {x : ℝ×ℝ}
    (B : x.1^2*((u 0 x)^2+(u 1 x)^2)≤1):
    ((u 0 x)^2+(u 1 x)^2)/3≤weakPhysicalAreaDensity u x := by
  let a:=(u 0 x)^2+(u 1 x)^2
  have A:0≤a:=by unfold a;positivity
  have S:0≤1+x.1^2*a:=by positivity
  have C:0<1+sqrt (1+x.1^2*a):=by positivity
  have D:1+sqrt (1+x.1^2*a)≤3:=by
    have E:sqrt (1+x.1^2*a)≤2:=by
      rw [←sqrt_sq (by norm_num : 0≤(2:ℝ))]
      apply sqrt_le_sqrt
      change x.1^2*a≤1 at B
      nlinarith only [B]
    linarith only [E]
  unfold weakPhysicalAreaDensity weakJacobiDensity damped
  simp only [one_pow,mul_one]
  have E:1+2*x.1^2*(a/2)=1+x.1^2*a:=by ring
  change a/3≤2*(a/2)/(1+sqrt (1+2*x.1^2*(a/2)))
  rw [E,show 2*(a/2)=a by ring]
  exact div_le_div_of_nonneg_left A C D

theorem actual_weak_area_local_scaled_slope_lower (u : DiskEnergyHilbert)
    (B : ∀ᵐx ∂diskMeasure,x.1^2*((u 0 x)^2+(u 1 x)^2)≤1):
    ‖u‖^2/3≤weakPhysicalAreaDefect u := by
  have I:Integrable (fun x=>(u 0 x)^2+(u 1 x)^2) diskMeasure:=
    (Lp.memLp (u 0)).integrable_sq.add (Lp.memLp (u 1)).integrable_sq
  have E:(∫x,((u 0 x)^2+(u 1 x)^2)/3 ∂diskMeasure)=‖u‖^2/3:=by
    rw [integral_div,integral_add (Lp.memLp (u 0)).integrable_sq (Lp.memLp (u 1)).integrable_sq,
      ←disk_L2_norm_sq_integral,←disk_L2_norm_sq_integral,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  rw [←E]
  unfold weakPhysicalAreaDefect
  exact integral_mono_ae (I.div_const 3) (weak_physical_area_integrable u)
    (B.mono fun x X=>actual_weak_area_local_scaled_slope_density_lower X)

theorem weak_physical_area_zero : weakPhysicalAreaDefect (0:DiskEnergyHilbert)=0 := by
  unfold weakPhysicalAreaDefect
  have E:weakPhysicalAreaDensity (0:DiskEnergyHilbert)=ᵐ[diskMeasure] fun _=>(0:ℝ):=by
    filter_upwards [Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=diskMeasure)] with x X
    unfold weakPhysicalAreaDensity weakJacobiDensity
    change damped 1 x.1 ((((0:DiskGradientL2) x)^2+((0:DiskGradientL2) x)^2)/2)=0
    change (0:DiskGradientL2) x=0 at X
    rw [X]
    norm_num [damped]
  rw [integral_congr_ae E,integral_zero]

#print axioms actual_weak_area_local_scaled_slope_lower
#print axioms weak_physical_area_zero
end AdS4CFT3.DiskQES.Angular
