import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalRobinEnergy
/-!
# Actual all-nonzero-frequency extremal polar Robin response

The exact incoming field with unit horizon amplitude has
nonzero physical Robin source. Scaling this field solves any
prescribed complex UV source. Uniqueness follows from the
single-integral fixed point at prescribed horizon amplitude
and the nonvanishing source. This is the full extremal compact
exterior, including the real-frequency axis away from zero.
-/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

variable {s:ℂ} {w V h:ℝ→ℂ}

lemma inner_scale (g:ℂ) (x:ℝ):
    inner 0 1 w V (fun y=>g*h y) x=g*inner 0 1 w V h x:=by
  unfold Jost.inner
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y Y
  unfold driving trim
  by_cases e:y∈Ioc (0:ℝ) 1
  · simp only [e,if_pos];ring
  · simp [e]

lemma single_scale (g:ℂ) (x:ℝ):
    singleAction s w V (fun y=>g*h y) x=g*singleAction s w V h x:=by
  unfold singleAction
  rw [inner_scale,inner_scale]
  ring

lemma SingleSolves.scale {H:ℂ} (A:SingleSolves s w V H h) (g:ℂ):
    SingleSolves s w V (g*H) (fun y=>g*h y):=by
  refine ⟨A.continuous.const_mul g,?_⟩
  intro x X
  rw [A.equation x X, single_scale]
  ring

lemma ext_robin_scale (K c:ℝ) (s g:ℂ) (Y:ℝ→ℂ):
    extRobin K c s (fun x=>g*Y x)=g*extRobin K c s Y:=by
  unfold extRobin extLightMomentum
  rw [inner_scale]
  ring

lemma ext_robin_local (K c:ℝ) (s:ℂ) {Y Z:ℝ→ℂ} (E:EqOn Y Z (Icc 0 1)):
    extRobin K c s Y=extRobin K c s Z:=by
  unfold extRobin extLightMomentum
  rw [inner_local (w:=FiniteKStability.w 3 s) (V:=loadP 3 K c) (E.mono Ioc_subset_Icc_self),
    E (show (1:ℝ)∈Icc 0 1 by norm_num)]

/-- A single global field realizes every prescribed source,
and every other actual incoming integral field with that source
agrees with it throughout the physical exterior. -/
theorem actual_extremal_robin {K c:ℝ} {s:ℂ} (K0:0<K) (rt:rootEq 3 K c)
    (S:0≤s.re) (s0:s≠0) (R:ℂ):
    ∃H:ℂ,∃Y:ℝ→ℂ,
      SingleSolves s (FiniteKStability.w 3 s) (loadP 3 K c) H Y∧
      extRobin K c s Y=R∧
      Polar.Wave 3 K c s (extSchY s Y) (extSchD K c s Y) (extSchP K c s Y)∧
      ∀G:ℂ,∀Z:ℝ→ℂ,
        SingleSolves s (FiniteKStability.w 3 s) (loadP 3 K c) G Z→
        extRobin K c s Z=R→EqOn Z Y (Icc 0 1):=by
  obtain ⟨Y,A⟩:=physical_single_exists K0 rt S s0 1
  have n:=ext_robin_nonzero K0 rt S s0 (by norm_num: (1:ℂ)≠0) A
  let g:=R/(extRobin K c s Y)
  let X:=fun u=>g*Y u
  have B:SingleSolves s (FiniteKStability.w 3 s) (loadP 3 K c) g X:=by
    simpa only [mul_one] using A.scale g
  have src:extRobin K c s X=R:=by
    unfold X g
    rw [ext_robin_scale]
    field_simp [n]
  refine ⟨g,X,B,src,ext_actual_wave K0 rt S s0 B,?_⟩
  intro G Z C Csrc
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  have D:=single_unique P s0 C (show SingleSolves s (FiniteKStability.w 3 s) (loadP 3 K c) G
    (fun u=>G*Y u) by simpa only [mul_one] using A.scale G)
  have e:extRobin K c s Z=G*extRobin K c s Y:=by
    rw [ext_robin_local K c s D,ext_robin_scale]
  have eg:G=g:=by
    rw [Csrc] at e
    exact (eq_div_iff n).mpr e.symm
  intro u U
  exact (D U).trans (by rw [eg])

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
