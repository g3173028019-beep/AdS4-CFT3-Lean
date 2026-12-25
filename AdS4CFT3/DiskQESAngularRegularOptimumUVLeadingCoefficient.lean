import AdS4CFT3.DiskQESAngularRegularOptimumActualCubicGraph
import Mathlib.Analysis.Calculus.Taylor

/-! # The genuine normalizable leading UV coefficient of a regular optimum

The radial primitive is C³ along every fixed angle, and its first
two rim derivatives vanish by actual finite weighted energy and
the independently derived strong Euler equation. The true Taylor
limit is h(t,φ)/t³→R_tt(0,φ)/6, while R(t,φ)/t² tends to
R_tt(0,φ)/2. The latter is also the finite radial physical momentum
at the conformal rim, giving the exact factor of three between
normalizable logarithmic-height coefficient and boundary momentum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_taylor_double_zero_quadratic_limit {f : ℝ→ℝ} (C : ContDiff ℝ 2 f)
    (Z : f 0=0) (D : deriv f 0=0):
    Tendsto (fun t=>f t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (iteratedDeriv 2 f 0/2)) := by
  have L:=Real.taylor_tendsto (s:=univ) (x₀:=0) (n:=2) convex_univ (mem_univ _) C.contDiffOn
  have L0:Tendsto (fun t=>(f t-taylorWithinEval f 2 univ 0 t)/t^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    rw [nhdsWithin_univ] at L
    simpa only [sub_zero] using L.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have P(t:ℝ):taylorWithinEval f 2 univ 0 t=t^2*(iteratedDeriv 2 f 0/2):=by
    norm_num [taylorWithinEval_succ,iteratedDerivWithin_univ,iteratedDeriv_one,Z,D,smul_eq_mul]
    ring
  have G:=L0.add_const (iteratedDeriv 2 f 0/2)
  rw [zero_add] at G
  apply G.congr'
  filter_upwards [self_mem_nhdsWithin] with t (T : t∈Ioi (0:ℝ))
  rw [P]
  field_simp [(show 0<t from T).ne'] <;> ring

theorem actual_taylor_triple_zero_cubic_limit {f : ℝ→ℝ} (C : ContDiff ℝ 3 f)
    (Z : f 0=0) (D : deriv f 0=0) (D2 : iteratedDeriv 2 f 0=0):
    Tendsto (fun t=>f t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (iteratedDeriv 3 f 0/6)) := by
  have L:=Real.taylor_tendsto (s:=univ) (x₀:=0) (n:=3) convex_univ (mem_univ _) C.contDiffOn
  have L0:Tendsto (fun t=>(f t-taylorWithinEval f 3 univ 0 t)/t^3) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    rw [nhdsWithin_univ] at L
    simpa only [sub_zero] using L.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have P(t:ℝ):taylorWithinEval f 3 univ 0 t=t^3*(iteratedDeriv 3 f 0/6):=by
    norm_num [taylorWithinEval_succ,iteratedDerivWithin_univ,iteratedDeriv_one,Z,D,D2,smul_eq_mul]
    ring
  have G:=L0.add_const (iteratedDeriv 3 f 0/6)
  rw [zero_add] at G
  apply G.congr'
  filter_upwards [self_mem_nhdsWithin] with t (T : t∈Ioi (0:ℝ))
  rw [P]
  field_simp [(show 0<t from T).ne'] <;> ring

theorem actual_regular_primitive_radial_contDiff_three {R : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 2 R) (φ : ℝ):
    ContDiff ℝ 3 (fun t=>anchoredRegularPhysicalPrimitive R t φ) := by
  have E:deriv (fun t=>anchoredRegularPhysicalPrimitive R t φ)=fun t=>R (t,φ):=
    funext fun t=>(anchored_regular_primitive_radial CR.continuous t φ).deriv
  rw [show (3:ℕ∞ω)=2+1 by decide,contDiff_succ_iff_deriv,E]
  exact ⟨fun t=>(anchored_regular_primitive_radial CR.continuous t φ).differentiableAt,fun X=>False.elim ((by decide : (2:ℕ∞ω)≠ω) X),
    CR.comp (contDiff_id.prodMk contDiff_const)⟩

theorem actual_regular_inverse_primitive_uv_coefficient {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0) (φ : ℝ):
    Tendsto (fun t=>anchoredRegularPhysicalPrimitive R t φ/t^3) (𝓝[>] (0:ℝ))
      (𝓝 (iteratedDeriv 2 (fun t=>R (t,φ)) 0/6)) := by
  let f:=fun t=>anchoredRegularPhysicalPrimitive R t φ
  have E:deriv f=fun t=>R (t,φ):=funext fun t=>(anchored_regular_primitive_radial CR.continuous t φ).deriv
  have Z0:f 0=0:=intervalIntegral.integral_same
  have D:deriv f 0=0:=by
    rw [E];exact actual_regular_inverse_radial_rim_zero CR.continuous S.radialPeriodic S.radialRep φ
  have D2:iteratedDeriv 2 f 0=0:=by
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ',E,iteratedDeriv_one,
      actual_chart_radial_partial_of_c1 S.radialSmooth (0,φ),Z]
  have P:iteratedDeriv 3 f 0=iteratedDeriv 2 (fun t=>R (t,φ)) 0:=by
    rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ',E]
  have B:=actual_taylor_triple_zero_cubic_limit (actual_regular_primitive_radial_contDiff_three CR φ) Z0 D D2
  rw [P] at B
  exact B

theorem actual_regular_inverse_radial_uv_coefficient {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0) (φ : ℝ):
    Tendsto (fun t=>R (t,φ)/t^2) (𝓝[>] (0:ℝ))
      (𝓝 (iteratedDeriv 2 (fun t=>R (t,φ)) 0/2)) :=
  actual_taylor_double_zero_quadratic_limit (CR.comp (contDiff_id.prodMk contDiff_const))
    (actual_regular_inverse_radial_rim_zero CR.continuous S.radialPeriodic S.radialRep φ)
    ((actual_chart_radial_hasDerivAt S.radialSmooth 0 φ).deriv.trans (Z φ))

#print axioms actual_regular_inverse_primitive_uv_coefficient
end AdS4CFT3.DiskQES.Angular
