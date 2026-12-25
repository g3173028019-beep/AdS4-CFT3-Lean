import AdS4CFT3.ThermalHairCharacteristicSlab
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the two radial regulators on a finite time slab

For an arbitrary (not separated) advanced-time solution, the two ends
are removed independently. Compact-time dominated convergence, not
an interchange of the horizon limit with a time derivative, controls
the process. Finite energy of the initial slice suffices: the final
slice has a limit because the finite-cutoff conservation law forces it.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

variable {R μ κ t0 t1 : ℝ} {D F U f : ℝ→ℝ} {H V : ℝ→ℝ→ℝ} {z : QBFTrace}
variable {α β dα dβ d p : ℝ→ℝ}

lemma qChar_integrate_traces {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {G : ι→ℝ→ℝ} {g b : ℝ→ℝ} (T : t0≤t1)
    (I : ∀ᶠ i in l,IntervalIntegrable (G i) volume t0 t1)
    (B : IntervalIntegrable b volume t0 t1)
    (D : ∀ᶠ i in l,∀ t∈Ioc t0 t1,|G i t|≤b t)
    (L : ∀ t∈Ioc t0 t1,Tendsto (fun i=>G i t) l (𝓝 (g t))) :
    Tendsto (fun i=>∫t in t0..t1,G i t) l (𝓝 (∫t in t0..t1,g t)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence b ?_ ?_ B ?_
  · filter_upwards [I] with i h
    exact (intervalIntegrable_iff.mp h).aestronglyMeasurable
  · filter_upwards [D] with i h
    exact Eventually.of_forall (fun t ht=>by rw [uIoc_of_le T] at ht; exact (Real.norm_eq_abs _).trans_le (h t ht))
  · exact Eventually.of_forall (fun t ht=>by rw [uIoc_of_le T] at ht; exact L t ht)

structure QCharTraceWindow (R μ t0 t1 : ℝ) (H V : ℝ→ℝ→ℝ) (α β dα dβ d p : ℝ→ℝ) : Prop where
  source : ∀ t,HasDerivAt α (dα t) t
  sourceVelocity : Continuous dα
  velocity : ∀ r,R<r → Continuous (fun t=>V t r)
  fieldUV : ∀ t∈Ioc t0 t1,QBFScalarTraceAt μ (H t) ⟨α t,β t⟩
  velocityUV : ∀ t∈Ioc t0 t1,QBFScalarTraceAt μ (V t) ⟨dα t,dβ t⟩
  slopeIR : ∀ t∈Ioc t0 t1,Tendsto (deriv (H t)) (𝓝[>]R) (𝓝 (p t))
  velocityIR : ∀ t∈Ioc t0 t1,Tendsto (V t) (𝓝[>]R) (𝓝 (d t))

/-- Local compact-time domination; no convergence of the energy,
horizon integral, or work integral is encoded in these fields. -/
structure QCharFluxBounds (R μ κ t0 t1 : ℝ) (D F : ℝ→ℝ) (H V : ℝ→ℝ→ℝ) (α dα : ℝ→ℝ) : Prop where
  uv : ∃ b : ℝ→ℝ,IntervalIntegrable b volume t0 t1 ∧
    ∀ᶠ r in atTop,∀ t∈Ioc t0 t1,|qCharUVWork μ κ (α t) (dα t) D F (H t) (V t) r|≤b t
  ir : ∃ b : ℝ→ℝ,IntervalIntegrable b volume t0 t1 ∧
    ∀ᶠ r in 𝓝[>]R,∀ t∈Ioc t0 t1,|qCharOutward D F H V t r|≤b t

lemma qChar_time_counter (Q : QCharacteristicWave R D F U H V) (W : QCharTraceWindow R μ t0 t1 H V α β dα dβ d p)
    {r : ℝ} (P : R<r) : Continuous (fun t=>qCharCutWork μ (H t) (V t) r+κ*α t*dα t) := by
  have h:Continuous (fun t=>H t r):=continuous_iff_continuousAt.mpr (fun t=>(Q.field t r P).continuousAt)
  have v:=W.velocity r P
  have a:Continuous α:=continuous_iff_continuousAt.mpr (fun t=>(W.source t).continuousAt)
  have b:=W.sourceVelocity
  unfold qCharCutWork qBFScaledX
  fun_prop

lemma qChar_time_uv (Q : QCharacteristicWave R D F U H V) (J : QCharSlabRegular R D F U H V)
    (W : QCharTraceWindow R μ t0 t1 H V α β dα dβ d p) {r : ℝ} (P : R<r) :
    Continuous (fun t=>qCharUVWork μ κ (α t) (dα t) D F (H t) (V t) r) := by
  convert (J.timeFlux r P).add (qChar_time_counter (κ:=κ) Q W P) using 1
  funext t; unfold qCharOutward qCharUVWork; dsimp; ring

theorem qChar_integrated_work (A : QBFStabilityReference R μ D F U f z) (N : QArealOpticalEnd R D F)
    (Q : QCharacteristicWave R D F U H V) (J : QCharSlabRegular R D F U H V)
    (W : QCharTraceWindow R μ t0 t1 H V α β dα dβ d p) (B : QCharFluxBounds R μ κ t0 t1 D F H V α dα) (T : t0≤t1) :
    Tendsto (fun c : ℝ×ℝ=>(∫t in t0..t1,qCharUVWork μ κ (α t) (dα t) D F (H t) (V t) c.2)-
      ∫t in t0..t1,qCharOutward D F H V t c.1) (qBFPhysicalExhaustion R)
      (𝓝 ((∫t in t0..t1,(κ*α t-β t)*dα t)-(∫t in t0..t1,R^2*(d t)^2))) := by
  obtain ⟨b,ib,ub⟩:=B.uv
  have u:=qChar_integrate_traces T (G:=fun r t=>qCharUVWork μ κ (α t) (dα t) D F (H t) (V t) r)
    ((eventually_gt_atTop R).mono (fun r h=>(qChar_time_uv Q J W h).intervalIntegrable _ _))
    ib ub (fun t ht=>qChar_uv_boundary_work A (W.fieldUV t ht) (W.velocityUV t ht))
  obtain ⟨c,ic,cb⟩:=B.ir
  have v:=qChar_integrate_traces T (G:=fun r t=>qCharOutward D F H V t r)
    ((show ∀ᶠ r in 𝓝[>]R,R<r from self_mem_nhdsWithin).mono (fun r h=>(J.timeFlux r h).intervalIntegrable _ _))
    ic cb (fun t ht=>qChar_horizon_work N (W.slopeIR t ht) (W.velocityIR t ht))
  exact (u.comp tendsto_snd).sub (v.comp tendsto_fst)

def qCharSliceEnergy (μ κ : ℝ) (D F U : ℝ→ℝ) (H : ℝ→ℝ→ℝ) (α : ℝ→ℝ) (t : ℝ) (c : ℝ×ℝ) : ℝ :=
  qBFRadialForm μ κ (α t) D F U (H t) c.1 c.2/2

theorem qChar_renormalized_evolution (A : QBFStabilityReference R μ D F U f z) (N : QArealOpticalEnd R D F)
    (Q : QCharacteristicWave R D F U H V) (J : QCharSlabRegular R D F U H V)
    (W : QCharTraceWindow R μ t0 t1 H V α β dα dβ d p) (B : QCharFluxBounds R μ κ t0 t1 D F H V α dα) (T : t0≤t1)
    {E0 : ℝ} (E : Tendsto (qCharSliceEnergy μ κ D F U H α t0) (qBFPhysicalExhaustion R) (𝓝 E0)) :
    Tendsto (qCharSliceEnergy μ κ D F U H α t1) (qBFPhysicalExhaustion R)
      (𝓝 (E0+((∫t in t0..t1,(κ*α t-β t)*dα t)-(∫t in t0..t1,R^2*(d t)^2)))) := by
  apply (E.add (qChar_integrated_work A N Q J W B T)).congr'
  filter_upwards [qBF_cutoff_exterior R] with c h
  have K:=qChar_regulated_balance Q J α dα W.source h.1 h.2 T
    ((qChar_time_counter (κ:=κ) Q W (h.1.trans_le h.2)).intervalIntegrable _ _)
  unfold qCharSliceEnergy; linarith only [K]

#print axioms qChar_renormalized_evolution
end
end AdS4CFT3.Scalar.Thermal
