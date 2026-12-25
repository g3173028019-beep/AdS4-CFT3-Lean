import AdS4CFT3.HydroElectricRNDownstreamFixedPoint

/-!
# Both reservoir limits and invariant charge intervals for the nonlinear fixed point

A bounded fixed point on the whole laboratory line need not in general
select the correct reservoirs. Uniform convergence of downstream Picard
profiles recovers both physical end states. Convex averaging keeps
every profile inside a closed charge slab, preventing a formal solution
from sampling superextremal values in the interior of a front.
-/
noncomputable section
set_option maxHeartbeats 470000
open Real Set Filter MeasureTheory BoundedContinuousFunction
open scoped Topology NNReal
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

theorem average_order {f:Trace} {a b : ℝ} (mem:∀x,f x∈Icc a b) (x:ℝ) : averaged f x∈Icc a b := by
  have lo:∀ᵐ t:ℝ ∂volume.restrict (Ioi 0),Real.exp (-t)*a≤Real.exp (-t)*f (x+t) :=
    ae_of_all _ fun t=>mul_le_mul_of_nonneg_left (mem _).1 (Real.exp_nonneg _)
  have hi:∀ᵐ t:ℝ ∂volume.restrict (Ioi 0),Real.exp (-t)*f (x+t)≤Real.exp (-t)*b :=
    ae_of_all _ fun t=>mul_le_mul_of_nonneg_left (mem _).2 (Real.exp_nonneg _)
  have A:= integral_mono_ae ((integrableOn_exp_neg_Ioi 0).mul_const a) (shifted_integrable f x) lo
  have B:= integral_mono_ae (shifted_integrable f x) ((integrableOn_exp_neg_Ioi 0).mul_const b) hi
  change a≤(∫t in Ioi 0,Real.exp (-t)*f (x+t)) ∧ (∫t in Ioi 0,Real.exp (-t)*f (x+t))≤b
  simpa only [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul] using And.intro A B

theorem fixed_inside_slab {k : ℝ≥0} {G : ℝ→ℝ} (small:k<1) (lip:LipschitzWith k G) (drive:Trace)
    {a b:ℝ} (ab:a≤b) (slab:∀x y,y∈Icc a b→G y+drive x∈Icc a b) :
    ∀x:ℝ,boundedCharge G small lip drive x∈Icc a b := by
  let T:=update G lip drive;let seed:=BoundedContinuousFunction.const ℝ a
  have alln (n:ℕ):∀x:ℝ,(T^[n] seed) x∈Icc a b := by
    induction n with
    | zero => exact fun _=>⟨le_rfl,ab⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply'];intro x
      apply average_order (f:=(T^[n] seed).comp G lip+drive)
      intro t; exact slab t _ (ih t)
  intro x
  have limit:Tendsto (fun n:ℕ=>T^[n] seed) atTop (𝓝 (boundedCharge G small lip drive)) :=
    (update_contraction small lip drive).tendsto_iterate_fixedPoint seed
  exact isClosed_Icc.mem_of_tendsto ((lipschitz_eval_const x).continuous.continuousAt.tendsto.comp limit)
    (Eventually.of_forall fun n=>alln n x)

theorem uniform_trace_end {p:Filter ℝ} {f:Trace} {a:ℝ} {u:ℕ→Trace}
    (uni:Tendsto u atTop (𝓝 f)) (ends:∀n,Tendsto (u n) p (𝓝 a)) : Tendsto f p (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr;intro ε ep
  obtain ⟨n,near⟩:∃n:ℕ,dist (u n) f<ε/2 := (Metric.tendsto_nhds.mp uni (ε/2) (half_pos ep)).exists
  filter_upwards [Metric.tendsto_nhds.mp (ends n) (ε/2) (half_pos ep)] with x small
  have F:dist (f x) (u n x)≤dist (u n) f := by rw [dist_comm (f x)];exact dist_coe_le_dist x
  exact (dist_triangle (f x) (u n x) a).trans_lt (by linarith only [F,near,small])

theorem fixed_end {p : Filter ℝ} [p.IsCountablyGenerated] {k : ℝ≥0} {G : ℝ→ℝ}
    (small:k<1) (lip:LipschitzWith k G) (drive:Trace) {c a:ℝ} (endD:Tendsto drive p (𝓝 c))
    (eq:G a+c=a) (shift:∀t:ℝ,Tendsto (fun x:ℝ=>x+t) p p) :
    Tendsto (boundedCharge G small lip drive) p (𝓝 a) := by
  let T:=update G lip drive;let seed:=BoundedContinuousFunction.const ℝ a
  apply uniform_trace_end (u:=fun n:ℕ=>T^[n] seed) ((update_contraction small lip drive).tendsto_iterate_fixedPoint seed)
  intro n;induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let h:Trace:=(T^[n] seed).comp G lip+drive
    have hz:Tendsto h p (𝓝 a) := by
      rw [←eq];exact (lip.continuous.continuousAt.tendsto.comp ih).add endD
    exact downstream_converges h.continuous h.norm_coe_le_norm (fun t=>hz.comp (shift t))

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
