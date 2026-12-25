import AdS4CFT3.ThermalHairBaldSupersolution
import AdS4CFT3.ThermalHairQuadraticScheme

/-!
# Unconditional nonnegative BF energy region from the explicit supersolution

The potential seen by the supersolution is below the physical potential.
Finite-slab comparison, followed by the independent horizon and BF
limits, proves the global inequality without assuming integrability of
the bare potential energy or of the comparison form. Together with the
explicit negative trial this gives a two-sided certified bracket having
no input from an exact hypergeometric zero mode.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

/-- Form comparison only uses the smaller background's nodeless regular
mode. The energy of the larger potential is the one whose limit is read. -/
theorem bf_supersolution_form_lower {ι : Type*} {l : Filter ι} [NeBot l]
    {R μ κ a b E : ℝ} {D F U UU f u : ℝ → ℝ} {z : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) (T : QBFQuadraticTrial R μ u a b)
    (V : ContinuousOn UU (Ioi R)) (O : ∀ r, R<r → U r≤UU r)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>] R)) (H : Tendsto hi l atTop)
    (Q : Tendsto (fun i => qBFRadialForm μ κ a D F UU u (lo i) (hi i)) l (𝓝 E)) :
    (κ-z.response/z.source)*a^2≤E := by
  have J := ((bf_picone_finite_surface (κ:=κ) A.scale A.source A.trace T.trace A.metricTrace).comp H)
      |>.sub ((A.horizon_zero T).comp L)
  rw [sub_zero] at J
  apply le_of_tendsto_of_tendsto J Q
  have P : ∀ᶠ i in l, R<lo i := L.eventually self_mem_nhdsWithin
  have X : ∀ᶠ i in l, lo i<R+1 := (tendsto_nhdsWithin_iff.mp L).1.eventually
    (Iio_mem_nhds (by linarith : R<R+1))
  filter_upwards [P,X,H.eventually (eventually_ge_atTop (R+1))] with i p x y
  have C := x.le.trans y
  have I : [[lo i,hi i]] ⊆ Ioi R := by rw [uIcc_of_le C]; exact fun _ s => p.trans_le s.1
  have DQ : ContinuousOn (qBFQuadraticDensity D F UU u) (Ioi R) :=
    (A.principalCont.mul (T.derivativeCont.pow 2)).add (V.mul (T.continuousOn.pow 2))
  have K := intervalIntegral.integral_mono_on (μ:=volume) C (((A.density_cont T).mono I).intervalIntegrable)
    ((DQ.mono I).intervalIntegrable) (fun r s => show
      qBFQuadraticDensity D F U u r≤qBFQuadraticDensity D F UU u r from
        add_le_add_right (mul_le_mul_of_nonneg_right (O r (p.trans_le s.1)) (sq_nonneg (u r))) _)
  have N := bf_picone_lower_slab p C A.mode A.nodeless T.scalar A.principal
    (((A.density_cont T).mono I).intervalIntegrable) (((A.square_cont T).mono I).intervalIntegrable)
  change qBFPiconeSurface μ κ a D F f u (hi i)-qBFGroundPrimitive D F f u (lo i)≤_
  unfold qBFPiconeSurface qBFRadialForm
  linarith

lemma qBFSuper_metric_trace : Tendsto (fun r => ((1:ℝ)*(qBFBaldF r/r^2)-1)*
    (qCutScaleLog 1 r)^2) atTop (𝓝 0) := by
  have L : Tendsto (fun r : ℝ => Real.log r/r) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  apply (show Tendsto (fun r : ℝ => -((Real.log r/r)^2)) atTop (𝓝 0) by simpa using (L.pow 2).neg).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r P
  rw [qBFBald_ident]; unfold qCutScaleLog
  field_simp [P.ne']; ring

lemma qBFRitzTrial_deriv_at_one (b c : ℝ) : ContinuousAt (deriv (qBFRitzTrial b c)) 1 := by
  have E : deriv (qBFRitzTrial b c) =ᶠ[𝓝 1] (fun t =>
      (qBFRitzY c t-3*qBFRitzX b c t/2)/(t*t^(3/2:ℝ))) := by
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with t P using qBFRitzTrial_derivative b c P
  apply ContinuousAt.congr_of_eventuallyEq _ E
  unfold qBFRitzY qBFRitzX qBFRitzI
  fun_prop (disch := norm_num)

theorem qBFSuper_reference :
    QBFStabilityReference 1 1 (fun _ => 1) qBFBaldF
      (qBFSuperSubPotential qBFSuperRobin (3/32)) (qBFRitzTrial qBFSuperRobin (3/32))
      ⟨1,qBFSuperRobin⟩ := by
  let b := qBFSuperRobin
  let c := (3/32:ℝ)
  let f := qBFRitzTrial b c
  refine ⟨zero_lt_one,one_ne_zero,qBFRitzTrial_trace _ _,qBFSuper_subpotential_mode,
    fun r p => (qBFSuper_field_positive p.le).ne',?_,?_,?_,
    (qBFRitzTrial_test _ _).derivativeCont,qBFSuper_metric_trace,?_⟩
  · intro r p
    exact mul_nonneg (mul_nonneg zero_le_one (sq_nonneg r)) (qBFBald_positive p).le
  · intro r p
    change ContinuousWithinAt (fun t => 1*t^2*qBFBaldF t) _ _
    simp only [qBFBald_ident,one_mul]
    fun_prop
  · intro r p
    have H := zero_lt_one.trans (show 1<r from p)
    have X := (qBFRitzX_jet b c H).continuousAt
    have N := qBFSuperX_positive (show 1≤r from p.le)
    have O : ContinuousAt (qBFRitzResidual b c) r := by
      unfold qBFRitzResidual qBFRitzI
      fun_prop (disch := positivity)
    have V : ContinuousAt qBFBaldV r := by unfold qBFBaldV; fun_prop
    exact (V.sub (O.div X N.ne')).continuousWithinAt
  · refine ⟨1,f 1,deriv f 1,(qBFSuper_field_positive (le_refl 1)).ne',tendsto_const_nhds,
      ?_,((qBFRitzTrial_diff b c zero_lt_one).continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
      (qBFRitzTrial_deriv_at_one b c).tendsto.mono_left nhdsWithin_le_nhds⟩
    have I : Tendsto id (𝓝[>](1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    apply (show Tendsto (fun r : ℝ => r^2-1) (𝓝[>]1) (𝓝 0) by simpa using (I.pow 2).sub_const 1).congr'
    exact Eventually.of_forall (fun r => (qBFBald_ident r).symm)

/-- Explicit sufficient **positive** region on the physical bald
background, uniform in the subtraction scale and in the choice of
UV/horizon regulators. No exact static mode is presumed to exist. -/
theorem bald_bf_supersolution_bound_any_scale {ι : Type*} {l : Filter ι} [NeBot l]
    {μ κ a b E : ℝ} {u : ℝ → ℝ} (M : 0<μ) (T : QBFQuadraticTrial 1 μ u a b)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop)
    (Q : Tendsto (fun i => qBFRadialForm μ κ a (fun _ => 1) qBFBaldF qBFBaldV
        u (lo i) (hi i)) l (𝓝 E)) :
    (κ-(Real.log μ+qBFSuperRobin))*a^2≤E := by
  have C : ContinuousOn qBFBaldV (Ioi 1) := by unfold qBFBaldV; fun_prop
  have A := qBFSuper_reference.change_scale M
  have J := bf_supersolution_form_lower A T C (fun r p => qBFSuper_subpot_le p.le) L H Q
  simpa only [QBFTrace.shift,qBFScaleShift,div_one,mul_one,add_comm qBFSuperRobin] using J

/-- Note the difference between this globally certified sign region
and the nearby finite-dimensional negative-direction bound. This
does not declare anything about the intervening open range. -/
theorem bald_bf_supersolution_nonnegative {ι : Type*} {l : Filter ι} [NeBot l]
    {μ κ a b E : ℝ} {u : ℝ → ℝ} (M : 0<μ) (K : Real.log μ+qBFSuperRobin≤κ)
    (T : QBFQuadraticTrial 1 μ u a b) {lo hi : ι → ℝ}
    (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop)
    (Q : Tendsto (fun i => qBFRadialForm μ κ a (fun _ => 1) qBFBaldF qBFBaldV
        u (lo i) (hi i)) l (𝓝 E)) : 0≤E :=
  (mul_nonneg (sub_nonneg.mpr K) (sq_nonneg a)).trans (bald_bf_supersolution_bound_any_scale M T L H Q)

#print axioms qBFSuper_reference
#print axioms bald_bf_supersolution_bound_any_scale
#print axioms bald_bf_supersolution_nonnegative
end
end AdS4CFT3.Scalar.Thermal
