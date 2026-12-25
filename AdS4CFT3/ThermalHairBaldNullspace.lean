import AdS4CFT3.ThermalHairBaldExactThreshold
import AdS4CFT3.ThermalHairSaturationRigidity

/-!
# Static BF trichotomy on the actual hyperbolic black hole

For the exact critical coupling already used by the fixed-temperature
hairy branch, the static quadratic kernel has one radial profile. Above
it every nonzero finite-energy radial trial has *strictly positive*
renormalized energy. No strictly positive spectral gap is claimed.
Below it every source-free direction stays nonnegative: the negative
cone must change the boundary source.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

/-- Two proportional exterior profiles have the expected proportional
physical BF coefficients. No derivative trace of the trial is needed. -/
theorem bf_trial_proportional_traces {R μ a b c a' b' : ℝ} {u f : ℝ → ℝ}
    (M : 0<μ) (T : QBFQuadraticTrial R μ u a b) (V : QBFQuadraticTrial R μ f a' b')
    (J : ∀ r, R<r → u r=c*f r) : a=c*a' ∧ b=c*b' := by
  have X : ∀ r, R<r → qBFScaledX u r=c*qBFScaledX f r := by
    intro r p; unfold qBFScaledX; rw [J r p]; ring
  have L := (qBFTrace_normalized M V.trace).const_mul c
  have A := tendsto_nhds_unique (qBFTrace_normalized M T.trace)
    (L.congr' (show (fun r => c*(qBFScaledX f r/qCutScaleLog μ r)) =ᶠ[atTop]
      (fun r => qBFScaledX u r/qCutScaleLog μ r) from by
        filter_upwards [eventually_gt_atTop R] with r p
        rw [X r p]; ring))
  refine ⟨A,tendsto_nhds_unique T.trace ((V.trace.const_mul c).congr' ?_)⟩
  filter_upwards [eventually_gt_atTop R] with r p
  change c*(qBFScaledX f r-a'*qCutScaleLog μ r)=qBFScaledX u r-a*qCutScaleLog μ r
  rw [A,X r p]; ring

/-- Above threshold, saturation by a nonzero multiple of the reference
would itself change the source and cost positive boundary energy. Thus
a zero energy at finite limit forces the zero *exterior* field. -/
theorem bf_supercritical_zero_iff {ι : Type*} {l : Filter ι} [NeBot l]
    {R μ κ a b E : ℝ} {D F U f u : ℝ → ℝ} {z : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) (T : QBFQuadraticTrial R μ u a b)
    (N : ∀ r, R<r → qBFJacobiPrincipal D F r≠0) (K : z.response/z.source<κ)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop)
    (Q : Tendsto (fun i => qBFRadialForm μ κ a D F U u (lo i) (hi i)) l (𝓝 E)) :
    E=0 ↔ ∀ r, R<r → u r=0 := by
  have B := bf_sharp_robin_lower_bound A T L H Q
  have S := bf_sharp_bound_equality A T N L H Q
  constructor
  · intro Z
    have az : a=0 := by
      by_contra n
      exact (not_lt_of_ge (Z ▸ B)) (mul_pos (sub_pos.mpr K) (sq_pos_of_ne_zero n))
    obtain ⟨c,C⟩ := S.mp (by simp [Z,az])
    have D0 := (bf_trial_proportional_traces A.scale T A.test_mode C).1
    rw [az] at D0
    have cz := (mul_eq_zero.mp D0.symm).resolve_right A.source
    intro r p; rw [C r p,cz,zero_mul]
  · intro Z
    have C : ∀ r, R<r → u r=(0:ℝ)*f r := by simpa only [zero_mul] using Z
    have D0 := (bf_trial_proportional_traces A.scale T A.test_mode C).1
    simpa only [D0,zero_mul,zero_pow (by decide : 2≠0),mul_zero] using S.mpr ⟨0,C⟩

lemma qBFBaldPrincipal_pos {r : ℝ} (p : 1<r) : 0<qBFJacobiPrincipal (fun _ => 1) qBFBaldF r :=
  mul_pos (mul_pos zero_lt_one (sq_pos_of_pos (zero_lt_one.trans p))) (qBFBald_positive p)

/-- At C42's exact fixed-branch Robin value, null trials are exactly
the real span of its independently constructed regular Euler solution. -/
theorem bald_bf_critical_nullspace {ι : Type*} {l : Filter ι} [NeBot l]
    {μ a b E : ℝ} {u : ℝ → ℝ} (M : 0<μ) (T : QBFQuadraticTrial 1 μ u a b)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop)
    (Q : Tendsto (fun i => qBFRadialForm μ (qCritical μ) a (fun _ => 1)
      qBFBaldF qBFBaldV u (lo i) (hi i)) l (𝓝 E)) :
    E=0 ↔ ∃ c : ℝ, ∀ r, 1<r → u r=c*qBFBaldStatic r := by
  have A := qBFBaldStatic_reference.change_scale M
  apply bf_threshold_nullspace A T (fun _ p => (qBFBaldPrincipal_pos p).ne') _ L H Q
  simp only [qCritical,QBFTrace.shift,qBFScaleShift,div_one,mul_one]

/-- Strict positivity (not uniform coercivity) above the known
critical Robin value in the static homogeneous radial sector. -/
theorem bald_bf_strictly_positive_above {ι : Type*} {l : Filter ι} [NeBot l]
    {μ κ a b E : ℝ} {u : ℝ → ℝ} (M : 0<μ) (K : qCritical μ<κ)
    (T : QBFQuadraticTrial 1 μ u a b) (NZ : ∃ r, 1<r ∧ u r≠0)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop)
    (Q : Tendsto (fun i => qBFRadialForm μ κ a (fun _ => 1)
      qBFBaldF qBFBaldV u (lo i) (hi i)) l (𝓝 E)) : 0<E := by
  have A := qBFBaldStatic_reference.change_scale M
  have k : (QBFTrace.shift (qBFScaleShift 1 μ) ⟨1,3*Real.log 2⟩).response/
      (QBFTrace.shift (qBFScaleShift 1 μ) ⟨1,3*Real.log 2⟩).source<κ := by
    simpa only [qCritical,QBFTrace.shift,qBFScaleShift,div_one,mul_one] using K
  have Z := bf_supercritical_zero_iff A T (fun _ p => (qBFBaldPrincipal_pos p).ne') k L H Q
  have B := bf_sharp_robin_lower_bound A T L H Q
  exact lt_of_le_of_ne ((mul_nonneg (sub_nonneg.mpr k.le) (sq_nonneg _)).trans B) (by
    intro e
    obtain ⟨r,p,n⟩ := NZ
    exact n (Z.mp e.symm r p))

/-- Even below threshold no zero-source variation supplies a negative
direction. This is a form bound without selecting an operator domain. -/
theorem bald_bf_source_free_nonnegative {ι : Type*} {l : Filter ι} [NeBot l]
    {μ κ b E : ℝ} {u : ℝ → ℝ} (M : 0<μ) (T : QBFQuadraticTrial 1 μ u 0 b)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop)
    (Q : Tendsto (fun i => qBFRadialForm μ κ 0 (fun _ => 1)
      qBFBaldF qBFBaldV u (lo i) (hi i)) l (𝓝 E)) : 0≤E := by
  simpa using bf_sharp_robin_lower_bound (qBFBaldStatic_reference.change_scale M) T L H Q

#print axioms bf_supercritical_zero_iff
#print axioms bald_bf_critical_nullspace
#print axioms bald_bf_strictly_positive_above
end
end AdS4CFT3.Scalar.Thermal
