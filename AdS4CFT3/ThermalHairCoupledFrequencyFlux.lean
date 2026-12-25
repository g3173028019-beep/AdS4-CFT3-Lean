import AdS4CFT3.ThermalHairCoupledIngoing

/-!
# The non-selfadjoint coupled radial pencil: current and off-axis uniqueness

The effective potential U is real but may depend on all radial metric
and scalar fields, including the gravitational derivative term. It
drops out of the polarized current. In the open quadrants we divide
the current, not the field, by 2sω. The result grows monotonically
with derivative (r²/DF)|u+iv|². Equal endpoint currents therefore give
pointwise zero in the *entire* exterior, with no missing horizon term.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma qAreal_speed_boundary {R μ : ℝ} {D F U f : ℝ→ℝ} {z : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) : Tendsto (fun r=>qArealSpeed D F r/r^2) atTop (𝓝 1) := by
  have J:=((A.metricTrace.mul ((tendsto_inv_atTop_zero.comp (qBFLog_toTop A.scale)).pow 2)).add_const 1)
  simp only [zero_mul,zero_add] at J
  apply J.congr'
  filter_upwards [(qBFLog_toTop A.scale).eventually (eventually_ne_atTop 0)] with r n
  unfold qArealSpeed
  dsimp only [Function.comp_apply]
  field_simp [n]; ring

lemma qAreal_current_adS {R μ : ℝ} {D F U f u v : ℝ→ℝ} {z x y : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) :
    Tendsto (qBFPhysicalPairFlux D F u v) atTop (𝓝 (x.pair y)) := by
  have J:=bf_physical_pair_flux_limit A.scale (tendsto_const_nhds (x:=(1:ℝ))) (qAreal_speed_boundary A) X Y
  rw [one_mul] at J
  apply J.congr'
  filter_upwards with r; unfold qBFPhysicalPairFlux qArealSpeed; ring

theorem qAreal_current_jet {R s ω r : ℝ} {D F U u v : ℝ→ℝ}
    (Q : QArealWavePair R s ω D F U u v) (p : R<r) :
    HasDerivAt (qBFPhysicalPairFlux D F u v)
      (2*s*ω*(qArealTimeWeight D F r*((u r)^2+(v r)^2))) r := by
  apply (bf_loaded_green_jet p Q.x Q.y).congr_deriv
  unfold qArealLoadX qArealLoadY qKGSecondX qKGSecondY; ring

/-- An order-theoretic uniqueness lemma for an exterior current;
the derivative need not extend to either endpoint. -/
lemma qAreal_monotone_between_ends {R h k : ℝ} {J : ℝ→ℝ} (A : MonotoneOn J (Ioi R))
    (L : Tendsto J (𝓝[>]R) (𝓝 h)) (H : Tendsto J atTop (𝓝 k)) {r : ℝ} (p : R<r) :
    h≤J r ∧ J r≤k := by
  constructor
  · apply le_of_tendsto L
    filter_upwards [Ioo_mem_nhdsGT p] with x q using A q.1 p q.2.le
  · apply ge_of_tendsto H
    filter_upwards [eventually_ge_atTop r] with x q using A p (p.trans_le q) q

theorem qAreal_off_axis_exterior {R μ s ω a b : ℝ} {D F U f u v : ℝ→ℝ} {z x y : QBFTrace}
    (A : QArealOpticalEnd R D F) (T : QBFStabilityReference R μ D F U f z)
    (S : 0<s) (O : ω≠0) (Q : QArealWavePair R s ω D F U u v)
    (I : QArealIngoingPair R s ω D F u v a b) (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) :
    0≤x.pair y/(2*s*ω) ∧ (x.pair y=0 → ∀ r,R<r → u r=0 ∧ v r=0) := by
  let c:=2*s*ω; have n:c≠0:=mul_ne_zero (mul_ne_zero (by norm_num) S.ne') O
  let j:=fun r=>qBFPhysicalPairFlux D F u v r/c
  have J (r : ℝ) (p : R<r) : HasDerivAt j (qArealTimeWeight D F r*((u r)^2+(v r)^2)) r:=by
    apply ((qAreal_current_jet Q p).div_const c).congr_deriv
    exact mul_div_cancel_left₀ _ n
  have MON:MonotoneOn j (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
    · exact fun r p=>(J r p).continuousAt.continuousWithinAt
    · exact fun r p=>(J r (interior_subset p)).differentiableAt.differentiableWithinAt
    · intro r p; rw [(J r (interior_subset p)).deriv]
      exact mul_nonneg (qArealTimeWeight_pos A (interior_subset p)).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have l:Tendsto j (𝓝[>]R) (𝓝 0):=by simpa only [zero_div] using (qOpt_growing_current A S I).div_const c
  have h:= (qAreal_current_adS T X Y).div_const c
  have B (r : ℝ) (p : R<r) :=qAreal_monotone_between_ends MON l h p
  exact ⟨(B (R+1) (by linarith)).1.trans (B (R+1) (by linarith)).2,by
    intro k r p
    have Z (x : ℝ) (q : R<x) : j x=0:=by
      obtain ⟨lo,hi⟩:=B x q
      rw [k,zero_div] at hi
      exact le_antisymm hi lo
    have H:HasDerivAt j 0 r:=(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq (qSchwExterior_germ p Z)
    have F:=(mul_eq_zero.mp ((J r p).unique H)).resolve_left (qArealTimeWeight_pos A p).ne'
    constructor <;> nlinarith [sq_nonneg (u r),sq_nonneg (v r)]⟩

#print axioms qAreal_off_axis_exterior
end
end AdS4CFT3.Scalar.Thermal
