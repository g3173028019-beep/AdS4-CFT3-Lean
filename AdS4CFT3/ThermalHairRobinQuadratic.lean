import AdS4CFT3.ThermalHairPiconeBoundary

/-!
# Sharp BF Robin threshold of the static radial quadratic form

A nodeless zero-energy Jacobi solution f regular at the horizon gives a
sharp threshold κ*=β_f/α_f for nonnegativity of the renormalized radial
quadratic **form**. This is proved from its bulk integral and physical
boundary counterterm. The reference solution itself tests sharpness.
The form domain permits arbitrary finite-response trial functions:
unlike the operator domain it does not impose β_u=κ α_u by hand.

There is no absolute-convergence assumption on the unsubtracted energy.
The horizons and UV regulators may be removed along *any* exhaustion.
No mode completeness, Lorentzian decay, or holographic identification is
assumed or deduced.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

/-- Geometric and trace inputs for the reference mode. -/
structure QBFStabilityReference (R μ : ℝ) (D F U f : ℝ → ℝ) (z : QBFTrace) : Prop where
  scale : 0<μ
  source : z.source≠0
  trace : QBFScalarTraceAt μ f z
  mode : QBFLoadedMode R D F (fun r => U r*f r) f
  nodeless : ∀ r, R<r → f r≠0
  principal : ∀ r, R<r → 0≤qBFJacobiPrincipal D F r
  principalCont : ContinuousOn (qBFJacobiPrincipal D F) (Ioi R)
  potentialCont : ContinuousOn U (Ioi R)
  derivativeCont : ContinuousOn (deriv f) (Ioi R)
  metricTrace : Tendsto (fun r => (D r*(F r/r^2)-1)*(qCutScaleLog μ r)^2) atTop (𝓝 0)
  horizon : ∃ d fh df : ℝ, fh≠0 ∧ Tendsto D (𝓝[>]R) (𝓝 d) ∧
    Tendsto F (𝓝[>]R) (𝓝 0) ∧ Tendsto f (𝓝[>]R) (𝓝 fh) ∧
    Tendsto (deriv f) (𝓝[>]R) (𝓝 df)

/-- No Euler–Lagrange equation or boundary Robin relation is imposed on
the trial class. It is a quadratic-*form* test space. -/
structure QBFQuadraticTrial (R μ : ℝ) (u : ℝ → ℝ) (a b : ℝ) : Prop where
  scalar : ∀ r, R<r → DifferentiableAt ℝ u r
  derivativeCont : ContinuousOn (deriv u) (Ioi R)
  horizon : ∃ uh : ℝ, Tendsto u (𝓝[>]R) (𝓝 uh)
  trace : Tendsto (fun r => qBFScaledX u r-a*qCutScaleLog μ r) atTop (𝓝 b)

def qBFRadialForm (μ κ α : ℝ) (D F U u : ℝ → ℝ) (lo hi : ℝ) : ℝ :=
  (∫ r in lo..hi, qBFQuadraticDensity D F U u r)+qBFPiconeCounter μ u hi+κ*α^2

variable {R μ κ a b : ℝ} {D F U f u : ℝ → ℝ} {z : QBFTrace}

lemma QBFQuadraticTrial.continuousOn (H : QBFQuadraticTrial R μ u a b) :
    ContinuousOn u (Ioi R) := fun r p => (H.scalar r p).continuousAt.continuousWithinAt

lemma QBFStabilityReference.test_mode (A : QBFStabilityReference R μ D F U f z) :
    QBFQuadraticTrial R μ f z.source z.response := by
  obtain ⟨_,fh,_,_,_,_,Y,_⟩ := A.horizon
  exact ⟨A.mode.scalar,A.derivativeCont,⟨fh,Y⟩,A.trace.response⟩

lemma QBFStabilityReference.density_cont (A : QBFStabilityReference R μ D F U f z)
    (T : QBFQuadraticTrial R μ u a b) :
    ContinuousOn (qBFQuadraticDensity D F U u) (Ioi R) :=
  (A.principalCont.mul (T.derivativeCont.pow 2)).add
    (A.potentialCont.mul (T.continuousOn.pow 2))

lemma QBFStabilityReference.square_cont (A : QBFStabilityReference R μ D F U f z)
    (T : QBFQuadraticTrial R μ u a b) :
    ContinuousOn (qBFGroundSquare D F f u) (Ioi R) :=
  A.principalCont.mul ((T.derivativeCont.sub
    ((T.continuousOn.mul A.derivativeCont).div A.mode.continuousOn (fun r p => A.nodeless r p))).pow 2)

lemma QBFStabilityReference.horizon_zero (A : QBFStabilityReference R μ D F U f z)
    (T : QBFQuadraticTrial R μ u a b) :
    Tendsto (qBFGroundPrimitive D F f u) (𝓝[>] R) (𝓝 0) := by
  obtain ⟨_,_,_,N,L,K,X,DX⟩ := A.horizon
  obtain ⟨_,Y⟩ := T.horizon
  exact bf_ground_regular_horizon N L K X Y DX

lemma QBFStabilityReference.slab (A : QBFStabilityReference R μ D F U f z)
    (T : QBFQuadraticTrial R μ u a b) {l h : ℝ} (P : R<l) (Q : l≤h) :
    qBFRadialForm μ κ a D F U u l h =
      (qBFPiconeSurface μ κ a D F f u h-qBFGroundPrimitive D F f u l)+
        ∫ r in l..h, qBFGroundSquare D F f u r := by
  have C : [[l,h]] ⊆ Ioi R := by rw [uIcc_of_le Q]; exact fun _ p => P.trans_le p.1
  unfold qBFRadialForm qBFPiconeSurface
  rw [bf_picone_slab P Q A.mode A.nodeless T.scalar
    (((A.density_cont T).mono C).intervalIntegrable) (((A.square_cont T).mono C).intervalIntegrable)]
  ring

private lemma qBFvalid_exhaustion {ι : Type*} {l : Filter ι} {lo hi : ι → ℝ}
    (L : Tendsto lo l (𝓝[>] R)) (H : Tendsto hi l atTop) :
    ∀ᶠ i in l, R<lo i ∧ lo i≤hi i := by
  have X : ∀ᶠ i in l, R<lo i := L.eventually self_mem_nhdsWithin
  have Y : ∀ᶠ i in l, lo i<R+1 := (tendsto_nhdsWithin_iff.mp L).1.eventually
    (Iio_mem_nhds (by linarith : R<R+1))
  filter_upwards [X,Y,H.eventually (eventually_ge_atTop (R+1))] with i x y z
  exact ⟨x,y.le.trans z⟩

/-- An exact relation of two limits: all regulator-dependent terms have
been controlled individually. The nonnegative bulk remainder is not
presumed summable on the full unbounded radial interval. -/
theorem bf_regulated_form_excess {ι : Type*} {l : Filter ι}
    (A : QBFStabilityReference R μ D F U f z) (T : QBFQuadraticTrial R μ u a b)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>] R)) (H : Tendsto hi l atTop) {E : ℝ} :
    Tendsto (fun i => qBFRadialForm μ κ a D F U u (lo i) (hi i)) l (𝓝 E) ↔
      Tendsto (fun i => ∫ r in lo i..hi i, qBFGroundSquare D F f u r) l
        (𝓝 (E-(κ-z.response/z.source)*a^2)) := by
  have C := ((bf_picone_finite_surface (κ:=κ) A.scale A.source A.trace T.trace A.metricTrace).comp H)
    |>.sub ((A.horizon_zero T).comp L)
  rw [sub_zero] at C
  constructor
  · intro K
    apply (K.sub C).congr'
    filter_upwards [qBFvalid_exhaustion L H] with i p
    have S := A.slab (κ:=κ) T p.1 p.2
    dsimp
    linarith
  · intro K
    have Q := C.add K
    rw [add_sub_cancel] at Q
    apply Q.congr'
    filter_upwards [qBFvalid_exhaustion L H] with i p
    exact (A.slab T p.1 p.2).symm

/-- Lower bound with its exact source normalization. -/
theorem bf_sharp_robin_lower_bound {ι : Type*} {l : Filter ι} [NeBot l]
    (A : QBFStabilityReference R μ D F U f z) (T : QBFQuadraticTrial R μ u a b)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>] R)) (H : Tendsto hi l atTop) {E : ℝ}
    (B : Tendsto (fun i => qBFRadialForm μ κ a D F U u (lo i) (hi i)) l (𝓝 E)) :
    (κ-z.response/z.source)*a^2≤E := by
  have C := (bf_regulated_form_excess A T L H).mp B
  have K : 0≤E-(κ-z.response/z.source)*a^2 := ge_of_tendsto C (by
    filter_upwards [qBFvalid_exhaustion L H] with i p
    exact intervalIntegral.integral_nonneg p.2
      (fun r v => bf_ground_square_nonnegative (A.principal r (p.1.trans_le v.1))))
  linarith

/-- The reference variation has *finite* full renormalized energy and
saturates the sharp lower bound, regardless of the sign of κ−κ*. -/
theorem bf_ground_attains_threshold {ι : Type*} {l : Filter ι}
    (A : QBFStabilityReference R μ D F U f z)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>] R)) (H : Tendsto hi l atTop) :
    Tendsto (fun i => qBFRadialForm μ κ z.source D F U f (lo i) (hi i)) l
      (𝓝 ((κ-z.response/z.source)*z.source^2)) := by
  apply (bf_regulated_form_excess A A.test_mode L H).mpr
  rw [sub_self]
  apply tendsto_const_nhds.congr'
  filter_upwards [qBFvalid_exhaustion L H] with i P
  have EQ : EqOn (qBFGroundSquare D F f f) (fun _ => (0:ℝ)) [[lo i,hi i]] := by
    rw [uIcc_of_le P.2]
    exact fun x h => qBFGroundSquare_self (A.nodeless x (P.1.trans_le h.1))
  rw [intervalIntegral.integral_congr EQ]
  simp

/-- Sharp equivalence on the finite-energy form domain. At κ below κ*
there is an explicit, horizon-regular negative direction f; this is a
variational instability direction, not itself a growing Lorentzian mode. -/
theorem bf_nonnegative_form_iff_robin {ι : Type*} {l : Filter ι} [NeBot l]
    (A : QBFStabilityReference R μ D F U f z)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>] R)) (H : Tendsto hi l atTop) :
    (∀ (u : ℝ → ℝ) (a b E : ℝ), QBFQuadraticTrial R μ u a b →
      Tendsto (fun i => qBFRadialForm μ κ a D F U u (lo i) (hi i)) l (𝓝 E) → 0≤E)
        ↔ z.response/z.source≤κ := by
  constructor
  · intro P
    have S := P f z.source z.response _ A.test_mode (bf_ground_attains_threshold A L H)
    have H0 := (mul_nonneg_iff_left_nonneg_of_pos (sq_pos_of_ne_zero A.source)).mp S
    linarith
  · intro P u a b E T B
    exact (mul_nonneg (sub_nonneg.mpr P) (sq_nonneg a)).trans (bf_sharp_robin_lower_bound A T L H B)

#print axioms bf_regulated_form_excess
#print axioms bf_ground_attains_threshold
#print axioms bf_nonnegative_form_iff_robin
end
end AdS4CFT3.Scalar.Thermal
