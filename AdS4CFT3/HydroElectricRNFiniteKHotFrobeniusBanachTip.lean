import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripSpecialCancellation
/-!
# Analytic actual horizon fields in the continuous radial path norm

The coefficient majorant controls the *norm* of the functions
on the compact physical radial interval, not just their values
at a chosen point. This makes the incoming horizon field and
its slope genuine Banach-valued holomorphic maps. In particular,
divided-frequency differences at the special Darboux point
have uniform physical radial limits.
-/
noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

abbrev FullRadial:=C(Icc (0:ℝ) 1,ℂ)

def banachFrobTerm (a K c:ℝ) (x:FullRadial) (s:ℂ) (n:ℕ):FullRadial :=
  frobCoeff a K c s 1 n • x^n
def banachFrobFirstTerm (a K c:ℝ) (x:FullRadial) (s:ℂ) (n:ℕ):FullRadial :=
  (((n+1:ℕ):ℂ)*frobCoeff a K c s 1 (n+1)) • x^n

lemma banach_frob_term_bound {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈incomingHalfStrip a)
    {x:FullRadial} (X:∀u,‖x u‖≤frobRadius a K c) (n:ℕ):
    ‖banachFrobTerm a K c x s n‖≤frobSeriesMajorant a K c 1 0 n:=by
  apply (ContinuousMap.norm_le _ (show 0≤frobSeriesMajorant a K c 1 0 n from by
    unfold frobSeriesMajorant;positivity)).2
  intro u
  change ‖frobTerm a K c s 1 (x u) n‖≤_
  exact incoming_term_bound hot S (X u) n

lemma banach_frob_first_bound {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈incomingHalfStrip a)
    {x:FullRadial} (X:∀u,‖x u‖≤frobRadius a K c) (n:ℕ):
    ‖banachFrobFirstTerm a K c x s n‖≤frobSeriesMajorant a K c 1 1 n:=by
  have G:=frobGrowth_pos hot K c
  apply (ContinuousMap.norm_le _ (show 0≤frobSeriesMajorant a K c 1 1 n from by
    unfold frobSeriesMajorant;positivity)).2
  intro u
  change ‖frobFirstTerm a K c s 1 (x u) n‖≤_
  exact incoming_first_bound hot S (X u) n

def banachFrobField (a K c:ℝ) (x:FullRadial) (s:ℂ):FullRadial:=
  ∑'n,banachFrobTerm a K c x s n
def banachFrobFirst (a K c:ℝ) (x:FullRadial) (s:ℂ):FullRadial:=
  ∑'n,banachFrobFirstTerm a K c x s n

lemma banach_frob_summable {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈incomingHalfStrip a)
    {x:FullRadial} (X:∀u,‖x u‖≤frobRadius a K c):
    Summable (banachFrobTerm a K c x s)∧Summable (banachFrobFirstTerm a K c x s):=
  ⟨Summable.of_norm_bounded (frob_majorant_summable a K c 1 0) (banach_frob_term_bound hot S X),
    Summable.of_norm_bounded (frob_majorant_summable a K c 1 1) (banach_frob_first_bound hot S X)⟩

theorem banach_frob_values {a K c:ℝ} (hot:a<3) {s:ℂ} (S:s∈incomingHalfStrip a)
    {x:FullRadial} (X:∀u,‖x u‖≤frobRadius a K c) (u:Icc (0:ℝ) 1):
    banachFrobField a K c x s u=frobField a K c s 1 (x u)∧
      banachFrobFirst a K c x s u=frobFirst a K c s 1 (x u):=by
  obtain ⟨A,B⟩:=banach_frob_summable hot S X
  constructor
  · exact (ContinuousMap.evalCLM ℂ (M:=ℂ) u).map_tsum A
  · exact (ContinuousMap.evalCLM ℂ (M:=ℂ) u).map_tsum B

theorem banach_frob_holomorphic {a K c:ℝ} (hot:a<3)
    {x:FullRadial} (X:∀u,‖x u‖≤frobRadius a K c):
    DifferentiableOn ℂ (banachFrobField a K c x) (incomingOpenHalfStrip a)∧
      DifferentiableOn ℂ (banachFrobFirst a K c x) (incomingOpenHalfStrip a):=by
  constructor
  · unfold banachFrobField
    apply Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c 1 0)
    · intro n
      exact (incoming_coeff_holomorphic hot (1:ℂ) n).smul_const _
    · exact incomingOpenHalfStrip_open a
    · intro n z Z
      exact banach_frob_term_bound hot (incoming_open_mem Z) X n
  · unfold banachFrobFirst
    apply Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c 1 1)
    · intro n
      exact ((incoming_coeff_holomorphic hot (1:ℂ) (n+1)).const_mul _).smul_const _
    · exact incomingOpenHalfStrip_open a
    · intro n z Z
      exact banach_frob_first_bound hot (incoming_open_mem Z) X n

lemma incoming_banach_analyticAt {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f:ℂ→E} {a:ℝ} {s:ℂ}
    (A:DifferentiableOn ℂ f (incomingOpenHalfStrip a)) (S:s∈incomingOpenHalfStrip a):
    AnalyticAt ℂ f s:=by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(incomingOpenHalfStrip_open a).mem_nhds S] with z Z
  exact A.differentiableAt ((incomingOpenHalfStrip_open a).mem_nhds Z)

theorem banach_frob_analytic {a K c:ℝ} (hot:a<3) {x:FullRadial}
    (X:∀u,‖x u‖≤frobRadius a K c) {s:ℂ} (S:s∈incomingOpenHalfStrip a):
    AnalyticAt ℂ (banachFrobField a K c x) s∧AnalyticAt ℂ (banachFrobFirst a K c x) s:=
  ⟨incoming_banach_analyticAt (banach_frob_holomorphic hot X).1 S,
    incoming_banach_analyticAt (banach_frob_holomorphic hot X).2 S⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
