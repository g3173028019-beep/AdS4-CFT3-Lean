import AdS4CFT3.ThermalHairBaldNullspace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Exact negative index of the renormalized static BF form

The Robin boundary correction has one source direction. Positivity on
the neutral subspace, plus a normalized trial attaining a negative
value, proves the exact variational negative index without assuming
compact resolvent, existence of a negative eigenfunction, or a
time-dependent evolution operator. Trial spaces below are linear
families whose energies are limits of the specified physical form,
not arbitrary quadratic forms stipulated to have any particular rank.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

lemma QBFQuadraticTrial.rescale {R μ a b : ℝ} {u : ℝ → ℝ}
    (T : QBFQuadraticTrial R μ u a b) (c : ℝ) :
    QBFQuadraticTrial R μ (fun r => c*u r) (c*a) (c*b) := by
  refine ⟨fun r p => ((T.scalar r p).hasDerivAt.const_mul c).differentiableAt,?_,?_,?_⟩
  · apply (continuousOn_const.mul T.derivativeCont).congr
    intro r p; exact ((T.scalar r p).hasDerivAt.const_mul c).deriv
  · obtain ⟨k,K⟩ := T.horizon
    exact ⟨c*k,K.const_mul c⟩
  · apply (T.trace.const_mul c).congr'
    filter_upwards with r; unfold qBFScaledX; ring

/-- All real multiples of the reference profile have a finite limit
on the physical cutoff exhaustion, even if the effective coupling is
negative. No completeness of the trial space is required. -/
theorem bf_reference_line_energy {ι : Type*} {l : Filter ι} {R μ κ c : ℝ}
    {D F U f : ℝ → ℝ} {z : QBFTrace} (A : QBFStabilityReference R μ D F U f z)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop) :
    Tendsto (fun i => qBFRadialForm μ κ (c*z.source) D F U (fun x => c*f x) (lo i) (hi i)) l
      (𝓝 ((κ-z.response/z.source)*(c*z.source)^2)) := by
  apply (bf_regulated_form_excess A (A.test_mode.rescale c) L H).mpr
  rw [sub_self]
  have J := L.eventually self_mem_nhdsWithin
  have X := (tendsto_nhdsWithin_iff.mp L).1.eventually (Iio_mem_nhds (by linarith : R<R+1))
  apply tendsto_const_nhds.congr'
  filter_upwards [J,X,H.eventually (eventually_ge_atTop (R+1))] with i b x y
  have C := x.le.trans y
  rw [show (∫ r in lo i..hi i, qBFGroundSquare D F f (fun t => c*f t) r)=
      ∫ _r in lo i..hi i, (0:ℝ) by
    apply intervalIntegral.integral_congr; rw [uIcc_of_le C]
    intro r j
    have p := (show R<lo i from b).trans_le j.1
    unfold qBFGroundSquare
    rw [((A.mode.scalar r p).hasDerivAt.const_mul c).deriv]
    field_simp [A.nodeless r p] <;> ring]
  simp

/-- A genuine finite-energy linear family. The source map is real
linear; its nonzero direction is not imposed on arbitrary vectors.
The finite response is the observed BF coefficient (its linearity
is not needed for the index bound). -/
structure QBFTrialSpace (V ι : Type*) [AddCommGroup V] [Module ℝ V] (l : Filter ι)
    (R μ κ : ℝ) (D F U : ℝ → ℝ) (lo hi : ι → ℝ) where
  field : V →ₗ[ℝ] (ℝ → ℝ)
  source : V →ₗ[ℝ] ℝ
  response : V → ℝ
  energy : V → ℝ
  trial : ∀ x, QBFQuadraticTrial R μ (field x) (source x) (response x)
  limit : ∀ x, Tendsto (fun i => qBFRadialForm μ κ (source x) D F U (field x) (lo i) (hi i)) l (𝓝 (energy x))

/-- Any strictly negative variational subspace injects into the
one-dimensional space of BF source coefficients. Thus the estimate
also excludes infinite-dimensional negative-definite subspaces. -/
theorem bf_negative_space_injects {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    {l : Filter ι} [NeBot l] {R μ κ : ℝ} {D F U f : ℝ → ℝ} {z : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) {lo hi : ι → ℝ}
    (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop)
    (S : QBFTrialSpace V ι l R μ κ D F U lo hi)
    (Neg : ∀ x : V, x≠0 → S.energy x<0) : Function.Injective S.source := by
  intro x y eq
  by_contra n
  have C : S.source (x-y)=0 := by rw [map_sub,eq,sub_self]
  have B := bf_sharp_robin_lower_bound A (S.trial (x-y)) L H (S.limit (x-y))
  rw [C] at B
  simp only [zero_pow (by decide : 2≠0),mul_zero] at B
  exact (not_lt_of_ge B) (Neg (x-y) (sub_ne_zero.mpr n))

theorem bf_negative_index_at_most_one {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    {l : Filter ι} [NeBot l] {R μ κ : ℝ} {D F U f : ℝ → ℝ} {z : QBFTrace}
    (A : QBFStabilityReference R μ D F U f z) {lo hi : ι → ℝ}
    (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop)
    (S : QBFTrialSpace V ι l R μ κ D F U lo hi)
    (Neg : ∀ x : V, x≠0 → S.energy x<0) : Module.finrank ℝ V≤1 := by
  simpa using LinearMap.finrank_le_finrank_of_injective (bf_negative_space_injects A L H S Neg)

private def qStaticLineField : ℝ →ₗ[ℝ] (ℝ → ℝ) where
  toFun c r := c*qBFBaldStatic r
  map_add' c d := by funext r; change (c+d)*_=c*_+d*_; ring
  map_smul' c d := by funext r; change (c*d)*_=c*(d*_); ring

/-- The explicit source-normalized regular mode realizes the abstract
index-one upper bound on the original massless hyperbolic black hole. -/
def qBFBaldReferenceLine {ι : Type*} {l : Filter ι} {μ κ : ℝ} (M : 0<μ)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop) :
    QBFTrialSpace ℝ ι l 1 μ κ (fun _ => 1) qBFBaldF qBFBaldV lo hi where
  field := qStaticLineField
  source := LinearMap.id
  response c := c*qCritical μ
  energy c := (κ-qCritical μ)*c^2
  trial c := by
    change QBFQuadraticTrial 1 μ (fun r => c*qBFBaldStatic r) c (c*qCritical μ)
    have J := (qBFBaldStatic_reference.change_scale M).test_mode.rescale c
    simpa only [qCritical,QBFTrace.shift,qBFScaleShift,div_one,mul_one] using J
  limit c := by
    change Tendsto (fun i => qBFRadialForm μ κ c (fun _ => 1) qBFBaldF qBFBaldV
      (fun x => c*qBFBaldStatic x) (lo i) (hi i)) l (𝓝 ((κ-qCritical μ)*c^2))
    have J := bf_reference_line_energy (κ:=κ) (c:=c) (qBFBaldStatic_reference.change_scale M) L H
    simpa only [qCritical,QBFTrace.shift,qBFScaleShift,div_one,mul_one] using J

/-- Exact variational Morse index below threshold: the real line
of regular modes is strictly negative away from zero, while *every*
negative-definite family has dimension at most one. This is an index
of the physical static radial form, not a count of Lorentzian modes. -/
theorem bald_bf_exact_negative_index {ι : Type*} {l : Filter ι} [NeBot l]
    {μ κ : ℝ} (M : 0<μ) (K : κ<qCritical μ)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>](1:ℝ))) (H : Tendsto hi l atTop) :
    (∀ c : ℝ, c≠0 → (qBFBaldReferenceLine (κ:=κ) M L H).energy c<0) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V]
      (S : QBFTrialSpace V ι l 1 μ κ (fun _ => 1) qBFBaldF qBFBaldV lo hi),
        (∀ x : V, x≠0 → S.energy x<0) → Module.finrank ℝ V≤1) := by
  refine ⟨fun c n => mul_neg_of_neg_of_pos (sub_neg.mpr K) (sq_pos_of_ne_zero n),?_⟩
  intro V _ _ S N
  exact bf_negative_index_at_most_one (qBFBaldStatic_reference.change_scale M) L H S N

#print axioms bf_negative_space_injects
#print axioms bf_negative_index_at_most_one
#print axioms bald_bf_exact_negative_index
end
end AdS4CFT3.Scalar.Thermal
