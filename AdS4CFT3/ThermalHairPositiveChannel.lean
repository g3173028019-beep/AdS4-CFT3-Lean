import AdS4CFT3.ThermalHairBaldThermalTransition

/-!
# Positive angular terms in the bald BF quadratic form

A separated scalar eigenfunction of the positive horizon Laplacian
shifts the bald radial potential by +λ. More generally use any
nonnegative continuous additional potential W. The same renormalized
BF surface term survives. Crucially we do not assume the separate
radial and angular integrals converge: the sum of the two positive
bulk terms is controlled directly on an arbitrary exhaustion.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def qBFChannelSquare (D F f u W : ℝ→ℝ) (r : ℝ) :=
  qBFGroundSquare D F f u r+W r*(u r)^2

variable {μ R κ α β : ℝ} {D F U W f u : ℝ→ℝ} {z : QBFTrace}

lemma qBFChannel_cont (A : QBFStabilityReference R μ D F U f z) (T : QBFQuadraticTrial R μ u α β)
    (C : ContinuousOn W (Ioi R)) : ContinuousOn (qBFChannelSquare D F f u W) (Ioi R) :=
  (A.square_cont T).add (C.mul (T.continuousOn.pow 2))

lemma qBFChannel_nonneg (A : QBFStabilityReference R μ D F U f z) (P : ∀ r, R<r → 0≤W r) {r : ℝ} (H : R<r) :
    0≤qBFChannelSquare D F f u W r :=
  add_nonneg (bf_ground_square_nonnegative (A.principal r H)) (mul_nonneg (P r H) (sq_nonneg (u r)))

lemma qBFChannel_slab (A : QBFStabilityReference R μ D F U f z) (T : QBFQuadraticTrial R μ u α β)
    (C : ContinuousOn W (Ioi R)) {l h : ℝ} (L : R<l) (H : l≤h) :
    qBFRadialForm μ κ α D F (fun r=>U r+W r) u l h=
      (qBFPiconeSurface μ κ α D F f u h-qBFGroundPrimitive D F f u l)+
        ∫ r in l..h, qBFChannelSquare D F f u W r := by
  have I : [[l,h]]⊆Ioi R := by rw [uIcc_of_le H]; exact fun _ P=>L.trans_le P.1
  have K : IntervalIntegrable (fun r=>W r*(u r)^2) volume l h := ((C.mul (T.continuousOn.pow 2)).mono I).intervalIntegrable
  have S : IntervalIntegrable (qBFGroundSquare D F f u) volume l h := ((A.square_cont T).mono I).intervalIntegrable
  have B : IntervalIntegrable (qBFQuadraticDensity D F U u) volume l h := ((A.density_cont T).mono I).intervalIntegrable
  have E : qBFQuadraticDensity D F (fun r=>U r+W r) u=(fun r=>qBFQuadraticDensity D F U u r+W r*(u r)^2) := by
    funext r; unfold qBFQuadraticDensity; ring
  have J:=A.slab (κ:=κ) T L H
  unfold qBFRadialForm at J ⊢
  unfold qBFChannelSquare
  rw [E,intervalIntegral.integral_add B K,intervalIntegral.integral_add S K]
  linarith

/-- Finite-channel bulk sum equals the measured quadratic limit less
the same Robin surface term as in the unshifted problem. -/
theorem bf_channel_excess {ι : Type*} {l : Filter ι} {lo hi : ι→ℝ}
    (A : QBFStabilityReference R μ D F U f z) (T : QBFQuadraticTrial R μ u α β)
    (C : ContinuousOn W (Ioi R)) (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop) {E : ℝ}
    (Q : Tendsto (fun i=>qBFRadialForm μ κ α D F (fun r=>U r+W r) u (lo i) (hi i)) l (𝓝 E)) :
    Tendsto (fun i=>∫ r in lo i..hi i, qBFChannelSquare D F f u W r) l
      (𝓝 (E-(κ-z.response/z.source)*α^2)) := by
  have B:=((bf_picone_finite_surface (κ:=κ) A.scale A.source A.trace T.trace A.metricTrace).comp H).sub
    ((A.horizon_zero T).comp L)
  rw [sub_zero] at B; apply (Q.sub B).congr'
  have X:=(tendsto_nhdsWithin_iff.mp L).1.eventually (Iio_mem_nhds (by linarith : R<R+1))
  filter_upwards [L.eventually self_mem_nhdsWithin,X,H.eventually (eventually_ge_atTop (R+1))] with i p x y
  have E:=qBFChannel_slab (κ:=κ) A T C p (x.le.trans y)
  dsimp only [Function.comp_apply,Pi.sub_apply]; linarith

theorem bf_positive_channel_strict {ι : Type*} {l : Filter ι} [NeBot l] {lo hi : ι→ℝ}
    (A : QBFStabilityReference R μ D F U f z) (T : QBFQuadraticTrial R μ u α β)
    (C : ContinuousOn W (Ioi R)) (P : ∀ r, R<r → 0≤W r) (K : z.response/z.source≤κ)
    (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop) {E : ℝ}
    (Q : Tendsto (fun i=>qBFRadialForm μ κ α D F (fun r=>U r+W r) u (lo i) (hi i)) l (𝓝 E)) :
    0≤E ∧ (E=0 → ∀ r, R<r → W r*(u r)^2=0) := by
  have B:=bf_channel_excess A T C L H Q
  have N : 0≤E-(κ-z.response/z.source)*α^2 := by
    apply ge_of_tendsto B
    have X:=(tendsto_nhdsWithin_iff.mp L).1.eventually (Iio_mem_nhds (by linarith : R<R+1))
    filter_upwards [L.eventually self_mem_nhdsWithin,X,H.eventually (eventually_ge_atTop (R+1))] with i p x y
    exact intervalIntegral.integral_nonneg (x.le.trans y) fun r h=>qBFChannel_nonneg A P ((show R<lo i from p).trans_le h.1)
  have Z:=mul_nonneg (sub_nonneg.mpr K) (sq_nonneg α)
  refine ⟨by linarith,?_⟩; intro V r h
  have e : E-(κ-z.response/z.source)*α^2=0 := by linarith
  rw [e] at B
  have J:=bf_zero_exhaustion_pointwise (qBFChannel_cont A T C) (fun _ p=>qBFChannel_nonneg A P p) L H B r h
  change qBFGroundSquare D F f u r+W r*(u r)^2=0 at J
  exact le_antisymm (by linarith [bf_ground_square_nonnegative (u:=u) (f:=f) (A.principal r h)]) (mul_nonneg (P r h) (sq_nonneg _))

#print axioms bf_positive_channel_strict
end
end AdS4CFT3.Scalar.Thermal
