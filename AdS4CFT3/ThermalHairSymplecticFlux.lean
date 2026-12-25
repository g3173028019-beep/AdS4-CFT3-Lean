import AdS4CFT3.ThermalHairSchemeCovariance

/-!
# Scalar symplectic flux at the saturated AdS₄ BF bound

For two real scalar variations in the same areal metric, compute the
actual physical Wronskian before removing the regulator.  The two
logarithmic divergences cancel, leaving the alternating pairing of the
independently measured source and finite response.  We then classify
the real one-dimensional boundary conditions with no scalar flux.

This is about the **scalar** symplectic current. The first part does
not assume linearized KG, metric perturbation equations, or vanishing
gravitational symplectic flux.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

structure QBFTrace where
  source : ℝ
  response : ℝ

@[ext] lemma QBFTrace.ext {u v : QBFTrace} (S : u.source = v.source)
    (B : u.response = v.response) : u = v := by cases u; cases v; congr

/-- Orientation corresponds to outward areal Wronskian φ₁φ₂′−φ₂φ₁′. -/
def QBFTrace.pair (v w : QBFTrace) : ℝ := v.response*w.source-w.response*v.source

def QBFTrace.shift (η : ℝ) (v : QBFTrace) : QBFTrace :=
  ⟨v.source,v.response+η*v.source⟩

def QBFTrace.smul (c : ℝ) (v : QBFTrace) : QBFTrace :=
  ⟨c*v.source,c*v.response⟩

def QBFTrace.add (v w : QBFTrace) : QBFTrace :=
  ⟨v.source+w.source,v.response+w.response⟩

@[simp] lemma QBFTrace.pair_self (v : QBFTrace) : v.pair v = 0 := sub_self _

lemma QBFTrace.pair_comm (v w : QBFTrace) : v.pair w = -w.pair v := by
  unfold QBFTrace.pair; ring

lemma QBFTrace.pair_linear (c : ℝ) (u v w : QBFTrace) :
    ((u.smul c).add v).pair w = c*u.pair w+v.pair w := by
  unfold QBFTrace.pair QBFTrace.smul QBFTrace.add; ring

lemma QBFTrace.pair_scale_invariant (η : ℝ) (v w : QBFTrace) :
    (v.shift η).pair (w.shift η) = v.pair w := by
  unfold QBFTrace.pair QBFTrace.shift
  ring

/-- Physical, not rescaled, radial Wronskian times the angular volume
density (unit quotient area). D denotes e^(−χ); F is the blackening factor. -/
def qBFPhysicalPairFlux (D F v w : ℝ → ℝ) (r : ℝ) : ℝ :=
  D r * r^2 * F r * (v r * deriv w r - w r * deriv v r)

lemma qBFPhysicalPairFlux_scaled {r : ℝ} (P : 0<r) (D F v w : ℝ → ℝ) :
    qBFPhysicalPairFlux D F v w r = D r*(F r/r^2) *
      (qBFScaledX v r*qBFScaledY w r - qBFScaledX w r*qBFScaledY v r) := by
  unfold qBFPhysicalPairFlux qBFScaledY qBFScaledX
  let p := r^(3/2:ℝ)
  have S : p^2 = r^3 := qBFPowerSquare P
  change _ = D r*(F r/r^2) *
    (p*v r*(3*(p*w r)/2+r*p*deriv w r) - p*w r*(3*(p*v r)/2+r*p*deriv v r))
  field_simp [P.ne']
  linear_combination (norm := ring_nf)
    (-2 * D r * F r * r * (v r * deriv w r - w r * deriv v r)) * S

/-- The borderline logarithmic derivative estimate is explicit.
Convergence of Y to α *without* this rate need not control a Wronskian. -/
structure QBFScalarTraceAt (μ : ℝ) (φ : ℝ → ℝ) (v : QBFTrace) : Prop where
  response : Tendsto (fun r => qBFScaledX φ r-v.source*qCutScaleLog μ r) atTop (𝓝 v.response)
  slope : Tendsto (fun r => qCutScaleLog μ r*(qBFScaledY φ r-v.source)) atTop (𝓝 0)

lemma QBFScalarTraceAt.slope_limit {μ : ℝ} (M : 0<μ) {φ : ℝ → ℝ} {v : QBFTrace}
    (H : QBFScalarTraceAt μ φ v) :
    Tendsto (qBFScaledY φ) atTop (𝓝 v.source) := by
  have T := qBFLog_toTop M
  have E := (H.slope.mul (tendsto_inv_atTop_zero.comp T)).add_const v.source
  apply (show Tendsto (fun r => (qCutScaleLog μ r*(qBFScaledY φ r-v.source))*
      (qCutScaleLog μ r)⁻¹+v.source) atTop (𝓝 v.source) by simpa using E).congr'
  filter_upwards [T.eventually (eventually_ne_atTop 0)] with r n
  field_simp [n]; ring

/-- Scheme transport preserves the *stronger*, log-weighted derivative
estimate; this is needed when comparing renormalized currents, not only
the source and response. -/
lemma QBFScalarTraceAt.change {μ ν : ℝ} (M : 0<μ) (N : 0<ν) {φ : ℝ → ℝ} {v : QBFTrace}
    (H : QBFScalarTraceAt μ φ v) :
    QBFScalarTraceAt ν φ (v.shift (qBFScaleShift μ ν)) := by
  constructor
  · simpa only [QBFTrace.shift,mul_comm (qBFScaleShift μ ν) v.source] using
      (qBFTrace_change (X:=qBFScaledX φ) (α:=v.source) (β:=v.response) M N H.response)
  change Tendsto (fun r => qCutScaleLog ν r*(qBFScaledY φ r-v.source)) atTop (𝓝 0)
  have E := H.slope.sub (((H.slope_limit M).sub_const v.source).const_mul (qBFScaleShift μ ν))
  apply (show Tendsto (fun r => qCutScaleLog μ r*(qBFScaledY φ r-v.source)-
      qBFScaleShift μ ν*(qBFScaledY φ r-v.source)) atTop (𝓝 0) by simpa using E).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r P
  change _ = qCutScaleLog ν r*(qBFScaledY φ r-v.source)
  rw [qBFLog_change M N P]; ring

private lemma qBFScaledWronskianLimit {μ : ℝ} (M : 0<μ) {v w : ℝ → ℝ}
    {a b : QBFTrace} (A : QBFScalarTraceAt μ v a) (B : QBFScalarTraceAt μ w b) :
    Tendsto (fun r => qBFScaledX v r*qBFScaledY w r-qBFScaledX w r*qBFScaledY v r)
      atTop (𝓝 (a.pair b)) := by
  have e1 := A.response.mul (B.slope_limit M)
  have e2 := B.response.mul (A.slope_limit M)
  have j := (((e1.sub e2).add (B.slope.const_mul a.source)).sub (A.slope.const_mul b.source))
  apply (show Tendsto (fun r =>
      ((qBFScaledX v r-a.source*qCutScaleLog μ r)*qBFScaledY w r -
        (qBFScaledX w r-b.source*qCutScaleLog μ r)*qBFScaledY v r) +
        a.source*(qCutScaleLog μ r*(qBFScaledY w r-b.source)) -
        b.source*(qCutScaleLog μ r*(qBFScaledY v r-a.source))) atTop (𝓝 (a.pair b)) by
    simpa only [mul_zero,add_zero,sub_zero,QBFTrace.pair] using j).congr'
  filter_upwards with r
  ring

/-- A physical boundary symplectic reading from two BF scalar traces in
an asymptotically AdS areal chart. A constant non-unit boundary lapse is
kept; no hidden normalization of boundary time enters the result. -/
theorem bf_physical_pair_flux_limit {μ dInf : ℝ} {D F v w : ℝ → ℝ} {a b : QBFTrace}
    (M : 0<μ) (DH : Tendsto D atTop (𝓝 dInf))
    (FH : Tendsto (fun r => F r/r^2) atTop (𝓝 1))
    (A : QBFScalarTraceAt μ v a) (B : QBFScalarTraceAt μ w b) :
    Tendsto (qBFPhysicalPairFlux D F v w) atTop (𝓝 (dInf*a.pair b)) := by
  have J := (DH.mul FH).mul (qBFScaledWronskianLimit M A B)
  apply (show Tendsto (fun r => D r*(F r/r^2)*
      (qBFScaledX v r*qBFScaledY w r - qBFScaledX w r*qBFScaledY v r))
      atTop (𝓝 (dInf*a.pair b)) by simpa only [mul_one] using J).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r P
  exact (qBFPhysicalPairFlux_scaled P D F v w).symm

/-- With a nondegenerate boundary metric, a nonzero Wronskian pairing
cannot be eliminated by changing radial gauge normalization. -/
theorem bf_no_scalar_flux_iff {μ dInf : ℝ} {D F v w : ℝ → ℝ} {a b : QBFTrace}
    (M : 0<μ) (H0 : dInf≠0) (DH : Tendsto D atTop (𝓝 dInf))
    (FH : Tendsto (fun r => F r/r^2) atTop (𝓝 1))
    (A : QBFScalarTraceAt μ v a) (B : QBFScalarTraceAt μ w b) :
    Tendsto (qBFPhysicalPairFlux D F v w) atTop (𝓝 0) ↔ a.pair b=0 := by
  have H := bf_physical_pair_flux_limit M DH FH A B
  constructor
  · intro J
    exact (mul_eq_zero.mp (tendsto_nhds_unique H J)).resolve_left H0
  · intro J; simpa only [J,mul_zero] using H

/-- For an admissible tangent with nonzero source, all zero-flux tangents
obey the same Robin graph. This excludes a putative second independent
admissible boundary variation without choosing an inner product. -/
theorem QBFTrace.robin_graph_iff {v w : QBFTrace} (H : v.source ≠ 0) :
    v.pair w=0 ↔ w.response=(v.response/v.source)*w.source := by
  unfold QBFTrace.pair
  constructor
  · intro B; field_simp [H]; linear_combination -B
  · intro B; rw [B]; field_simp [H]; ring

/-- The vertical line is the remaining case in the real projective
classification and cannot be described by a finite Robin slope. -/
theorem QBFTrace.vertical_iff {v w : QBFTrace} (S : v.source=0) (B : v.response≠0) :
    v.pair w=0 ↔ w.source=0 := by
  simp [QBFTrace.pair,S,B]

/-- Tangents to a general nonlinear designer boundary condition β=B(α)
carry zero scalar symplectic flux when B′ exists at the background. -/
theorem QBFTrace.graph_tangents {B : ℝ → ℝ} {a p : ℝ} (D : HasDerivAt B p a)
    {u v : ℝ → ℝ} {bu bv au av x y : ℝ}
    (U : HasDerivAt u au x) (V : HasDerivAt v av y) (X : u x=a) (Y : v y=a)
    (Ru : HasDerivAt (B ∘ u) bu x) (Rv : HasDerivAt (B ∘ v) bv y) :
    (QBFTrace.mk au bu).pair ⟨av,bv⟩=0 := by
  have H := Ru.unique ((X ▸ D).comp x U)
  have K := Rv.unique ((Y ▸ D).comp y V)
  unfold QBFTrace.pair
  dsimp
  rw [H,K]; ring

/-- Varying the coupling across the admissible data creates a flux. This
distinguishes changes of boundary theory from changes of bulk state:
at fixed κ it vanishes, at independent δκ it may not. -/
theorem QBFTrace.varying_mixed_pair (α κ dα₁ dκ₁ dα₂ dκ₂ : ℝ) :
    (QBFTrace.mk dα₁ (κ*dα₁+α*dκ₁)).pair ⟨dα₂,κ*dα₂+α*dκ₂⟩ =
      α*(dκ₁*dα₂-dκ₂*dα₁) := by
  unfold QBFTrace.pair
  dsimp
  ring

#print axioms bf_physical_pair_flux_limit
#print axioms bf_no_scalar_flux_iff
#print axioms QBFTrace.graph_tangents
end
end AdS4CFT3.Scalar.Thermal
