import AdS4CFT3.ThermalHairWeylVariation

/-!
# Strict spectral positivity without a pre-assumed norming constant

For a positive radial weight, the spectral Wronskian decreases throughout
the exterior. A nonzero BF source produces a nonzero profile on some
interior slab, so the decrease between its two limiting endpoints is
strict. In a regular, flux-free real-frequency family this forces the
Robin slope d(β/α)/dλ to be strictly positive. A change of subtraction
scale cannot alter that slope.

These are explicitly statements about a real Sturm boundary problem.
Neither a frequency-independent ingoing condition nor a positive norm
for general complex quasinormal modes is implied.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

variable {R lam : ℝ} {D F U W : ℝ → ℝ} {φ P : QBFArealChart → ℝ}

lemma QBFRealSpectralFamily.current_antitone (A : QBFRealSpectralFamily R lam D F U W φ P)
    (V : ∀ r, R<r → 0≤W r) : AntitoneOn (qBFSpectralCurrent D F φ lam) (Ioi R) := by
  have E := fun r (Q : R<r) => A.current_jet Q
  apply antitoneOn_of_deriv_nonpos (convex_Ioi R)
  · intro x X; exact (E x X).continuousAt.continuousWithinAt
  · intro x X; exact (E x (interior_subset X)).differentiableAt.differentiableWithinAt
  · intro x X
    have I : R<x := interior_subset X
    rw [(E x I).deriv]
    exact neg_nonpos.mpr (mul_nonneg (V x I) (sq_nonneg _))

/-- One compact interval certifies strict positivity even in a problem
where it is not yet known that the full norm is finite. -/
lemma QBFRealSpectralFamily.current_drops (A : QBFRealSpectralFamily R lam D F U W φ P)
    (CW : ContinuousOn W (Ioi R)) (V : ∀ r, R<r → 0≤W r)
    {x : ℝ} (X : R<x) (WX : 0<W x) (FX : φ (lam,x)≠0) :
    qBFSpectralCurrent D F φ lam (x+1)<qBFSpectralCurrent D F φ lam x := by
  have Y : x<x+1 := by linarith
  have H : Icc x (x+1) ⊆ Ioi R := fun t h => X.trans_le h.1
  have Z : 0<∫ t in x..x+1, qBFSpectralNorm W φ lam t := by
    apply intervalIntegral.integral_pos Y ((A.norm_cont CW).mono H)
    · intro t h; exact mul_nonneg (V t (X.trans h.1)) (sq_nonneg _)
    · exact ⟨x,⟨le_rfl,Y.le⟩,mul_pos WX (sq_pos_of_ne_zero FX)⟩
  rw [A.norm_slab CW X Y.le] at Z
  linarith

/-- Two finite limits of the same spectral current cannot coincide if
there is a nonzero mode in a positive-weight interior region. -/
theorem bf_spectral_strict_boundary_drop {h uv : ℝ}
    (A : QBFRealSpectralFamily R lam D F U W φ P)
    (CW : ContinuousOn W (Ioi R)) (V : ∀ r, R<r → 0≤W r)
    {x : ℝ} (X : R<x) (WX : 0<W x) (FX : φ (lam,x)≠0)
    (H : Tendsto (qBFSpectralCurrent D F φ lam) (𝓝[>]R) (𝓝 h))
    (B : Tendsto (qBFSpectralCurrent D F φ lam) atTop (𝓝 uv)) : uv<h := by
  let J := qBFSpectralCurrent D F φ lam
  have F1 : J x≤h := by
    apply ge_of_tendsto H
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=R) (s:=Ioi R))).eventually
        (Iio_mem_nhds X)] with t Ht T
    exact A.current_antitone V Ht X (show t<x from T).le
  have Y : R<x+1 := by linarith
  have F2 : uv≤J (x+1) := by
    apply le_of_tendsto B
    filter_upwards [eventually_ge_atTop (x+1)] with r T
    exact A.current_antitone V Y (Y.trans_le T) T
  exact F2.trans_lt ((A.current_drops CW V X WX FX).trans_le F1)

lemma qBFSourced_has_interior_value {R μ : ℝ} {f : ℝ → ℝ} {a : QBFTrace}
    (M : 0<μ) (N : a.source≠0) (A : QBFScalarTraceAt μ f a) :
    ∃ r, R<r ∧ f r≠0 := by
  have E := (qBFTrace_normalized M A.response).eventually_ne N
  obtain ⟨r,X,H⟩ := (E.and (eventually_gt_atTop R)).exists
  refine ⟨r,H,?_⟩
  intro V; exact X (by simp [qBFScaledX,V])

/-- The positivity of the derivative is deduced, not encoded as a
positivity assumption about an infinite radial integral. -/
theorem bf_regular_weyl_slope_positive {μ d : ℝ} {a v : QBFTrace} {α β : ℝ → ℝ}
    (M : 0<μ) (N : a.source≠0) (Ntime : 0<d)
    (A : QBFRealSpectralFamily R lam D F U W φ P)
    (CW : ContinuousOn W (Ioi R)) (VW : ∀ r, R<r → 0<W r)
    (DH : Tendsto D atTop (𝓝 d)) (FH : Tendsto (fun r => F r/r^2) atTop (𝓝 1))
    (T : QBFScalarTraceAt μ (qBFFamilySlice φ lam) a)
    (Z : QBFScalarTraceAt μ (qBFParamPartial φ lam) v)
    (J : Tendsto (qBFSpectralCurrent D F φ lam) (𝓝[>]R) (𝓝 0))
    (AU : HasDerivAt α v.source lam) (BU : HasDerivAt β v.response lam)
    (X : α lam=a.source) (Y : β lam=a.response) :
    0<deriv (fun s => β s/α s) lam := by
  obtain ⟨r,E,S⟩ := qBFSourced_has_interior_value (R:=R) M N T
  have H := bf_spectral_strict_boundary_drop A CW (fun t p => (VW t p).le) E
    (VW r E) S J (bf_physical_pair_flux_limit M DH FH T Z)
  have K : a.pair v<0 := by
    by_contra! Q
    exact (not_lt_of_ge (mul_nonneg Ntime.le Q)) H
  rw [(bf_weyl_slope AU BU X Y N).deriv]
  exact div_pos (neg_pos.mpr K) (sq_pos_of_ne_zero N)

/-- Rephasing of the BF logarithm shifts the Robin value by η but not
its tangent, so spectral positivity is an intrinsic statement. -/
theorem bf_weyl_slope_scale_covariant {lam η : ℝ} {α β : ℝ → ℝ} {a v : QBFTrace}
    (AU : HasDerivAt α v.source lam) (BU : HasDerivAt β v.response lam)
    (X : α lam=a.source) (Y : β lam=a.response) (N : a.source≠0) :
    deriv (fun s => (β s+η*α s)/α s) lam = deriv (fun s => β s/α s) lam := by
  have H := (bf_weyl_slope (a:=a.shift η) (v:=v.shift η) AU (BU.fun_add (AU.const_mul η))
    X (by dsimp only [QBFTrace.shift];rw [X,Y]) N).deriv
  rw [H,(bf_weyl_slope AU BU X Y N).deriv,QBFTrace.pair_scale_invariant]
  rfl

#print axioms bf_spectral_strict_boundary_drop
#print axioms bf_regular_weyl_slope_positive
#print axioms bf_weyl_slope_scale_covariant
end
end AdS4CFT3.Scalar.Thermal
