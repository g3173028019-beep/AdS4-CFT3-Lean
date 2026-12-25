import AdS4CFT3.ThermalHairJacobiFamilyJets

/-!
# Frequency variation of the BF radial response at fixed geometry

For a real spectral family (p f′)′=(U−λW)f, differentiate with respect to
the *spectral parameter itself*. The inhomogeneous term is −Wf; it is
not an assumed forcing term. The result gives the physical norming
identity for the logarithmic Robin quotient. Regular horizon conditions
are not automatically ingoing boundary conditions at arbitrary real
frequency; the horizon term is retained.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

/-- Nonlinear differentiability in the field is not needed here. The
coefficients D,F,U,W are independent of λ; the function values and
radial momenta of the spectral family are allowed to change with λ. -/
structure QBFRealSpectralFamily (R b : ℝ) (D F U W : ℝ → ℝ) (φ P : QBFArealChart → ℝ) : Prop where
  scalarSmooth : ∀ r, R<r → ContDiffAt ℝ 2 φ (b,r)
  momentumSmooth : ∀ r, R<r → ContDiffAt ℝ 2 P (b,r)
  physical : ∀ r, R<r → ∀ᶠ s in 𝓝 b, P (s,r)=D r*r^2*F r*qBFRadPartial φ s r
  equation : ∀ r, R<r → ∀ᶠ s in 𝓝 b,
    qBFRadPartial P s r=(U r-s*W r)*φ (s,r)

variable {R lam : ℝ} {D F U W : ℝ → ℝ} {φ P : QBFArealChart → ℝ}

lemma QBFRealSpectralFamily.momentum_read (A : QBFRealSpectralFamily R lam D F U W φ P)
    {r : ℝ} (K : R<r) :
    qBFFamilySlice P lam r = qBFRadialMomentum D F (qBFFamilySlice φ lam) r := by
  rw [qBFRadialMomentum,(qBFrad_slice_jet ((A.scalarSmooth r K).differentiableAt (by norm_num))).deriv]
  exact (A.physical r K).self_of_nhds

lemma QBFRealSpectralFamily.mode (A : QBFRealSpectralFamily R lam D F U W φ P) :
    QBFLoadedMode R D F (qBFModeLoad U W lam (qBFFamilySlice φ lam)) (qBFFamilySlice φ lam) := by
  constructor
  · intro r K; exact (qBFrad_slice_jet ((A.scalarSmooth r K).differentiableAt (by norm_num))).differentiableAt
  · intro r K
    have E := qBFrad_slice_jet ((A.momentumSmooth r K).differentiableAt (by norm_num))
    apply (E.congr_of_eventuallyEq (show qBFRadialMomentum D F (qBFFamilySlice φ lam)
      =ᶠ[𝓝 r] qBFFamilySlice P lam from by
      filter_upwards [Ioi_mem_nhds K] with t Q using (A.momentum_read Q).symm)).congr_deriv
    exact (A.equation r K).self_of_nhds

lemma QBFRealSpectralFamily.varied_momentum_read (A : QBFRealSpectralFamily R lam D F U W φ P)
    {r : ℝ} (K : R<r) : qBFParamPartial P lam r=qBFRadialMomentum D F (qBFParamPartial φ lam) r := by
  have E := (qBFpartial_s_of_r_jet (A.scalarSmooth r K)).const_mul (D r*r^2*F r)
  have C := (qBFparam_slice_jet ((A.momentumSmooth r K).differentiableAt
    (by norm_num))).unique (E.congr_of_eventuallyEq (A.physical r K))
  unfold qBFRadialMomentum
  rw [(qBFpartial_r_of_s_jet (A.scalarSmooth r K)).deriv]
  exact C

/-- Differentiated Sturm equation with its correct sign, from the
non-differentiated ODE and actual mixed partial derivatives. -/
theorem QBFRealSpectralFamily.varied_mode (A : QBFRealSpectralFamily R lam D F U W φ P) :
    QBFLoadedMode R D F (fun r => qBFModeLoad U W lam (qBFParamPartial φ lam) r -
        W r*qBFFamilySlice φ lam r) (qBFParamPartial φ lam) := by
  constructor
  · intro r K; exact (qBFpartial_r_of_s_jet (A.scalarSmooth r K)).differentiableAt
  · intro r K
    have X := (qBFparam_slice_jet ((A.scalarSmooth r K).differentiableAt (by norm_num)))
    have E := ((((hasDerivAt_id' lam).mul_const (W r)).const_sub (U r)).fun_mul X)
      |>.congr_of_eventuallyEq (A.equation r K)
    have H := qBFpartial_swap (A.momentumSmooth r K) E
    apply (H.congr_of_eventuallyEq (show qBFRadialMomentum D F (qBFParamPartial φ lam)
      =ᶠ[𝓝 r] qBFParamPartial P lam from by
        filter_upwards [Ioi_mem_nhds K] with t Q using (A.varied_momentum_read Q).symm)).congr_deriv
    unfold qBFModeLoad qBFFamilySlice
    ring

def qBFSpectralCurrent (D F : ℝ → ℝ) (φ : QBFArealChart → ℝ) (lam : ℝ) : ℝ → ℝ :=
  qBFPhysicalPairFlux D F (qBFFamilySlice φ lam) (qBFParamPartial φ lam)

def qBFSpectralNorm (W : ℝ → ℝ) (φ : QBFArealChart → ℝ) (lam r : ℝ) : ℝ :=
  W r*(φ (lam,r))^2

theorem QBFRealSpectralFamily.current_jet (A : QBFRealSpectralFamily R lam D F U W φ P)
    {r : ℝ} (K : R<r) :
    HasDerivAt (qBFSpectralCurrent D F φ lam) (-qBFSpectralNorm W φ lam r) r := by
  apply (bf_loaded_green_jet K A.mode A.varied_mode).congr_deriv
  unfold qBFModeLoad qBFSpectralNorm qBFFamilySlice
  ring

lemma QBFRealSpectralFamily.norm_cont (A : QBFRealSpectralFamily R lam D F U W φ P)
    (CW : ContinuousOn W (Ioi R)) : ContinuousOn (qBFSpectralNorm W φ lam) (Ioi R) :=
  CW.mul (A.mode.continuousOn.pow 2)

theorem QBFRealSpectralFamily.norm_slab (A : QBFRealSpectralFamily R lam D F U W φ P)
    (CW : ContinuousOn W (Ioi R)) {a b : ℝ} (E : R<a) (F0 : a≤b) :
    (∫ r in a..b, qBFSpectralNorm W φ lam r) =
      qBFSpectralCurrent D F φ lam a-qBFSpectralCurrent D F φ lam b := by
  have S : [[a,b]] ⊆ Ioi R := by rw [uIcc_of_le F0]; exact fun _ Q => E.trans_le Q.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun r => -qBFSpectralCurrent D F φ lam r)
    (f':=qBFSpectralNorm W φ lam) (a:=a) (b:=b) _ (((A.norm_cont CW).mono S).intervalIntegrable)
    |>.trans _
  · intro x p; simpa only [neg_neg,Pi.neg_def] using (A.current_jet (S p)).neg
  · ring

/-- The total regulated norm from nonzero horizon flux to the physical
BF boundary. Finiteness of the integrated norm is a *conclusion*, not
an extra hypothesis. -/
theorem bf_spectral_norm_readout {ι : Type*} {l : Filter ι}
    {μ d jH : ℝ} {a v : QBFTrace} (M : 0<μ)
    (A : QBFRealSpectralFamily R lam D F U W φ P) (CW : ContinuousOn W (Ioi R))
    (DH : Tendsto D atTop (𝓝 d)) (FH : Tendsto (fun r => F r/r^2) atTop (𝓝 1))
    (V : QBFScalarTraceAt μ (qBFFamilySlice φ lam) a)
    (Z : QBFScalarTraceAt μ (qBFParamPartial φ lam) v)
    (J : Tendsto (qBFSpectralCurrent D F φ lam) (𝓝[>]R) (𝓝 jH))
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop) :
    Tendsto (fun i => ∫ r in lo i..hi i, qBFSpectralNorm W φ lam r) l (𝓝 (jH-d*a.pair v)) := by
  have C := (J.comp L).sub ((bf_physical_pair_flux_limit M DH FH V Z).comp H)
  apply C.congr'
  have S : ∀ᶠ i in l, R<lo i := L.eventually self_mem_nhdsWithin
  have T : ∀ᶠ i in l, lo i<R+1 := (tendsto_nhdsWithin_iff.mp L).1.eventually
    (Iio_mem_nhds (by linarith : R<R+1))
  filter_upwards [S,T,H.eventually (eventually_ge_atTop (R+1))] with i s t q
  exact (A.norm_slab CW s (t.le.trans q)).symm

/-- Derivative of the actual source-normalized finite response. If both
coefficients scale by the same arbitrary spectral normalization, the
spurious normalization derivative cancels in the determinant. -/
theorem bf_weyl_slope {lam : ℝ} {α β : ℝ → ℝ} {a v : QBFTrace}
    (A : HasDerivAt α v.source lam) (B : HasDerivAt β v.response lam)
    (X : α lam=a.source) (Y : β lam=a.response) (N : a.source≠0) :
    HasDerivAt (fun s => β s/α s) (-(a.pair v)/a.source^2) lam := by
  have U : α lam≠0 := X ▸ N
  apply (B.fun_div A U).congr_deriv
  rw [X,Y]; unfold QBFTrace.pair
  ring

/-- Norming constant identity for the physical Robin slope in a regular
horizon family with independently checked differentiable BF traces. -/
theorem bf_weyl_norming_identity {ι : Type*} {l : Filter ι}
    {μ d : ℝ} {a v : QBFTrace} {α β : ℝ → ℝ} (M : 0<μ) (N : a.source≠0)
    (A : QBFRealSpectralFamily R lam D F U W φ P) (CW : ContinuousOn W (Ioi R))
    (DH : Tendsto D atTop (𝓝 d)) (FH : Tendsto (fun r => F r/r^2) atTop (𝓝 1))
    (V : QBFScalarTraceAt μ (qBFFamilySlice φ lam) a)
    (Z : QBFScalarTraceAt μ (qBFParamPartial φ lam) v)
    (J : Tendsto (qBFSpectralCurrent D F φ lam) (𝓝[>]R) (𝓝 0))
    (AU : HasDerivAt α v.source lam) (BU : HasDerivAt β v.response lam)
    (X : α lam=a.source) (Y : β lam=a.response)
    {lo hi : ι → ℝ} (L : Tendsto lo l (𝓝[>]R)) (H : Tendsto hi l atTop) :
    Tendsto (fun i => ∫ r in lo i..hi i, qBFSpectralNorm W φ lam r) l
      (𝓝 (d*a.source^2*deriv (fun s => β s/α s) lam)) := by
  have G := bf_spectral_norm_readout M A CW DH FH V Z J L H
  rw [(bf_weyl_slope AU BU X Y N).deriv]
  convert G using 1 <;> first | rfl | congr 1 <;> field_simp [N] <;> ring

#print axioms QBFRealSpectralFamily.varied_mode
#print axioms bf_spectral_norm_readout
#print axioms bf_weyl_norming_identity
end
end AdS4CFT3.Scalar.Thermal
