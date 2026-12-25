import AdS4CFT3.ThermalHairThermalDeterminant

/-!
# Every entry and the sign of the measured Gibbs Hessian

We identify both diagonal and both mixed derivatives in one and the
same two-dimensional (T,j) inverse of the physical equation of state.
The fixed-T source line is compared with the independently constructed
nonlinear source inverse; the fixed-source temperature line is compared
with C42's ordered family. With the measured determinant, all nonzero
simultaneous temperature/source variations have strictly negative
Gibbs curvature close to the bifurcation on the ordered side.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma qEOS_horizontal_readout {g γ a : ℝ} {h : QControl→QControl} {V : QControl→ℝ} {f : ℝ→ℝ}
    (D : DifferentiableAt ℝ (V ∘ h) (qMatchedTemperature g γ a,0))
    (T : DifferentiableAt ℝ (qMatchedTemperature g γ) a) (Z : DifferentiableAt ℝ (qEOSBase g γ) a)
    (N : deriv (qMatchedTemperature g γ) a≠0)
    (L : ∀ᶠ u : QControl in 𝓝 (qEOSBase g γ a), h (qEOSReadouts g γ (qFixBase g γ) u)=u)
    (S : ∀ᶠ t : ℝ in 𝓝 a, qEOSReadouts g γ (qFixBase g γ) (qEOSBase g γ t)=(qMatchedTemperature g γ t,0))
    (U : ∀ᶠ t : ℝ in 𝓝 a, V (qEOSBase g γ t)=f t) :
    qGradS (V ∘ h) (qMatchedTemperature g γ a,0)=deriv f a/deriv (qMatchedTemperature g γ) a := by
  have J:=D.hasFDerivAt.comp_hasDerivAt a (T.hasDerivAt.prodMk (hasDerivAt_const a (0:ℝ)))
  have E : f=ᶠ[𝓝 a] (fun t=>V (h (qMatchedTemperature g γ t,0))) := by
    filter_upwards [Z.continuousAt.tendsto.eventually L,S,U] with t e s u
    rw [←s,e,u]
  have F:=(J.congr_of_eventuallyEq E).deriv
  rw [qGrad_apply,zero_mul,add_zero] at F
  apply (eq_div_iff N).mpr; linarith

lemma qEOS_isotherm_observed_T {g γ a : ℝ} {C : ℝ→ℝ} (H : QNonlinearIsotherm g γ a C) :
    ∀ᶠ t : ℝ in 𝓝 a, qEOST g γ (qFixBase g γ) (t,C t)=qMatchedTemperature g γ a := by
  filter_upwards [H.physicalTemperature,H.path.eqn] with t h eq
  have P : 0<1-t^2*C t := (qThRad_unique (R:=qIsoR C t) (x:=qIsoX C t) (Real.exp_pos _) eq.2).1
  exact congrArg (·/(4*Real.pi)) (tendsto_nhds_unique (qThCone (g:=g) (γ:=γ) (b:=qFixBase g γ) P) h)

lemma qEOS_vertical_readout {μ g γ a : ℝ} {h : QControl→QControl} (M : 0<μ)
    (D : DifferentiableAt ℝ (qEOSA ∘ h) (qMatchedTemperature g γ a,0))
    (L : ∀ᶠ u : QControl in 𝓝 (qEOSBase g γ a), h (qEOSReadouts g γ (qFixBase g γ) u)=u)
    {C k : ℝ→ℝ} (H : QNonlinearIsotherm g γ a C) (K : k 0=a) (J : ContinuousAt k 0)
    (I : ∀ᶠ j : ℝ in 𝓝 0, qIsoDrive μ g γ C (k j)=j)
    (A : HasDerivAt (qIsoAlpha C ∘ k) (qIsothermalSusceptibility g γ a) 0) :
    qGradC (qEOSA ∘ h) (qMatchedTemperature g γ a,0)=qIsothermalSusceptibility g γ a := by
  let b:=qFixBase g γ; let z:=qEOSBase g γ a
  have P:=J.tendsto; rw [K] at P
  have Y:=P.prodMk_nhds (H.smooth.continuousAt.tendsto.comp P)
  change Tendsto (fun j=>((k j),C (k j))) _ (𝓝 (a,C a)) at Y
  have Z : (a,C a)=z := by change (a,C a)=(a,qTC g γ a); rw [H.center]
  rw [Z] at Y
  have E : (fun j=>(qEOSA ∘ h) (qMatchedTemperature g γ a,j))=ᶠ[𝓝 0] (qIsoAlpha C ∘ k) := by
    filter_upwards [Y.eventually L,P.eventually (qEOS_isotherm_observed_T H),I] with j e T i
    have F : qEOSReadouts g γ b (k j,C (k j))=(qMatchedTemperature g γ a,j) := by
      apply Prod.ext T
      exact (qTh_readouts M g γ b (k j) (C (k j))).2.symm.trans i
    rw [F] at e
    change qEOSA (h (_,_))=qIsoAlpha C (k j)
    rw [e]; exact (qEOS_readout_id M g γ b (k j,C (k j))).1.symm
  exact qGrad_vertical_slice D (A.congr_of_eventuallyEq E)

/-- No unspecified Gibbs derivatives remain in this sign statement:
the whole quadratic form is identified with the physical diagonal and
cross responses, and is strictly negative in each nonzero direction. -/
theorem actual_ordered_gibbs_negative_definite {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, let b:=qFixBase g γ; let θ:QControl:=(qMatchedTemperature g γ a,0)
      ∃ h : QControl→QControl, ContDiffAt ℝ 1 h θ ∧ h θ=qEOSBase g γ a ∧
        (∀ᶠ p : QControl in 𝓝 θ, qEOSReadouts g γ b (h p)=p) ∧
        (∀ᶠ u : QControl in 𝓝 (qEOSBase g γ a), h (qEOSReadouts g γ b u)=u) ∧
        qGradS (qEOSS γ ∘ h) θ=qOrderedST g γ a ∧
        qGradC (qEOSS γ ∘ h) θ=qOrderedCross g γ a ∧
        qGradS (qEOSA ∘ h) θ=qOrderedCross g γ a ∧
        qGradC (qEOSA ∘ h) θ=qIsothermalSusceptibility g γ a ∧
        ∀ t j : ℝ, t≠0 ∨ j≠0 → fderiv ℝ (fderiv ℝ (qEOSG μ g γ b ∘ h)) θ (t,j) (t,j)<0 := by
  let b:=qFixBase g γ
  have P:=(qFixedControls_tendsto g γ).eventually (qTh_chart_points g γ b)
  have R:=eventually_eventually_nhds.mpr (qTh_ordered_center g γ)
  filter_upwards [actual_ordered_thermal_maxwell M G Y,actual_local_isothermal_source_response M G Y,
    qThermal_order_derivatives G Y,qEOS_fixed_source_germ g γ,actual_thermodynamic_response_positive G Y,
    eventually_nhdsWithin_of_eventually_nhds P,eventually_nhdsWithin_of_eventually_nhds R] with a H W D S V P R
  let θ:QControl:=(qMatchedTemperature g γ a,0)
  obtain ⟨h,B,A,I,L,F,_,M2⟩:=H
  obtain ⟨C,k,Q,K,J,_,E,Z⟩:=W
  change h θ=qEOSBase g γ a at A
  obtain ⟨_,α,U,_,_⟩:=qEOS_C1 (z:=qEOSBase g γ a) P
  rw [←A] at α U
  have α1:=(α.comp θ B).differentiableAt one_ne_zero
  have U1:=(U.comp θ B).differentiableAt one_ne_zero
  have Sa : ∀ᶠ t : ℝ in 𝓝 a, qEOSS γ (qEOSBase g γ t)=qOrderedEntropy g γ t := by
    filter_upwards [R] with t r
    change Real.pi*(qThRad (qFixedX g γ (t^2)))^2/γ=Real.pi*(qTR g γ t)^2/γ
    rw [r.1]
  have TT:=qEOS_horizontal_readout U1 D.1 D.2.1 D.2.2 L S Sa
  have AT:=qEOS_horizontal_readout α1 D.1 D.2.1 D.2.2 L S (f:=qOrderedAlpha g γ) (Eventually.of_forall fun _=>rfl)
  have AJ:=qEOS_vertical_readout M α1 L Q K E.continuousAt J Z.hasDerivAt
  have SJ:=M2.trans AT
  refine ⟨h,B,A,I,L,TT,SJ,AT,AJ,?_⟩
  intro t j nz
  have B:=gibbs_directional_curvature (Q:=qEOSG μ g γ b ∘ h) (S:=qEOSS γ ∘ h) (A:=qEOSA ∘ h) F U1 α1 t j
  change qGradS (qEOSS γ ∘ h) θ=qOrderedST g γ a at TT
  change qGradC (qEOSS γ ∘ h) θ=qOrderedCross g γ a at SJ
  change qGradC (qEOSA ∘ h) θ=qIsothermalSusceptibility g γ a at AJ
  change fderiv ℝ (fderiv ℝ (qEOSG μ g γ b ∘ h)) θ (t,j) (t,j)=
    -(qGradS (qEOSS γ ∘ h) θ)*t^2-2*(qGradC (qEOSS γ ∘ h) θ)*t*j-(qGradC (qEOSA ∘ h) θ)*j^2 at B
  rw [TT,SJ,AJ] at B
  linarith [V.2 t j nz]

#print axioms actual_ordered_gibbs_negative_definite
end
end AdS4CFT3.Scalar.Thermal
