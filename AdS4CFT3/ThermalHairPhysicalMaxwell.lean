import AdS4CFT3.ThermalHairStateFirstLaw
import AdS4CFT3.ThermalHairConjugateHessian

/-!
# Finite mixed Maxwell reciprocity on the actual AdS4/CFT3 equation of state

The thermodynamic controls here are the geometrically measured T and
the actual mixed external source j. We prove the mixed derivatives
of entropy and the areal BF order parameter agree at every small
ordered solution. Neither a source/temperature ensemble equivalence
nor a C² bulk ansatz is assumed: only the nonlinear local inverse,
the finite Einstein first law and C¹ boundary readouts enter.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qEOSLine (w v : QControl) (t : ℝ) := w+t • v

lemma qEOSLine_zero (w v : QControl) : qEOSLine w v 0=w := by simp [qEOSLine]

lemma qEOSLine_jet (w v : QControl) : HasDerivAt (qEOSLine w v) v 0 := by
  exact ((hasDerivAt_const (0:ℝ) w).add ((hasDerivAt_id' (0:ℝ)).smul_const v)).congr_deriv (by simp)

/-- Use the actual directional first law, for every direction in the
two observable coordinates, to identify the full Fréchet differential. -/
lemma qEOS_inverse_gibbs_jet {μ g γ b : ℝ} (M : 0<μ) (Y : γ≠0) {h : QControl→QControl} {w : QControl}
    (D : DifferentiableAt ℝ h w)
    (P : ∀ᶠ u : QControl in 𝓝 w, QThChartPoint g γ b (qEOSX (h u)))
    (I : ∀ᶠ u : QControl in 𝓝 w, qEOSReadouts g γ b (h u)=u) :
    HasFDerivAt (qEOSG μ g γ b ∘ h) (qConjugateLin (qEOSS γ (h w),qEOSA (h w))) w := by
  have R:=((qEOSE_C1 M P.self_of_nhds).2.differentiableAt one_ne_zero).comp w D
  have E : fderiv ℝ (qEOSG μ g γ b ∘ h) w=qConjugateLin (qEOSS γ (h w),qEOSA (h w)) := by
    apply ContinuousLinearMap.ext; intro v
    let l:=qEOSLine w v; let p:=h ∘ l
    have Z : l 0=w := qEOSLine_zero w v
    have B : HasDerivAt l v 0 := qEOSLine_jet w v
    have J:=B.continuousAt.tendsto; rw [Z] at J
    have HD : DifferentiableAt ℝ p 0 := by rw [←Z] at D; exact D.comp 0 B.differentiableAt
    have F:=physical_state_gibbs_tangent M Y HD (J.eventually P)
    have T : qEOST g γ b ∘ p=ᶠ[𝓝 0] (fun t=>(l t).1) := (J.eventually I).mono fun t H=>congrArg Prod.fst H
    have V : qEOSJ g γ b ∘ p=ᶠ[𝓝 0] (fun t=>(l t).2) := (J.eventually I).mono fun t H=>congrArg Prod.snd H
    have BF : HasDerivAt (fun t=>(l t).1) v.1 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 B
    have BS : HasDerivAt (fun t=>(l t).2) v.2 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 B
    have Tj : HasDerivAt (qEOST g γ b ∘ p) v.1 0 :=
      (BF.congr_of_eventuallyEq T)
    have Vj : HasDerivAt (qEOSJ g γ b ∘ p) v.2 0 :=
      (BS.congr_of_eventuallyEq V)
    have F0 := R.hasFDerivAt.comp_hasDerivAt_of_eq 0 B Z.symm
    have X := F0.unique F
    rw [Tj.deriv,Vj.deriv,show p 0=h w from congrArg h Z] at X
    exact X.trans (qConjugate_apply (qEOSS γ (h w),qEOSA (h w)) v).symm
  exact E ▸ R.hasFDerivAt

/-- All derivatives refer to independent physical controls, so the
off-diagonal response is (∂S/∂j)_T=(∂α/∂T)_j, including backreaction. -/
theorem actual_ordered_thermal_maxwell {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, let b:=qFixBase g γ; let z:=qEOSBase g γ a
      let θ : QControl := (qFixedTau g γ (a^2)/(4*Real.pi),0)
      ∃ h : QControl→QControl, ContDiffAt ℝ 1 h θ ∧ h θ=z ∧
        (∀ᶠ p : QControl in 𝓝 θ, qEOSReadouts g γ b (h p)=p) ∧
        (∀ᶠ u : QControl in 𝓝 z, h (qEOSReadouts g γ b u)=u) ∧
        (∀ᶠ p : QControl in 𝓝 θ, HasFDerivAt (qEOSG μ g γ b ∘ h)
          (qConjugateLin (qEOSS γ (h p),qEOSA (h p))) p) ∧
        HasFDerivAt (fderiv ℝ (qEOSG μ g γ b ∘ h)) (qConjugateJac (qEOSS γ ∘ h) (qEOSA ∘ h) θ) θ ∧
        qGradC (qEOSS γ ∘ h) θ=qGradS (qEOSA ∘ h) θ := by
  let b:=qFixBase g γ
  have X:=(qFixedControls_tendsto g γ).eventually (eventually_eventually_nhds.mpr (qTh_chart_points g γ b))
  filter_upwards [actual_thermal_coordinate_inverse M G Y,eventually_nhdsWithin_of_eventually_nhds X] with a H X
  let z:=qEOSBase g γ a; let θ:QControl:=(qFixedTau g γ (a^2)/(4*Real.pi),0)
  obtain ⟨h,D,Z,I,L⟩:=H
  change ContDiffAt ℝ 1 h θ at D; change h θ=z at Z
  have V:=D.continuousAt.tendsto; rw [Z] at V
  have W:=(qEOSX_smooth.continuous.continuousAt (x:=z)).tendsto.comp V
  have P : ∀ᶠ u : QControl in 𝓝 θ, QThChartPoint g γ b (qEOSX (h u)) := W.eventually X
  have T : ∀ᶠ u : QControl in 𝓝 θ, HasFDerivAt (qEOSG μ g γ b ∘ h)
      (qConjugateLin (qEOSS γ (h u),qEOSA (h u))) u := by
    filter_upwards [D.eventually (by decide),eventually_eventually_nhds.mpr P,
      eventually_eventually_nhds.mpr I] with u B K J
    exact qEOS_inverse_gibbs_jet M Y.ne' (B.differentiableAt one_ne_zero) K J
  obtain ⟨_,A,S,_,_⟩:=qEOS_C1 P.self_of_nhds
  have S1:=((S.comp θ D).differentiableAt one_ne_zero)
  have A1:=((A.comp θ D).differentiableAt one_ne_zero)
  obtain ⟨U,B⟩:=gibbs_conjugate_hessian (Q:=qEOSG μ g γ b ∘ h) (S:=qEOSS γ ∘ h) (A:=qEOSA ∘ h) T S1 A1
  exact ⟨h,D,Z,I,L,T,U,B⟩

#print axioms actual_ordered_thermal_maxwell
end
end AdS4CFT3.Scalar.Thermal
