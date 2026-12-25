import AdS4CFT3.ThermalHairPhysicalMaxwell
import AdS4CFT3.ThermalHairDifferentialCapacity

/-!
# Critical residue of the scalar–entropy cross susceptibility

A temperature shift at fixed j=0 moves the actual ordered branch;
the reciprocal source shift tests its horizon entropy at fixed T.
Their finite equality follows from the nonlinear two-dimensional
Maxwell relation. The signed pole is proportional to 1/a (and
to |T−Tc|^(-1/2) on the positive-amplitude phase), in contrast to
the stronger 1/a² diagonal scalar susceptibility.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qOrderedAlpha (g γ : ℝ) := qEOSA ∘ qEOSBase g γ
lemma qThermalDeriv_cont {f : ℝ→ℝ} {x : ℝ} (C : ContDiffAt ℝ 1 f x) : ContinuousAt (deriv f) x :=
  (C.continuousAt_fderiv one_ne_zero).clm_apply (g:=fun _=>1) continuousAt_const

def qOrderedCross (g γ a : ℝ) := deriv (qOrderedAlpha g γ) a/deriv (qMatchedTemperature g γ) a

lemma qEOSBase_C1 (g γ : ℝ) : ContDiffAt ℝ 1 (qEOSBase g γ) 0 := by
  have F := qFixedC_C1 g γ
  have S : ContDiffAt ℝ 1 (fun a : ℝ=>a^2) 0 := contDiffAt_id.pow 2
  have D : ContDiffAt ℝ 1 (qFixedC g γ) ((0:ℝ)^2) := by simpa using F
  exact contDiffAt_id.prodMk (D.comp 0 S)

lemma qOrderedAlpha_jet (g γ : ℝ) : ContDiffAt ℝ 1 (qOrderedAlpha g γ) 0 ∧ HasDerivAt (qOrderedAlpha g γ) 1 0 := by
  have C:=qThLead_C1 (qFixBase g γ)
  have X:=qEOSX_smooth.contDiffAt.comp 0 (qEOSBase_C1 g γ)
  have E : qEOSX (qEOSBase g γ 0)=(0,qFixBase g γ) := by simp [qEOSX,qEOSBase,qTC,qFixedC_zero]
  rw [←E] at C
  have R:=C.comp 0 X
  refine ⟨contDiffAt_id.mul R,((hasDerivAt_id' (0:ℝ)).fun_mul (R.differentiableAt one_ne_zero).hasDerivAt).congr_deriv ?_⟩
  simp only [Function.comp_apply,id_eq,E,qThLead_slice,one_mul,zero_mul,add_zero]

lemma qThermalSlope_normalized (g γ : ℝ) :
    Tendsto (fun a=>deriv (qMatchedTemperature g γ) a/a) (𝓝[≠]0) (𝓝 (-(qThermalSteep g γ)/(2*Real.pi))) := by
  have C:=qMatchedTau_C1 g γ
  have F:=(qThermalDeriv_cont C).tendsto.comp qSquare_value
  rw [(fixed_thermal_tangent g γ).hasDerivAt.deriv] at F
  have E:=F.div_const (2*Real.pi); apply E.congr'
  filter_upwards [qSquare_value.eventually (C.eventually (by decide)),self_mem_nhdsWithin] with a h n
  have N : a≠0 := n
  have H:=((h.differentiableAt one_ne_zero).hasDerivAt.comp a ((hasDerivAt_id' a).fun_pow 2)).div_const (4*Real.pi)
  change deriv (qFixedTau g γ) (a^2)/(2*Real.pi)=deriv (qMatchedTemperature g γ) a/a
  rw [show deriv (qMatchedTemperature g γ) a=_ from H.deriv]
  field_simp [N,Real.pi_ne_zero]; ring

lemma qThermal_order_derivatives {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, DifferentiableAt ℝ (qMatchedTemperature g γ) a ∧
      DifferentiableAt ℝ (qEOSBase g γ) a ∧ deriv (qMatchedTemperature g γ) a≠0 := by
  have N := (qThermalSlope_normalized g γ).eventually (Iio_mem_nhds
    (div_neg_of_neg_of_pos (neg_neg_of_pos (qThermalSteep_positive G Y)) (by positivity : 0<2*Real.pi)))
  have T : ContDiffAt ℝ 1 (qMatchedTemperature g γ) 0 :=
    ((show ContDiffAt ℝ 1 (qFixedTau g γ) ((0:ℝ)^2) by simpa using qMatchedTau_C1 g γ).comp 0 (contDiffAt_id.pow 2)).div_const _
  filter_upwards [N,eventually_nhdsWithin_of_eventually_nhds (T.eventually (by decide)),
    eventually_nhdsWithin_of_eventually_nhds ((qEOSBase_C1 g γ).eventually (by decide))] with a h D Z
  refine ⟨D.differentiableAt one_ne_zero,Z.differentiableAt one_ne_zero,?_⟩
  intro eq; have J : deriv (qMatchedTemperature g γ) a/a<0 := h; simp [eq] at J

theorem actual_ordered_cross_pole {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun a=>a*qOrderedCross g γ a) (𝓝[≠]0) (𝓝 (-(2*Real.pi)/qThermalSteep g γ)) := by
  obtain ⟨C,Z⟩:=qOrderedAlpha_jet g γ
  have J:=(qThermalDeriv_cont C).tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ)))
  rw [Z.deriv] at J
  have T:=J.div (qThermalSlope_normalized g γ) (div_ne_zero (neg_ne_zero.mpr (qThermalSteep_positive G Y).ne') (by positivity))
  have R : 1/(-(qThermalSteep g γ)/(2*Real.pi))= -(2*Real.pi)/qThermalSteep g γ := by field_simp [(qThermalSteep_positive G Y).ne',Real.pi_ne_zero]
  rw [R] at T; apply T.congr'
  filter_upwards with a
  unfold qOrderedCross; simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

lemma qEOS_fixed_source_germ (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ᶠ t : ℝ in 𝓝 a,
      qEOSReadouts g γ (qFixBase g γ) (qEOSBase g γ t)=(qMatchedTemperature g γ t,0) := by
  apply (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen (isOpen_compl_singleton : IsOpen ({0}ᶜ:Set ℝ))).mpr
  filter_upwards [actual_nonlinear_isothermal_contour g γ,self_mem_nhdsWithin] with t S n
  obtain ⟨C,H⟩:=S; exact qEOS_at_ordered (show t≠0 from n) H

theorem actual_source_entropy_cross_readout {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, let θ : QControl := (qMatchedTemperature g γ a,0)
      ∃ h : QControl→QControl, h θ=qEOSBase g γ a ∧
        (∀ᶠ p : QControl in 𝓝 θ, qEOSReadouts g γ (qFixBase g γ) (h p)=p) ∧
        qGradC (qEOSS γ ∘ h) θ=qOrderedCross g γ a ∧ qGradS (qEOSA ∘ h) θ=qOrderedCross g γ a := by
  let b:=qFixBase g γ
  have Z:=(qFixedControls_tendsto g γ).eventually (qTh_chart_points g γ b)
  filter_upwards [actual_ordered_thermal_maxwell M G Y,qThermal_order_derivatives G Y,qEOS_fixed_source_germ g γ,
    eventually_nhdsWithin_of_eventually_nhds Z] with a H K W P
  obtain ⟨h,D,A,I,L,_,_,MX⟩:=H
  let θ:QControl:=(qMatchedTemperature g γ a,0)
  change h θ=qEOSBase g γ a at A
  have U:=(qEOS_C1 (z:=qEOSBase g γ a) P).2.1
  rw [←A] at U
  have B:= (U.comp θ D).differentiableAt one_ne_zero
  have J:=B.hasFDerivAt.comp_hasDerivAt a (K.1.hasDerivAt.prodMk (hasDerivAt_const a (0:ℝ)))
  have l:=K.2.1.continuousAt.tendsto.eventually L
  have E : (fun t=>qEOSA (h (qMatchedTemperature g γ t,0)))=ᶠ[𝓝 a] qOrderedAlpha g γ := by
    filter_upwards [l,W] with t H B
    exact congrArg qEOSA (B ▸ H)
  have Q:=J.congr_of_eventuallyEq E.symm
  have F:=Q.deriv
  change deriv (qOrderedAlpha g γ) a=fderiv ℝ (qEOSA ∘ h) θ (deriv (qMatchedTemperature g γ) a,0) at F
  rw [qGrad_apply,zero_mul,add_zero] at F
  have V : qGradS (qEOSA ∘ h) θ=qOrderedCross g γ a := by
    unfold qOrderedCross; apply (eq_div_iff K.2.2).mpr; linarith
  exact ⟨h,A,I,MX.trans V,V⟩

#print axioms actual_ordered_cross_pole
#print axioms actual_source_entropy_cross_readout
end
end AdS4CFT3.Scalar.Thermal
