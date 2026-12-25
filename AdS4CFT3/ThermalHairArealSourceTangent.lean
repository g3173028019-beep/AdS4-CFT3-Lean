import AdS4CFT3.ThermalHairResponseMatrix

/-!
# Physical zero-charge radial response as a nonlinear area-constrained derivative

The master-field susceptibility was previously measured from the
horizon-regular linearized radial operator and its BF trace. Here we
differentiate the full nonlinear (T,j) equation of state along the
genuine same-area family through that saddle, checking the physical
normalization of both α and j. The small branch has no zero derivative
of j in this direction.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qAreaControlPath (g γ a t : ℝ) : QControl := (t,qLevelC g γ a t)

lemma qAreaControl_lift (g γ a t : ℝ) :
    qEOSX (qAreaControlPath g γ a t)=qLevelControl a (qTC g γ a) t := rfl

lemma qAreaControl_center {a : ℝ} (A : a≠0) (g γ : ℝ) :
    qAreaControlPath g γ a a=qEOSBase g γ a := by
  change (a,qLevelC g γ a a)=(a,qTC g γ a); rw [(qLevel_thermal_center A g γ).1]

lemma qAreaControl_diff {a : ℝ} (A : a≠0) (g γ : ℝ) : DifferentiableAt ℝ (qAreaControlPath g γ a) a :=
  differentiableAt_id.prodMk (qLevelControl_jet A (qTC g γ a)).differentiableAt.snd

lemma qAreaControl_fixed_radius (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ᶠ t : ℝ in 𝓝 a, qEOSR (qAreaControlPath g γ a t)=qTR g γ a := by
  filter_upwards [actual_fixed_boundary_transverse_path g γ] with a H
  filter_upwards [H.1.eqn] with t Q
  exact (qThRad_unique (x:=qEOSX (qAreaControlPath g γ a t)) (Real.exp_pos _) Q.2).2

/-- Exact physical drive, including the area factor shared by α and β.
The cubic profile is never replaced by a raw (unweighted) derivative
of the implicit Banach parameter. -/
lemma qAreaDrive_formula {μ R : ℝ} (M : 0<μ) (P : 0<R) (t : ℝ) (z : QProfile) :
    qCritical μ*qBFAlpha R t-qBFBeta R μ t z=R^(3/2:ℝ)*(t*Real.log R-qReadZ (t^3 • z)) := by
  have U : qEvaluate (qPSolve z) 0=qReadZ z := qEvaluate_apply _ qUZero
  unfold qCritical qBFAlpha qBFBeta qHairP
  rw [Real.log_div P.ne' M.ne',U,map_smul,smul_eq_mul]; ring

theorem actual_radial_area_source_jets {μ : ℝ} (M : 0<μ) (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, let p:=qAreaControlPath g γ a; let b:=qFixBase g γ
      let A:=(qTR g γ a)^(3/2:ℝ)
      HasDerivAt (qEOSA ∘ p) A a ∧
      HasDerivAt (qEOSJ g γ b ∘ p) (A*(qCritical μ-qLevelRobin μ g γ a)) a ∧
      HasDerivAt (qEOSS γ ∘ p) 0 a := by
  let b:=qFixBase g γ
  filter_upwards [qAreaControl_fixed_radius g γ,qLevelProfile_jet g γ] with a H V
  let p:=qAreaControlPath g γ a; let R:=qTR g γ a; let A:=R^(3/2:ℝ)
  let y:=qLevelY g γ a; let Z:=qStationZ y
  have P : 0<R := Real.exp_pos _
  have α : qEOSA ∘ p=ᶠ[𝓝 a] (fun t=>t*A) := by
    filter_upwards [H] with t h
    change qEOSA (p t)=_
    rw [←(qEOS_readout_id M g γ b (p t)).1,qBFAlpha]
    change qEOSR (p t)^(3/2:ℝ)*t=t*A; rw [h]; ring
  have β : qEOSJ g γ b ∘ p=ᶠ[𝓝 a] (fun t=>A*(t*Real.log R-qReadZ (Z t))) := by
    filter_upwards [H] with t h
    have D:=qEOS_readout_id M g γ b (p t)
    rw [←D.1] at D
    change qEOSJ g γ b (p t)=_
    rw [←D.2,qAreaDrive_formula (R:=qEOSR (p t)) M (Real.exp_pos _),h]
    rfl
  have S : (qEOSS γ ∘ p)=ᶠ[𝓝 a] (fun _=>Real.pi*R^2/γ) := by
    filter_upwards [H] with t h; change Real.pi*(qEOSR (p t))^2/γ=_; rw [h]
  have J : HasDerivAt Z (qLevelTangentProfile g γ a) a := V.differentiableAt.hasDerivAt
  have k:=qReadZ.hasFDerivAt.comp_hasDerivAt a J
  have B:=(qBFRobin_unit P M (qLevelTangentProfile g γ a))
  change qLevelRobin μ g γ a=qCritical μ-Real.log R+qReadZ (qLevelTangentProfile g γ a) at B
  refine ⟨((hasDerivAt_id' a).mul_const A).congr_deriv (one_mul A) |>.congr_of_eventuallyEq α,?_,
    (hasDerivAt_const a _).congr_of_eventuallyEq S⟩
  apply ((((hasDerivAt_id' a).mul_const (Real.log R)).fun_sub k).const_mul A).congr_deriv _ |>.congr_of_eventuallyEq β
  rw [B]; ring

/-- This is the independently constructed BF-normalized radial
susceptibility, not a new definition made to agree with the
thermodynamic Schur complement. -/
theorem actual_radial_area_nonlinear_slope {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, let p:=qAreaControlPath g γ a; let b:=qFixBase g γ
      0<deriv (qEOSJ g γ b ∘ p) a ∧ deriv (qEOSA ∘ p) a/deriv (qEOSJ g γ b ∘ p) a=qOrderedSusceptibility μ g γ a := by
  filter_upwards [actual_radial_area_source_jets M g γ,fixed_boundary_above_transverse M G Y] with a H K
  dsimp only; rw [H.1.deriv,H.2.1.deriv]
  have A : 0<qTR g γ a^(3/2:ℝ) := Real.rpow_pos_of_pos (Real.exp_pos _) _
  refine ⟨mul_pos A (sub_pos.mpr K),?_⟩
  unfold qOrderedSusceptibility; field_simp [A.ne',(sub_ne_zero.mpr K.ne')]

#print axioms actual_radial_area_nonlinear_slope
end
end AdS4CFT3.Scalar.Thermal
