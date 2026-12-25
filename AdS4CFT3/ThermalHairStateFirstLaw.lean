import AdS4CFT3.ThermalHairEquationOfState
import AdS4CFT3.ThermalHairSourcedFirstLaw

/-!
# The Gibbs differential on the full two-control physical chart

The quantities E,S,T,j,α all come from the same actual exterior. For
any differentiable curve through the chart, first-law transport gives
dG=−S dT−α dj. The proof does not require separate differentiability
of a divergent boundary term or a C² bulk field. This is the input
for exchanging mixed thermal and source derivatives.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qEOSE (μ g γ b : ℝ) (z : QControl) :=
  qVacMass (qEOSR z)/γ+(qEOSR z)^3*(z.1^4*qEvUV (qEOSY g γ b z).2/γ+
    ((Real.log (qEOSR z/μ)-3*Real.log 2)/2)*z.1^2)+qCritical μ*(qEOSA z)^2/2

def qEOSG (μ g γ b : ℝ) (z : QControl) :=
  qEOSE μ g γ b z-qEOST g γ b z*qEOSS γ z-qEOSJ g γ b z*qEOSA z

lemma qEOSE_matches {μ : ℝ} (M : 0<μ) (g γ b : ℝ) (p : ℝ→QControl) (t : ℝ) :
    qHairMixedEnergy μ γ (qEOSR ∘ p) (fun t=>(p t).1) (fun _=>qCritical μ) (qEOSY g γ b ∘ p) t=
      qEOSE μ g γ b (p t) := by
  unfold qHairMixedEnergy qFamilyRenEnergy qSchemeScale qEOSE qFamilyAlpha
  simp only [Function.comp_apply]; rw [(qEOS_readout_id M g γ b (p t)).1]

lemma qEOSE_C1 {μ g γ b : ℝ} (M : 0<μ) {z : QControl} (P : QThChartPoint g γ b (qEOSX z)) :
    ContDiffAt ℝ 1 (qEOSE μ g γ b) z ∧ ContDiffAt ℝ 1 (qEOSG μ g γ b) z := by
  obtain ⟨T,A,S,Y,R⟩:=qEOS_C1 P
  have H : ContDiffAt ℝ 1 (fun z=>qVacMass (qEOSR z)) z := ((R.pow 3).sub R).div_const 2
  have L := (R.div_const μ).log (div_ne_zero (Real.exp_pos _).ne' M.ne')
  have E : ContDiffAt ℝ 1 (qEOSE μ g γ b) z :=
    ((H.div_const _).add ((R.pow 3).mul
      ((((contDiffAt_fst.pow 4).mul (qEvUV.contDiff.contDiffAt.comp z Y.snd)).div_const _).add
        (((L.sub contDiffAt_const).div_const 2).mul (contDiffAt_fst.pow 2))))).add
          ((contDiffAt_const.mul (A.pow 2)).div_const 2)
  exact ⟨E,(E.sub (T.fst.mul S)).sub (T.snd.mul A)⟩

lemma qEOS_path_on {g γ b t : ℝ} {p : ℝ→QControl} (D : DifferentiableAt ℝ p t)
    (N : ∀ᶠ u : ℝ in 𝓝 t, QThChartPoint g γ b (qEOSX (p u))) :
    QHairPath g γ (qEOSR ∘ p) (fun u=>(p u).1) (fun u=>(p u).2) (qEOSY g γ b ∘ p) t ∧
    (∀ᶠ u : ℝ in 𝓝 t, QOnPath g γ (qEOSR ∘ p) (fun u=>(p u).1) (fun u=>(p u).2) (qEOSY g γ b ∘ p) u) := by
  obtain ⟨_,_,_,Y,R⟩:=qEOS_C1 N.self_of_nhds
  refine ⟨⟨Real.exp_pos _,(R.differentiableAt one_ne_zero).comp t D,D.fst,D.snd,
    (Y.differentiableAt one_ne_zero).comp t D,?_⟩,?_⟩
  · filter_upwards [N] with u P; exact ⟨P.chart.integral,qThRad_shape P.domain⟩
  · filter_upwards [N] with u P; exact qLevelGeometry (Real.exp_pos _) (qThRad_shape P.domain) P.chart

/-- Differential of the finite mixed energy for every tangent, with κ
fixed once and for all. The genuine source may vary away from zero. -/
theorem physical_state_energy_tangent {μ g γ b t : ℝ} (M : 0<μ) (Y : γ≠0) {p : ℝ→QControl}
    (D : DifferentiableAt ℝ p t) (N : ∀ᶠ u : ℝ in 𝓝 t, QThChartPoint g γ b (qEOSX (p u))) :
    HasDerivAt (qEOSE μ g γ b ∘ p)
      (qEOST g γ b (p t)*deriv (qEOSS γ ∘ p) t+qEOSJ g γ b (p t)*deriv (qEOSA ∘ p) t) t := by
  obtain ⟨H,O⟩:=qEOS_path_on D N
  have F:=physical_driven_hair_first_law H O M Y (differentiableAt_const (qCritical μ))
  have E := funext (qEOSE_matches M g γ b p)
  have A : qFamilyAlpha (qEOSR ∘ p) (fun u=>(p u).1)=qEOSA ∘ p :=
    funext fun u=>(qEOS_readout_id M g γ b (p u)).1
  have J : qHairBoundaryDrive μ (qEOSR ∘ p) (fun u=>(p u).1) (fun _=>qCritical μ) (qEOSY g γ b ∘ p) t=qEOSJ g γ b (p t) := by
    unfold qHairBoundaryDrive; rw [A]
    exact (qEOS_readout_id M g γ b (p t)).2
  rw [E,A,J,deriv_const,mul_zero,zero_div,add_zero] at F
  have T : qHairLocalT g γ (qEOSR ∘ p) (fun u=>(p u).1) (qEOSY g γ b ∘ p) t=qEOST g γ b (p t) :=
    qEOS_geometry_temperature N.self_of_nhds
  rwa [T] at F

private theorem qGibbs_algebra_jet {E S T j A : ℝ→ℝ} {t : ℝ}
    (H : HasDerivAt E (T t*deriv S t+j t*deriv A t) t)
    (T1 : DifferentiableAt ℝ T t) (S1 : DifferentiableAt ℝ S t)
    (J1 : DifferentiableAt ℝ j t) (A1 : DifferentiableAt ℝ A t) :
    HasDerivAt (fun u=>E u-T u*S u-j u*A u) (-(S t)*deriv T t-A t*deriv j t) t := by
  apply ((H.fun_sub (T1.hasDerivAt.fun_mul S1.hasDerivAt)).fun_sub (J1.hasDerivAt.fun_mul A1.hasDerivAt)).congr_deriv
  ring

/-- The actual Gibbs chart satisfies the conjugacy identity for every
control path, not only on the zero-drive or constant-temperature axes. -/
theorem physical_state_gibbs_tangent {μ g γ b t : ℝ} (M : 0<μ) (Y : γ≠0) {p : ℝ→QControl}
    (D : DifferentiableAt ℝ p t) (N : ∀ᶠ u : ℝ in 𝓝 t, QThChartPoint g γ b (qEOSX (p u))) :
    HasDerivAt (qEOSG μ g γ b ∘ p)
      (-(qEOSS γ (p t))*deriv (qEOST g γ b ∘ p) t-qEOSA (p t)*deriv (qEOSJ g γ b ∘ p) t) t := by
  obtain ⟨F,A,S,_,_⟩:=qEOS_C1 N.self_of_nhds
  have T : DifferentiableAt ℝ (qEOST g γ b) (p t) := F.fst.differentiableAt one_ne_zero
  have J : DifferentiableAt ℝ (qEOSJ g γ b) (p t) := F.snd.differentiableAt one_ne_zero
  exact qGibbs_algebra_jet (E:=qEOSE μ g γ b ∘ p) (S:=qEOSS γ ∘ p) (T:=qEOST g γ b ∘ p)
    (j:=qEOSJ g γ b ∘ p) (A:=qEOSA ∘ p) (physical_state_energy_tangent M Y D N)
    (T.comp t D) ((S.differentiableAt one_ne_zero).comp t D) (J.comp t D) ((A.differentiableAt one_ne_zero).comp t D)

#print axioms physical_state_energy_tangent
#print axioms physical_state_gibbs_tangent
end
end AdS4CFT3.Scalar.Thermal
