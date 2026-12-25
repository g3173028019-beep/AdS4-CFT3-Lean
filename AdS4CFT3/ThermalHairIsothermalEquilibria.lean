import AdS4CFT3.ThermalHairIsothermalDrive

/-!
# Genuine fixed-temperature perturbations of the ordered branch

For each background a≠0 the implicit contour passes through the same
C42 solution, with its actual horizon radius. On a neighborhood of a,
every point is an Einstein–Klein–Gordon exterior and has *exactly*
the same conical temperature. Thus differentiating the physical BF
source and response below is not differentiation along an arbitrary
temperature proxy or a frozen-radius curve.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qIsoX (C : ℝ→ℝ) (t : ℝ) : QControl := (t^2,C t)
def qIsoR (C : ℝ→ℝ) (t : ℝ) := qThRad (qIsoX C t)
def qIsoY (g γ b : ℝ) (C : ℝ→ℝ) (t : ℝ) := qFreeState g γ b (qIsoX C t)

structure QThChartPoint (g γ b : ℝ) (x : QControl) : Prop where
  chart : QLevelChart g γ b x
  domain : 0<1-x.1*x.2
  thermal : ContDiffAt ℝ 1 (qThK g γ b) x
  radial : ContDiffAt ℝ 1 qThRad x
  leading : ContDiffAt ℝ 1 qThLead x
  drive : ContDiffAt ℝ 1 (qThDrive g γ b) x
  invert : qGradC (qThK g γ b) x≠0

lemma qTh_chart_points (g γ b : ℝ) : ∀ᶠ x : QControl in 𝓝 (0,b), QThChartPoint g γ b x := by
  have D := qThK_C1 g γ b
  have N := (qGrad_cont D).2.eventually_ne (show qGradC (qThK g γ b) (0,b)≠0 by rw [qThK_vertical]; norm_num)
  have A : ContinuousAt (fun x : QControl => 1-x.1*x.2) (0,b) :=
    continuousAt_const.sub (continuousAt_fst.mul continuousAt_snd)
  have P:= continuousAt_const.eventually_lt A (show 0<1-(0:ℝ)*b by simp)
  filter_upwards [qLevel_chart_near g γ b,P,D.eventually (by decide),(qThRad_C1 b).eventually (by decide),
    (qThLead_C1 b).eventually (by decide),(qThDrive_C1 g γ b).eventually (by decide),N] with x H J K R A B C
  exact ⟨H,J,K,R,A,B,C⟩

lemma qThCone {g γ b a c : ℝ} (P : 0<1-a^2*c) :
    let x : QControl := (a^2,c)
    let v := qHairField a (qFreeState g γ b x).1
    Tendsto (qConeReading g γ (qThRad x) v) (𝓝[<](1:ℝ)) (𝓝 (qThTau g γ b x)) := by
  let x : QControl := (a^2,c)
  let y := qFreeState g γ b x
  let v := qHairField a y.1
  have R : 0<qThRad x := Real.exp_pos _
  have T := actual_areal_temperature g γ R (qFromRatio_seed (qHairH_reg a y.1))
  have E : qAreaTemperature g γ (qThRad x) v=qThTau g γ b x := by
    rw [qThTau_geometric g γ b P,qAreaTemperature,show 2*γ*qPotential g (v 1)=2*(γ*qPotential g (v 1)) by ring]
    unfold v; rw [qHair_hlapse γ a y,qHair_hpotential g γ a y]
    change Real.exp (-(a^2*qThL g γ b x))*((3-2*(a^2*qThV g γ b x))*qThRad x-1/qThRad x)=_
    change _=Real.exp (-(a^2*qThL g γ b x))*((3-2*a^2*qThV g γ b x)*qThRad x-1/qThRad x)
    ring
  change Tendsto (qConeReading g γ (qThRad x) v) _ (𝓝 (qAreaTemperature g γ (qThRad x) v)) at T
  rwa [E] at T

lemma qTh_ordered_center (g γ : ℝ) : ∀ᶠ a : ℝ in 𝓝 0,
    let x:=qFixedX g γ (a^2)
    qThRad x=qTR g γ a ∧ qThTau g γ (qFixBase g γ) x=qFixedTau g γ (a^2) := by
  filter_upwards [qSquare_at_zero.eventually (fixed_boundary_shape g γ)] with a E
  let x:=qFixedX g γ (a^2)
  have H := qThRad_unique (x:=x) (R:=qTR g γ a) (Real.exp_pos _) E
  refine ⟨H.2,?_⟩
  rw [qThTau_geometric _ _ _ H.1,H.2]
  rfl

structure QNonlinearIsotherm (g γ a : ℝ) (C : ℝ→ℝ) : Prop where
  center : C a=qTC g γ a
  radius : qIsoR C a=qTR g γ a
  state : qIsoY g γ (qFixBase g γ) C a=qTY g γ a
  smooth : ContDiffAt ℝ 1 C a
  controls : HasStrictDerivAt (qIsoX C)
    ((2/a) • qThermalLevelVector (qThK g γ (qFixBase g γ)) (qFixedX g γ (a^2))) a
  path : QHairPath g γ (qIsoR C) id C (qIsoY g γ (qFixBase g γ) C) a
  exterior : ∀ᶠ t : ℝ in 𝓝 a, QOnPath g γ (qIsoR C) id C (qIsoY g γ (qFixBase g γ) C) t
  physicalTemperature : ∀ᶠ t : ℝ in 𝓝 a,
    Tendsto (qConeReading g γ (qIsoR C t) (qHairField t (qIsoY g γ (qFixBase g γ) C t).1))
      (𝓝[<](1:ℝ)) (𝓝 (qFixedTau g γ (a^2)))

theorem actual_nonlinear_isothermal_contour (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∃ C : ℝ→ℝ, QNonlinearIsotherm g γ a C := by
  let b:=qFixBase g γ
  have K:=(qFixedControls_tendsto g γ).eventually (eventually_eventually_nhds.mpr (qTh_chart_points g γ b))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds K,
    eventually_nhdsWithin_of_eventually_nhds (qTh_ordered_center g γ),self_mem_nhdsWithin] with a Z U n
  have A : a≠0 := n
  let c:=qTC g γ a
  let x:=qFixedX g γ (a^2)
  have P : QThChartPoint g γ b x := Z.self_of_nhds
  obtain ⟨C,E,J,L,SC⟩ := qDesing_isothermal_path (c:=c) A P.thermal P.invert
  have X : qIsoX C a=x := by change (a^2,C a)=(a^2,c); rw [E]
  change HasStrictDerivAt (qIsoX C) ((2/a) • qThermalLevelVector (qThK g γ b) x) a at J
  have N:=J.hasDerivAt.continuousAt.tendsto; rw [X] at N
  have T:=N.eventually Z
  have rD := P.radial.differentiableAt one_ne_zero
  have yD := P.chart.state.differentiableAt one_ne_zero
  rw [←X] at rD yD
  have R : qIsoR C a=qTR g γ a := by change qThRad (qIsoX C a)=_; rw [X]; exact U.1
  have Y : qIsoY g γ b C a=qTY g γ a := by unfold qIsoY; rw [X]; rfl
  refine ⟨C,E,R,Y,SC,J,⟨Real.exp_pos _,rD.comp a J.hasDerivAt.differentiableAt,differentiableAt_id,
    J.hasDerivAt.differentiableAt.snd,yD.comp a J.hasDerivAt.differentiableAt,?_⟩,?_,?_⟩
  · filter_upwards [T] with t H; exact ⟨H.chart.integral,qThRad_shape H.domain⟩
  · filter_upwards [T] with t H
    exact qLevelGeometry (Real.exp_pos _) (qThRad_shape H.domain) H.chart
  · filter_upwards [T,L] with t H V
    have S := qThCone (g:=g) (γ:=γ) (b:=b) H.domain
    have Eτ : qThTau g γ b (qIsoX C t)=qFixedTau g γ (a^2) := by
      rw [←U.2]
      exact congrArg ((2:ℝ)+·) V
    change Tendsto (qConeReading g γ (qIsoR C t) (qHairField t (qIsoY g γ b C t).1)) _ (𝓝 (qThTau g γ b (qIsoX C t))) at S
    rwa [Eτ] at S

#print axioms actual_nonlinear_isothermal_contour
end
end AdS4CFT3.Scalar.Thermal
