import AdS4CFT3.ThermalHairFixedRadiusControl

/-!
# Actual constant-area families through the original fixed-κ curve

For each nonzero point on C42's fixed-boundary thermal branch we fix
its own horizon R and vary the source *transversely* by keeping
a²c fixed. The center of the resulting family is exactly the original
background; neither the new backgrounds' κ nor their temperature is
held fixed. Exterior positivity and the nonlinear KG equation hold
on an actual open neighborhood along the transverse path.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qLevelPair (g γ b : ℝ) (x : QControl) : QSD := (x.1,qFreeState g γ b x)

structure QLevelChart (g γ b : ℝ) (x : QControl) : Prop where
  state : ContDiffAt ℝ 1 (qFreeState g γ b) x
  integral : qFreeState g γ b x=qFreeStep g γ x.2 (qLevelPair g γ b x)
  black : |x.1| * ‖qFreeK g γ x.2 (qLevelPair g γ b x)‖<1

/-- A neighborhood of admissible controls, established before
selecting any curve to pass through a particular background. -/
lemma qLevel_chart_near (g γ b : ℝ) : ∀ᶠ x : QControl in 𝓝 (0,b), QLevelChart g γ b x := by
  let y := qFreeState g γ b ((0,b):QControl)
  have G := qFreeState_C1 g γ b
  have W : ContinuousAt (qLevelPair g γ b) (0,b) := continuousAt_fst.prodMk G.continuousAt
  have S := qSection_smooth g γ y
  have C : ContDiffAt ℝ 1 (qCSection g γ) (0,y) := qShapeC_smooth contDiffAt_fst S.1 S.2.1 rfl
  have K : ContDiffAt ℝ 1 (qKSection g γ) (qLevelPair g γ b (0,b)) := S.2.2
  change ContDiffAt ℝ 1 (qCSection g γ) (qLevelPair g γ b (0,b)) at C
  have V : ContinuousAt (fun x : QControl => qFreeK g γ x.2 (qLevelPair g γ b x)) (0,b) :=
    (K.continuousAt.comp W).add
      ((continuousAt_snd.sub (C.continuousAt.comp W)).smul continuousAt_const)
  have L := ((continuousAt_fst.abs.mul V.norm).eventually_lt continuousAt_const
    (show |((0,b):QControl).1| * ‖qFreeK g γ b (qLevelPair g γ b (0,b))‖<1 by simp))
  filter_upwards [G.eventually (by decide),two_parameter_hair_integral g γ b,L] with x X E K
  exact ⟨X,E,K⟩

/-- Pointwise geometric reconstruction directly in the free-radius
chart, rather than postulating existence of neighboring solutions. -/
theorem qLevelGeometry {g γ b R a c : ℝ} (R0 : 0<R) (C : qShapeShift R=a^2*c)
    (P : QLevelChart g γ b (a^2,c)) :
    let v := qHairField a (qFreeState g γ b (a^2,c)).1
    QArealExterior g γ R (qPhysM R (qAreaMass g γ (a^2*c) v)) (qPull R (qSolvedLapse γ v)) (qPull R v) := by
  let y := qFreeState g γ b (a^2,c)
  let v := qHairField a y.1
  change QArealExterior g γ R (qPhysM R (qAreaMass g γ (a^2*c) v)) (qPull R (qSolvedLapse γ v)) (qPull R v)
  rw [←C]
  apply qArealData_of_compact g γ R0 (qFromRatio_seed (qHairH_reg a y.1))
    (fun u U => (qFromRatio_jet (qHairH_reg a y.1) ⟨U.1,U.2.le⟩).differentiableAt)
    (fun u U => qHairField_diff2 a y.1 U)
  · intro u U
    apply qPositive_black_of_flux R0 U.1
    let e : QInterval := ⟨u,Ioo_subset_Icc_self U⟩
    have B := qFree_Kmetric g γ a c P.integral U
    let k := qFreeK g γ c (qLevelPair g γ b (a^2,c))
    change qAreaP (a^2*c) u-2*u*qAreaMass g γ (a^2*c) v u=(1+a^2*k e)*qP u at B
    rw [C]
    change 0<qAreaP (a^2*c) u-2*u*qAreaMass g γ (a^2*c) v u
    rw [B]; apply mul_pos _ (mul_pos (sub_pos.mpr U.2) (Real.rpow_pos_of_pos U.1 _))
    have Z : |a^2*k e|<1 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (k.norm_coe_le_norm e) (abs_nonneg _)).trans_lt P.black
    linarith [(abs_lt.mp Z).1]
  · intro u U; rw [C]; exact free_radius_KG g γ a c P.integral U

def qLevelC (g γ a t : ℝ) := (qLevelControl a (qTC g γ a) t).2

def qLevelY (g γ a t : ℝ) := qFreeState g γ (qFixBase g γ) (qLevelControl a (qTC g γ a) t)

lemma qLevel_thermal_center {a : ℝ} (A : a≠0) (g γ : ℝ) :
    qLevelC g γ a a=qTC g γ a ∧ qLevelY g γ a a=qTY g γ a := by
  constructor
  · unfold qLevelC; rw [qLevelControl_self A]
  · unfold qLevelY; rw [qLevelControl_self A]; rfl

/-- The honest fixed-area path through a *nonunit* physical horizon
of the C42 fixed-κ hairy solution, including the radial on-shell data
required to identify its neutral perturbation. -/
theorem actual_fixed_boundary_transverse_path (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, QHairPath g γ (fun _ => qTR g γ a) id (qLevelC g γ a) (qLevelY g γ a) a ∧
      ∀ᶠ t : ℝ in 𝓝 a, QOnPath g γ (fun _ => qTR g γ a) id (qLevelC g γ a) (qLevelY g γ a) t := by
  let b := qFixBase g γ
  have H := (qFixedControls_tendsto g γ).eventually (eventually_eventually_nhds.mpr (qLevel_chart_near g γ b))
  have S := qSquare_at_zero.eventually (fixed_boundary_shape g γ)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds H,eventually_nhdsWithin_of_eventually_nhds S,self_mem_nhdsWithin]
    with a C F N
  have A : a≠0 := N
  let c := qTC g γ a
  have J := qLevelControl_jet A c
  have E : qLevelControl a c a=qFixedX g γ (a^2) := qLevelControl_self A c
  have T : ∀ᶠ t : ℝ in 𝓝 a, QLevelChart g γ b (qLevelControl a c t) := by
    have K := J.continuousAt.tendsto
    rw [E] at K; exact K.eventually C
  have D := T.self_of_nhds
  have V : ∀ᶠ t : ℝ in 𝓝 a, qShapeShift (qTR g γ a)=t^2*qLevelC g γ a t := by
    filter_upwards [eventually_ne_nhds A] with t n
    exact F.trans (qLevelControl_shape n a c).symm
  refine ⟨⟨Real.exp_pos _,differentiableAt_const _,differentiableAt_id,
    J.differentiableAt.snd,(D.state.differentiableAt one_ne_zero).comp a J.differentiableAt,?_⟩,?_⟩
  · filter_upwards [T,V] with t B Z
    exact ⟨B.integral,Z⟩
  · filter_upwards [T,V] with t B Z
    exact qLevelGeometry (Real.exp_pos _) Z B

#print axioms qLevelGeometry
#print axioms actual_fixed_boundary_transverse_path
end
end AdS4CFT3.Scalar.Thermal
