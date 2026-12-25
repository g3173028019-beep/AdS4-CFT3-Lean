import AdS4CFT3.ThermalHairHomogeneousActualCanonicalStaticReadoutUnique
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticCanonicalResponse

/-! # Same original physical background determines the same canonical thermodynamic matrix

Two nonlinear physical curves need not share their original time
parameter or the choice of constructed static basis. When their
original areal mass, lapse and scalar slices coincide at the base
saddle, the true Weyl geometry is literally the same. Its horizon
rate, lapse and scalar-gradient limits uniquely fix the tip data.
Its normalized static boundary responses and lapse tip values
are independent of which actual canonical basis was constructed.
The physical BF and energy base readouts are also unique.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_horizon_data_unique
    {R k₁ k₂ d₁ d₂ p₁ p₂ n₁ n₂ l₁ l₂ B₁ B₂ U₁ U₂:ℝ} {d s p b M:ℝ→ℝ}
    (H₁:HorizonLimits R k₁ d₁ p₁ n₁ l₁ B₁ U₁ d s p b M)
    (H₂:HorizonLimits R k₂ d₂ p₂ n₂ l₂ B₂ U₂ d s p b M):
    k₁=k₂∧d₁=d₂∧p₁=p₂∧n₁=n₂∧l₁=l₂∧B₁=B₂∧U₁=U₂:=
  ⟨tendsto_nhds_unique H₁.speedRatio H₂.speedRatio,tendsto_nhds_unique H₁.lapseTip H₂.lapseTip,
    tendsto_nhds_unique H₁.scalarTip H₂.scalarTip,tendsto_nhds_unique H₁.scalarNormal H₂.scalarNormal,
    tendsto_nhds_unique H₁.density H₂.density,tendsto_nhds_unique H₁.potentialTip H₂.potentialTip,
    tendsto_nhds_unique H₁.massTip H₂.massTip⟩

theorem actual_same_physical_background_canonical_state_response
    {P:PhysicalWeylProblem} {τ₁ τ₂:ℝ→ℝ}
    (A₁:ActualHomogeneousJostData P τ₁) (A₂:ActualHomogeneousJostData P τ₂)
    (M₁ M₂:StaticMetricBasis P) (B:WeylBackground P)
    {d₁ d₂ p₁ p₂ n₁ n₂ l₁ l₂ B₁ B₂ U₁ U₂:ℝ}
    (H₁:HorizonLimits P.R A₁.k d₁ p₁ n₁ l₁ B₁ U₁ P.d P.s P.p P.b P.M)
    (H₂:HorizonLimits P.R A₂.k d₂ p₂ n₂ l₂ B₂ U₂ P.d P.s P.p P.b P.M)
    (κ vol G:ℝ):
    A₁.k=A₂.k∧p₁=p₂∧
      M₁.realStateResponse A₁.k d₁ l₁ p₁ κ vol G=M₂.realStateResponse A₂.k d₂ l₂ p₂ κ vol G:=by
  obtain ⟨k,d,p,n,l,b,u⟩:=actual_horizon_data_unique H₁ H₂
  refine ⟨k,p,?_⟩
  rw [←k,←d,←l,←p]
  exact (M₁.actual_canonical_real_state_response_unique M₂ A₁ B H₁ κ vol G).symm

theorem actual_equal_physical_background_canonical_state_response
    {P Q:PhysicalWeylProblem} (equal:P=Q) {τ₁ τ₂:ℝ→ℝ}
    (A₁:ActualHomogeneousJostData P τ₁) (A₂:ActualHomogeneousJostData Q τ₂)
    (M₁:StaticMetricBasis P) (M₂:StaticMetricBasis Q) (B:WeylBackground P)
    {d₁ d₂ p₁ p₂ n₁ n₂ l₁ l₂ B₁ B₂ U₁ U₂:ℝ}
    (H₁:HorizonLimits P.R A₁.k d₁ p₁ n₁ l₁ B₁ U₁ P.d P.s P.p P.b P.M)
    (H₂:HorizonLimits Q.R A₂.k d₂ p₂ n₂ l₂ B₂ U₂ Q.d Q.s Q.p Q.b Q.M)
    (κ vol G:ℝ):
    A₁.k=A₂.k∧p₁=p₂∧
      M₁.realStateResponse A₁.k d₁ l₁ p₁ κ vol G=M₂.realStateResponse A₂.k d₂ l₂ p₂ κ vol G:=by
  subst Q
  exact actual_same_physical_background_canonical_state_response A₁ A₂ M₁ M₂ B H₁ H₂ κ vol G

theorem legacy_quartic_problem_eq_of_base_slices
    {R γ lam μ t₁ t₂ h:ℝ} {m₁ χ₁ φ₁ m₂ χ₂ φ₂:QBFArealChart→ℝ}
    (M:qBFFamilySlice m₁ t₁=qBFFamilySlice m₂ t₂)
    (Χ:qBFFamilySlice χ₁ t₁=qBFFamilySlice χ₂ t₂)
    (Φ:qBFFamilySlice φ₁ t₁=qBFFamilySlice φ₂ t₂):
    legacyQuarticProblem R γ lam μ t₁ h m₁ χ₁ φ₁=legacyQuarticProblem R γ lam μ t₂ h m₂ χ₂ φ₂:=by
  have F:qBFMetricBlack m₁ t₁=qBFMetricBlack m₂ t₂:=by
    funext r
    have E:=congrFun M r
    change m₁ (t₁,r)=m₂ (t₂,r) at E
    simp [qBFMetricBlack,E]
  have D:qBFMetricLapse χ₁ t₁=qBFMetricLapse χ₂ t₂:=by
    funext r
    have E:=congrFun Χ r
    change χ₁ (t₁,r)=χ₂ (t₂,r) at E
    simp [qBFMetricLapse,E]
  have V:(fun r=>qBFPotential h (φ₁ (t₁,r)))=(fun r=>qBFPotential h (φ₂ (t₂,r))):=
    congrArg (fun f:ℝ→ℝ=>qBFPotential h ∘ f) Φ
  have B:(fun r=>qBFQuarticForce h (φ₁ (t₁,r)))=(fun r=>qBFQuarticForce h (φ₂ (t₂,r))):=
    congrArg (fun f:ℝ→ℝ=>qBFQuarticForce h ∘ f) Φ
  have C:(fun r=>qBFQuarticCurvature h (φ₁ (t₁,r)))=(fun r=>qBFQuarticCurvature h (φ₂ (t₂,r))):=
    congrArg (fun f:ℝ→ℝ=>qBFQuarticCurvature h ∘ f) Φ
  unfold legacyQuarticProblem legacyActualWeylProblem
  rw [F,D,Φ,V,B,C]

theorem legacy_quartic_physical_base_readout_unique
    {R γ lam μ t₁ t₂ h:ℝ} {m₁ χ₁ φ₁ m₂ χ₂ φ₂:QBFArealChart→ℝ}
    (I₁:LegacyQuarticPhysicalInputs R γ lam μ t₁ h m₁ χ₁ φ₁)
    (I₂:LegacyQuarticPhysicalInputs R γ lam μ t₂ h m₂ χ₂ φ₂)
    (M:qBFFamilySlice m₁ t₁=qBFFamilySlice m₂ t₂)
    (Φ:qBFFamilySlice φ₁ t₁=qBFFamilySlice φ₂ t₂):
    I₁.H.φH=I₂.H.φH∧I₁.α=I₂.α∧I₁.β=I₂.β∧I₁.energy=I₂.energy:=by
  have tip:=I₁.H.scalarTip
  rw [Φ] at tip
  have p:=tendsto_nhds_unique tip I₂.H.scalarTip
  have H:=I₁.normalBF
  rw [Φ] at H
  have a:=tendsto_nhds_unique H I₂.normalBF
  have X:=I₁.valueBF
  rw [Φ,a] at X
  have b:=tendsto_nhds_unique X I₂.valueBF
  have E:=I₁.energyUV
  rw [M,Φ] at E
  exact ⟨p,a,b,tendsto_nhds_unique E I₂.energyUV⟩

theorem actual_original_curves_same_saddle_response
    {R γ lam μ t₁ t₂ h:ℝ} {m₁ χ₁ φ₁ m₂ χ₂ φ₂:QBFArealChart→ℝ}
    {I₁:LegacyQuarticPhysicalInputs R γ lam μ t₁ h m₁ χ₁ φ₁}
    {I₂:LegacyQuarticPhysicalInputs R γ lam μ t₂ h m₂ χ₂ φ₂}
    (C₁:LegacyQuarticCanonicalResponse I₁) (C₂:LegacyQuarticCanonicalResponse I₂)
    (M:qBFFamilySlice m₁ t₁=qBFFamilySlice m₂ t₂)
    (Χ:qBFFamilySlice χ₁ t₁=qBFFamilySlice χ₂ t₂)
    (Φ:qBFFamilySlice φ₁ t₁=qBFFamilySlice φ₂ t₂)
    (κ vol G:ℝ):
    C₁.J.k=C₂.J.k∧I₁.H.pH=I₂.H.pH∧I₁.H.φH=I₂.H.φH∧I₁.α=I₂.α∧I₁.β=I₂.β∧I₁.energy=I₂.energy∧
    C₁.staticMetric.realStateResponse C₁.J.k I₁.H.dH (γ*R*I₁.H.pH^2) I₁.H.pH κ vol G=
      C₂.staticMetric.realStateResponse C₂.J.k I₂.H.dH (γ*R*I₂.H.pH^2) I₂.H.pH κ vol G:=by
  have Q:=legacy_quartic_problem_eq_of_base_slices (R:=R) (γ:=γ) (lam:=lam) (μ:=μ) (h:=h) M Χ Φ
  obtain ⟨k,p,J⟩:=actual_equal_physical_background_canonical_state_response Q C₁.J C₂.J C₁.staticMetric C₂.staticMetric
    C₁.background C₁.horizon C₂.horizon κ vol G
  obtain ⟨φ,a,b,e⟩:=legacy_quartic_physical_base_readout_unique I₁ I₂ M Φ
  exact ⟨k,p,φ,a,b,e,J⟩

#print axioms actual_original_curves_same_saddle_response
#print axioms legacy_quartic_problem_eq_of_base_slices
#print axioms actual_same_physical_background_canonical_state_response
#print axioms legacy_quartic_physical_base_readout_unique
end AdS4CFT3.Scalar.Thermal.Homogeneous
