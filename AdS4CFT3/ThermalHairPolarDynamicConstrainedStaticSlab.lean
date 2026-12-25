import AdS4CFT3.ThermalHairPolarDynamicRegularizedSlabConstraint
import AdS4CFT3.ThermalHairPolarDynamicRegularizedStaticBridge

/-!
# True on-shell analytic exterior continuation through zero frequency

A holomorphic raw center sample satisfying the physical
diagonal constraint on the punctured nonstatic germ
has a removable shift quotient. Its regularized
initial residual is holomorphic and identically zero.
The verified analytic finite radial transfer and
constraint propagation then give a genuinely
constrained holomorphic family on every ordinary
slab, including the undivided static Einstein–KG
system at z=0. The horizon and BF readout still need
their physical analytic endpoint adapters.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex UVScale FiniteTransfer
open scoped Topology

theorem regular_initial_residual_analytic (r d s Z p b γ l:ℂ) {u:ℂ→Cell}
    (A:AnalyticAt ℂ u 0):
    AnalyticAt ℂ (fun z=>regularConstraint r d s Z p b γ l (z^2) (u z)) 0:=by
  have h(i:Fin 5):AnalyticAt ℂ (fun z=>u z i) 0:=analyticAt_pi_iff.mp A i
  have h0:=h 0;have h1:=h 1;have h2:=h 2;have h3:=h 3;have h4:=h 4
  unfold regularConstraint regularOffSlope regularHamiltonianLoad
  fun_prop (disch:=first | assumption)

theorem regularized_center_constraint_germ {r d s Z p b γ l:ℂ} (rn:r≠0)
    {v:ℂ→Cell} (A:AnalyticAt ℂ v 0) (zero:v 0 1=0)
    (nonstatic:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),diagonal r d s Z p b γ l z (v z)=0):
    ∀ᶠ z:ℂ in 𝓝 (0:ℂ),
      regularConstraint r d s Z p b γ l (z^2) (regularizedCenter v z)=0:=by
  have F:=regular_initial_residual_analytic r d s Z p b γ l (regularized_center_analytic A)
  have E:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),
      regularConstraint r d s Z p b γ l (z^2) (regularizedCenter v z)=0:=by
    filter_upwards [nonstatic,self_mem_nhdsWithin] with z h zn
    rw [←diagonal_scaleShift (show z≠0 from zn) rn,regularized_center_recovers_raw zero]
    exact h
  exact F.frequently_zero_iff_eventually_zero.mp E.frequently

theorem actual_constrained_holomorphic_slab {R g l a b:ℝ} {d s Z p b₀ M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b₀ M g l))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift b₀) (realLift M) g)
    (ra:R<a) (ab:a≤b)
    {v:ℂ→Cell} (A:AnalyticAt ℂ v 0) (zero:v 0 1=0)
    (nonstatic:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),diagonal a (d a) (s a) (Z a) (p a) (b₀ a) g l z (v z)=0):
    ∃W:ℂ→Traj a b,AnalyticAt ℂ W 0 ∧
      ∀ᶠ z:ℂ in 𝓝 (0:ℂ),
        W z ⟨a,⟨le_rfl,ab⟩⟩=regularizedCenter v z ∧
        (∀r∈Ioo a b,HasDerivAt (extRad ab (W z))
          (regularVelocity r (d r) (s r) (Z r) (p r) (b₀ r) (M r) g l (z^2)
            (extRad ab (W z) r)) r)∧
        ∀r∈Icc a b,regularConstraint r (d r) (s r) (Z r) (p r) (b₀ r) g l (z^2)
          (extRad ab (W z) r)=0:=by
  obtain ⟨W,WA,J⟩:=physical_regularized_slab_germ H ra ab (regularized_center_analytic A)
  have n:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (H.radius.trans ra).ne'
  have E:=regularized_center_constraint_germ n A zero nonstatic
  refine ⟨W,WA,?_⟩
  filter_upwards [J,E] with z j e
  have init:regularConstraint a (d a) (s a) (Z a) (p a) (b₀ a) g l (z^2) (extRad ab (W z) a)=0:=by
    rw [extRad_at (W z) (show a∈Icc a b from ⟨le_rfl,ab⟩),j.1]
    exact e
  exact ⟨j.1,j.2,true_regularized_slab_constraint H G ra ab j.2 init⟩

theorem actual_holomorphic_slab_static_jets {R g l a b:ℝ} {d s Z p b₀ M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b₀ M g l))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift b₀) (realLift M) g)
    (ra:R<a) (ab:a≤b) (Znonzero:∀r∈Ioo a b,Z r≠0)
    {v:ℂ→Cell} (A:AnalyticAt ℂ v 0) (zero:v 0 1=0)
    (nonstatic:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),diagonal a (d a) (s a) (Z a) (p a) (b₀ a) g l z (v z)=0):
    ∃W:ℂ→Traj a b,AnalyticAt ℂ W 0 ∧
      (∀r∈Ioo a b,
        let u:=extRad ab (W 0)
        let V:=AdS4CFT3.Scalar.Thermal.Polar.StaticCore.evolution r (d r) (s r) (Z r) (p r) (b₀ r) (M r) g l (staticProject (u r))
        HasDerivAt (fun t=>(staticProject (u t)).lapse) V.lapse r ∧
        HasDerivAt (fun t=>(staticProject (u t)).area) V.area r ∧
        HasDerivAt (fun t=>(staticProject (u t)).matter) V.matter r ∧
        HasDerivAt (fun t=>(staticProject (u t)).normal) V.normal r):=by
  obtain ⟨W,WA,J⟩:=actual_constrained_holomorphic_slab H G ra ab A zero nonstatic
  have j:=J.self_of_nhds
  refine ⟨W,WA,?_⟩
  intro r hr
  have U:=j.2.1 r hr
  have C:=j.2.2 r (Ioo_subset_Icc_self hr)
  simp only [zero_pow (by norm_num : (2:ℕ)≠0)] at U C
  have e:=zero_velocity_is_true_static (Complex.ofReal_ne_zero.mpr (Znonzero r hr))
    r (d r) (s r) (p r) (b₀ r) (M r) g l (extRad ab (W 0) r) C
  dsimp only
  rw [←e]
  exact ⟨hasDerivAt_pi.mp U 0,hasDerivAt_pi.mp U 2,hasDerivAt_pi.mp U 3,hasDerivAt_pi.mp U 4⟩

#print axioms actual_constrained_holomorphic_slab
#print axioms actual_holomorphic_slab_static_jets
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
