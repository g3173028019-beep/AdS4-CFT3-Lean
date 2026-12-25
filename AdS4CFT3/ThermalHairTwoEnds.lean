import AdS4CFT3.ThermalHairCoupledReciprocity

/-!
# Two-boundary reciprocity with nonzero Einstein–scalar charges

The coupled two-variation identity is evaluated independently at spatial
infinity and at a regular horizon from the exterior. Varying the boundary
time normalization is allowed explicitly. At the horizon a bare scalar
Wronskian would incorrectly return zero: the difference of the two lapse
work terms remains when one or both mass charges are nonzero.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- Horizon data of a perturbation: value of δχ, value and radial slope
of δφ read as limits *from the exterior*. -/
structure QBFHorizonTangent where
  lapse : ℝ
  field : ℝ
  slope : ℝ

structure QBFHorizonTangentRead (R : ℝ) (z w : ℝ → ℝ) (h : QBFHorizonTangent) : Prop where
  lapse : Tendsto z (𝓝[>]R) (𝓝 h.lapse)
  field : Tendsto w (𝓝[>]R) (𝓝 h.field)
  slope : Tendsto (deriv w) (𝓝[>]R) (𝓝 h.slope)

def qBFHorizonWork (γ R p : ℝ) (h : QBFHorizonTangent) : ℝ :=
  h.lapse+2*γ*(R*p)*h.field

lemma qBFConjugate_horizon {γ R p : ℝ} {φ z w : ℝ → ℝ} {h : QBFHorizonTangent}
    (V : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p)) (H : QBFHorizonTangentRead R z w h) :
    Tendsto (qBFConjugateLapse γ φ z w) (𝓝[>]R) (𝓝 (qBFHorizonWork γ R p h)) := by
  have I : Tendsto id (𝓝[>]R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  have K := H.lapse.add (((I.mul V).const_mul (2*γ)).mul H.field)
  change Tendsto (fun r => z r+2*γ*(r*deriv φ r)*w r) _ _
  simpa only [id_eq,qBFHorizonWork] using K

theorem bf_coupled_reciprocity_horizon {R γ J1 J2 d p : ℝ} {D F φ z1 z2 w1 w2 : ℝ → ℝ}
    {h k : QBFHorizonTangent} (DH : Tendsto D (𝓝[>]R) (𝓝 d))
    (FH : Tendsto F (𝓝[>]R) (𝓝 0)) (V : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p))
    (A : QBFHorizonTangentRead R z1 w1 h) (B : QBFHorizonTangentRead R z2 w2 k) :
    Tendsto (qBFStaticTwoCurrent γ J1 J2 D F φ z1 z2 w1 w2) (𝓝[>]R)
      (𝓝 (J1*qBFHorizonWork γ R p k-J2*qBFHorizonWork γ R p h)) := by
  have C := bf_pair_flux_regular_horizon DH FH A.field B.field A.slope B.slope
  have E := (((C.const_mul γ).sub ((qBFConjugate_horizon (γ:=γ) V A).const_mul J2))).add
    ((qBFConjugate_horizon (γ:=γ) V B).const_mul J1)
  have T : γ*0-J2*qBFHorizonWork γ R p h+J1*qBFHorizonWork γ R p k =
      J1*qBFHorizonWork γ R p k-J2*qBFHorizonWork γ R p h := by ring
  rw [T] at E
  change Tendsto (fun r => γ*qBFPhysicalPairFlux D F w1 w2 r -
    J2*qBFConjugateLapse γ φ z1 w1 r+J1*qBFConjugateLapse γ φ z2 w2 r) _ _
  exact E

/-- A reusable boundary reading of a conserved exterior current with
no assumption on its value exactly at the horizon. -/
lemma qBFStatic_ends_eq {R a b : ℝ} {F : ℝ → ℝ}
    (E : ∃ c, ∀ r, R<r → F r=c)
    (A : Tendsto F atTop (𝓝 a)) (B : Tendsto F (𝓝[>]R) (𝓝 b)) : a=b := by
  obtain ⟨c,h⟩ := E
  have V : Tendsto F atTop (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with r p using (h r p).symm
  have K : Tendsto F (𝓝[>]R) (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r p using (h r p).symm
  exact (tendsto_nhds_unique A V).trans (tendsto_nhds_unique K B)

/-- Complete *static* two-boundary Ward identity for a pair of
linearized Einstein–scalar solutions. No presupposed reciprocity of
the boundary data appears among its hypotheses. -/
theorem bf_static_hair_two_boundary_ward
    {R μ γ J1 J2 dInf x1 x2 dH p : ℝ} {D F φ v1 v2 m1 m2 z1 z2 w1 w2 : ℝ → ℝ}
    {z a b : QBFTrace} {h k : QBFHorizonTangent}
    (BG : QBFJacobiBackground R γ D F φ v1)
    (T : QBFJacobiTangent R γ D F φ v1 v2 m1 z1 w1)
    (S : QBFJacobiTangent R γ D F φ v1 v2 m2 z2 w2)
    (J : ∀ r, R<r → qBFJacobiCurrent γ D F φ m1 w1 r=J1)
    (K : ∀ r, R<r → qBFJacobiCurrent γ D F φ m2 w2 r=J2)
    (M : 0<μ) (DB : Tendsto D atTop (𝓝 dInf)) (FB : Tendsto (fun r => F r/r^2) atTop (𝓝 1))
    (V : QBFScalarTraceAt μ φ z) (A : QBFScalarTraceAt μ w1 a) (B : QBFScalarTraceAt μ w2 b)
    (L1 : Tendsto z1 atTop (𝓝 x1)) (L2 : Tendsto z2 atTop (𝓝 x2))
    (DH : Tendsto D (𝓝[>]R) (𝓝 dH)) (FH : Tendsto F (𝓝[>]R) (𝓝 0))
    (P : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p))
    (H1 : QBFHorizonTangentRead R z1 w1 h) (H2 : QBFHorizonTangentRead R z2 w2 k) :
    γ*(dInf*a.pair b)-J2*x1+J1*x2 =
      J1*qBFHorizonWork γ R p k-J2*qBFHorizonWork γ R p h := by
  exact qBFStatic_ends_eq (bf_static_two_current_constant BG T S J K)
    (bf_coupled_reciprocity_uv M DB FB V A B L1 L2)
    (bf_coupled_reciprocity_horizon DH FH P H1 H2)

/-- At fixed boundary normalization and fixed charge, no pair of
regular static perturbations can have linearly independent physical
boundary source/response traces. The conclusion is independent of
what happens at a zero of the background scalar derivative. -/
theorem bf_neutral_regular_pair_isotropic {γ dInf : ℝ} {a b : QBFTrace}
    (G : γ≠0) (D : dInf≠0) {x1 x2 h1 h2 : ℝ}
    (W : γ*(dInf*a.pair b)-0*x1+0*x2=0*h2-0*h1) : a.pair b=0 := by
  simp only [zero_mul,sub_zero,add_zero,sub_self] at W
  exact (mul_eq_zero.mp ((mul_eq_zero.mp W).resolve_left G)).resolve_left D

/-- A genuine mixed UV coupling variation has a definite contribution
to the difference of the horizon readouts. This does not presume that
different values of the coupling are the same boundary theory. -/
theorem bf_running_mixed_horizon_pair
    {γ R p α κ a1 a2 k1 k2 J1 J2 : ℝ} {h k : QBFHorizonTangent}
    (W : γ*(1*(QBFTrace.mk a1 (κ*a1+α*k1)).pair ⟨a2,κ*a2+α*k2⟩)-J2*0+J1*0 =
      J1*qBFHorizonWork γ R p k-J2*qBFHorizonWork γ R p h) :
    γ*α*(k1*a2-k2*a1) = J1*qBFHorizonWork γ R p k-J2*qBFHorizonWork γ R p h := by
  rw [QBFTrace.varying_mixed_pair] at W
  linear_combination W

#print axioms bf_static_hair_two_boundary_ward
#print axioms bf_running_mixed_horizon_pair
end
end AdS4CFT3.Scalar.Thermal
