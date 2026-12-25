import AdS4CFT3.TwistedABJMActualPrincipalFlavorReflection
import AdS4CFT3.TwistedABJMGenericPrincipalDensity
/-! # A strict reflected selected-handle coefficient gap inside the physical chamber

Use the exact archival selected *genus-three* handle coefficient
sqrt(2 k ∏ Δ_a)/3 ∑1/Δ_a, with Δ_a=2πθ_a, NOT a full-index
pressure assertion. It is the expression in the preexisting
`TwistedFlavorPhysicalIndexCoefficient.coefficient_original_labels`
and `full_simplex_selected_index`. Both source and reflected
angles are positive with sum one, every θ_a<1/2, and both
doublets split under generic integer independence. Thus
the chemical normalization matches the existing principal
localization convention; the standard principal half-lift
and reflected flux are matched in the prior exact physical
reflection module.

At θ=(5,29,31,35)/100, reflected θ'=(19,15,45,21)/100,
the squared dimensionless shape is exactly 5396329/3933125
versus 80089/83125, a positive difference. The strict gap
persists in an open neighborhood with all angles in the
central principal chamber. The prior dense integer-
independence theorem supplies genuine generic points there;
their reflected points are also generic. This is an
algebraic comparison of the selected coefficient only,
not a disproof of the conditional selected-saddle theorem. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Set Filter

def centralPrincipalAngles(θ:Angles):Prop:=∀a,0<θ a∧θ a<1/2

def selectedGenusThreeShapeSquared(θ:Angles):ℝ:=
  θ 0*θ 1*θ 2*θ 3*(1/θ 0+1/θ 1+1/θ 2+1/θ 3)^2

def selectedPhysicalChemicalAngle(θ:Angles)(a:Fin 4):ℝ:=2*Real.pi*θ a

def selectedGenusThreePhysicalCoefficient(k:ℕ)(θ:Angles):ℝ:=
  Real.sqrt (2*(k:ℝ)*∏a:Fin 4,selectedPhysicalChemicalAngle θ a)/3*
    ∑a:Fin 4,1/selectedPhysicalChemicalAngle θ a

theorem selected_physical_chemical_angle_principal {θ:Angles}(P:principalAngles θ):
    (∀a,0<selectedPhysicalChemicalAngle θ a)∧
      ∑a:Fin 4,selectedPhysicalChemicalAngle θ a=2*Real.pi:=by
  refine ⟨fun a=>mul_pos (by positivity) (P.1 a),?_⟩
  unfold selectedPhysicalChemicalAngle
  rw [←mul_sum,P.2,mul_one]

theorem selected_principal_doublet_split {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ):
    selectedPhysicalChemicalAngle θ 0≠selectedPhysicalChemicalAngle θ 1∧
      selectedPhysicalChemicalAngle θ 2≠selectedPhysicalChemicalAngle θ 3:=by
  refine ⟨?_,?_⟩
  · intro E
    have H:θ 0=θ 1:=mul_left_cancel₀ (by positivity:2*Real.pi≠0) E
    have A:=I 1 (-1) 0 0 (by push_cast;linarith)
    norm_num at A
  · intro E
    have H:θ 2=θ 3:=mul_left_cancel₀ (by positivity:2*Real.pi≠0) E
    have S:=P.2
    rw [Fin.sum_univ_four] at S
    have A:=I 1 1 2 1 (by push_cast;linarith)
    norm_num at A

def selectedReflectionSampleAngles:Angles:=![5/100,29/100,31/100,35/100]

theorem selected_reflection_sample_principal:principalAngles selectedReflectionSampleAngles:=by
  constructor
  · intro a;fin_cases a <;>norm_num [selectedReflectionSampleAngles]
  · norm_num [selectedReflectionSampleAngles,Fin.sum_univ_four]

theorem selected_reflection_sample_central:centralPrincipalAngles selectedReflectionSampleAngles:=by
  intro a;fin_cases a <;>norm_num [selectedReflectionSampleAngles]

theorem selected_reflection_sample_shape_exact:
    selectedGenusThreeShapeSquared selectedReflectionSampleAngles=5396329/3933125∧
      selectedGenusThreeShapeSquared (principalHalfTurnReflection selectedReflectionSampleAngles)=80089/83125:=by
  norm_num [selectedGenusThreeShapeSquared,selectedReflectionSampleAngles,principalHalfTurnReflection]

theorem selected_reflection_sample_shape_gap:
    selectedGenusThreeShapeSquared (principalHalfTurnReflection selectedReflectionSampleAngles)<
      selectedGenusThreeShapeSquared selectedReflectionSampleAngles:=by
  rw [selected_reflection_sample_shape_exact.1,selected_reflection_sample_shape_exact.2]
  norm_num

theorem selected_shape_squared_continuous_at {θ:Angles}(P:centralPrincipalAngles θ):
    ContinuousAt selectedGenusThreeShapeSquared θ:=by
  have hn(a:Fin 4):θ a≠0:=(P a).1.ne'
  have invCont (a:Fin 4):ContinuousAt (fun x:Angles=>1/x a) θ:=
    continuousAt_const.div (continuous_apply a).continuousAt (hn a)
  have L:ContinuousAt (fun x:Angles=>1/x 0+1/x 1+1/x 2+1/x 3) θ :=
    (((invCont 0).add (invCont 1)).add (invCont 2)).add (invCont 3)
  unfold selectedGenusThreeShapeSquared
  exact ((((continuous_apply 0).continuousAt.mul (continuous_apply 1).continuousAt).mul
    (continuous_apply 2).continuousAt).mul (continuous_apply 3).continuousAt).mul (L.pow 2)

theorem principal_half_turn_reflection_continuous:Continuous principalHalfTurnReflection:=by
  apply continuous_pi
  intro a;fin_cases a <;>simp [principalHalfTurnReflection] <;>fun_prop

theorem central_principal_reflection {θ:Angles}(P:centralPrincipalAngles θ):
    centralPrincipalAngles (principalHalfTurnReflection θ):=by
  intro a
  fin_cases a
  · change 0<1/2-θ 2∧1/2-θ 2<1/2
    exact ⟨by linarith [(P 2).2],by linarith [(P 2).1]⟩
  · change 0<1/2-θ 3∧1/2-θ 3<1/2
    exact ⟨by linarith [(P 3).2],by linarith [(P 3).1]⟩
  · change 0<1/2-θ 0∧1/2-θ 0<1/2
    exact ⟨by linarith [(P 0).2],by linarith [(P 0).1]⟩
  · change 0<1/2-θ 1∧1/2-θ 1<1/2
    exact ⟨by linarith [(P 1).2],by linarith [(P 1).1]⟩

theorem central_principal_angles_open:IsOpen {θ:Angles | centralPrincipalAngles θ}:=by
  have E:{θ:Angles | centralPrincipalAngles θ}=
      ⋂a:Fin 4,({θ:Angles | 0<θ a}∩{θ:Angles | θ a<1/2}):=by
    ext θ
    simp [centralPrincipalAngles]
  rw [E]
  apply isOpen_iInter_of_finite
  intro a
  exact (isOpen_lt continuous_const (continuous_apply a)).inter
    (isOpen_lt (continuous_apply a) continuous_const)

theorem generic_selected_reflection_shape_gap:
    ∃θ:Angles,principalAngles θ∧centralPrincipalAngles θ∧integerIndependent θ∧
      selectedGenusThreeShapeSquared (principalHalfTurnReflection θ)<selectedGenusThreeShapeSquared θ:=by
  let θ:=selectedReflectionSampleAngles
  have C:=selected_shape_squared_continuous_at selected_reflection_sample_central
  have R:ContinuousAt (fun x:Angles=>selectedGenusThreeShapeSquared (principalHalfTurnReflection x)) θ:=
    (selected_shape_squared_continuous_at (central_principal_reflection selected_reflection_sample_central)).comp
      principal_half_turn_reflection_continuous.continuousAt
  have G:∀ᶠx in 𝓝 θ,selectedGenusThreeShapeSquared (principalHalfTurnReflection x)<selectedGenusThreeShapeSquared x:=
    R.eventually_lt C selected_reflection_sample_shape_gap
  have U:∀ᶠx in 𝓝 θ,centralPrincipalAngles x:=
    central_principal_angles_open.mem_nhds selected_reflection_sample_central
  obtain ⟨ε,ep,E⟩:=Metric.eventually_nhds_iff.mp (U.and G)
  obtain ⟨w,M,P,I⟩:=every_principal_angle_neighborhood_has_independent_point
    selected_reflection_sample_principal Metric.isOpen_ball (Metric.mem_ball_self ep)
  obtain ⟨A,B⟩:=E (Metric.mem_ball.mp M)
  exact ⟨w,P,A,I,B⟩

theorem selected_genus_three_coefficient_square(k:ℕ){θ:Angles}(P:centralPrincipalAngles θ):
    (selectedGenusThreePhysicalCoefficient k θ)^2=
      (8*Real.pi^2*(k:ℝ)/9)*selectedGenusThreeShapeSquared θ:=by
  have hn(a:Fin 4):θ a≠0:=(P a).1.ne'
  have hp(a:Fin 4):0<selectedPhysicalChemicalAngle θ a:=mul_pos (by positivity) (P a).1
  unfold selectedGenusThreePhysicalCoefficient
  have F:0≤2*(k:ℝ)*∏a:Fin 4,selectedPhysicalChemicalAngle θ a:=
    mul_nonneg (by positivity) (prod_nonneg (fun a _=>(hp a).le))
  rw [mul_pow,div_pow,Real.sq_sqrt F]
  simp only [Fin.prod_univ_four,Fin.sum_univ_four,selectedPhysicalChemicalAngle,selectedGenusThreeShapeSquared]
  field_simp [Real.pi_ne_zero,hn 0,hn 1,hn 2,hn 3] <;>ring

theorem selected_genus_three_coefficient_nonnegative(k:ℕ){θ:Angles}(P:centralPrincipalAngles θ):
    0≤selectedGenusThreePhysicalCoefficient k θ:=by
  unfold selectedGenusThreePhysicalCoefficient selectedPhysicalChemicalAngle
  apply mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
  apply sum_nonneg
  intro a _
  exact one_div_nonneg.mpr (le_of_lt (mul_pos (by positivity) (P a).1))

theorem selected_genus_three_reflection_gap_of_shape {k:ℕ}(hk:0<k){θ:Angles}(P:centralPrincipalAngles θ)
    (G:selectedGenusThreeShapeSquared (principalHalfTurnReflection θ)<selectedGenusThreeShapeSquared θ):
    selectedGenusThreePhysicalCoefficient k (principalHalfTurnReflection θ)<
      selectedGenusThreePhysicalCoefficient k θ:=by
  have E:=selected_genus_three_coefficient_square k P
  have F:=selected_genus_three_coefficient_square k (central_principal_reflection P)
  have pos:0<8*Real.pi^2*(k:ℝ)/9:=by positivity
  have Sq: (selectedGenusThreePhysicalCoefficient k (principalHalfTurnReflection θ))^2<
      (selectedGenusThreePhysicalCoefficient k θ)^2:=by rw [E,F];exact mul_lt_mul_of_pos_left G pos
  have A:=selected_genus_three_coefficient_nonnegative k P
  have B:=selected_genus_three_coefficient_nonnegative k (central_principal_reflection P)
  nlinarith

#print axioms generic_selected_reflection_shape_gap
#print axioms selected_genus_three_coefficient_square
#print axioms selected_genus_three_reflection_gap_of_shape
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
