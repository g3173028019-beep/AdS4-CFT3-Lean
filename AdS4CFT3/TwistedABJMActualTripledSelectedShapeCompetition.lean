import AdS4CFT3.TwistedABJMActualTripledMixedSectorLift
import AdS4CFT3.TwistedABJMPrincipalSelectedCoefficientReflectionGap

/-! # A genuine open positive-split comparison of mixed-lift coefficients

For the true three-sheet map θ=(φ+one turn on the lower
doublet)/3, the candidate selected genus-three coefficient
after normalizing at rank 3m would be C_κ(φ)/√3 if the exact
physical transverse determinant correction is subleading.
This can be STRICTLY BIGGER than C_(3κ)(θ) at an open set of
physical split parameters, not merely on a singular wall.
The comparison is algebraic through the existing selected
coefficient convention and is NOT a claim that either
microscopic coefficient limit or the transverse condition
has yet been proved at this sample. It identifies a concrete
mixed mechanism where a naive uniform dominance theorem
cannot discard the actual transverse data.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Set Filter

def actualTripledNormalizedAngles(α:Angles):Angles:=
  fun a=>(α a+(if a.val<2 then 1 else 0))/3

theorem actual_tripled_angle_normalization(α:Angles):
    actualTripledMixedAngles (selectedPhysicalChemicalAngle α)=
      selectedPhysicalChemicalAngle (actualTripledNormalizedAngles α):=by
  funext i
  unfold actualTripledMixedAngles selectedPhysicalChemicalAngle actualTripledNormalizedAngles
  split_ifs <;>ring

theorem actual_tripled_normalized_principal(α:Angles)(P:principalAngles α)(C:centralPrincipalAngles α):
    principalAngles (actualTripledNormalizedAngles α)∧centralPrincipalAngles (actualTripledNormalizedAngles α):=by
  constructor
  · constructor
    · intro i
      unfold actualTripledNormalizedAngles
      split_ifs <;>linarith [(C i).1]
    · have E:=P.2
      rw [Fin.sum_univ_four] at E ⊢
      change (α 0+1)/3+(α 1+1)/3+(α 2+0)/3+(α 3+0)/3=1
      linarith
  · intro i
    unfold actualTripledNormalizedAngles
    split_ifs <;>constructor <;>linarith [(C i).1,(C i).2]

theorem actual_tripled_normalized_independent(α:Angles)(I:integerIndependent α):
    integerIndependent (actualTripledNormalizedAngles α):=by
  intro a b c d E
  change (a:ℝ)*((α 0+1)/3)+(b:ℝ)*((α 1+1)/3)+(c:ℝ)*((α 2+0)/3)=(d:ℝ) at E
  have T:(a:ℝ)*α 0+(b:ℝ)*α 1+(c:ℝ)*α 2=((3*d-a-b:ℤ):ℝ):=by push_cast;linarith
  obtain ⟨A,B,C,D⟩:=I a b c (3*d-a-b) T
  exact ⟨A,B,C,by omega⟩

def actualTripledCompetitionSample:Angles:=![1/1000,1/5,2/5,399/1000]

theorem actual_tripled_competition_sample_physical:
    principalAngles actualTripledCompetitionSample∧centralPrincipalAngles actualTripledCompetitionSample:=by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i;fin_cases i <;>norm_num [actualTripledCompetitionSample]
  · norm_num [actualTripledCompetitionSample,Fin.sum_univ_four]
  · intro i;fin_cases i <;>norm_num [actualTripledCompetitionSample]

theorem actual_tripled_competition_sample_shape:
    9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles actualTripledCompetitionSample)<
      selectedGenusThreeShapeSquared actualTripledCompetitionSample:=by
  norm_num [selectedGenusThreeShapeSquared,actualTripledNormalizedAngles,actualTripledCompetitionSample,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]

theorem actual_tripled_normalized_continuous:Continuous actualTripledNormalizedAngles:=by
  apply continuous_pi
  intro i
  unfold actualTripledNormalizedAngles
  fun_prop

theorem actual_tripled_open_shape_gap:
    ∃U:Set Angles,IsOpen U∧actualTripledCompetitionSample∈U∧
      (∀α∈U,centralPrincipalAngles α∧centralPrincipalAngles (actualTripledNormalizedAngles α)∧
        9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles α)<selectedGenusThreeShapeSquared α):=by
  let α:=actualTripledCompetitionSample
  have C:=actual_tripled_competition_sample_physical.2
  have C':centralPrincipalAngles (actualTripledNormalizedAngles α):=
    (actual_tripled_normalized_principal α actual_tripled_competition_sample_physical.1 C).2
  have H:=selected_shape_squared_continuous_at C
  have K:ContinuousAt (fun x:Angles=>9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles x)) α:=
    continuousAt_const.mul ((selected_shape_squared_continuous_at C').comp actual_tripled_normalized_continuous.continuousAt)
  have G:=K.eventually_lt H actual_tripled_competition_sample_shape
  have O:∀ᶠx in 𝓝 α,centralPrincipalAngles x:=central_principal_angles_open.mem_nhds C
  have Q:∀ᶠx in 𝓝 α,centralPrincipalAngles (actualTripledNormalizedAngles x):=
    actual_tripled_normalized_continuous.continuousAt (central_principal_angles_open.mem_nhds C')
  obtain ⟨ε,hε,E⟩:=Metric.eventually_nhds_iff.mp (O.and (Q.and G))
  exact ⟨Metric.ball α ε,Metric.isOpen_ball,Metric.mem_ball_self hε,fun x hx=>E (Metric.mem_ball.mp hx)⟩

theorem actual_tripled_generic_shape_gap:
    ∃α:Angles,principalAngles α∧centralPrincipalAngles α∧integerIndependent α∧
      principalAngles (actualTripledNormalizedAngles α)∧centralPrincipalAngles (actualTripledNormalizedAngles α)∧
      integerIndependent (actualTripledNormalizedAngles α)∧
      9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles α)<selectedGenusThreeShapeSquared α:=by
  obtain ⟨U,O,M,H⟩:=actual_tripled_open_shape_gap
  obtain ⟨α,A,P,I⟩:=every_principal_angle_neighborhood_has_independent_point
    actual_tripled_competition_sample_physical.1 O M
  obtain ⟨C,C',G⟩:=H α A
  exact ⟨α,P,C,I,(actual_tripled_normalized_principal α P C).1,C',actual_tripled_normalized_independent α I,G⟩

theorem actual_tripled_selected_coefficient_competition {κ:ℕ}(hκ:0<κ){α:Angles}
    (C:centralPrincipalAngles α)(C':centralPrincipalAngles (actualTripledNormalizedAngles α))
    (G:9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles α)<selectedGenusThreeShapeSquared α):
    selectedGenusThreePhysicalCoefficient (3*κ) (actualTripledNormalizedAngles α)<
      selectedGenusThreePhysicalCoefficient κ α/Real.sqrt 3:=by
  have E:=selected_genus_three_coefficient_square κ C
  have F:=selected_genus_three_coefficient_square (3*κ) C'
  have A:=selected_genus_three_coefficient_nonnegative κ C
  have B:=selected_genus_three_coefficient_nonnegative (3*κ) C'
  have K:0<8*Real.pi^2*(κ:ℝ)/27:=by positivity
  have H:=mul_lt_mul_of_pos_left G K
  have T:(selectedGenusThreePhysicalCoefficient (3*κ) (actualTripledNormalizedAngles α))^2<
      (selectedGenusThreePhysicalCoefficient κ α/Real.sqrt 3)^2:=by
    rw [F,div_pow,E,Real.sq_sqrt (by norm_num : 0≤(3:ℝ))]
    push_cast
    nlinarith only [H]
  have Q:0≤selectedGenusThreePhysicalCoefficient κ α/Real.sqrt 3:=div_nonneg A (Real.sqrt_nonneg _)
  nlinarith

#print axioms actual_tripled_generic_shape_gap
#print axioms actual_tripled_selected_coefficient_competition
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
