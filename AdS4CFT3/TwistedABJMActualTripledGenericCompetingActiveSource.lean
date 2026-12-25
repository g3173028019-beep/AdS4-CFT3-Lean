import AdS4CFT3.TwistedABJMActualTripledMixedCountableActivation
import AdS4CFT3.TwistedABJMActualTripledSelectedShapeCompetition
import Mathlib.Analysis.Real.Cardinality

/-! # Actual all-rank activated mixed roots on genuine generic shape-gap sources

The countable-exception analytic activation theorem and the
strict open selected coefficient gap are combined on an
affine physical path from an antipodal paired source to an
integer-independent gap point. Integer resonance itself
excludes only countably many points on this path because the
target endpoint is independent. A genuine interval near
that target contains uncountably many parameters, giving a
literal balanced positive nonresonant split source with
true mixed-sheet activation at EVERY positive rank and the
strict standard coefficient competition inequality. Only
the actual transverse extensive log correction and actual
base selected pressure remain unknown for the coefficient
comparison; not the existence/activation of the mixed roots.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Set
variable {m κ:ℕ}

theorem actual_tripled_selected_active_mixed (hκ:0<κ)(hm:0<m)(ω:ℂ)(hω:IsPrimitiveRoot ω 3)
    (φ:Fin 4→ℝ)(P:actualSplitPhysicalAngles φ)
    (T:actualTripledTransverseDet ω κ φ (actualTripledLogLower (actualSplitSelectedLog hκ hm φ))
      (actualTripledLogUpper (actualSplitSelectedLog hκ hm φ))≠0):
    let w:=actualSplitSelectedLog hκ hm φ
    let z:=actualTripledMixedPoint ω (actualTripledLogLower w) (actualTripledLogUpper w)
    let θ:=actualTripledMixedAngles φ
    ActiveOriginalVacuum (3*κ) 1 (actualPhysicalAngleFugacity θ) z∧
      ¬actualForwardPointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) z∧
      ¬actualReversePointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) z:=by
  dsimp only
  let w:=actualSplitSelectedLog hκ hm φ
  let z:=actualExpCartanLogPoint w
  let x:=actualTripledLogLower w
  let y:=actualTripledLogUpper w
  let Y:=actualPhysicalAngleFugacity (actualTripledMixedAngles φ)
  obtain ⟨S,L,V⟩:=actual_split_selected_log_spec hκ hm φ P
  have E:powered 3 Y=actualPhysicalAngleFugacity φ:=actual_tripled_mixed_powered_fugacities φ
  have X:quotientPoint 3 x=lowerTuple z:=actual_tripled_log_lower_power w
  have Z:quotientPoint 3 y=upperTuple z:=actual_tripled_log_upper_power w
  have nx:∀i,x i≠0:=fun _=>Complex.exp_ne_zero _
  have ny:∀j,y j≠0:=fun _=>Complex.exp_ne_zero _
  have D:distinctRegularSolution κ 1 (powered 3 Y) (quotientPoint 3 x) (quotientPoint 3 y):=by
    rw [E,X,Z]
    exact ⟨V.1.2.2.2,V.1.2.2.1,V.1.1,V.1.2.1⟩
  obtain ⟨So,Reg,Dx,Dy⟩:=(exact_torus_and_Weyl_sectors hω (by decide) κ 1 Y x y nx ny).mpr D
  let f:Fin (m*3)≃Fin m×Fin 3:=finProdFinEquiv.symm
  have R:OriginalRegularVacuum (3*κ) 1 Y (actualTripledMixedPoint ω x y):=by
    change (Function.Injective ((spread (d:=3) ω x)∘f)∧Function.Injective ((spread (d:=3) ω y)∘f)∧
      configurationRegular Y ((spread (d:=3) ω x)∘f) ((spread (d:=3) ω y)∘f)∧
      solutions (3*κ) 1 Y ((spread (d:=3) ω x)∘f) ((spread (d:=3) ω y)∘f))
    exact ⟨Dx.comp f.injective,Dy.comp f.injective,
      ⟨fun i=>Reg.1 (f i),fun j=>Reg.2.1 (f j),fun i j=>Reg.2.2 (f i) (f j)⟩,
      independent_Bethe_relabel So f f⟩
  refine ⟨⟨R,(actual_tripled_mixed_handle_nonzero_iff ω hω φ z V x y X Z).mpr T⟩,?_⟩
  obtain ⟨P',B'⟩:=actual_tripled_mixed_angles_physical φ P.1 P.2
  have Par:=(actual_split_centered_parameters (actualTripledMixedAngles φ) P' B').1
  exact actual_tripled_mixed_no_coherent_arc ω hω ⟨0,hm⟩ x y nx ny Par.2.1 Par.2.2.2

theorem actual_affine_integer_dependence_countable(α β:Angles)(I:integerIndependent β):
    {t:ℝ | ¬integerIndependent (actualSplitAffineAngles α (β-α) t)}.Countable:=by
  let bad(e:Fin 4→ℤ):Set ℝ:={t |
    (¬(e 0=0∧e 1=0∧e 2=0∧e 3=0))∧
    (e 0:ℝ)*actualSplitAffineAngles α (β-α) t 0+
    (e 1:ℝ)*actualSplitAffineAngles α (β-α) t 1+
    (e 2:ℝ)*actualSplitAffineAngles α (β-α) t 2=(e 3:ℝ)}
  have H(e:Fin 4→ℤ):(bad e).Subsingleton:=by
    intro s S t T
    by_contra ne
    let a:ℝ:=(e 0:ℝ)*α 0+(e 1:ℝ)*α 1+(e 2:ℝ)*α 2-(e 3:ℝ)
    let b:ℝ:=(e 0:ℝ)*β 0+(e 1:ℝ)*β 1+(e 2:ℝ)*β 2-(e 3:ℝ)
    have F(r:ℝ):(e 0:ℝ)*actualSplitAffineAngles α (β-α) r 0+
        (e 1:ℝ)*actualSplitAffineAngles α (β-α) r 1+
        (e 2:ℝ)*actualSplitAffineAngles α (β-α) r 2-(e 3:ℝ)=a+r*(b-a):=by
      unfold actualSplitAffineAngles a b
      simp only [Pi.sub_apply];ring
    have Es:a+s*(b-a)=0:=by rw [←F s,S.2,sub_self]
    have Et:a+t*(b-a)=0:=by rw [←F t,T.2,sub_self]
    have Q:(s-t)*(b-a)=0:=by linear_combination Es-Et
    have E:b=a:=sub_eq_zero.mp ((mul_eq_zero.mp Q).resolve_left (sub_ne_zero.mpr ne))
    rw [E,sub_self,mul_zero,add_zero] at Es
    have B:b=0:=E.trans Es
    have J:(e 0:ℝ)*β 0+(e 1:ℝ)*β 1+(e 2:ℝ)*β 2=(e 3:ℝ):=by
      unfold b at B;exact sub_eq_zero.mp B
    exact S.1 (I (e 0) (e 1) (e 2) (e 3) J)
  have E:{t:ℝ | ¬integerIndependent (actualSplitAffineAngles α (β-α) t)}⊆⋃e:Fin 4→ℤ,bad e:=by
    intro t ht
    change ¬integerIndependent _ at ht
    unfold integerIndependent at ht
    push Not at ht
    obtain ⟨a,b,c,d,F,J⟩:=ht
    apply Set.mem_iUnion.mpr
    refine ⟨![a,b,c,d],?_⟩
    change (¬(a=0∧b=0∧c=0∧d=0))∧_= _
    exact ⟨fun ⟨A,B,C,D⟩=>J A B C D,F⟩
  exact (Set.countable_iUnion fun e=>(H e).countable).mono E

theorem actual_tripled_generic_competing_active_source(hκ:0<κ)(ω:ℂ)(hω:IsPrimitiveRoot ω 3):
    ∃α:Angles,principalAngles α∧centralPrincipalAngles α∧integerIndependent α∧
      principalAngles (actualTripledNormalizedAngles α)∧centralPrincipalAngles (actualTripledNormalizedAngles α)∧
      integerIndependent (actualTripledNormalizedAngles α)∧
      selectedGenusThreePhysicalCoefficient (3*κ) (actualTripledNormalizedAngles α)<
        selectedGenusThreePhysicalCoefficient κ α/Real.sqrt 3∧
      ∀m:ℕ,∀hm:0<m,
        let φ:=selectedPhysicalChemicalAngle α
        let w:=actualSplitSelectedLog hκ hm φ
        let z:=actualTripledMixedPoint ω (actualTripledLogLower w) (actualTripledLogUpper w)
        let θ:=actualTripledMixedAngles φ
        ActiveOriginalVacuum (3*κ) 1 (actualPhysicalAngleFugacity θ) z∧
          ¬actualForwardPointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) z∧
          ¬actualReversePointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) z:=by
  obtain ⟨β,Pβ,Cβ,Iβ,Pβ',Cβ',Iβ',Gap⟩:=actual_tripled_generic_shape_gap
  let γ:Angles:=fun _=>1/4
  let α(r:ℝ):Angles:=actualSplitAffineAngles γ (β-γ) r
  let φ0:=actualPairedBaseAngles (Real.pi/2)
  let ψ:=selectedPhysicalChemicalAngle β
  have Pψ:actualSplitPhysicalAngles ψ:=by
    constructor
    · intro i
      unfold ψ selectedPhysicalChemicalAngle
      exact ⟨mul_pos (by positivity) (Cβ i).1,by linarith [mul_lt_mul_of_pos_left (Cβ i).2 (by positivity:0<2*Real.pi)]⟩
    · exact (selected_physical_chemical_angle_principal Pβ).2
  have Pφ:actualSplitPhysicalAngles φ0:=actual_paired_base_physical (Real.pi/2) (by positivity) (by linarith [Real.pi_pos])
  have E0:selectedPhysicalChemicalAngle γ=φ0:=by
    funext i
    fin_cases i <;>simp [selectedPhysicalChemicalAngle,γ,φ0,actualPairedBaseAngles] <;>ring
  have E(r:ℝ):actualSplitAffineAngles φ0 (ψ-φ0) r=selectedPhysicalChemicalAngle (α r):=by
    rw [←E0]
    funext i
    simp only [actualSplitAffineAngles,selectedPhysicalChemicalAngle,α,ψ,Pi.sub_apply]
    ring
  obtain ⟨bad,cbad,Hbad⟩:=actual_tripled_every_rank_generic_activation hκ ω hω (Real.pi/2)
    (by positivity) (by linarith [Real.pi_pos]) ψ Pψ
  let badNR: Set ℝ:={r | ¬integerIndependent (α r)}
  have Nbad:badNR.Countable:=actual_affine_integer_dependence_countable γ β Iβ
  have Acont:Continuous α:=by unfold α actualSplitAffineAngles;fun_prop
  have E1:α 1=β:=by funext i;simp [α,actualSplitAffineAngles]
  have L0:ContinuousAt (selectedGenusThreeShapeSquared∘α) 1:=
    ContinuousAt.comp_of_eq (f:=α) (g:=selectedGenusThreeShapeSquared) (selected_shape_squared_continuous_at Cβ) Acont.continuousAt E1
  have L:ContinuousAt (fun r=>selectedGenusThreeShapeSquared (α r)) 1:=L0
  have qA:ContinuousAt (actualTripledNormalizedAngles∘α) 1:=
    actual_tripled_normalized_continuous.continuousAt.comp Acont.continuousAt
  have R0:ContinuousAt (selectedGenusThreeShapeSquared∘actualTripledNormalizedAngles∘α) 1:=
    ContinuousAt.comp_of_eq (f:=actualTripledNormalizedAngles∘α) (g:=selectedGenusThreeShapeSquared)
      (selected_shape_squared_continuous_at Cβ') qA (congrArg actualTripledNormalizedAngles E1)
  have R:ContinuousAt (fun r=>9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles (α r))) 1:=
    continuousAt_const.mul R0
  have G:∀ᶠr in 𝓝 (1:ℝ),9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles (α r))<
      selectedGenusThreeShapeSquared (α r):=R.eventually_lt L (by rw [E1];exact Gap)
  obtain ⟨ε,hε,Safe⟩:=Metric.eventually_nhds_iff.mp G
  let l:=max 0 (1-ε/2)
  have hl:l<1:=max_lt (by norm_num) (by linarith)
  have hbad: (bad∪badNR).Countable:=cbad.union Nbad
  have Ex:∃r∈Set.Ioo l 1,r∉bad∪badNR:=by
    by_contra Z
    push Not at Z
    have J:(Set.Ioo l 1).Countable:=hbad.mono Z
    exact (not_le.mpr hl) (Cardinal.Real.Ioo_countable_iff.mp J)
  obtain ⟨r,hr,N⟩:=Ex
  have rr:r∈Set.Icc 0 1:=⟨(le_max_left 0 (1-ε/2)).trans hr.1.le,hr.2.le⟩
  have nr:r∉bad:=fun J=>N (Or.inl J)
  have I:integerIndependent (α r):=by
    by_contra J
    exact N (Or.inr J)
  have Pφr:=actual_split_affine_segment_physical φ0 ψ Pφ Pψ r rr
  rw [E r] at Pφr
  have C:centralPrincipalAngles (α r):=by
    intro i
    have J:=Pφr.1 i
    unfold selectedPhysicalChemicalAngle at J
    constructor
    · exact pos_of_mul_pos_right J.1 (by positivity)
    · exact lt_of_mul_lt_mul_left (show 2*Real.pi*α r i<2*Real.pi*(1/2) by linarith [J.2]) (by positivity)
  have Pα:principalAngles (α r):=by
    refine ⟨fun i=>(C i).1,?_⟩
    have J:=Pφr.2
    unfold selectedPhysicalChemicalAngle at J
    rw [←mul_sum] at J
    exact mul_left_cancel₀ (by positivity:2*Real.pi≠0) (J.trans (by ring))
  have G':9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles (α r))<
      selectedGenusThreeShapeSquared (α r):=by
    apply Safe
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hr.2)]
    have J:1-ε/2≤l:=le_max_right _ _
    linarith [hr.1,J]
  obtain ⟨Pα',Cα'⟩:=actual_tripled_normalized_principal (α r) Pα C
  refine ⟨α r,Pα,C,I,Pα',Cα',actual_tripled_normalized_independent _ I,
    actual_tripled_selected_coefficient_competition hκ C Cα' G',?_⟩
  intro m hm
  have V:=Hbad r rr nr m hm
  dsimp only at V
  have T:actualTripledTransverseDet ω κ (selectedPhysicalChemicalAngle (α r))
      (actualTripledLogLower (actualSplitSelectedLog hκ hm (selectedPhysicalChemicalAngle (α r))))
      (actualTripledLogUpper (actualSplitSelectedLog hκ hm (selectedPhysicalChemicalAngle (α r))))≠0:=by
    rw [E r] at V
    exact V
  exact actual_tripled_selected_active_mixed hκ hm ω hω (selectedPhysicalChemicalAngle (α r)) Pφr T

#print axioms actual_tripled_generic_competing_active_source
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
