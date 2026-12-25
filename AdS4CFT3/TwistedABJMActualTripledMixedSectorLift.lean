import AdS4CFT3.TwistedABJMActualSplitAllRankPositiveOrbit
import AdS4CFT3.TwistedABJMCyclicRegularQuotient

/-! # Genuine mixed three-sheet physical sources and actual all-rank lifts

For any positive balanced four-angle base φ, place the first
two angles one positive turn above before dividing all four
angles by three:
  θ₀,₁=(φ₀,₁+2π)/3, θ₂,₃=φ₂,₃/3.
Then θ is itself strictly positive balanced within (0,π),
and the actual chemical fugacity cubes are exactly those
of φ, not a conjectured continuum coefficient transformation.

At k=3κ,N=3m, every actual base active solution at κ, m
and τ=1 produces a true original regular Weyl-distinct
three-sheet vacuum at θ. Its physical relative holonomies
include a whole primitive cube-root orbit for each base pair.
Their rotated real parts sum to zero, so neither all-positive
nor all-negative coherent arc is possible. This places the
lift in the genuine mixed/wall sector, without yet claiming
its two transverse Jacobian determinants are nonzero.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {m κ:ℕ}

def actualTripledMixedAngles(φ:Fin 4→ℝ):Fin 4→ℝ:=
  fun a=>(φ a+(if a.val<2 then 2*Real.pi else 0))/3

theorem actual_tripled_mixed_angles_physical(φ:Fin 4→ℝ)
    (P:∀a,0<φ a∧φ a<Real.pi)(Bal:∑a:Fin 4,φ a=2*Real.pi):
    (∀a,0<actualTripledMixedAngles φ a∧actualTripledMixedAngles φ a<Real.pi)∧
      ∑a:Fin 4,actualTripledMixedAngles φ a=2*Real.pi:=by
  constructor
  · intro i
    have H:=P i
    unfold actualTripledMixedAngles
    split_ifs <;>constructor <;>linarith [Real.pi_pos,H.1,H.2]
  · rw [Fin.sum_univ_four] at Bal ⊢
    change (φ 0+2*Real.pi)/3+(φ 1+2*Real.pi)/3+(φ 2+0)/3+(φ 3+0)/3=2*Real.pi
    linarith

theorem actual_tripled_mixed_powered_fugacities(φ:Fin 4→ℝ):
    powered 3 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))=actualPhysicalAngleFugacity φ:=by
  funext i
  unfold powered actualPhysicalAngleFugacity actualTripledMixedAngles
  rw [←Complex.exp_natCast_mul]
  norm_num only [Nat.cast_ofNat]
  split_ifs with h
  · have A:(3:ℂ)*(I*((φ i+2*Real.pi)/3:ℝ))=I*(φ i:ℂ)+(2:ℂ)*(Real.pi:ℂ)*I:=by
      push_cast;ring
    rw [A,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  · congr 1
    push_cast;ring

def actualTripledMixedPoint(ω:ℂ)(x y:Fin m→ℂ):CoeffPoint (m*3):=
  joinTuples ((spread (d:=3) ω x)∘finProdFinEquiv.symm)
    ((spread (d:=3) ω y)∘finProdFinEquiv.symm)

theorem actual_tripled_mixed_no_coherent_arc(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(i0:Fin m)
    (x y:Fin m→ℂ)(nx:∀i,x i≠0)(ny:∀j,y j≠0){δ a b:ℝ}(A:a≤Real.pi/2)(B:b≤Real.pi/2):
    ¬actualForwardPointArc δ a b (actualTripledMixedPoint ω x y)∧
      ¬actualReversePointArc δ a b (actualTripledMixedPoint ω x y):=by
  let z:=actualTripledMixedPoint ω x y
  let i:=finProdFinEquiv (i0,(0:Fin 3))
  let j(s:Fin 3):Fin (m*3):=finProdFinEquiv (i0,s)
  have W(s:Fin 3):upperTuple z (j s)/lowerTuple z i=ω^s.val*(y i0/x i0):=by
    change sheet ω ((finProdFinEquiv.symm (j s)).2) (y ((finProdFinEquiv.symm (j s)).1))/
      sheet ω ((finProdFinEquiv.symm i).2) (x ((finProdFinEquiv.symm i).1))=_
    unfold i j
    simp only [Equiv.symm_apply_apply,sheet,Fin.val_zero,pow_zero,one_mul]
    ring
  have S:(∑s:Fin 3,actualRotatedRatio δ (upperTuple z (j s)/lowerTuple z i))=0:=by
    simp_rw [W,actualRotatedRatio]
    have Q(s:Fin 3):Complex.exp (-I*(δ:ℂ))*(ω^s.val*(y i0/x i0))=
      ω^s.val*(Complex.exp (-I*(δ:ℂ))*(y i0/x i0)):=by ring
    simp_rw [Q]
    rw [←sum_mul,Fin.sum_univ_eq_sum_range (fun s:ℕ=>ω^s) 3,hω.geom_sum_eq_zero (by decide),zero_mul]
  have R(s:Fin 3):upperTuple z (j s)/lowerTuple z i≠0:=by
    rw [W]
    exact mul_ne_zero (pow_ne_zero _ (hω.ne_zero (by decide))) (div_ne_zero (ny _) (nx _))
  have Sre:=congrArg Complex.re S
  rw [Complex.re_sum,Complex.zero_re] at Sre
  constructor
  · intro F
    have T(s:Fin 3):0<(actualRotatedRatio δ (upperTuple z (j s)/lowerTuple z i)).re:=
      actual_forward_ratio_positive_real (R s) A B (F i (j s))
    have H:=sum_pos (s:=univ) (fun s _=>T s) ⟨0,mem_univ _⟩
    linarith
  · intro F
    have T(s:Fin 3):(actualRotatedRatio δ (upperTuple z (j s)/lowerTuple z i)).re<0:=
      actual_reverse_ratio_negative_real (R s) A B (F i (j s))
    have H:=sum_neg (s:=univ) (fun s _=>T s) ⟨0,mem_univ _⟩
    linarith

theorem actual_tripled_mixed_regular_lift(ω:ℂ)(hω:IsPrimitiveRoot ω 3)
    (φ:Fin 4→ℝ)(z:CoeffPoint m)
    (V:ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) z):
    ∃x y:Fin m→ℂ,quotientPoint 3 x=lowerTuple z∧quotientPoint 3 y=upperTuple z∧
      OriginalRegularVacuum (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
        (actualTripledMixedPoint ω x y):=by
  let Y:=actualPhysicalAngleFugacity (actualTripledMixedAngles φ)
  have E:powered 3 Y=actualPhysicalAngleFugacity φ:=actual_tripled_mixed_powered_fugacities φ
  have Q:solutions κ 1 (powered 3 Y) (lowerTuple z) (upperTuple z):=by rw [E];exact V.1.2.2.2
  obtain ⟨x,y,X,Z,S⟩:=lift_all_reduced_vacua hω (by decide) κ 1 Y (lowerTuple z) (upperTuple z) Q
  have nx:∀i,x i≠0:=fun i H=>V.1.2.2.1.1 i (by
    have A:=congrFun X i
    change x i^3=lowerTuple z i at A
    rw [H,zero_pow (by decide)] at A
    exact A.symm)
  have ny:∀j,y j≠0:=fun j H=>V.1.2.2.1.2.1 j (by
    have A:=congrFun Z j
    change y j^3=upperTuple z j at A
    rw [H,zero_pow (by decide)] at A
    exact A.symm)
  have B:distinctRegularSolution κ 1 (powered 3 Y) (quotientPoint 3 x) (quotientPoint 3 y):=by
    rw [E,X,Z]
    exact ⟨V.1.2.2.2,V.1.2.2.1,V.1.1,V.1.2.1⟩
  obtain ⟨So,Reg,Dx,Dy⟩:=(exact_torus_and_Weyl_sectors hω (by decide) κ 1 Y x y nx ny).mpr B
  refine ⟨x,y,X,Z,?_⟩
  let f:Fin (m*3)≃Fin m×Fin 3:=finProdFinEquiv.symm
  change (Function.Injective ((spread (d:=3) ω x)∘f)∧Function.Injective ((spread (d:=3) ω y)∘f)∧
    configurationRegular Y ((spread (d:=3) ω x)∘f) ((spread (d:=3) ω y)∘f)∧
    solutions (3*κ) 1 Y ((spread (d:=3) ω x)∘f) ((spread (d:=3) ω y)∘f))
  exact ⟨Dx.comp f.injective,Dy.comp f.injective,
    ⟨fun i=>Reg.1 (f i),fun j=>Reg.2.1 (f j),fun i j=>Reg.2.2 (f i) (f j)⟩,
    independent_Bethe_relabel So f f⟩

theorem actual_tripled_mixed_all_rank_regular_exists (ω:ℂ)(hω:IsPrimitiveRoot ω 3)(hκ:0<κ)(hm:0<m)
    (φ:Fin 4→ℝ)(P:∀a,0<φ a∧φ a<Real.pi)(Bal:∑a:Fin 4,φ a=2*Real.pi):
    ∃w:CoeffPoint m,
      actualSplitCartanStrip φ w∧ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) (actualExpCartanLogPoint w)∧
      ∃x y:Fin m→ℂ,
        quotientPoint 3 x=lowerTuple (actualExpCartanLogPoint w)∧
        quotientPoint 3 y=upperTuple (actualExpCartanLogPoint w)∧
        OriginalRegularVacuum (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
          (actualTripledMixedPoint ω x y)∧
        ¬actualForwardPointArc (actualSplitAngleCenter (actualTripledMixedAngles φ)) (actualSplitLowerAngle (actualTripledMixedAngles φ))
          (actualSplitUpperAngle (actualTripledMixedAngles φ)) (actualTripledMixedPoint ω x y)∧
        ¬actualReversePointArc (actualSplitAngleCenter (actualTripledMixedAngles φ)) (actualSplitLowerAngle (actualTripledMixedAngles φ))
          (actualSplitUpperAngle (actualTripledMixedAngles φ)) (actualTripledMixedPoint ω x y):=by
  obtain ⟨w,S,L,V,G,Uni⟩:=actual_split_all_rank_positive_triangular_orbit hκ hm φ P Bal
  obtain ⟨x,y,X,Y,R⟩:=actual_tripled_mixed_regular_lift ω hω φ _ V
  refine ⟨w,S,V,x,y,X,Y,R,?_⟩
  have nx:∀i,x i≠0:=fun i H=>V.1.2.2.1.1 i (by
    have A:=congrFun X i
    change x i^3=lowerTuple (actualExpCartanLogPoint w) i at A
    rw [H,zero_pow (by decide)] at A
    exact A.symm)
  have ny:∀j,y j≠0:=fun j H=>V.1.2.2.1.2.1 j (by
    have A:=congrFun Y j
    change y j^3=upperTuple (actualExpCartanLogPoint w) j at A
    rw [H,zero_pow (by decide)] at A
    exact A.symm)
  obtain ⟨P',B'⟩:=actual_tripled_mixed_angles_physical φ P Bal
  have Par:=(actual_split_centered_parameters (actualTripledMixedAngles φ) P' B').1
  exact actual_tripled_mixed_no_coherent_arc ω hω ⟨0,hm⟩ x y nx ny Par.2.1 Par.2.2.2

#print axioms actual_tripled_mixed_all_rank_regular_exists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
