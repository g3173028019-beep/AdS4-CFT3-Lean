import AdS4CFT3.TwistedABJMActualTripledMixedHandleRatio
import AdS4CFT3.TwistedABJMActualTripledPairedSplitAngles
import AdS4CFT3.TwistedABJMActualTripledAntipodalDetProduct

/-! # Unconditional actual mixed active families at arbitrarily large rank

At physical positive balanced base split (a,a,π−a,π−a),
the transformed original three-sheet source is literal
antipodal paired fugacity. Both genuine nonzero character
Jacobian matrices are diagonal similar to the neutral one;
therefore the original transverse product is EXACTLY
3^(4m) D_base². The true base active Bethe saddle exists
at every m,κ>0, its literal genus-three handle is positive.
Our exact handle quotient and the true mixed sector lift
then yield an actual rank-3m,level-3κ active mixed/wall
candidate with H_lift=H_base³>0, not merely a formal regular
root or a conditional Fourier determinant. This is an
infinite-rank genuine competing sector with exact physical
extensive normalization. It does not establish its
large-N coefficient or domination.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal
variable {m κ:ℕ}

attribute [local irreducible] originalJacobian Matrix.det transverseProduct in
theorem actual_tripled_paired_transverse_exact (ω:ℂ)(hω:IsPrimitiveRoot ω 3)(a:ℝ)
    (z:CoeffPoint m)(V:ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity (actualPairedBaseAngles a)) z)
    (x y:Fin m→ℂ)(X:quotientPoint 3 x=lowerTuple z)(Y:quotientPoint 3 y=upperTuple z):
    actualTripledTransverseDet ω κ (actualPairedBaseAngles a) x y=
      (3:ℂ)^(4*m)*(actualTripledBaseJacobian κ (actualPairedBaseAngles a) z)^2:=by
  let b:=actualPairedMixedB a
  let φ:=actualPairedBaseAngles a
  have hb:b≠0:=Complex.exp_ne_zero _
  have C:powered 3 (pairedFugacity b)=actualPhysicalAngleFugacity φ:=actual_paired_tripled_powered_fugacity a
  have nx:∀i,x i≠0:=fun i Q=>V.1.2.2.1.1 i (by
    have H:=congrFun X i;change x i^3=lowerTuple z i at H;rw [Q,zero_pow (by decide)] at H;exact H.symm)
  have ny:∀j,y j≠0:=fun j Q=>V.1.2.2.1.2.1 j (by
    have H:=congrFun Y j;change y j^3=upperTuple z j at H;rw [Q,zero_pow (by decide)] at H;exact H.symm)
  have R:∀i j,regular (powered 3 (pairedFugacity b)) ((y j/x i)^3):=by
    intro i j
    rw [C,div_pow,show y j^3=upperTuple z j from congrFun Y j,show x i^3=lowerTuple z i from congrFun X i]
    exact V.1.2.2.1.2.2 i j
  have S:solutions κ 1 (powered 3 (pairedFugacity b)) (quotientPoint 3 x) (quotientPoint 3 y):=by
    rw [C,X,Y];exact V.1.2.2.2
  unfold actualTripledTransverseDet actualTripledBaseJacobian
  rw [actual_paired_tripled_fugacity]
  have E:=actual_paired_on_shell_transverse_product hω hb κ x y nx ny R S
  rw [C,X,Y] at E
  let d0:DecidableEq (Fin m⊕Fin m):=
    @instDecidableEqSum (Fin m) (Fin m) (fun a b=>Classical.propDecidable (a=b)) (fun a b=>Classical.propDecidable (a=b))
  let d1:DecidableEq (Fin m⊕Fin m):=
    @instDecidableEqSum (Fin m) (Fin m) (instDecidableEqFin m) (instDecidableEqFin m)
  let Q(d:DecidableEq (Fin m⊕Fin m)):Prop:=
    transverseProduct (d:=3) ω κ (pairedFugacity b) x y=(3:ℂ)^(4*m)*
      (@Matrix.det (Fin m⊕Fin m) d _ ℂ _ (originalJacobian κ 1 (actualPhysicalAngleFugacity φ) (lowerTuple z) (upperTuple z)))^2
  have H:Q d0:=by simpa only [Fintype.card_fin] using E
  exact (congrArg Q (Subsingleton.elim d0 d1)).mp H

theorem actual_tripled_paired_all_rank_active_mixed (ω:ℂ)(hω:IsPrimitiveRoot ω 3)(hκ:0<κ)(hm:0<m)
    (a:ℝ)(A:0<a)(B:a<Real.pi):
    let φ:=actualPairedBaseAngles a
    let θ:=actualTripledMixedAngles φ
    ∃w:CoeffPoint m,
      actualSplitCartanStrip φ w∧ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) (actualExpCartanLogPoint w)∧
      ∃x y:Fin m→ℂ,
        quotientPoint 3 x=lowerTuple (actualExpCartanLogPoint w)∧
        quotientPoint 3 y=upperTuple (actualExpCartanLogPoint w)∧
        ActiveOriginalVacuum (3*κ) 1 (actualPhysicalAngleFugacity θ) (actualTripledMixedPoint ω x y)∧
        ¬actualForwardPointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ)
          (actualSplitUpperAngle θ) (actualTripledMixedPoint ω x y)∧
        ¬actualReversePointArc (actualSplitAngleCenter θ) (actualSplitLowerAngle θ)
          (actualSplitUpperAngle θ) (actualTripledMixedPoint ω x y)∧
        ∃p:ℝ,0<p∧
          handleElement κ 1 (actualPhysicalAngleFugacity φ) (lowerTuple (actualExpCartanLogPoint w))
            (upperTuple (actualExpCartanLogPoint w))=(p:ℂ)∧
          handleElement (3*κ) 1 (actualPhysicalAngleFugacity θ)
            (lowerTuple (actualTripledMixedPoint ω x y)) (upperTuple (actualTripledMixedPoint ω x y))=(p^3:ℝ):=by
  dsimp only
  let φ:=actualPairedBaseAngles a
  let θ:=actualTripledMixedAngles φ
  obtain ⟨P,Bal⟩:=actual_paired_base_physical a A B
  obtain ⟨w,S,L,V,⟨p,hp,H⟩,Uni⟩:=actual_split_all_rank_positive_triangular_orbit hκ hm φ P Bal
  let z:=actualExpCartanLogPoint w
  obtain ⟨x,y,X,Y,R⟩:=actual_tripled_mixed_regular_lift ω hω φ z V
  have T:=actual_tripled_paired_transverse_exact ω hω a z V x y X Y
  have D:actualTripledBaseJacobian κ φ z≠0:=actual_tripled_base_det_nonzero φ z V
  have nz:actualTripledTransverseDet ω κ φ x y≠0:=by
    rw [T]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ D)
  have V':ActiveOriginalVacuum (3*κ) 1 (actualPhysicalAngleFugacity θ) (actualTripledMixedPoint ω x y):=
    ⟨R,(actual_tripled_mixed_handle_nonzero_iff ω hω φ z V x y X Y).mpr nz⟩
  have nx:∀i,x i≠0:=fun i Q=>V.1.2.2.1.1 i (by
    have J:=congrFun X i;change x i^3=lowerTuple z i at J;rw [Q,zero_pow (by decide)] at J;exact J.symm)
  have ny:∀j,y j≠0:=fun j Q=>V.1.2.2.1.2.1 j (by
    have J:=congrFun Y j;change y j^3=upperTuple z j at J;rw [Q,zero_pow (by decide)] at J;exact J.symm)
  obtain ⟨P',B'⟩:=actual_tripled_mixed_angles_physical φ P Bal
  have Par:=(actual_split_centered_parameters θ P' B').1
  obtain ⟨NF,NR⟩:=actual_tripled_mixed_no_coherent_arc ω hω ⟨0,hm⟩ x y nx ny Par.2.1 Par.2.2.2
  refine ⟨w,S,V,x,y,X,Y,V',NF,NR,p,hp,H,?_⟩
  rw [actual_tripled_mixed_exact_handle_ratio ω hω φ z V x y X Y,T]
  rw [div_self (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ D)),one_pow,mul_one,H]
  push_cast
  rfl

#print axioms actual_tripled_paired_all_rank_active_mixed
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
