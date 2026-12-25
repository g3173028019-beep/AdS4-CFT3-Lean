import AdS4CFT3.TwistedABJMActualTripledAntipodalDetProduct
import AdS4CFT3.TwistedABJMActualTripledPairedSplitAngles

/-! # Actual physical paired-split three-sheet transverse activation

For every physical balanced base with angles (a,a,π-a,π-a),
0<a<π, gravity's genuine mixed triple-sheet fugacities are
exactly the repeated antipodal pair specialization. Join the
true all-rank transverse determinant identity to the
original active base vacuum and actual quotient roots.
Hence this one-parameter physical subfamily has active
transverse blocks in its original mixed lift at all ranks.
No analogous assertion is made for generic split angles.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal
variable {m κ:ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem actual_paired_tripled_transverse_det (ω:ℂ)(hω:IsPrimitiveRoot ω 3)(a:ℝ)
    (z:CoeffPoint m)(V:ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity (actualPairedBaseAngles a)) z)
    (x y:Fin m→ℂ)(X:quotientPoint 3 x=lowerTuple z)(Y:quotientPoint 3 y=upperTuple z):
    transverseProduct (d:=3) ω κ (actualPhysicalAngleFugacity (actualTripledMixedAngles (actualPairedBaseAngles a))) x y=
      (3:ℂ)^(4*m)*(originalJacobian κ 1 (actualPhysicalAngleFugacity (actualPairedBaseAngles a)) (lowerTuple z) (upperTuple z)).det^2:=by
  let b:=actualPairedMixedB a
  have hb:b≠0:=Complex.exp_ne_zero _
  have P:powered 3 (pairedFugacity b)=actualPhysicalAngleFugacity (actualPairedBaseAngles a):=
    actual_paired_tripled_powered_fugacity a
  have nx:∀i,x i≠0:=fun i H=>V.1.2.2.1.1 i (by
    have E:=congrFun X i
    change x i^3=lowerTuple z i at E
    rw [H,zero_pow (by decide)] at E
    exact E.symm)
  have ny:∀j,y j≠0:=fun j H=>V.1.2.2.1.2.1 j (by
    have E:=congrFun Y j
    change y j^3=upperTuple z j at E
    rw [H,zero_pow (by decide)] at E
    exact E.symm)
  have R:∀i j,regular (powered 3 (pairedFugacity b)) ((y j/x i)^3):=by
    intro i j
    rw [div_pow,P,show y j^3=upperTuple z j from congrFun Y j,show x i^3=lowerTuple z i from congrFun X i]
    exact V.1.2.2.1.2.2 i j
  have S:solutions κ 1 (powered 3 (pairedFugacity b)) (quotientPoint 3 x) (quotientPoint 3 y):=by
    rw [P,X,Y]
    exact V.1.2.2.2
  rw [actual_paired_tripled_fugacity]
  have E:=actual_paired_on_shell_transverse_product hω hb κ x y nx ny R S
  rw [Fintype.card_fin,P,X,Y] at E
  exact E

theorem actual_paired_tripled_transverse_nonzero (ω:ℂ)(hω:IsPrimitiveRoot ω 3)(a:ℝ)
    (z:CoeffPoint m)(V:ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity (actualPairedBaseAngles a)) z)
    (x y:Fin m→ℂ)(X:quotientPoint 3 x=lowerTuple z)(Y:quotientPoint 3 y=upperTuple z):
    transverseProduct (d:=3) ω κ (actualPhysicalAngleFugacity (actualTripledMixedAngles (actualPairedBaseAngles a))) x y≠0:=by
  rw [actual_paired_tripled_transverse_det ω hω a z V x y X Y]
  have D:(originalJacobian κ 1 (actualPhysicalAngleFugacity (actualPairedBaseAngles a)) (lowerTuple z) (upperTuple z)).det≠0:=by
    intro H
    apply V.2
    simp [handleElement,H]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ D)

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_paired_tripled_transverse_det
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_paired_tripled_transverse_nonzero
