import AdS4CFT3.D4FluxActualMonoQuadraticHaarProjection
import AdS4CFT3.D4FluxActualQuadraticHaarNorm

/-! # Quadrupole times a true normal Killing polarization

In the positive degree-zero ordinary angular branch a
constant opposite-Weyl spinor is multiplied by the true
unit normal. Its same-output Weyl Cartesian linear
coefficients are Γ_i η. A symmetric tracefree quadratic
scalar insertion has projected degree-one coefficients
   Σ_j A_ij Γ_j η /5.
The symmetric Clifford anticommutator and tracefreeness
imply their actual gamma trace vanishes, so the whole
degree-one scalar compression lands in the genuine negative
monogenic angular layer. There is no component back in the
normal Killing linear subspace. This is a genuine
ordinary angular inter-branch coupling, not full Yukawa or
SCFT OPE.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualQuadrupoleNormalMonogenicCoupling
open D4FluxActualMonoQuadraticProjectionCore (gammaInsert traceMap monoProject mono_fixed compressedMonogenic trace_adjoint)
open D4FluxActualSpinQuadraticLinearOverlap (SpinLinear act compress insertion exact_spin_matrix)
open D4FluxActualQuadraticLinearOverlap (Mat trace symmetric tracefree quad)
open D4FluxActualLinearMonogenicCoordinates (actual_monogenic_iff gammaTrace spinPoly)
open D4FluxActualRaritaProjectionHermitian (spinPair arrayPair spin_zero_right)
open D4FluxActualFockRealCliffordCombination (spin_smul_right)
open D4FluxEightCliffordChiralRealization (S G mixed)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxActualHaarCoordinateGram (area)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

theorem trace_act_expanded (c:Bool) (A:Mat) (η:S):
    gammaTrace c (act A (gammaInsert c η))=
      ∑i:Axis,∑j:Axis,A i j • G (!c) i (G c j η):=by
  simp only [gammaTrace,act,gammaInsert,map_sum,map_smul]

theorem trace_act_swap (c:Bool) (A:Mat) (h:symmetric A) (η:S):
    gammaTrace c (act A (gammaInsert c η))=
      ∑i:Axis,∑j:Axis,A i j • G (!c) j (G c i η):=by
  rw [trace_act_expanded,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h j i]

theorem mixed_clifford (c:Bool) (i j:Axis) (η:S):
    G (!c) i (G c j η)+G (!c) j (G c i η)=if i=j then (2:ℂ) • η else 0:=by
  cases c
  · exact mixed true i j η
  · exact mixed false i j η

theorem trace_act_symmetric (c:Bool) (A:Mat) (h:symmetric A) (η:S):
    gammaTrace c (act A (gammaInsert c η))=trace A • η:=by
  let z:=gammaTrace c (act A (gammaInsert c η))
  have E:z+z=(2:ℂ) • (trace A • η):=by
    change gammaTrace c (act A (gammaInsert c η))+gammaTrace c (act A (gammaInsert c η))=_
    conv_lhs=>lhs;rw [trace_act_expanded]
    conv_lhs=>rhs;rw [trace_act_swap c A h η]
    rw [←Finset.sum_add_distrib]
    simp only [←Finset.sum_add_distrib,←smul_add,mixed_clifford]
    calc
      _=∑i:Axis,A i i • ((2:ℂ) • η):=by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ J;simp [Ne.symm J]
        · simp
      _=trace A • ((2:ℂ) • η):=by rw [trace,Finset.sum_smul]
      _=_:=by rw [smul_comm]
  have Z:(2:ℂ) • (z-trace A • η)=0:=by
    rw [smul_sub,two_smul,E,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp Z).resolve_left (by norm_num))

theorem tracefree_act (c:Bool) (A:Mat) (hs:symmetric A) (ht:tracefree A) (η:S):
    gammaTrace c (act A (gammaInsert c η))=0:=by
  rw [trace_act_symmetric c A hs η,ht,zero_smul]

theorem tracefree_compress (c:Bool) (A:Mat) (hs:symmetric A) (ht:tracefree A) (η:S):
    gammaTrace c (compress A (gammaInsert c η))=0:=by
  change traceMap c ((1/5:ℂ) • act A (gammaInsert c η))=0
  rw [map_smul]
  change (1/5:ℂ) • gammaTrace c (act A (gammaInsert c η))=0
  rw [tracefree_act c A hs ht,smul_zero]

theorem exact_normal_to_mono (c:Bool) (A:Mat) (hs:symmetric A) (ht:tracefree A) (η:S):
    compressedMonogenic c A (gammaInsert c η)=compress A (gammaInsert c η):=
  mono_fixed c (tracefree_compress c A hs ht η)

theorem normal_normal_zero (c:Bool) (A:Mat) (hs:symmetric A) (ht:tracefree A) (η ζ:S):
    insertion A (gammaInsert c η) (gammaInsert c ζ)=0:=by
  rw [exact_spin_matrix A hs ht]
  -- The verified adjoint relation is oriented with gamma insertion on the right.
  have E:arrayPair (gammaInsert c η) (act A (gammaInsert c ζ))=0:=by
    have Q:=trace_adjoint c (act A (gammaInsert c ζ)) η
    rw [tracefree_act c A hs ht, D4FluxActualRaritaProjectionHermitian.spin_zero_left] at Q
    have T:=D4FluxActualRaritaProjectionHermitian.array_swap (act A (gammaInsert c ζ)) (gammaInsert c η)
    rw [Q,star_zero] at T
    exact T.symm
  rw [E,mul_zero]

end D4FluxActualQuadrupoleNormalMonogenicCoupling
#print axioms AdS4CFT3.D4FluxActualQuadrupoleNormalMonogenicCoupling.exact_normal_to_mono
#print axioms AdS4CFT3.D4FluxActualQuadrupoleNormalMonogenicCoupling.normal_normal_zero
