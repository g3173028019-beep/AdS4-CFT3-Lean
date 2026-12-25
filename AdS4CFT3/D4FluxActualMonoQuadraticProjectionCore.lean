import AdS4CFT3.D4FluxActualLinearMonogenicCoordinates

/-! # Actual gamma-trace removal in the ordinary linear-spinor insertion

The true Fock gamma trace and its adjoint insertion on
linear spinor coefficients satisfy trace∘insert=8 id by
the actual Clifford square. Its exact orthogonal projector
onto genuine degree-one monogenic coefficients is therefore
v_i−Γ_i Γ^j v_j/8.

The actual scalar quadrupole first acts by A/5 on these
Cartesian coefficients; then the actual monogenic angular
projection is the trace-removing map. Prove the projected
angular matrix element for every actual monogenic test by
true Fock adjointness and the actual Haar Gram. No physical
interaction beyond the angular insertion is asserted.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualMonoQuadraticProjectionCore
open D4FluxActualLinearMonogenicCoordinates (gammaTrace spinPoly actual_monogenic_iff)
open D4FluxActualSpinQuadraticLinearOverlap (SpinLinear act compress insertion exact_spin_matrix insertion_exact array_smul_right)
open D4FluxActualQuadraticLinearOverlap (Mat symmetric tracefree)
open D4FluxActualRaritaProjectionHermitian (spinPair arrayPair spin_sum_left chiral_adjoint spin_zero_left array_sub_right)
open D4FluxActualCoordinateSpinHaarNorm (physicalPair exact_physical_pair)
open D4FluxEightCliffordChiralRealization (S Ket G gamma square)
open D4FluxChiralRaritaTwoFormRank (Axis)
open D4FluxActualHaarCoordinateGram (area)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

def gammaInsert (c:Bool) (u:S):SpinLinear:=fun i=>G c i u

def traceMap (c:Bool):SpinLinear→ₗ[ℂ]S where
  toFun:=gammaTrace c
  map_add' u v:=by simp [gammaTrace,Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' a v:=by simp [gammaTrace,Pi.smul_apply,map_smul,Finset.smul_sum]

def insertMap (c:Bool):S→ₗ[ℂ]SpinLinear where
  toFun:=gammaInsert c
  map_add' u v:=by funext i;exact map_add (G c i) u v
  map_smul' r v:=by funext i;exact map_smul (G c i) r v

theorem trace_insert (c:Bool) (u:S):gammaTrace c (gammaInsert c u)=(8:ℂ) • u:=by
  unfold gammaTrace gammaInsert
  have E(i:Axis):G (!c) i (G c i u)=u:=by cases c <;>exact square _ _ _
  simp only [E,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  module

theorem trace_adjoint (c:Bool) (v:SpinLinear) (u:S):
    arrayPair v (gammaInsert c u)=spinPair (gammaTrace c v) u:=by
  unfold arrayPair gammaTrace gammaInsert
  rw [spin_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  have H:=chiral_adjoint c i (v i) u
  have E:(gamma (!c)).p i=G (!c) i:=rfl
  have J:(gamma (!c)).m i=G c i:=by cases c <;>rfl
  rw [E,J] at H
  exact H.symm

def monoProject (c:Bool) (v:SpinLinear):SpinLinear:=
  v-(1/8:ℂ) • gammaInsert c (gammaTrace c v)

theorem mono_trace_zero (c:Bool) (v:SpinLinear):gammaTrace c (monoProject c v)=0:=by
  change traceMap c (v-(1/8:ℂ) • gammaInsert c (gammaTrace c v))=0
  rw [map_sub,map_smul]
  change gammaTrace c v-(1/8:ℂ) • gammaTrace c (gammaInsert c (gammaTrace c v))=0
  rw [trace_insert,smul_smul]
  norm_num

theorem mono_fixed (c:Bool) {v:SpinLinear} (h:gammaTrace c v=0):monoProject c v=v:=by
  unfold monoProject
  rw [h,show gammaInsert c (0:S)=0 by funext i;exact map_zero (G c i),smul_zero,sub_zero]

theorem residual_orthogonal (c:Bool) (u v:SpinLinear) (h:gammaTrace c u=0):
    arrayPair u (v-monoProject c v)=0:=by
  rw [monoProject,sub_sub_cancel,array_smul_right,trace_adjoint,h,spin_zero_left,mul_zero]

theorem project_pair (c:Bool) (u v:SpinLinear) (h:gammaTrace c u=0):
    arrayPair u v=arrayPair u (monoProject c v):=by
  have E:=residual_orthogonal c u v h
  rw [array_sub_right,sub_eq_zero] at E
  exact E

def compressedMonogenic (c:Bool) (A:Mat) (v:SpinLinear):SpinLinear:=monoProject c (compress A v)

theorem compressed_monogenic (c:Bool) (A:Mat) (v:SpinLinear):
    gammaTrace c (compressedMonogenic c A v)=0:=mono_trace_zero c (compress A v)

theorem exact_monogenic_insertion (c:Bool) (A:Mat) (hs:symmetric A) (ht:tracefree A)
    (u v:SpinLinear) (h:gammaTrace c u=0):
    insertion A u v=physicalPair u (compressedMonogenic c A v):=by
  rw [insertion_exact A hs ht,exact_physical_pair,exact_physical_pair,compressedMonogenic,
    project_pair c u (compress A v) h]

end D4FluxActualMonoQuadraticProjectionCore
#print axioms AdS4CFT3.D4FluxActualMonoQuadraticProjectionCore.exact_monogenic_insertion
