import AdS4CFT3.D4FluxActualSpinQuadraticLinearOverlap
import AdS4CFT3.D4FluxActualRaritaHaarProjectionNorm

/-! # Actual lowest transverse RS quadrupole angular compression

A true lowest vector-spinor field has skew ambient coefficient
tensor t_ij, physical vector component Σ_j t_ij x_j. Scalar
quadrupole insertion acts by A/5 on the polynomial Cartesian
slot, not the spinor or external vector slot. Compress back
to the actual skew-linear vector family by skew symmetrization:
    S_A(t)_ij = (1/10)(Σ_l A_jl t_il − Σ_l A_il t_jl).
Against any skew test the skew symmetrization does not change
the true angular matrix element; this uses the actual
Cartesian fourth moment and real physical RS norm.
The already checked genuine transverse Fock gamma-trace
projector then gives the true rank-160 transverse angular
compression P_RS S_A. This is not the full 11D cubic vertex.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualRaritaQuadrupoleAngularProjection
open D4FluxActualSpinQuadraticLinearOverlap (act insertion exact_spin_matrix)
open D4FluxActualQuadraticLinearOverlap (Mat quad symmetric tracefree)
open D4FluxActualRaritaHaarProjectionNorm (field fieldPair expandedPair field_pair expand_skew physical_projection_hermitian)
open D4FluxActualKillingSpinorRaritaProjection (TwoSpin Transverse projected projected_mem projected_fixed)
open D4FluxActualRaritaProjectionHermitian (spinPair arrayPair spin_sub_right)
open D4FluxActualFockRealCliffordCombination (spin_smul_right)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxChiralRaritaTwoFormRank (Axis Pair expand expand_smul)
open D4FluxEightCliffordChiralRealization (S Ket)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

def rowAction (A:Mat) (u:TwoSpin) (i j:Axis):S:=act A (expand u i) j

def skewAction (A:Mat) (u:TwoSpin):TwoSpin:=fun a=>
  (1/2:ℂ) • (rowAction A u a.1.1 a.1.2-rowAction A u a.1.2 a.1.1)

theorem expand_skewAction (A:Mat) (u:TwoSpin) (i j:Axis):
    expand (skewAction A u) i j=
      (1/2:ℂ) • (rowAction A u i j-rowAction A u j i):=by
  rcases lt_trichotomy i j with H|rfl|H
  · simp [expand,H,skewAction]
  · simp [expand,skewAction]
  · rw [expand]
    simp only [not_lt_of_ge H.le,if_false,H,if_true,skewAction,←smul_neg,neg_sub,dite_false,dite_true]

def actedPair (A:Mat) (t u:TwoSpin):ℂ:=
  ∑i:Axis,∑j:Axis,spinPair (expand t i j) (rowAction A u i j)

theorem reversed_pair (A:Mat) (t u:TwoSpin):
    (∑i:Axis,∑j:Axis,spinPair (expand t i j) (rowAction A u j i))= -actedPair A t u:=by
  unfold actedPair
  rw [Finset.sum_comm]
  simp only [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [expand_skew t i j]
  simp [spinPair,Pi.neg_apply,inner_neg_left,Finset.sum_neg_distrib]

theorem skewAction_pair (A:Mat) (t u:TwoSpin):
    expandedPair t (skewAction A u)=actedPair A t u:=by
  unfold expandedPair
  simp only [expand_skewAction,spin_smul_right,spin_sub_right]
  calc
    _=(1/2:ℂ)*(actedPair A t u-
          ∑i:Axis,∑j:Axis,spinPair (expand t i j) (rowAction A u j i)):=by
      unfold actedPair
      simp only [Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
    _=_:=by rw [reversed_pair];ring

def rsInsertion (A:Mat) (t u:TwoSpin):ℂ:=
  ∑i:Axis,∑s:Ket,pair (field t i s) (quad A*field u i s)

theorem insertion_angular_pair (A:Mat) (hs:symmetric A) (ht:tracefree A) (t u:TwoSpin):
    rsInsertion A t u=area/40*actedPair A t u:=by
  have E:rsInsertion A t u=∑i:Axis,insertion A (expand t i) (expand u i):=rfl
  rw [E]
  simp only [exact_spin_matrix A hs ht,arrayPair,actedPair,rowAction,Finset.mul_sum]

def compressedSkew (A:Mat) (u:TwoSpin):TwoSpin:=(1/5:ℂ) • skewAction A u

theorem expanded_smul_right (a:ℂ) (t u:TwoSpin):expandedPair t (a • u)=a*expandedPair t u:=by
  simp only [expandedPair,expand_smul,spin_smul_right,Finset.mul_sum]

theorem exact_skew_compression (A:Mat) (hs:symmetric A) (ht:tracefree A) (t u:TwoSpin):
    rsInsertion A t u=fieldPair t (compressedSkew A u):=by
  rw [insertion_angular_pair A hs ht,field_pair,compressedSkew,expanded_smul_right,skewAction_pair]
  ring

def compressedRS (c:Bool) (A:Mat) (u:TwoSpin):TwoSpin:=
  projected c (compressedSkew A u)
theorem compressedRS_mem (c:Bool) (A:Mat) (u:TwoSpin):compressedRS c A u∈Transverse c:=
  projected_mem c _

theorem exact_transverse_insertion (c:Bool) (A:Mat) (hs:symmetric A) (ht:tracefree A)
    (t u:TwoSpin) (h:t∈Transverse c):
    rsInsertion A t u=fieldPair t (compressedRS c A u):=by
  rw [exact_skew_compression A hs ht,compressedRS,←physical_projection_hermitian,projected_fixed c h]

end D4FluxActualRaritaQuadrupoleAngularProjection
#print axioms AdS4CFT3.D4FluxActualRaritaQuadrupoleAngularProjection.exact_transverse_insertion
