import AdS4CFT3.D4FluxRaritaPolynomialFieldJets
import AdS4CFT3.D4FluxRaritaActualMonogenicRank
import AdS4CFT3.D4FluxRaritaNormalConjugateEigen

/-! # Genuine ordinary spinor angular modes in the same Fock system

The actual monogenic polynomial coefficients yield the ordinary
intrinsic spin connection on the real sphere. A homogeneous degree-p
spinor with ambient Dirac zero gives ordinary Dirac eigenvalue
-(p+7/2); its differentiated normal Clifford partner gives
+(p+7/2). These are the precise ordinary components appearing in
the inverse TT component reduction; no separate choice of Clifford
representation or conventional spectral table is made. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualOrdinarySphereModes
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaPolynomialFieldJets (Spin G G_full evaluate evaluate_Gamma evaluate_X)
open D4FluxRaritaWeylCliffordAlgebra (D Euler D_apply Euler_apply slash slash_apply)
open D4FluxRaritaPolynomialGrades (mono hom)
open D4FluxAmbientSphereCliffordSplit
open D4FluxRaritaNormalConjugateEigen

def value (n:X) (f:F):Spin:=evaluate n f
def jet (n:X) (f:F) (i:Axis):Spin:=evaluate n (actual.deriv i f)
def projectedJet (n:X) (f:F) (i:Axis):Spin:=
  jet n f i-n i • (∑j,n j • jet n f j)
def spinJet (n:X) (f:F) (i:Axis):Spin:=
  projectedJet n f i+(1/2:ℂ) • intrinsic G n i (value n f)
def angularD (n:X) (f:F):Spin:=∑i,intrinsic G n i (spinJet n f i)
theorem Euler_eval (d:ℂ) (n:X) (f:F) (h:hom actual d f):
    (∑i,n i • jet n f i)=d • value n f:=by
  have E:Euler actual f=d • f:=h
  have H:=congrArg (evaluate n) E
  simpa only [Euler_apply,map_sum,evaluate_X,map_smul,value,jet] using H
theorem Dirac_eval (n:X) (f:F) (h:D actual f=0):
    (∑i,G i (jet n f i))=0:=by
  have E:=congrArg (evaluate n) h
  simpa only [D_apply,map_sum,evaluate_Gamma,map_zero,jet] using E
theorem slash_eval (n:X) (f:F):value n (slash actual f)=normal G n (value n f):=by
  simp only [value,slash_apply,map_sum,evaluate_X,evaluate_Gamma,normal_apply]
theorem projected_radial_zero (n:X) (hn:unit n) (f:F):
    (∑i,n i • projectedJet n f i)=0:=by
  have h:(∑i,n i^2)=1:=hn
  simp only [projectedJet,smul_sub,Finset.sum_sub_distrib,smul_smul,←pow_two,←Finset.sum_smul,h,one_smul,sub_self]
theorem projected_dirac (n:X) (hn:unit n) (f:F) (h:D actual f=0) (d:ℂ) (he:hom actual d f):
    (∑i,intrinsic G n i (projectedJet n f i))= -d • value n f:=by
  have E:(∑i,intrinsic G n i (jet n f i))=
      -normal G n (normal G n (d • value n f)):=by
    simp only [intrinsic_apply,←map_sum,tangent_apply,Finset.sum_sub_distrib,Dirac_eval n f h,zero_sub]
    have Z:(∑i,n i • normal G n (jet n f i))=normal G n (∑i,n i • jet n f i):=by
      simp [map_sum,map_smul]
    rw [Z,Euler_eval d n f he,map_neg]
  have Z:(∑i,n i • intrinsic G n i (d • value n f))=0:=by
    calc
      _=normal G n (∑i,n i • tangent G n i (d • value n f)):=by
        simp [intrinsic_apply,map_sum,map_smul]
      _=0:=by rw [tangent_weighted G n hn,map_zero]
  have Z':(∑i,n i • d • intrinsic G n i (value n f))=0:=by
    simpa only [map_smul] using Z
  simp only [projectedJet,Euler_eval d n f he,map_sub,map_smul,Finset.sum_sub_distrib,E,Z',
    sub_zero,normal_square G G_full n hn,neg_smul]
theorem ordinary_negative (p:ℕ) (n:X) (hn:unit n) (f:F) (h:mono actual (p:ℂ) f):
    angularD n f=(-((p:ℂ)+7/2)) • value n f:=by
  simp only [angularD,spinJet,map_add,map_smul,Finset.sum_add_distrib,←Finset.smul_sum,
    projected_dirac n hn f h.2 (p:ℂ) h.1,intrinsic_clifford_trace G G_full n hn]
  module
/-- Actual derivative of slash x-times-polynomial, projected to Pe_i.
The derivative of the normal Clifford is not dropped. -/
theorem slash_jet (n:X) (f:F) (i:Axis):
    jet n (slash actual f) i=G i (value n f)+normal G n (jet n f i):=by
  simp only [jet,slash_apply,map_sum,actual.dX,actual.dΓ,evaluate_X,evaluate_Gamma,
    normal_apply,value,map_add,Finset.sum_add_distrib]
  have E:(∑j:Axis,evaluate n (if i=j then actual.Γ j f else 0))=G i (evaluate n f):=by
    rw [Finset.sum_eq_single i]
    · simp [evaluate_Gamma]
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  rw [E]
theorem slash_projected (n:X) (f:F) (i:Axis):
    projectedJet n (slash actual f) i=tangent G n i (value n f)+normal G n (projectedJet n f i):=by
  have E:(∑j,n j • jet n (slash actual f) j)=
      normal G n (value n f)+normal G n (∑j,n j • jet n f j):=by
    simp only [slash_jet,smul_add,Finset.sum_add_distrib,←normal_apply]
    congr 1
    simp [map_sum,map_smul]
  rw [projectedJet,slash_jet,E,tangent_apply,projectedJet,map_sub,map_smul,smul_add]
  abel
theorem slash_spin_parallel (n:X) (hn:unit n) (f:F) (i:Axis):
    spinJet n (slash actual f) i=normal G n (spinJet n f i):=by
  simp only [spinJet,slash_projected,slash_eval,intrinsic_normal G G_full n hn,map_add,map_smul,
    normal_intrinsic G G_full n hn]
  module
theorem ordinary_positive (p:ℕ) (n:X) (hn:unit n) (f:F) (h:mono actual (p:ℂ) f):
    angularD n (slash actual f)=((p:ℂ)+7/2) • value n (slash actual f):=by
  simp only [angularD,slash_spin_parallel n hn,gamma_parallel_anticommute G G_full n hn,
    Finset.sum_neg_distrib,←map_sum]
  change -normal G n (angularD n f)=_
  rw [ordinary_negative p n hn f h,map_smul,slash_eval,neg_smul,neg_neg]
end AdS4CFT3.D4FluxActualOrdinarySphereModes
#print axioms AdS4CFT3.D4FluxActualOrdinarySphereModes.ordinary_negative
#print axioms AdS4CFT3.D4FluxActualOrdinarySphereModes.ordinary_positive
