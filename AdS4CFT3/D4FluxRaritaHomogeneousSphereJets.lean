import AdS4CFT3.D4FluxRaritaNormalConjugateEigen

/-! # Any degree of global ambient tangent monogenic vector-spinor
has a genuine intrinsic RS eigen-equation.

At degree p the jet constraints are the ambient Euler relation,
the separate monogenic equation for each vector component, and
the derivative of the tangency identity n·W=0. Differentiating the
latter forces the Clifford trace automatically. The true vector
connection and spin connection then compute -(p+7/2), not just the
p=1 seed. A second-jet lemma below in the companion module supplies
vanishing divergence from integrability, rather than assuming
the mode is transverse by representation theory. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaHomogeneousSphereJets
open D4FluxAmbientSphereCliffordSplit D4FluxRaritaNormalConjugateEigen
variable {S:Type*} [AddCommGroup S] [Module ℂ S]
abbrev Field (S:Type*):=Axis→S
abbrev Jet (S:Type*):=Axis→Axis→S
structure Data (G:Gamma S) (n:X) (p:ℕ) where
  w:Field S
  J:Jet S
  euler:∀a,(∑i,n i • J i a)=(p:ℂ) • w a
  monogenic:∀a,(∑i,G i (J i a))=0
  tangent:(∑a,n a • w a)=0
  tangent_d:∀i,(∑a,n a • J i a)= -w i
theorem gamma_trace {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p):
    (∑i,G i (d.w i))=0:=by
  have H (i:Axis):d.w i= -(∑a,n a • d.J i a):=by rw [d.tangent_d,neg_neg]
  simp only [H,map_neg,map_sum,map_smul,←Finset.sum_neg_distrib] -- expand only the field entries
  rw [Finset.sum_comm]
  simp only [Finset.sum_neg_distrib,←Finset.smul_sum,d.monogenic,smul_zero,Finset.sum_const_zero,neg_zero]
theorem projected_trace {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p):
    (∑i,tangent G n i (d.w i))=0:=by
  simp only [tangent_apply,Finset.sum_sub_distrib,gamma_trace d,zero_sub]
  have H:(∑i,n i • normal G n (d.w i))=normal G n (∑i,n i • d.w i):=by
    simp [map_sum,map_smul]
  rw [H,d.tangent,map_zero,neg_zero]
theorem intrinsic_trace {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p):
    (∑i,intrinsic G n i (d.w i))=0:=by
  simp only [intrinsic_apply,←map_sum,projected_trace d,map_zero]

def vectorJet {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p) (i a:Axis):S:=
  d.J i a-(p:ℂ) • (n i • d.w a)+n a • d.w i
theorem vector_projection {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p) (i a:Axis):
    vectorJet d i a=(d.J i a-n i • (∑j,n j • d.J j a))-
      n a • (∑b,n b • (d.J i b-n i • (∑j,n j • d.J j b))):=by
  simp only [d.euler,vectorJet,smul_sub,Finset.sum_sub_distrib,d.tangent_d]
  have Z:(∑b,n b • (n i • ((p:ℂ) • d.w b)))=n i • ((p:ℂ) • (∑b,n b • d.w b)):=by
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl;intro b _
    simp only [smul_smul]
    congr 1;ring
  rw [Z,d.tangent]
  module

def sphereJet {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p) (i a:Axis):S:=
  vectorJet d i a+(1/2:ℂ) • intrinsic G n i (d.w a)
def sphereD {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p) (a:Axis):S:=
  ∑i,intrinsic G n i (sphereJet d i a)
def sphereDiv {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p):S:=∑i,sphereJet d i i
theorem vectorDirac {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p) (H:full G) (hn:unit n) (a:Axis):
    (∑i,intrinsic G n i (vectorJet d i a))=(-(p:ℂ)) • d.w a:=by
  have first:(∑i,tangent G n i (d.J i a))= -(p:ℂ) • normal G n (d.w a):=by
    simp only [tangent_apply,Finset.sum_sub_distrib,d.monogenic,zero_sub]
    have E:(∑i,n i • normal G n (d.J i a))=normal G n (∑i,n i • d.J i a):=by
      simp [map_sum,map_smul]
    rw [E,d.euler,map_smul,neg_smul]
  have second:(∑i,n i • normal G n (tangent G n i (d.w a)))=0:=by
    calc
      _=normal G n (∑i,n i • tangent G n i (d.w a)):=by simp [map_sum,map_smul]
      _=0:=by rw [tangent_weighted G n hn,map_zero]
  simp only [vectorJet,map_sub,map_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    intrinsic_apply,←map_sum,first,map_smul,normal_square G H n hn,
    ←Finset.smul_sum,projected_trace d,map_zero,smul_zero,add_zero,second,sub_zero]
theorem dirac_eigen {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p) (H:full G) (hn:unit n) (a:Axis):
    sphereD d a=(-((p:ℂ)+7/2)) • d.w a:=by
  simp only [sphereD,sphereJet,map_add,map_smul,Finset.sum_add_distrib,←Finset.smul_sum,
    vectorDirac d H hn,intrinsic_clifford_trace G H n hn]
  module
theorem divergence {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p):
    sphereDiv d=(∑i,d.J i i):=by
  simp only [sphereDiv,sphereJet,vectorJet,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.smul_sum,d.tangent,intrinsic_trace d,smul_zero,sub_zero,add_zero]

def conjugateJet {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p) (i a:Axis):S:=
  tangent G n i (d.w a)+normal G n (vectorJet d i a)+
    (1/2:ℂ) • intrinsic G n i (normal G n (d.w a))
theorem conjugate_parallel {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p) (H:full G) (hn:unit n) (i a:Axis):
    conjugateJet d i a=normal G n (sphereJet d i a):=by
  simp only [conjugateJet,sphereJet,intrinsic_normal G H n hn,map_add,map_smul,
    normal_intrinsic G H n hn]
  module
theorem positive_eigen {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p) (H:full G) (hn:unit n) (a:Axis):
    (∑i,intrinsic G n i (conjugateJet d i a))=((p:ℂ)+7/2) • normal G n (d.w a):=by
  simp only [conjugate_parallel d H hn,gamma_parallel_anticommute G H n hn,
    Finset.sum_neg_distrib,←map_sum]
  change -normal G n (sphereD d a)=_
  rw [dirac_eigen d H hn,map_smul,neg_smul,neg_neg]
theorem positive_divergence {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p) (H:full G) (hn:unit n):
    (∑i,conjugateJet d i i)=normal G n (∑i,d.J i i):=by
  simp only [conjugate_parallel d H hn,←map_sum]
  change normal G n (sphereDiv d)=_
  rw [divergence]
end AdS4CFT3.D4FluxRaritaHomogeneousSphereJets
#print axioms AdS4CFT3.D4FluxRaritaHomogeneousSphereJets.dirac_eigen
#print axioms AdS4CFT3.D4FluxRaritaHomogeneousSphereJets.positive_eigen
