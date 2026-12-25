import AdS4CFT3.D4FluxRaritaNormalConjugateEigen

/-! # Inverse reduction of arbitrary smooth TT spherical eigenfields

For a tangent vector-spinor the covariant derivative on the
ambient vector index differs from the ordinary spinor covariant
derivative by the extrinsic term n_a W_i, using the redundant
Parseval tangent frame Pe_i. Its contracted Dirac term is exactly
n_a times the intrinsic Clifford trace. Therefore it vanishes on
a gamma-traceless vector-spinor, and the genuine RS eigen-equation
is the ordinary spinor Dirac equation on EACH ambient vector
component. This is the missing inverse step toward smooth spectral
completeness: a smooth TT eigenmode is not assumed to arise from
a homogeneous polynomial ansatz.

All jet statements below use the actual projected tangent derivative
of an ambient-component field: n_i J_i a=0, with the differentiated
tangency condition n_a J_i a=-W_i. The physical Clifford trace is
the intrinsic one; ambient trace is derived by invertibility of
the normal Clifford. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaOrdinaryComponentReduction
open D4FluxAmbientSphereCliffordSplit D4FluxRaritaNormalConjugateEigen
variable {S:Type*} [AddCommGroup S] [Module ℂ S]

structure TTJet (G:Gamma S) (n:X) where
  w:Axis→S
  J:Axis→Axis→S
  value_tangent:(∑a,n a • w a)=0
  radial_zero:∀a,(∑i,n i • J i a)=0
  diff_tangent:∀i,(∑a,n a • J i a)= -w i
  trace_zero:(∑i,intrinsic G n i (w i))=0

def spinJet {G:Gamma S} {n:X} (d:TTJet G n) (i a:Axis):S:=
  d.J i a+(1/2:ℂ) • intrinsic G n i (d.w a)
def vectorJet {G:Gamma S} {n:X} (d:TTJet G n) (i a:Axis):S:=
  d.J i a+n a • d.w i
def trueJet {G:Gamma S} {n:X} (d:TTJet G n) (i a:Axis):S:=
  vectorJet d i a+(1/2:ℂ) • intrinsic G n i (d.w a)
def ordinaryD {G:Gamma S} {n:X} (d:TTJet G n) (a:Axis):S:=
  ∑i,intrinsic G n i (spinJet d i a)
def raritaD {G:Gamma S} {n:X} (d:TTJet G n) (a:Axis):S:=
  ∑i,intrinsic G n i (trueJet d i a)
def divergence {G:Gamma S} {n:X} (d:TTJet G n):S:=∑i,trueJet d i i

/-- Actual projection of the differentiated ambient vector index. -/
theorem true_vector_projection {G:Gamma S} {n:X} (d:TTJet G n) (i a:Axis):
    vectorJet d i a=d.J i a-n a • (∑j,n j • d.J i j):=by
  rw [vectorJet,d.diff_tangent,smul_neg,sub_neg_eq_add]
theorem TT_connection_difference {G:Gamma S} {n:X} (d:TTJet G n) (a:Axis):
    raritaD d a=ordinaryD d a:=by
  have E (i:Axis):trueJet d i a=spinJet d i a+n a • d.w i:=by
    unfold trueJet vectorJet spinJet;abel
  simp only [raritaD,E,map_add,map_smul,Finset.sum_add_distrib,←Finset.smul_sum,d.trace_zero,
    smul_zero,add_zero,ordinaryD]
theorem ordinary_eigen_of_TT {G:Gamma S} {n:X} (d:TTJet G n) (e:ℂ)
    (H:∀a,raritaD d a=e • d.w a) (a:Axis):ordinaryD d a=e • d.w a:=by
  rw [←TT_connection_difference];exact H a

theorem ambient_trace_zero {G:Gamma S} {n:X} (d:TTJet G n) (H:full G) (hn:unit n):
    (∑i,G i (d.w i))=0:=by
  have E:(∑i,intrinsic G n i (d.w i))=normal G n (∑i,G i (d.w i)):=by
    simp only [intrinsic_apply,←map_sum,tangent_apply,Finset.sum_sub_distrib]
    have Z:(∑i,n i • normal G n (d.w i))=0:=by
      calc
        _=normal G n (∑i,n i • d.w i):=by simp [map_sum,map_smul]
        _=0:=by rw [d.value_tangent,map_zero]
    rw [Z,sub_zero]
  rw [d.trace_zero] at E
  have He:=congrArg (normal G n) E
  rw [map_zero,normal_square G H n hn] at He
  exact He.symm

/-- A genuine TT eigenmode with eigenvalue e supplies the ambient
radial Euler degree -e-7/2, before any integrality has been assumed. -/
def radialJet {G:Gamma S} {n:X} (d:TTJet G n) (p:ℂ) (i a:Axis):S:=
  d.J i a+p • (n i • d.w a)
theorem radial_euler {G:Gamma S} {n:X} (d:TTJet G n) (hn:unit n) (p:ℂ) (a:Axis):
    (∑i,n i • radialJet d p i a)=p • d.w a:=by
  have h:(∑i,n i^2)=1:=hn
  simp only [radialJet,smul_add,Finset.sum_add_distrib,d.radial_zero,zero_add,smul_smul]
  have E (i:Axis):n i*(p*n i)=p*n i^2:=by ring
  simp only [E,←Finset.sum_smul,←Finset.mul_sum,h,mul_one]
theorem ordinary_polar {G:Gamma S} {n:X} (d:TTJet G n) (H:full G) (hn:unit n) (a:Axis):
    ordinaryD d a=normal G n (∑i,G i (d.J i a))-(7/2:ℂ) • d.w a:=by
  have E:(∑i,intrinsic G n i (d.J i a))=normal G n (∑i,G i (d.J i a)):=by
    simp only [intrinsic_apply,←map_sum,tangent_apply,Finset.sum_sub_distrib]
    have Z:(∑i,n i • normal G n (d.J i a))=0:=by
      calc
        _=normal G n (∑i,n i • d.J i a):=by simp [map_sum,map_smul]
        _=0:=by rw [d.radial_zero,map_zero]
    rw [Z,sub_zero]
  simp only [ordinaryD,spinJet,map_add,map_smul,Finset.sum_add_distrib,←Finset.smul_sum,E,
    intrinsic_clifford_trace G H n hn]
  module
theorem radial_dirac {G:Gamma S} {n:X} (d:TTJet G n) (H:full G) (hn:unit n)
    (e:ℂ) (he:∀a,raritaD d a=e • d.w a) (a:Axis):
    (∑i,G i (radialJet d (-e-7/2) i a))=0:=by
  have Q:ordinaryD d a=e • d.w a:=ordinary_eigen_of_TT d e he a
  rw [ordinary_polar d H hn] at Q
  have Z:normal G n (∑i,G i (d.J i a))=(e+7/2) • d.w a:=by
    rw [add_smul,←Q,sub_add_cancel]
  have E:=congrArg (normal G n) Z
  rw [normal_square G H n hn,map_smul] at E
  simp only [radialJet,map_add,map_smul,Finset.sum_add_distrib,←Finset.smul_sum,←normal_apply,E]
  module
end AdS4CFT3.D4FluxRaritaOrdinaryComponentReduction
#print axioms AdS4CFT3.D4FluxRaritaOrdinaryComponentReduction.TT_connection_difference
#print axioms AdS4CFT3.D4FluxRaritaOrdinaryComponentReduction.radial_dirac
