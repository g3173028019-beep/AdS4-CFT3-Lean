import AdS4CFT3.D4FluxGlobalRaritaLinearSphereEigen

/-! # Both signs of the actual lowest transverse spin-3/2 eigenvalue

The two ambient chirality realizations are identified on the sphere
by the invertible normal Clifford γ(n). It is parallel for the
intrinsic spin connection: dγ(n) along Pe_i is γ(Pe_i) and the
commutator with ½γ(n)γ(Pe_i) cancels this derivative. It anticommutes
with the intrinsic Dirac matrices. Consequently the normal-Clifford
image of the opposite chirality seed is a genuine positive eigenmode
of eigenvalue +9/2 (same sign convention as the -9/2 linear seed).
The divergence and Clifford trace remain zero. The derivative of the
normal Clifford is retained; simply changing a table sign would not
give this assertion. -/

noncomputable section
namespace AdS4CFT3.D4FluxRaritaNormalConjugateEigen
open D4FluxAmbientSphereCliffordSplit D4FluxGlobalRaritaLinearSphereEigen
variable {S:Type*} [AddCommGroup S] [Module ℂ S]
theorem normal_intrinsic (G:Gamma S) (H:full G) (n:X) (hn:unit n) (i:Axis) (x:S):
    normal G n (intrinsic G n i x)=tangent G n i x:=by
  rw [intrinsic_apply,normal_square G H n hn]
theorem intrinsic_normal (G:Gamma S) (H:full G) (n:X) (hn:unit n) (i:Axis) (x:S):
    intrinsic G n i (normal G n x)= -tangent G n i x:=by
  rw [intrinsic_apply,eq_neg_iff_add_eq_zero.mpr (tangent_normal_anticommute G H n hn i x),
    map_neg,normal_square G H n hn]
theorem gamma_parallel_anticommute (G:Gamma S) (H:full G) (n:X) (hn:unit n)
    (i:Axis) (x:S):intrinsic G n i (normal G n x)= -normal G n (intrinsic G n i x):=by
  rw [intrinsic_normal G H n hn,normal_intrinsic G H n hn]
def transformed (G:Gamma S) (T:TwoForm S) (n:X) (a:Axis):S:=
  normal G n (W T n a)
/-- Product rule on the ambient vector derivative, then the same
intrinsic spin connection as in the original differential operator. -/
def actualTransformedJet (G:Gamma S) (T:TwoForm S) (n:X) (i a:Axis):S:=
  tangent G n i (W T n a)+normal G n (vectorJet T n i a)+
    (1/2:ℂ) • intrinsic G n i (transformed G T n a)
theorem parallel (G:Gamma S) (H:full G) (T:TwoForm S) (n:X) (hn:unit n) (i a:Axis):
    actualTransformedJet G T n i a=normal G n (sphereJet G T n i a):=by
  simp only [actualTransformedJet,transformed,intrinsic_normal G H n hn,sphereJet,
    map_add,map_smul,normal_intrinsic G H n hn]
  module
theorem transformed_trace (G:Gamma S) (H:full G) (T:TwoForm S)
    (hT:skew T) (hC:columnTrace G T) (n:X) (hn:unit n):
    (∑i,intrinsic G n i (transformed G T n i))=0:=by
  simp only [transformed,gamma_parallel_anticommute G H n hn,Finset.sum_neg_distrib,
    ←map_sum,intrinsic_trace G T hT hC,map_zero,neg_zero]
theorem transformed_tangent (G:Gamma S) (T:TwoForm S) (hT:skew T) (n:X):
    (∑i,n i • transformed G T n i)=0:=by
  simp only [transformed,←map_smul,←map_sum,W_tangent T hT,map_zero]
theorem transformed_divergence (G:Gamma S) (H:full G) (T:TwoForm S)
    (hT:skew T) (hC:columnTrace G T) (n:X) (hn:unit n):
    (∑i,actualTransformedJet G T n i i)=0:=by
  simp only [parallel G H T n hn,←map_sum]
  change normal G n (sphereDiv G T n)=0
  rw [transverse G T hT hC,map_zero]
theorem transformed_eigen (G:Gamma S) (H:full G) (T:TwoForm S)
    (hT:skew T) (hC:columnTrace G T) (n:X) (hn:unit n) (a:Axis):
    (∑i,intrinsic G n i (actualTransformedJet G T n i a))=(9/2:ℂ) • transformed G T n a:=by
  simp only [parallel G H T n hn,gamma_parallel_anticommute G H n hn,
    Finset.sum_neg_distrib,←map_sum]
  change -normal G n (sphereD G T n a)=_
  rw [actual_eigen G H T hT hC n hn,map_smul,transformed]
  module
theorem nonzero_iff (G:Gamma S) (H:full G) (T:TwoForm S) (n:X) (hn:unit n) (a:Axis):
    transformed G T n a=0 ↔W T n a=0:=by
  constructor
  · intro h
    have z:=congrArg (normal G n) h
    simp only [transformed,normal_square G H n hn,map_zero] at z
    exact z
  · intro h;simp [transformed,h]
theorem genuine_positive (G:Gamma S) (H:full G) (T:TwoForm S)
    (hT:skew T) (hC:columnTrace G T) (n:X) (hn:unit n):
    (∑i,n i • transformed G T n i)=0 ∧
    (∑i,intrinsic G n i (transformed G T n i))=0 ∧
    (∑i,actualTransformedJet G T n i i)=0 ∧
    ∀a,(∑i,intrinsic G n i (actualTransformedJet G T n i a))=
       (9/2:ℂ) • transformed G T n a:=
  ⟨transformed_tangent G T hT n,transformed_trace G H T hT hC n hn,
    transformed_divergence G H T hT hC n hn,transformed_eigen G H T hT hC n hn⟩
end AdS4CFT3.D4FluxRaritaNormalConjugateEigen
#print axioms AdS4CFT3.D4FluxRaritaNormalConjugateEigen.genuine_positive
