import AdS4CFT3.M2DunklFiniteFixedCutChannels
import AdS4CFT3.M2DunklFinitePeriodKernels
import AdS4CFT3.M2DunklFinitePlacementTriangle
/-! # One finite linear functional for all three physical trace channels
Multiplying the cubic residual by n+2 removes the triangular averaging
denominator. The resulting functional takes (n+1)(n+2) times the edge
cut minus six copies of every Weyl cut. Its action commutes with an
arbitrary fixed trace polynomial; hence it legitimately acts on the
scalar cut coefficients without separating finite-rank traces. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial TraceCensus
variable {N:ℕ}
def cutFunctional {E:Type*}[AddCommGroup E][Module ℂ E](n:ℕ):(ℕ→ℕ→E)→ₗ[ℂ]E where
  toFun f:=(((n:ℂ)+1)*(n+2)) • f n n-(6:ℂ) • ∑q∈range (n+1),∑k∈range (q+1),f q k
  map_add' f g:=by simp only [Pi.add_apply,Finset.sum_add_distrib,smul_add];abel
  map_smul' a f:=by
    simp only [Pi.smul_apply,←Finset.smul_sum,RingHom.id_apply,smul_sub,smul_smul]
    rw [mul_comm a _,mul_comm a (6:ℂ)]

theorem functional_on_scalars (n:ℕ)(f:ℕ→ℕ→ℂ):
    cutFunctional n f=(((n:ℂ)+1)*(n+2))*f n n-6*cuts n f:=rfl

theorem coefficient_in_trace {E:Type*}[AddCommGroup E][Module ℂ E]
    (n:ℕ)(f:ℕ→ℕ→ℂ)(P:E):cutFunctional n (fun q k=>f q k • P)=cutFunctional n f • P:=by
  change _ • (f n n • P)-_ • (∑q∈range (n+1),∑k∈range (q+1),f q k • P)=_
  simp only [←Finset.sum_smul,smul_smul,functional_on_scalars,cuts,sub_smul]

theorem shell_average_census (c:ℂ)(m:ℕ):
    (∑p:Places (m+2),scalarPlacement N c (front p) (middle p) (back p))=
      triangleSum (m+2) (fun q k=>cutChannels N c m q k):=by
  rw [true_gap_census];unfold triangleSum
  apply Finset.sum_congr rfl;intro q qh
  apply Finset.sum_congr rfl;intro k kh
  have kq:k≤q:=by have a:=mem_range.mp kh;omega
  have qn:q≤m+2:=by have a:=mem_range.mp qh;omega
  change scalarPlacement N c (m+2-q) (q-k) k=cutChannels N c m q k
  rw [actual_cut_shell c m _ _ _ (by omega),Nat.sub_add_cancel kq]

theorem functional_channel_decomposition (c:ℂ)(m n:ℕ):
    cutFunctional n (cutChannels N c m)=
      (cutFunctional n (singleWeight c)) • powerSum N m-
      (c*(1+c)) • (∑s∈range (m+1),(cutFunctional n (pairWeight s)) • pairTrace N m s)+
      c^2 • ∑p:Places m,(cutFunctional n (tripleWeight (back p) (front p))) •
        tripleTrace N m (front p) (back p):=by
  have shape:cutChannels N c m=
    (fun q k=>singleWeight c q k • powerSum N m)-
      (c*(1+c)) • (∑s∈range (m+1),(fun q k=>pairWeight s q k • pairTrace N m s))+
      c^2 • (∑p:Places m,(fun q k=>tripleWeight (back p) (front p) q k • tripleTrace N m (front p) (back p))):=by
    funext q k;simp only [cutChannels,paddedPairs,paddedTriples,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,Finset.sum_apply,scalar_as_constant]
  rw [shape];simp only [map_add,map_sub,map_smul,map_sum,coefficient_in_trace]

theorem measure_normalization (n:ℕ):
    (((n:ℂ)+1)*(n+2))*3*(Fintype.card (Places n):ℂ)⁻¹=6:=by
  have h:=congrArg (fun z:ℕ=>(z:ℂ)) (exact_number_of_placements n)
  push_cast at h;rw [←h];field_simp [places_card_nonzero n];ring

theorem measured_scalar_functional (c:ℂ)(m:ℕ)(P:Wave N)(s:P.IsSymmetric):
    (((m:ℂ)+4) • hierarchyResidual c (m+2) P)=cutFunctional (m+2) (cutChannels N c m)*P:=by
  have raw (n:ℕ)(U:ℕ→ℕ→Wave N):cutFunctional n U=
      C (((n:ℂ)+1)*(n+2))*U n n-C 6*triangleSum n U:=by
    change (((n:ℂ)+1)*(n+2)) • U n n-(6:ℂ) • triangleSum n U=_
    rw [scalar_as_constant,scalar_as_constant]
  rw [exact_nonlinear_multiplier c (m+2) P s,actual_cut_shell c m 0 0 (m+2) (by omega),
    normalizedPlacementScalar,shell_average_census,scalar_as_constant,raw,zero_add]
  let z:ℂ:=((((m+2:ℕ):ℂ)+1)*(((m+2:ℕ):ℂ)+2))
  have base:C ((m:ℂ)+4)*(C ((m+2+1:ℕ):ℂ):Wave N)=C z:=by
    rw [←map_mul];unfold z;congr 1;push_cast;ring
  have unit:C z*(3:Wave N)*C (Fintype.card (Places (m+2)):ℂ)⁻¹=C (6:ℂ):=by
    have e:=congrArg (fun b:ℂ=>(C b:Wave N)) (measure_normalization (m+2))
    simpa only [map_mul,map_ofNat,z] using e
  change _=(C z*cutChannels N c m (m+2) (m+2)-
    C 6*triangleSum (m+2) (cutChannels N c m))*P
  calc
    _=(C z*cutChannels N c m (m+2) (m+2)-
      (C z*3*C (Fintype.card (Places (m+2)):ℂ)⁻¹)*triangleSum (m+2) (cutChannels N c m))*P:=by
        rw [←base];ring
    _=_:=by rw [unit]

#print axioms functional_channel_decomposition
#print axioms measured_scalar_functional
end AdS4CFT3.M2DunklFinite
