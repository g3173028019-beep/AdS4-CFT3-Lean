import AdS4CFT3.D4FluxHolomorphicLensPacket

/-! # Orthogonally compressing the physical neutral scalar source

The linear operator on an arbitrary, possibly entangled-coefficient
degree-q holomorphic packet is obtained by integrating the *actual*
multiplication operator H_A. Its unnormalized polynomial is
(Tr A+Σ Aᵢⱼ zⱼ∂ᵢ)f. Every test state belongs to the full degree-q
monomial span; equality of all these integrals characterizes one and
only one projected packet by the positive angular Gram matrix. -/
noncomputable section
namespace AdS4CFT3.D4FluxNeutralAngularCompression
open MeasureTheory Gravity ABJM
open scoped ComplexConjugate
open D4FluxNeutralLensDifferential (exponent basisPoly generator withTrace degree_preserved)
open D4FluxNeutralLensSource (source integral_matrix)
open D4FluxNeutralLensToeplitzKernel (neutral integrable)
open D4FluxHolomorphicLensPacket (Level Packet basis packet poly admissible recover exists_integral)
open HarmonicNorm (moment moment_pos lensProbability)
theorem generator_add (M:ColorMatrix 4) (P Q:Coordinates):
    generator M (P+Q)=generator M P+generator M Q := by simp [generator,map_add,mul_add,Finset.sum_add_distrib]
theorem generator_scalar (M:ColorMatrix 4) (c:ℂ) (P:Coordinates):
    generator M (MvPolynomial.C c*P)=MvPolynomial.C c*generator M P := by
  simp only [generator,MvPolynomial.pderiv_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
theorem with_add (M:ColorMatrix 4) (P Q:Coordinates):
    withTrace M (P+Q)=withTrace M P+withTrace M Q := by rw [withTrace,withTrace,withTrace,generator_add,mul_add];ring
theorem with_scalar (M:ColorMatrix 4) (c:ℂ) (P:Coordinates):
    withTrace M (MvPolynomial.C c*P)=MvPolynomial.C c*withTrace M P := by rw [withTrace,withTrace,generator_scalar];ring
theorem with_sum {I:Type*} (M:ColorMatrix 4) (S:Finset I) (f:I→Coordinates):
    withTrace M (∑i∈S,f i)=∑i∈S,withTrace M (f i) := by
  classical
  induction S using Finset.induction with
  | empty=>simp [withTrace,generator]
  | insert i s n ih=>rw [Finset.sum_insert n,Finset.sum_insert n,with_add,ih]
theorem integrated {k q:ℕ} [NeZero k] (K:k∣q) (M:ColorMatrix 4) (a b:Level q):
    Integrable (fun x=>source k M x*basis K a x*conj (basis K b x)) (lensProbability k) := by
  have E (x:Lens k):source k M x*basis K a x*conj (basis K b x)=
      ∑u:D4FluxNeutralLensSource.Pair,M u.1 u.2*(neutral k u.1 u.2 x*basis K a x*conj (basis K b x)):=by
    simp only [source,Finset.sum_mul];apply Finset.sum_congr rfl;intro _ _;ring
  simp_rw [E];apply integrable_finsetSum;intro u _
  exact (integrable a.val b.val (admissible K a) (admissible K b) u.1 u.2).const_mul _
theorem packet_expansion {k q:ℕ} [NeZero k] (K:k∣q) (M:ColorMatrix 4) (u:Packet q) (b:Level q) (x:Lens k):
    source k M x*packet K u x*conj (basis K b x)=
      ∑a,u a*(source k M x*basis K a x*conj (basis K b x)) := by
  simp only [packet,Finset.mul_sum,Finset.sum_mul];apply Finset.sum_congr rfl;intro _ _;ring
theorem all_integrable {k q:ℕ} [NeZero k] (K:k∣q) (M:ColorMatrix 4) (u:Packet q) (b:Level q):
    Integrable (fun x=>source k M x*packet K u x*conj (basis K b x)) (lensProbability k) := by
  simp_rw [packet_expansion];apply integrable_finsetSum;intro a _;exact (integrated K M a b).const_mul _
theorem coefficient {k q:ℕ} [NeZero k] (K:k∣q) (M:ColorMatrix 4) (u:Packet q) (b:Level q):
    ((q:ℂ)+4)*(∫x,source k M x*packet K u x*conj (basis K b x) ∂lensProbability k)=
       (withTrace M (poly u)).coeff (exponent b.val)*(moment b.val:ℂ) := by
  simp_rw [packet_expansion];rw [integral_finsetSum _ (fun a _=>(integrated K M a b).const_mul _),Finset.mul_sum]
  simp only [integral_const_mul,poly,with_sum,with_scalar,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro a _;rw [mul_left_comm,mul_assoc]
  congr 1
  simpa only [b.property,basis] using integral_matrix M a.val b.val (admissible K a) (admissible K b)
def output {q:ℕ} (M:ColorMatrix 4) (u:Packet q):Packet q:=
  fun b=>(withTrace M (poly u)).coeff (exponent b.val)/((q:ℂ)+4)
theorem nonzero (q:ℕ):((q:ℂ)+4)≠0:=by exact_mod_cast (show (q:ℕ)+4≠0 by omega)
theorem weak {k q:ℕ} [NeZero k] (K:k∣q) (M:ColorMatrix 4) (u:Packet q) (b:Level q):
    (∫x,source k M x*packet K u x*conj (basis K b x) ∂lensProbability k)=
    (∫x,packet K (output M u) x*conj (basis K b x) ∂lensProbability k) := by
  rw [recover];apply mul_left_cancel₀ (nonzero q)
  rw [coefficient,output];field_simp [nonzero q]
theorem response {k q:ℕ} [NeZero k] (K:k∣q) (M:ColorMatrix 4) (u v:Packet q):
    (∀b:Level q,(∫x,source k M x*packet K u x*conj (basis K b x) ∂lensProbability k)=
         (∫x,packet K v x*conj (basis K b x) ∂lensProbability k)) ↔ v=output M u := by
  constructor
  · intro H;funext b;apply mul_right_cancel₀ (show (moment b.val:ℂ)≠0 by exact_mod_cast (moment_pos b.val).ne')
    rw [←recover K v b,←recover K (output M u) b,←H b];exact weak K M u b
  · rintro rfl b;exact weak K M u b
theorem test {k q:ℕ} [NeZero k] (K:k∣q) (F:Lens k→ℂ)
    (I:∀a:Level q, Integrable (fun x=>F x*conj (basis K a x)) (lensProbability k)) (v:Packet q):
    (∫x,F x*conj (packet K v x) ∂lensProbability k)=
       ∑a,conj (v a)*(∫x,F x*conj (basis K a x) ∂lensProbability k) := by
  have E (x:Lens k):F x*conj (packet K v x)=∑a,conj (v a)*(F x*conj (basis K a x)):=by
    simp only [packet,map_sum,map_mul,Finset.mul_sum];apply Finset.sum_congr rfl;intro _ _;ring
  simp_rw [E];rw [integral_finsetSum _ (fun a _=>(I a).const_mul _)];simp only [integral_const_mul]
theorem all_tests {k q:ℕ} [NeZero k] (K:k∣q) (M:ColorMatrix 4) (u v:Packet q):
    (∫x,source k M x*packet K u x*conj (packet K v x) ∂lensProbability k)=
      (∫x,packet K (output M u) x*conj (packet K v x) ∂lensProbability k) := by
  rw [test K (fun x=>source k M x*packet K u x) (all_integrable K M u) v,test K (packet K (output M u)) _ v]
  · apply Finset.sum_congr rfl;intro a _;rw [weak K M u a]
  · intro b;simp_rw [packet,Finset.sum_mul,mul_assoc];apply integrable_finsetSum;intro a _
    exact (exists_integral K a b).const_mul _
end AdS4CFT3.D4FluxNeutralAngularCompression
#print axioms AdS4CFT3.D4FluxNeutralAngularCompression.all_tests
#print axioms AdS4CFT3.D4FluxNeutralAngularCompression.response
