import AdS4CFT3.D4FluxNeutralLensSource

/-! # All degree-q holomorphic functions in the ABJM lens KK space

A packet has one complex coefficient for each four-component
occupation row of total degree q. When k|q these are coordinates
on *all* ABJM invariant homogeneous polynomials of that level, not
just on the two highest-polarization variables. The actual lens
Gram form recovers each coefficient from an angular integral, giving
a nondegenerate pairing for the later weak projection theorem. -/
noncomputable section
namespace AdS4CFT3.D4FluxHolomorphicLensPacket
open Gravity ABJM MeasureTheory
open scoped ComplexConjugate
open HarmonicNorm (Row weight moment moment_pos lensMon lensMon_mk lensMon_measurable lensProbability probability_overlap)
open D4FluxNeutralLensToeplitzKernel (bounded)
open D4FluxNeutralLensDifferential (basisPoly exponent exponent_injective coordinate_degree)
abbrev Level (q:ℕ):={a:Row//weight a=q}
def boundedIndex {q:ℕ} (a:Level q) (i:Fin 4):Fin (q+1):=⟨a.val i,by
  have H:a.val i≤weight a.val:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  rw [a.property] at H;omega⟩
noncomputable instance levelFinite (q:ℕ):Fintype (Level q):=Fintype.ofInjective boundedIndex (by
  intro a b eq;apply Subtype.ext;funext i;exact congrArg Fin.val (congrFun eq i))
abbrev Packet (q:ℕ):=Level q→ℂ
def poly {q:ℕ} (u:Packet q):Coordinates:=∑a:Level q,MvPolynomial.C (u a)*basisPoly a.val
def coeffs {k q:ℕ} (P:homogeneousInvariants k q):Packet q:=fun a=>P.val.coeff (exponent a.val)
theorem basis_homogeneous {q:ℕ} (a:Level q): (basisPoly a.val).IsHomogeneous q :=
  MvPolynomial.isHomogeneous_monomial _ ((coordinate_degree _).trans a.property)
theorem homogeneous {q:ℕ} (u:Packet q):(poly u).IsHomogeneous q := by
  change (∑a:Level q,_)∈MvPolynomial.homogeneousSubmodule (Fin 4) ℂ q
  apply Submodule.sum_mem;intro a _
  rw [←MvPolynomial.smul_eq_C_mul]
  exact (MvPolynomial.homogeneousSubmodule (Fin 4) ℂ q).smul_mem (u a) (basis_homogeneous a)
def invariant {k q:ℕ} [NeZero k] (K:k∣q) (u:Packet q):homogeneousInvariants k q:=
  ⟨poly u,by rw [homogeneousInvariants_eq,if_pos K];exact homogeneous u⟩
theorem coefficient {q:ℕ} (u:Packet q) (b:Level q):(poly u).coeff (exponent b.val)=u b := by
  classical
  rw [poly,MvPolynomial.coeff_sum,Finset.sum_eq_single b]
  · simp [basisPoly,MvPolynomial.coeff_monomial]
  · intro a _ ne
    have n:exponent a.val≠exponent b.val:=fun e=>ne (Subtype.ext (exponent_injective e))
    simp [basisPoly,MvPolynomial.coeff_monomial,n,Ne.symm n]
  · simp
theorem homogeneous_support {q:ℕ} {P:Coordinates} (H:P.IsHomogeneous q) (e:Fin 4→₀ℕ) (V:P.coeff e≠0):
    weight (fun i=>e i)=q := by
  have E:e.degree=q:=by rw [Finsupp.degree_eq_weight_one];exact H V
  have F:exponent (fun i=>e i)=e:=by ext i;rfl
  rw [←coordinate_degree,F];exact E
theorem complete {k q:ℕ} [NeZero k] (K:k∣q) (P:homogeneousInvariants k q):
    invariant K (coeffs P)=P := by
  classical
  apply Subtype.ext;apply MvPolynomial.ext;intro e
  let row:Row:=fun i=>e i
  have R:exponent row=e:=by ext i;rfl
  by_cases Q:weight row=q
  · let a:Level q:=⟨row,Q⟩
    change (poly (coeffs P)).coeff e=P.val.coeff e
    rw [←R];exact coefficient (coeffs P) a
  · have N (p:Coordinates) (h:p.IsHomogeneous q):p.coeff e=0:=by
      by_contra hz;exact Q (homogeneous_support h e hz)
    exact (N _ (homogeneous _)).trans (N _ P.property.1).symm
def dictionary {k q:ℕ} [NeZero k] (K:k∣q):Packet q≃homogeneousInvariants k q where
  toFun:=invariant K
  invFun:=coeffs
  left_inv u:=funext (coefficient u)
  right_inv:=complete K
theorem admissible {k q:ℕ} (K:k∣q) (a:Level q):k∣weight a.val:=a.property.symm ▸ K
def basis {k q:ℕ} [NeZero k] (K:k∣q) (a:Level q):Lens k→ℂ:=lensMon a.val (admissible K a)
def packet {k q:ℕ} [NeZero k] (K:k∣q) (u:Packet q) (x:Lens k):ℂ:=∑a,u a*basis K a x
theorem restriction {k q:ℕ} [NeZero k] (K:k∣q) (u:Packet q):ABJM.lensRestriction k q (invariant K u)=packet K u := by
  funext x;induction x using Quotient.inductionOn with | _ s=>
    change MvPolynomial.aeval (fun i=>s.val i) (poly u)=_
    simp only [poly,map_sum,map_mul,MvPolynomial.aeval_C,packet,basis,lensMon_mk]
    apply Finset.sum_congr rfl;intro a _
    change u a*MvPolynomial.eval (fun i=>s.val i) (basisPoly a.val)=_
    simp only [basisPoly,MvPolynomial.eval_monomial,one_mul,HarmonicNorm.mon,Finsupp.prod_fintype (exponent a.val) (fun i n=>s.val i^n) (fun _=>pow_zero _)]
    rfl
theorem exists_integral {k q:ℕ} [NeZero k] (K:k∣q) (a b:Level q):
    Integrable (fun x=>basis K a x*conj (basis K b x)) (lensProbability k) := by
  apply (integrable_const (1:ℝ)).mono'
  · exact ((lensMon_measurable _ _).mul (Complex.continuous_conj.measurable.comp (lensMon_measurable _ _))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro x
    rw [norm_mul,Complex.norm_conj];exact mul_le_one₀ (bounded _ _ _) (norm_nonneg _) (bounded _ _ _)
theorem recover {k q:ℕ} [NeZero k] (K:k∣q) (u:Packet q) (b:Level q):
    (∫x,packet K u x*conj (basis K b x) ∂lensProbability k)=u b*(moment b.val:ℂ) := by
  classical
  simp_rw [packet,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun a _=>(exists_integral K a b).const_mul _)]
  simp only [integral_const_mul,basis,probability_overlap]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ ne;simp [show a.val≠b.val from fun e=>ne (Subtype.ext e)]
  · simp
end AdS4CFT3.D4FluxHolomorphicLensPacket
#print axioms AdS4CFT3.D4FluxHolomorphicLensPacket.dictionary
#print axioms AdS4CFT3.D4FluxHolomorphicLensPacket.recover
