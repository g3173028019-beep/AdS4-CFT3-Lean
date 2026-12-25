import AdS4CFT3.D4CollectiveMixedTensorMultiplicity

/-! # A gauge-independent trace on the actual polynomial middle states

The trace of an ambient 4×4 matrix is not the trace of the induced
endomorphism of a 3-plane. The induced normal line contributes a:
tr_W(A)=tr(A)−a. For T_i;jk=x_j A_ik−x_k A_ij its contraction is
Σ_i T_i;ji=x_j(tr(A)−a). Taking a homogeneous divergence recovers the
right scalar globally without chart divisions. The identity mode has
trace three, so the quotient map splits, and the kernel is exactly
the traceless internal part of the external doublet. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveMixedTrace
open MvPolynomial
open D4CollectiveSymmetricCore (F P H dotX)
open D4CollectiveDoubleKoszul (x divergence)
open D4CollectiveMixedTensorCore (space Admissible Source represent value condition rowWedge)

def contract (t : D4CollectiveMixedTensorCore.Three) (j : F) := ∑ i, t i j i
def ambient {d : ℕ} (a : Admissible d) : H d :=
  (∑ i, a.1.1 i i)-a.1.2

theorem trace_contracted {d : ℕ} (a : Admissible d) (j : F) :
    contract (represent d a).1 j=x j*(ambient a).1 := by
  change (∑ i, (x j*(a.1.1 i i).1-x i*(a.1.1 i j).1))=_
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  change x j*(∑ i,(a.1.1 i i).1)-dotX (fun i=>(a.1.1 i j).1)=_
  rw [condition,ambient,Submodule.coe_sub,Submodule.coe_sum,mul_sub]

theorem contract_hom {n : ℕ} (t : space n) (j : F) : (contract t.1 j).IsHomogeneous n :=
  (H n).sum_mem fun i _=>t.2.homogeneous i j i

def raw (d : ℕ) (t : space (d+1)) : H d :=
  ⟨divergence (contract t.1),by simpa using D4CollectiveDoubleKoszul.div_hom (contract_hom t)⟩

theorem raw_represent {d : ℕ} (a : Admissible d) :
    raw d (represent d a)=((d:ℂ)+4) • ambient a := by
  apply Subtype.ext
  change divergence (contract (represent d a).1)=((d:ℂ)+4) • (ambient a).1
  have e : contract (represent d a).1=(fun j=>x j*(ambient a).1) := funext (trace_contracted a)
  rw [e,D4CollectiveDoubleKoszul.div_radial _ (ambient a).2,MvPolynomial.smul_eq_C_mul]
  simp only [map_add,map_natCast,map_ofNat]

theorem normal_ne (d : ℕ) : (d:ℂ)+4 ≠ 0 := by exact_mod_cast (by omega : d+4≠0)
def physical (d : ℕ) (t : space (d+1)) : H d := ((d:ℂ)+4)⁻¹ • raw d t

theorem recovers {d : ℕ} (a : Admissible d) : physical d (represent d a)=ambient a := by
  rw [physical,raw_represent,inv_smul_smul₀ (normal_ne d)]

theorem ambient_add {d : ℕ} (a b : Admissible d) : ambient (a+b)=ambient a+ambient b := by
  change (∑ i,(a.1.1 i i+b.1.1 i i))-(a.1.2+b.1.2)=(∑ i,a.1.1 i i)-a.1.2+((∑ i,b.1.1 i i)-b.1.2)
  rw [Finset.sum_add_distrib]; abel

theorem ambient_smul {d : ℕ} (c : ℂ) (a : Admissible d) : ambient (c • a)=c • ambient a := by
  change (∑ i,c • a.1.1 i i)-c • a.1.2=c • ((∑ i,a.1.1 i i)-a.1.2)
  rw [← Finset.smul_sum,smul_sub]

/-- Constructing linearity with the proven surjectivity of the actual
global lift avoids assuming existence of a global tangent frame. -/
def trace (d : ℕ) : space (d+1) →ₗ[ℂ] H d where
  toFun := physical d
  map_add' a b := by
    obtain ⟨r,rfl⟩ := D4CollectiveMixedTensorCore.onto d a
    obtain ⟨s,rfl⟩ := D4CollectiveMixedTensorCore.onto d b
    rw [← map_add,recovers,recovers,recovers,ambient_add]
  map_smul' c a := by
    obtain ⟨r,rfl⟩ := D4CollectiveMixedTensorCore.onto d a
    rw [← map_smul,recovers,recovers,ambient_smul]; rfl

def diagPair {d : ℕ} (p : H d) : Source d :=
  (fun i j=>if i=j then p else 0,p)

theorem diag_compatible {d : ℕ} (p : H d) : diagPair p ∈ Admissible d := by
  apply LinearMap.mem_ker.mpr; funext j; apply Subtype.ext
  change dotX (fun i=>((if i=j then p else 0 : H d) : P))-x j*p.1=0
  classical
  simp [dotX,x,apply_ite,ite_mul,mul_ite]

def diagonal (d : ℕ) (p : H d) : space (d+1) :=
  represent d ⟨diagPair p,diag_compatible p⟩

theorem trace_identity (d : ℕ) (p : H d) : trace d (diagonal d p)=(3:ℂ) • p := by
  change physical d (represent d _) = _
  rw [recovers]
  change (∑ i : Fin 4, (if i=i then p else 0)) -p = _
  have e (i : Fin 4) : (if i=i then p else 0)=p := if_pos rfl
  simp only [e,Fin.sum_univ_four]
  apply Subtype.ext
  change p.1+p.1+p.1+p.1-p.1=(3:ℂ) • p.1
  rw [MvPolynomial.smul_eq_C_mul]; simp only [map_ofNat]; ring

theorem onto (d : ℕ) : Function.Surjective (trace d) := by
  intro p; refine ⟨(3:ℂ)⁻¹ • diagonal d p,?_⟩
  rw [map_smul,trace_identity,inv_smul_smul₀ (by norm_num : (3:ℂ)≠0)]

def traceless (d : ℕ) := Module.finrank ℂ (LinearMap.ker (trace d))

local instance finiteHom (d : ℕ) : Module.Finite ℂ (H d) := Module.finite_of_finrank_pos (by
  rw [D4CollectiveSymmetricMultiplicity.polynomial_rank 3]; exact Nat.choose_pos (by omega))

local instance finiteSpace (d : ℕ) : Module.Finite ℂ (space (d+1)) :=
  Module.Finite.of_surjective (D4CollectiveMixedTensorCore.represent d)
    (D4CollectiveMixedTensorCore.onto d)

theorem split_rank (d : ℕ) :
    (d+3).choose 3+traceless d=D4CollectiveMixedTensorMultiplicity.mult (d+1) := by
  have e := (trace d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto d),finrank_top,D4CollectiveSymmetricMultiplicity.polynomial_rank 3] at e
  exact e

/-- The trace-free branch vanishes at N=2 and first has twenty
components *per external spin weight* at N=3. Here d=N−2. -/
theorem first_traceless : traceless 0=0 ∧ traceless 1=20 ∧ traceless 2=64 ∧ traceless 3=140 := by
  have a := split_rank 0
  have b := split_rank 1
  have c := split_rank 2
  have e := split_rank 3
  rcases D4CollectiveMixedTensorMultiplicity.low_degrees with ⟨v,w,y,z⟩
  norm_num [v,w,y,z,Nat.choose] at a b c e
  omega

end AdS4CFT3.D4CollectiveMixedTrace
#print axioms AdS4CFT3.D4CollectiveMixedTrace.recovers
#print axioms AdS4CFT3.D4CollectiveMixedTrace.first_traceless
