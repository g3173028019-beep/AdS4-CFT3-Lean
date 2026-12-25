import AdS4CFT3.TwistedABJMReciprocalWilsonOccupations
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! # Complete finite Wilson algebra and its microscopic Frobenius pairing
No Bethe enumeration is assumed. Positive windings 0,…,k−1 of the
lower and upper gauge Wilson traces generate all functions on the true
regular reciprocal-pair spectra. Multiplicities are independent Weyl
occupations at both nodes. The occupation idempotents diagonalize the
actual genus-three trace with diagonal coefficients equal to the genuine
microscopic weights. This is a Wilson algebra for this special torus;
it is not the 1d Higgs-branch OPE algebra. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {N k:ℕ}{a b τ ω:ℂ}
def finiteWilsonGenerators (N k:ℕ)(τ a b:ℂ):Set (PairedStates N k τ a b→ℂ):=
  {f|∃m:ℕ,m<k ∧ (f=lowPowerWilson m ∨ f=highPowerWilson m)}
def physicalWilsonAlgebra (N k:ℕ)(τ a b:ℂ):Subalgebra ℂ (PairedStates N k τ a b→ℂ):=
  Algebra.adjoin ℂ (finiteWilsonGenerators N k τ a b)

private theorem reconstruct_single_probe {ι:Type}(A:Subalgebra ℂ (ι→ℂ))(U:ι→Finset ℂ)
    (z:ℂ)(mem:∀m<k,(fun i=>windingSum m (U i))∈A):
    (fun i=>resolvedProbe k z (U i))∈A:=by
  have E:(fun i=>resolvedProbe k z (U i))=
      ((k:ℂ)⁻¹) • (∑m∈range k,(z⁻¹)^m • (fun i=>windingSum m (U i))):=by
    funext i;simp only [resolvedProbe,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  rw [E];apply A.toSubmodule.smul_mem
  exact A.sum_mem (fun m hm=>A.toSubmodule.smul_mem _ (mem m (mem_range.mp hm)))

theorem all_primitive_Wilson_occupations_belong (P:PairedStates N k τ a b):
    primitiveOccupation P∈physicalWilsonAlgebra N k τ a b:=by
  let A:=physicalWilsonAlgebra N k τ a b
  have L(z:ℂ):(fun Q:PairedStates N k τ a b=>resolvedProbe k z Q.val.val.1)∈A:=
    reconstruct_single_probe A _ z (fun m h=>Algebra.subset_adjoin ⟨m,h,Or.inl rfl⟩)
  have U(z:ℂ):(fun Q:PairedStates N k τ a b=>resolvedProbe k z Q.val.val.2)∈A:=
    reconstruct_single_probe A _ z (fun m h=>Algebra.subset_adjoin ⟨m,h,Or.inr rfl⟩)
  have E:primitiveOccupation P=
      (∏z∈P.val.val.1,(fun Q:PairedStates N k τ a b=>resolvedProbe k z Q.val.val.1))*
      (∏z∈P.val.val.2,(fun Q:PairedStates N k τ a b=>resolvedProbe k z Q.val.val.2)):=by
    funext Q;simp only [primitiveOccupation,fundamentalOccupation,Pi.mul_apply,Finset.prod_apply]
  rw [E];exact A.mul_mem (A.prod_mem (fun z _=>L z)) (A.prod_mem (fun z _=>U z))

theorem finite_physical_Wilson_generation (w:IsPrimitiveRoot ω k)(hk:0<k)
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k):
    physicalWilsonAlgebra N k τ a b=⊤:=by
  let E:=occupationEquiv w hk N na nb nt A B
  letI:Fintype (PairedStates N k τ a b):=Fintype.ofEquiv ↥(twoRootLists ω k hk N τ) E.symm
  apply top_unique;intro f _
  have expand:(∑Q:PairedStates N k τ a b,f Q • primitiveOccupation Q)=f:=by
    funext P;simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actual_Wilson_primitive_idempotent hk na nb nt,mul_ite]
  rw [←expand];exact (physicalWilsonAlgebra N k τ a b).sum_mem
    (fun P _=>(physicalWilsonAlgebra N k τ a b).toSubmodule.smul_mem _ (all_primitive_Wilson_occupations_belong P))

theorem exact_Wilson_state_dimension (w:IsPrimitiveRoot ω k)(hk:0<k)
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k):
    Module.finrank ℂ (PairedStates N k τ a b→ℂ)=(k.choose N)^2:=by
  let E:=occupationEquiv w hk N na nb nt A B
  letI:Fintype (PairedStates N k τ a b):=Fintype.ofEquiv ↥(twoRootLists ω k hk N τ) E.symm
  rw [Module.finrank_fintype_fun_eq_card,←Nat.card_eq_fintype_card]
  exact full_paired_regular_vacuum_count w hk N na nb nt A B

def occupationTrace [Fintype (PairedStates N k τ a b)](f:PairedStates N k τ a b→ℂ):ℂ:=
  ∑p:PairedStates N k τ a b,labelledOccupation p*f p

theorem complete_trace_reads_one_orbit [Fintype (PairedStates N k τ a b)](hk:0<k)(na:a≠0)(nb:b≠0)(nt:τ≠0)
    (P:PairedStates N k τ a b)(f:PairedStates N k τ a b→ℂ):
    occupationTrace (primitiveOccupation P*f)=labelledOccupation P*f P:=by
  simp [occupationTrace,Pi.mul_apply,actual_Wilson_primitive_idempotent hk na nb nt,ite_mul,mul_ite]

theorem complete_Wilson_trace_is_microscopic (w:IsPrimitiveRoot ω k)(hk:0<k)
    (na:a≠0)(nb:b≠0)(nt:τ≠0)(A:τ⁻¹≠a^k)(B:τ⁻¹≠b^k)[Fintype (PairedStates N k τ a b)]:
    occupationTrace (fun _:PairedStates N k τ a b=>(1:ℂ))=fullPairedSum w hk N na nb nt A B:=by
  let e:=occupationEquiv w hk N na nb nt A B
  simpa only [occupationTrace,fullPairedSum,mul_one] using (Equiv.sum_comp e.symm labelledOccupation).symm

theorem compact_Wilson_Frobenius_radical [Fintype (PairedStates N k τ a b)](hk:0<k)
    (A:‖a‖=1)(B:‖b‖=1)(T:‖τ‖=1)(f:PairedStates N k τ a b→ℂ):
    (∀g:PairedStates N k τ a b→ℂ,occupationTrace (g*f)=0)↔f=0:=by
  constructor
  · intro H;funext p
    have z:=H (primitiveOccupation p)
    rw [complete_trace_reads_one_orbit hk (compact_fugacity_nonzero A) (compact_fugacity_nonzero B)
      (compact_fugacity_nonzero T)] at z
    obtain ⟨r,h,eq⟩:=genuine_occupation_has_one_phase hk A B T p
    rw [eq] at z;exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.ofReal_ne_zero.mpr h.ne'))
  · rintro rfl g;simp [occupationTrace]

#print axioms finite_physical_Wilson_generation
#print axioms compact_Wilson_Frobenius_radical
end AdS4CFT3.Twisted.CyclicSector
