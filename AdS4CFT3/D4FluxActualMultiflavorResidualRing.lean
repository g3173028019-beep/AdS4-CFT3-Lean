import AdS4CFT3.D4FluxActualSingleFlavorPhysicalSelection

/-! # Actual four-flavor residual GNO polynomial ring

At arbitrary finite rank and positive level k, the independent
residual phases select the *total* four-flavor row degree on each
individual brane. Unlike the preceding one-flavor sector, each
allowed row need not have k-divisible degree in any one flavor.
This is precisely the mixed Veronese lattice of the physical
classical Cartan ring. The statement is about actual Cartesian
polynomials and evaluation on all configurations, including
mixed, repeated and zero eigenvalue strata. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualMultiflavorResidualRing
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent permuteSlots)
open D4FluxActualSingleFlavorPhysicalSelection
  (Slot ResidualInvariant factor scale scale_coeff scale_eval scale_factor_one)
abbrev Row:=Fin 4→ℕ
def row {N:ℕ} (d:ActualExponent N) (i:Fin N):Row:=fun a=>d (i,a)
def weight (r:Row):ℕ:=∑a:Fin 4,r a
def allowed {N:ℕ} (k:ℕ) (d:ActualExponent N):Prop:=∀i:Fin N,k∣weight (row d i)
def rowPhase {N:ℕ} (g:Fin N→ℂ) (d:ActualExponent N):ℂ:=∏i:Fin N,g i^weight (row d i)
theorem phase_factor {N:ℕ} (g:Fin N→ℂ) (d:ActualExponent N):
    factor (fun ia=>g ia.1) d=rowPhase g d:=by
  simp [factor,rowPhase,Fintype.prod_prod_type,weight,row,Finset.prod_pow_eq_pow_sum]
theorem row_selection {N k:ℕ} [NeZero k] (p:Polys N):
    ResidualInvariant k p ↔ ∀d∈p.support,allowed k d :=by
  constructor
  · intro h d hd i
    let t:ℂ:=Complex.exp (2*Real.pi*Complex.I/k)
    have T:IsPrimitiveRoot t k:=Complex.isPrimitiveRoot_exp k (NeZero.ne k)
    let g:Fin N→ℂ:=fun j=>if j=i then t else 1
    have G:∀j,g j^k=1:=by intro j;by_cases H:j=i <;> simp [g,H,T.pow_eq_one]
    have E:=scale_factor_one (h g G) hd
    rw [phase_factor,rowPhase,Finset.prod_eq_single i] at E
    · simp only [g,ite_true] at E
      exact T.dvd_of_pow_eq_one _ E
    · intro j _ ne;simp [g,ne]
    · simp
  · intro H g hg x
    have E:scale (fun ia=>g ia.1) p=p:=by
      ext d
      rw [scale_coeff,phase_factor]
      by_cases Z:p.coeff d=0
      · simp [Z]
      · have Q:rowPhase g d=1:=by
          unfold rowPhase
          apply Finset.prod_eq_one;intro i _
          obtain ⟨m,hm⟩:=H d (mem_support_iff.mpr Z) i
          rw [hm,pow_mul,hg]
          simp
        rw [Q,one_mul]
    rw [←scale_eval, E]
def WeylInvariant {N:ℕ} (p:Polys N):Prop:=
  ∀π:Equiv.Perm (Fin N),rename (permuteSlots π) p=p
theorem weyl_eval_test {N:ℕ} (p:Polys N):
    WeylInvariant p ↔
      ∀π:Equiv.Perm (Fin N),∀x:Slot N→ℂ,eval (x∘permuteSlots π) p=eval x p:=by
  constructor
  · intro H π x
    exact (eval_rename ..).symm.trans (congrArg (eval x) (H π))
  · intro H π
    exact MvPolynomial.funext (fun x=>(eval_rename ..).trans (H π x))
def physicalRing (N k:ℕ):Subalgebra ℂ (Polys N) where
  carrier:={p | ResidualInvariant k p ∧ WeylInvariant p}
  algebraMap_mem' c:=by
    constructor <;> simp [ResidualInvariant,WeylInvariant]
  add_mem':=by
    intro f g hf hg
    refine ⟨?_,?_⟩
    · intro t ht x;simp [map_add,hf.1 t ht x,hg.1 t ht x]
    · intro π;simp [map_add,hf.2 π,hg.2 π]
  mul_mem':=by
    intro f g hf hg
    refine ⟨?_,?_⟩
    · intro t ht x;simp [map_mul,hf.1 t ht x,hg.1 t ht x]
    · intro π;simp [map_mul,hf.2 π,hg.2 π]
theorem physical_test {N k:ℕ} [NeZero k] (p:Polys N):
    p∈physicalRing N k↔(∀d∈p.support,allowed k d) ∧ WeylInvariant p:=by
  change (ResidualInvariant k p ∧ WeylInvariant p)↔_
  rw [row_selection]
/-- The physical invariant ring includes mixed independent-brane
    magnetic dressings, with all four fields on each row retained. -/
def rowExponent {N:ℕ} (i:Fin N) (r:Row):ActualExponent N:=
  ∑a:Fin 4,Finsupp.single (i,a) (r a)
theorem rowExponent_entry {N:ℕ} (i j:Fin N) (r:Row) (a:Fin 4):
    rowExponent i r (j,a)=if i=j then r a else 0:=by
  classical
  simp only [rowExponent,Finset.sum_apply',Finsupp.single_apply,Prod.mk.injEq]
  by_cases H:i=j
  · subst j;simp
  · simp [H,Ne.symm H]
def rowMonomial {N:ℕ} (i:Fin N) (r:Row):Polys N:=monomial (rowExponent i r) 1
theorem rowMonomial_cartan {N:ℕ} (i:Fin N) (r:Row) (v:Slot N→ℂ):
    eval v (rowMonomial i r)=∏a:Fin 4,(v (i,a))^r a:=by
  rw [rowMonomial,rowExponent,monomial_sum_index,C_1,one_mul,map_prod]
  simp only [←X_pow_eq_monomial,map_pow,eval_X]
def trace {N:ℕ} (r:Row):Polys N:=∑i:Fin N,rowMonomial i r
theorem trace_value {N:ℕ} (r:Row) (v:Slot N→ℂ):
    eval v (trace r)=∑i:Fin N,∏a:Fin 4,(v (i,a))^r a:=by
  simp [trace,map_sum,rowMonomial_cartan]
theorem trace_physical {N k:ℕ} (r:Row) (hr:k∣weight r):
    trace (N:=N) r∈physicalRing N k:=by
  constructor
  · intro g hg v
    rw [trace_value,trace_value]
    apply Finset.sum_congr rfl;intro i _
    simp_rw [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    have H:g i^weight r=1:=by
      obtain ⟨m,hm⟩:=hr;rw [hm,pow_mul,hg,one_pow]
    rw [weight] at H
    rw [H,one_mul]
  · apply (weyl_eval_test _).mpr
    intro π v
    rw [trace_value,trace_value]
    exact Equiv.sum_comp π (fun i=>∏a:Fin 4,v (i,a)^r a)
end AdS4CFT3.D4FluxActualMultiflavorResidualRing
#print axioms AdS4CFT3.D4FluxActualMultiflavorResidualRing.physical_test
#print axioms AdS4CFT3.D4FluxActualMultiflavorResidualRing.trace_physical
