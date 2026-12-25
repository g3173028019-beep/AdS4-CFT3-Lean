import AdS4CFT3.D4FluxActualMultiflavorResidualRing

/-! # The actual signed N=2 ABJM chiral diagonal Cartan action

In the N=2 complex structure the four holomorphic
variables are A₁,A₂,B₁,B₂. They are not the four same-Hopf
Y fields: the B coordinates have opposite baryonic weight.
The residual independent Z_k action is (g A,g⁻¹ B) on
each genuine diagonal color row. Coefficient support is
exactly signed divisibility k | (#A−#B) on every row;
the proof tests the actual primitive root action.
This is the classical diagonal protected branch with the
standard chiral/GNO dictionary as input, not the full
interacting non-diagonal quantum chiral ring. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralSignedRowSelection
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualSingleFlavorPhysicalSelection
  (Slot factor scale scale_eval scale_coeff scale_factor_one)
open D4FluxActualMultiflavorResidualRing (Row row weight WeylInvariant)
def countA (r:Row):ℕ:=r 0+r 1
def countB (r:Row):ℕ:=r 2+r 3
def signedWeight (r:Row):ℤ:=(countA r:ℤ)-(countB r:ℤ)
def signedScale (g:ℂ) (a:Fin 4):ℂ:=if a.val<2 then g else g⁻¹
def signedAllowed {N:ℕ} (k:ℕ) (d:ActualExponent N):Prop:=
  ∀i:Fin N,(k:ℤ)∣signedWeight (row d i)
def signedInvariant {N:ℕ} (k:ℕ) (p:Polys N):Prop:=
  ∀g:Fin N→ℂ,(∀i,g i^k=1)→∀x:Slot N→ℂ,
    eval (fun ia=>signedScale (g ia.1) ia.2*x ia) p=eval x p
theorem weight_split (r:Row):weight r=countA r+countB r:=by
  rw [weight,Fin.sum_univ_four,countA,countB];omega
theorem signed_add (r s:Row):signedWeight (r+s)=signedWeight r+signedWeight s:=by
  simp [signedWeight,countA,countB,Nat.cast_add]
  ring
theorem signed_zero:signedWeight (0:Row)=0:=by simp [signedWeight,countA,countB]
theorem nonzero_phase {k:ℕ} [NeZero k] {g:ℂ} (h:g^k=1):g≠0:=by
  intro E
  rw [E,zero_pow (NeZero.ne k)] at h
  exact zero_ne_one h
theorem row_factor {g:ℂ} (hg:g≠0) (r:Row):
    (∏a:Fin 4,signedScale g a ^ r a)=g^signedWeight r:=by
  rw [Fin.prod_univ_four]
  simp only [signedScale,show (0:Fin 4).val<2 by decide,show (1:Fin 4).val<2 by decide,
    show ¬(2:Fin 4).val<2 by decide,show ¬(3:Fin 4).val<2 by decide,if_true,if_false]
  rw [signedWeight,zpow_sub₀ hg]
  simp only [countA,countB,zpow_natCast,pow_add,inv_pow]
  field_simp [hg]
theorem exact_signed_factor {N:ℕ} (g:Fin N→ℂ) (hg:∀i,g i≠0) (d:ActualExponent N):
    factor (fun ia=>signedScale (g ia.1) ia.2) d=∏i:Fin N,g i^signedWeight (row d i):=by
  rw [factor,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun i _=>row_factor (hg i) (row d i))
theorem signed_action_selection {N k:ℕ} [NeZero k] (p:Polys N):
    signedInvariant k p↔∀d∈p.support,signedAllowed k d:=by
  constructor
  · intro H d hd i
    let t:ℂ:=Complex.exp (2*Real.pi*Complex.I/k)
    have T:IsPrimitiveRoot t k:=Complex.isPrimitiveRoot_exp k (NeZero.ne k)
    let g:Fin N→ℂ:=fun j=>if j=i then t else 1
    have G:∀j,g j^k=1:=by intro j;by_cases Z:j=i <;>simp [g,Z,T.pow_eq_one]
    have E:=scale_factor_one (H g G) hd
    rw [exact_signed_factor g (fun j=>nonzero_phase (G j)),Finset.prod_eq_single i] at E
    · simp only [g,ite_true] at E
      exact (T.zpow_eq_one_iff_dvd _).mp E
    · intro j _ ne;simp [g,ne]
    · simp
  · intro H g hg x
    have E:scale (fun ia=>signedScale (g ia.1) ia.2) p=p:=by
      ext d
      rw [scale_coeff,exact_signed_factor g (fun j=>nonzero_phase (hg j))]
      by_cases Z:p.coeff d=0
      · simp [Z]
      · have Q:(∏i:Fin N,g i^signedWeight (row d i))=1:=by
          apply Finset.prod_eq_one
          intro i _
          obtain ⟨m,hm⟩:=H d (mem_support_iff.mpr Z) i
          rw [hm,zpow_mul,zpow_natCast,hg,one_zpow]
        rw [Q,one_mul]
    rw [←scale_eval,E]
def chiralRing (N k:ℕ):Subalgebra ℂ (Polys N) where
  carrier:={p|signedInvariant k p∧WeylInvariant p}
  algebraMap_mem' c:=by constructor <;>simp [signedInvariant,WeylInvariant]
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
theorem signed_physical_test {N k:ℕ} [NeZero k] (p:Polys N):
    p∈chiralRing N k↔(∀d∈p.support,signedAllowed k d)∧WeylInvariant p:=by
  change (signedInvariant k p∧WeylInvariant p)↔_
  rw [signed_action_selection]
theorem trace_signed_physical {N k:ℕ} [NeZero k] (r:Row) (h:(k:ℤ)∣signedWeight r):
    D4FluxActualMultiflavorResidualRing.trace (N:=N) r∈chiralRing N k:=by
  constructor
  · intro g hg x
    rw [D4FluxActualMultiflavorResidualRing.trace_value,D4FluxActualMultiflavorResidualRing.trace_value]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_pow,Finset.prod_mul_distrib]
    rw [row_factor (nonzero_phase (hg i)) r]
    obtain ⟨m,E⟩:=h
    rw [E,zpow_mul,zpow_natCast,hg,one_zpow,one_mul]
  · apply (D4FluxActualMultiflavorResidualRing.weyl_eval_test _).mpr
    intro π x
    rw [D4FluxActualMultiflavorResidualRing.trace_value,D4FluxActualMultiflavorResidualRing.trace_value]
    exact Equiv.sum_comp π (fun i=>∏a:Fin 4,x (i,a)^r a)
end AdS4CFT3.D4FluxActualABJMChiralSignedRowSelection
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedRowSelection.signed_physical_test
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedRowSelection.trace_signed_physical
