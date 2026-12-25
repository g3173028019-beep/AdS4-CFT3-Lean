import AdS4CFT3.D4FluxActualSingleFlavorFixedSector
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Exact physical evaluation test for the one-flavor invariant sector

Here the lattice restriction of the actual dressed degree-kJ
polynomials is proved equivalent to real independent residual gauge
phase transformations and dependence only on the selected scalar
flavor. A genuine primitive complex kth root selects divisibility of
each brane magnetic power, not merely total degree. Weyl symmetry of
the evaluation function is equivalent to the polynomial rename
condition. Thus the Schur basis is the full actual classical polynomial
sector defined by these physical invariance tests. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSingleFlavorPhysicalSelection
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage
open D4FluxActualSchurQuotient (dress)
open D4FluxActualSingleFlavorFixedSector (Sector)
abbrev Slot (N:ℕ):=Fin N × Fin 4
def factor {N:ℕ} (g:Slot N→ℂ) (d:ActualExponent N):ℂ:=∏i:Slot N,g i^d i
def scale {N:ℕ} (g:Slot N→ℂ) (p:Polys N):Polys N:=
  ∑d∈p.support,monomial d (factor g d*p.coeff d)
theorem scale_coeff {N:ℕ} (g:Slot N→ℂ) (p:Polys N) (d:ActualExponent N):
    (scale g p).coeff d=factor g d*p.coeff d:=by
  classical
  by_cases h:d∈p.support
  · simp [scale,coeff_monomial,Finset.sum_ite_eq,h]
  · have Z:=notMem_support_iff.mp h
    simp [scale,coeff_monomial,Finset.sum_ite_eq,h,Z]
theorem scale_eval {N:ℕ} (g x:Slot N→ℂ) (p:Polys N):
    eval x (scale g p)=eval (fun i=>g i*x i) p:=by
  classical
  rw [scale,map_sum,eval_eq']
  apply Finset.sum_congr rfl;intro d _
  simp only [eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),mul_pow,
    Finset.prod_mul_distrib]
  rw [factor];ring
theorem scale_factor_one {N:ℕ} {g:Slot N→ℂ} {p:Polys N}
    (h:∀x:Slot N→ℂ,eval (fun i=>g i*x i) p=eval x p)
    {d:ActualExponent N} (hd:d∈p.support):factor g d=1:=by
  have E:scale g p=p:=MvPolynomial.funext (fun x=>(scale_eval g x p).trans (h x))
  have T:=congrArg (fun q:Polys N=>q.coeff d) E
  rw [scale_coeff] at T
  exact mul_right_cancel₀ (mem_support_iff.mp hd) (T.trans (one_mul _).symm)
def selectFlavor {N:ℕ} (a:Fin 4) (x:Slot N→ℂ):Slot N→ℂ:=
  fun i=>if i.2=a then x i else 0
def OneFlavor {N:ℕ} (a:Fin 4) (p:Polys N):Prop:=
  ∀x:Slot N→ℂ,eval (selectFlavor a x) p=eval x p
def ResidualInvariant {N:ℕ} (k:ℕ) (p:Polys N):Prop:=
  ∀g:Fin N→ℂ,(∀i,g i^k=1)→∀x:Slot N→ℂ,
    eval (fun i=>g i.1*x i) p=eval x p
theorem no_other_flavors {N:ℕ} {a:Fin 4} {p:Polys N}
    (h:OneFlavor a p) {d:ActualExponent N} (hd:d∈p.support)
    (i:Fin N) (b:Fin 4) (hb:b≠a):d (i,b)=0:=by
  let g:Slot N→ℂ:=fun ia=>if ia.2=a then 1 else 0
  have H:∀x:Slot N→ℂ,eval (fun i=>g i*x i) p=eval x p:=by
    intro x
    have E:(fun i=>g i*x i)=selectFlavor a x:=by funext j;by_cases T:j.2=a <;> simp [g,selectFlavor,T]
    rw [E];exact h x
  have E:=scale_factor_one H hd
  by_contra hz
  have Z:factor g d=0:=by
    apply Finset.prod_eq_zero (Finset.mem_univ (i,b))
    simp [g,hb,hz]
  exact zero_ne_one (Z.symm.trans E)
theorem actual_phase_selection {N k:ℕ} [NeZero k] {a:Fin 4} {p:Polys N}
    (hf:OneFlavor a p) (hr:ResidualInvariant k p):InFlavorLattice k a p:=by
  classical
  intro d hd
  have M:=no_other_flavors hf hd
  refine ⟨?_,M⟩
  intro i
  let t:ℂ:=Complex.exp (2*Real.pi*Complex.I/k)
  have T:IsPrimitiveRoot t k:=Complex.isPrimitiveRoot_exp k (NeZero.ne k)
  let g:Fin N→ℂ:=fun j=>if j=i then t else 1
  have G:∀j,g j^k=1:=by intro j;by_cases H:j=i <;> simp [g,H,T.pow_eq_one]
  have E:=scale_factor_one (hr g G) hd
  have F:factor (fun ia=>g ia.1) d=t^d (i,a):=by
    unfold factor
    rw [Finset.prod_eq_single (i,a)]
    · simp [g]
    · rintro ⟨j,b⟩ _ hne
      by_cases H:j=i
      · subst j
        have B:b≠a:=fun e=>hne (Prod.ext rfl e)
        rw [M i b B,pow_zero]
      · simp [g,H]
    · simp
  rw [F] at E
  exact T.dvd_of_pow_eq_one _ E
theorem selected_flavor_and_phase {N k:ℕ} [NeZero k] (a:Fin 4) (p:Polys N):
    InFlavorLattice k a p ↔ OneFlavor a p ∧ ResidualInvariant k p:=by
  constructor
  · intro H
    obtain ⟨q,rfl,_⟩:=(exact_image k a p).mp H
    have E (x:Slot N→ℂ):
        (eval x).comp (dress k a).toRingHom=eval (fun i=>x (i,a)^k):=by
      apply MvPolynomial.ringHom_ext
      · intro c;simp [dress]
      · intro i;simp [dress,D4FluxActualDressedAlternantPieri.w]
    refine ⟨?_,?_⟩
    · intro x
      change (eval (selectFlavor a x)).comp (dress k a).toRingHom q=
        (eval x).comp (dress k a).toRingHom q
      rw [E,E]
      simp [selectFlavor]
    · intro g hg x
      change (eval (fun i=>g i.1*x i)).comp (dress k a).toRingHom q=
        (eval x).comp (dress k a).toRingHom q
      rw [E,E];simp [mul_pow,hg]
  · rintro ⟨hf,hr⟩;exact actual_phase_selection hf hr
theorem physical_invariant_sector {N k J:ℕ} [NeZero k] (a:Fin 4) (p:Polys N):
    p∈Sector N k J a ↔ p.IsHomogeneous (k*J) ∧
      OneFlavor a p ∧ ResidualInvariant k p ∧
      (∀π:Equiv.Perm (Fin N),∀x:Slot N→ℂ,
        eval (x∘permuteSlots π) p=eval x p):=by
  change (p.IsHomogeneous (k*J) ∧ InFlavorLattice k a p ∧ _)↔_
  rw [selected_flavor_and_phase]
  constructor
  · rintro ⟨hd,⟨hf,hr⟩,hw⟩
    exact ⟨hd,hf,hr,fun π x=>(eval_rename ..).symm.trans (congrArg (eval x) (hw π))⟩
  · rintro ⟨hd,hf,hr,hw⟩
    exact ⟨hd,⟨hf,hr⟩,fun π=>MvPolynomial.funext (fun x=>(eval_rename ..).trans (hw π x))⟩
end AdS4CFT3.D4FluxActualSingleFlavorPhysicalSelection
#print axioms AdS4CFT3.D4FluxActualSingleFlavorPhysicalSelection.physical_invariant_sector
