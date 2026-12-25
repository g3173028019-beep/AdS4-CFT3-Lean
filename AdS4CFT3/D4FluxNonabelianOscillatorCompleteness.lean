import AdS4CFT3.D4FluxNonabelianOrdinaryIndexShell

/-! # Completeness of the full nonabelian monopole Fock shell

The occupancy bounds of the coefficient formula are not a chiral
or large-N approximation. Every finite-support Pauli-allowed state
of both gauge nodes and all derivative levels with the required
energy appears exactly once; conversely every enumerated occupation
is an actual global state. Roots connecting coincident fluxes may
have zero cost, but their fermionic exclusion remains, so the
exact shell is finite without deleting the nonabelian Haar roots. -/
noncomputable section
namespace AdS4CFT3.D4FluxNonabelianOscillatorCompleteness
open D4FluxNonabelianOrdinaryIndexShell
open D4FluxAbelianAllOrderFock (Atom Local includeAtom include_injective deg positive fermion)
open D4FluxAnyRankResidualWeylIntegral (Root)
abbrev All (n:ℕ):=(Fin n×Fin n×Atom)⊕Root n
abbrev Global (n:ℕ):=All n→₀ℕ
def inc {n d:ℕ}:Modes n d→All n
  | .inl (i,j,a)=>.inl (i,j,includeAtom a)
  | .inr r=>.inr r
theorem inject {n d:ℕ}:Function.Injective (inc (n:=n) (d:=d)) := by
  rintro (⟨i,j,a⟩|x) (⟨i',j',a'⟩|y) h
  · simpa only [inc,Sum.inl.injEq,Prod.mk.injEq,include_injective.eq_iff] using h
  · cases h
  · cases h
  · simpa [inc] using h
def fullCost {n:ℕ} (m t:Flux n):All n→ℕ
  | .inl (i,j,a)=>deg a+2*(m i-t j).natAbs
  | .inr a=>2*((if a.val.1 then t else m) a.val.2.1-(if a.val.1 then t else m) a.val.2.2).natAbs
def binary {n:ℕ}:All n→Bool
  | .inl (_,_,a)=>fermion a
  | .inr _=>true
def pauli {n:ℕ} (f:Global n):Prop:=∀a,binary a=true→f a≤1
def energy {n:ℕ} (m t:Flux n) (f:Global n):ℕ:=f.sum (fun a v=>v*fullCost m t a)
theorem included {n d:ℕ} (m t:Flux n) (i:Modes n d):fullCost m t (inc i)=cost m t i := by cases i <;>rfl
theorem contribution {n:ℕ} (m t:Flux n) (f:Global n) (a:All n):f a*fullCost m t a≤energy m t f := by
  classical
  by_cases e:a∈f.support
  · exact Finset.single_le_sum (fun j (_:j∈f.support)=>Nat.zero_le (f j*fullCost m t j)) e
  · simp [Finsupp.notMem_support_iff.mp e]
theorem bounds {n d:ℕ} {m t:Flux n} {f:Global n} (H:energy m t f≤d) (P:pauli f) (i:Modes n d):f (inc i)≤maxOcc i := by
  rcases i with ⟨a,b,u⟩|r
  · let w:All n:=Sum.inl (a,b,includeAtom u)
    have C: f w*(deg (includeAtom u)+2*(m a-t b).natAbs)≤d:=(contribution m t f w).trans H
    by_cases F:fermion (includeAtom u)=true
    · change f w≤D4FluxAbelianAllOrderFock.cap u
      simpa only [D4FluxAbelianAllOrderFock.cap,F,ite_true] using (P w F)
    · change f w≤D4FluxAbelianAllOrderFock.cap u
      rw [D4FluxAbelianAllOrderFock.cap,if_neg F]
      apply (Nat.le_div_iff_mul_le (positive _)).mpr
      exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans C
  · exact P _ rfl
def encode {n d:ℕ} {m t:Flux n} {f:Global n} (H:energy m t f≤d) (P:pauli f):Fock n d:=
  fun i=>⟨f (inc i),Nat.lt_succ_of_le (bounds H P i)⟩
def global {n d:ℕ} (v:Fock n d):Global n:=∑i:Modes n d,Finsupp.single (inc i) (v i).val
theorem at_entry {n d:ℕ} (v:Fock n d) (i:Modes n d):global v (inc i)=(v i).val := by
  classical
  rw [global,Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply,inject.eq_iff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne;simp [ne,Ne.symm ne]
  · simp
theorem vanishes {n d:ℕ} (v:Fock n d) (a:All n) (H:a∉Set.range (inc (d:=d))):global v a=0 := by
  classical
  have I (i:Modes n d):inc i≠a:=fun e=>H ⟨i,e⟩
  simp [global,Finset.sum_apply,Finsupp.single_apply,I]
theorem supported {n d:ℕ} {m t:Flux n} {f:Global n} (H:energy m t f≤d) (a:All n) (F:f a≠0):
    a∈Set.range (inc (d:=d)) := by
  rcases a with ⟨i,j,b⟩|r
  · have E:fullCost m t (.inl (i,j,b))≤d:=
      (show fullCost m t (.inl (i,j,b))≤f (.inl (i,j,b))*fullCost m t (.inl (i,j,b)) by
        simpa using Nat.mul_le_mul_right (fullCost m t (.inl (i,j,b))) (show 1≤f (.inl (i,j,b)) by omega)).trans ((contribution m t f _).trans H)
    have l:b.2.2.2≤d/4:=by by_contra! B;exact (Nat.not_lt_of_ge E) (derivative_cut m t i j b B)
    exact ⟨.inl (i,j,b.1,b.2.1,b.2.2.1,⟨b.2.2.2,by omega⟩),rfl⟩
  · exact ⟨.inr r,rfl⟩
theorem complete {n d:ℕ} {m t:Flux n} {f:Global n} (H:energy m t f≤d) (P:pauli f):global (encode H P)=f := by
  ext a;by_cases h:a∈Set.range (inc (d:=d))
  · obtain ⟨i,rfl⟩:=h;rw [at_entry];rfl
  · rw [vanishes _ _ h];exact Eq.symm (not_ne_iff.mp (fun F=>h (supported H a F)))
theorem unique (n d:ℕ):Function.Injective (global (n:=n) (d:=d)) := by
  intro v w H;funext i;apply Fin.ext;simpa only [at_entry] using DFunLike.congr_fun H (inc i)
theorem weighted {n d:ℕ} (m t:Flux n) (v:Fock n d):energy m t (global v)=totalCost m t v := by
  classical
  let S:Finset (All n):=Finset.univ.image (inc (d:=d))
  have sub:(global v).support⊆S:=by
    intro a h;by_contra H;apply Finsupp.mem_support_iff.mp h
    apply vanishes; rintro ⟨i,rfl⟩;exact H (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  change (∑a∈(global v).support,global v a*fullCost m t a)=_
  rw [Finset.sum_subset sub (by intro a _ ha;simp [Finsupp.notMem_support_iff.mp ha])]
  dsimp [S];rw [Finset.sum_image inject.injOn];simp only [at_entry,included,totalCost]
theorem physical {n d:ℕ} (v:Fock n d):pauli (global v) := by
  intro a H;by_cases e:a∈Set.range (inc (d:=d))
  · obtain ⟨i,rfl⟩:=e;rw [at_entry]
    have b:(v i).val≤maxOcc i:=Nat.le_of_lt_succ (v i).isLt
    rcases i with ⟨j,l,u⟩|r
    · change fermion (includeAtom u)=true at H
      simpa only [maxOcc,D4FluxAbelianAllOrderFock.cap,H,ite_true] using b
    · exact b
  · rw [vanishes _ _ e];decide
abbrev Cut {n:ℕ} (d:ℕ) (m t:Flux n):={v:Fock n d//totalCost m t v=d}
abbrev Entire {n:ℕ} (d:ℕ) (m t:Flux n):={f:Global n//energy m t f=d ∧ pauli f}
def physicalShell {n:ℕ} (d:ℕ) (m t:Flux n):Cut d m t≃Entire d m t where
  toFun v:=⟨global v.val,(weighted m t v.val).trans v.property,physical v.val⟩
  invFun f:=⟨encode f.property.1.le f.property.2,by rw [←weighted,complete,f.property.1]⟩
  left_inv v:=by apply Subtype.ext;apply unique n d;exact complete ((weighted m t v.val).trans v.property).le (physical v.val)
  right_inv f:=Subtype.ext (complete f.property.1.le f.property.2)
end AdS4CFT3.D4FluxNonabelianOscillatorCompleteness
#print axioms AdS4CFT3.D4FluxNonabelianOscillatorCompleteness.complete

#print axioms AdS4CFT3.D4FluxNonabelianOscillatorCompleteness.physicalShell
