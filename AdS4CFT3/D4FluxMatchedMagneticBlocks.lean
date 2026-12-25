import AdS4CFT3.D4FluxRegularMagneticDeterminant
import AdS4CFT3.D4FluxGaugeBlockFubini

/-! # Exact block decomposition of the saturated matched-cocharacter determinant

This identifies the polynomial before Haar integration for an
arbitrary signed magnetic vector, including degeneracies and zero
eigenvalues. Every equal nonzero flux block keeps its full square
matrix of two scalar polarisations. Every equal flux block,
including zero, keeps both complete residual Weyl numerators.
Different fluxes have neither matter nor vector factors between
them at this threshold. This replaces a case-by-case list of
isolated colors, spectators and enhanced centralizers. -/
noncomputable section
namespace AdS4CFT3.D4FluxMatchedMagneticBlocks
open Polynomial (C)
open RankOneBF (T ch)
open D4FluxNonabelianOrdinaryIndexShell (Flux Modes entry cost maxOcc letter)
open D4FluxAnyRankResidualWeylIntegral (Color Root root)
open D4FluxIndexHaarProjection (Holonomy character at_edge)
open D4FluxAbelianAllOrderFock (Local cap deg includeAtom fermion flav charge1)
open D4FluxCriticalGNOOscillators (active classification)
open D4FluxRegularMagneticDeterminant (orientation sign flavor scalar with_sign different)
open D4FluxSaturatedMagneticDeterminant (slack selected factors)
open D4FluxUnitChargeScalarPair (boson)
def matrixPair (d:ℕ) (r s:ℂ) (a b:ℤ) (left right:T):Polynomial ℂ:=
  if a=b ∧ a≠0 then
    let t:=if 0<a then r else s
    let z:=ch (if 0<a then (1:ℤ) else -1) (right-left)
    boson d (t*z)*boson d (t⁻¹*z)
  else 1
def rootPair (a b:ℤ) (left right:T):ℂ:=if a=b then 1-ch 1 (left-right) else 1
def numerator {n:ℕ} (m:Flux n) (x:Holonomy (Color n)):ℂ:=
  ∏b:Bool,∏i:Fin n,∏j:Fin n,if i≠j then rootPair (m i) (m j) (x (b,i)) (x (b,j)) else 1
def scalars {n:ℕ} (d:ℕ) (m:Flux n) (r s:ℂ) (x:Holonomy (Color n)):Polynomial ℂ:=
  ∏i:Fin n,∏j:Fin n,matrixPair d r s (m i) (m j) (x (false,i)) (x (true,j))
theorem choice {n d:ℕ} (m:Flux n) (i j:Fin n) (a:Local d):
    slack m m (.inl (i,j,a))=0 ↔ m i=m j ∧ m i≠0 ∧ ∃b:Bool,a=scalar d (orientation m i) b := by
  rcases a with ⟨o,f,b,u⟩;rw [D4FluxCriticalGNOOscillators.matter]
  change (m i=m j ∧ f=false ∧ u.val=0 ∧ ((0<m i ∧ o=true) ∨ (m i<0 ∧ o=false))) ↔_
  constructor
  · rintro ⟨e,rfl,z,h⟩
    have nz:m i≠0:=by rcases h with h|h <;>omega
    have O: o=orientation m i:=(with_sign m i nz o).1 h;subst o
    have U:u=0:=Fin.ext z;subst u;exact ⟨e,nz,b,rfl⟩
  · rintro ⟨e,nz,c,Q⟩;simp [scalar] at Q;rcases Q with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨e,rfl,rfl,(with_sign m i nz _).2 rfl⟩
theorem factor {n:ℕ} (d:ℕ) (m:Flux n) (i j:Fin n) (E:m i=m j) (b:Bool) (r s:ℂ) (x:Holonomy (Color n)):
    (∑u,entry m m r s x (.inl (i,j,scalar d (orientation m i) b)) u)=
    boson d ((if b then flavor m r s i else (flavor m r s i)⁻¹)*ch (sign m i) (x (true,j)-x (false,i))) := by
  rw [D4FluxIndexWeylRelabel.factor]
  cases O:orientation m i <;>simp [D4FluxIndexWeylRelabel.ordinaryFactor,boson,scalar,entry,maxOcc,cost,letter,
    D4FluxNonabelianOrdinaryIndexShell.gauge,cap,deg,includeAtom,fermion,flav,charge1,D4FluxAbelianIndexOneLoop.kind,sign,flavor,O,at_edge,E]
open Classical in
theorem components {n:ℕ} (d:ℕ) (m:Flux n) (i j:Fin n) (r s:ℂ) (x:Holonomy (Color n)):
    (∏a:Local d,if slack m m (.inl (i,j,a))=0 then ∑u,entry m m r s x (.inl (i,j,a)) u else 1)=
    matrixPair d r s (m i) (m j) (x (false,i)) (x (true,j)) := by
  classical
  by_cases K:m i=m j ∧ m i≠0
  · let S:Finset (Local d):={scalar d (orientation m i) true,scalar d (orientation m i) false}
    have A (b:Bool):slack m m (.inl (i,j,scalar d (orientation m i) b))=0:=(choice m i j _).2 ⟨K.1,K.2,b,rfl⟩
    rw [←Finset.prod_subset (Finset.subset_univ S)]
    · let u:=scalar d (orientation m i) true
      let v:=scalar d (orientation m i) false
      have ne:u∉({v}:Finset (Local d)):=by simpa [u,v] using Ne.symm (different d (orientation m i))
      change (∏a∈insert u {v},if slack m m (.inl (i,j,a))=0 then ∑j',entry m m r s x (.inl (i,j,a)) j' else 1)=_
      rw [Finset.prod_insert ne,Finset.prod_singleton,if_pos (A true),if_pos (A false),factor d m i j K.1,factor d m i j K.1,matrixPair,if_pos K]
      simp only [Bool.false_eq_true,ite_true,ite_false,flavor,sign,orientation,decide_eq_true_eq]
    · intro a _ ne;rw [if_neg (by intro e;obtain ⟨c,rfl⟩:=((choice m i j a).1 e).2.2;cases c <;>simp [S] at ne)]
  · rw [matrixPair,if_neg K];apply Finset.prod_eq_one;intro a _
    rw [if_neg (by intro e;have h:=(choice m i j a).1 e;exact K ⟨h.1,h.2.1⟩)]
open Classical in
theorem vector {n d:ℕ} (m:Flux n) (a:Root n) (r s:ℂ) (x:Holonomy (Color n)):
    (if slack (d:=d) m m (.inr a)=0 then ∑u,entry (d:=d) m m r s x (.inr a) u else 1)=
    C (rootPair (m a.val.2.1) (m a.val.2.2) (x (a.val.1,a.val.2.1)) (x (a.val.1,a.val.2.2))) := by
  have H:slack (d:=d) m m (.inr a)=0 ↔ m a.val.2.1=m a.val.2.2:=by simpa only [ite_self] using D4FluxCriticalGNOOscillators.adjoint (d:=d) m m a
  by_cases E:m a.val.2.1=m a.val.2.2
  · rw [if_pos (H.mpr E)]
    have z:cost (d:=d) m m (.inr a)=0:=by simp [cost,E]
    change (∑u:Fin 2,entry (d:=d) m m r s x (.inr a) u)=_
    simp [rootPair,E,Fin.sum_univ_two,entry,z,letter,D4FluxNonabelianOrdinaryIndexShell.gauge,root,at_edge,map_sub];ring
  · simp [rootPair,E,if_neg (E ∘ H.mp)]
theorem roots {n:ℕ} (m:Flux n) (x:Holonomy (Color n)):
    (∏a:Root n,rootPair (m a.val.2.1) (m a.val.2.2) (x (a.val.1,a.val.2.1)) (x (a.val.1,a.val.2.2)))=numerator m x := by
  let f:=fun a:Bool×Fin n×Fin n=>rootPair (m a.2.1) (m a.2.2) (x (a.1,a.2.1)) (x (a.1,a.2.2))
  have e:=D4FluxUnitaryBlockDenominator.restricted (fun a:Bool×Fin n×Fin n=>a.2.1≠a.2.2) f
  simpa only [Fintype.prod_prod_type,numerator,f] using e
theorem resolved {n:ℕ} (d:ℕ) (m:Flux n) (r s:ℂ) (x:Holonomy (Color n)):
    selected (d:=d) m m r s x=C (numerator m x)*scalars d m r s x := by
  classical
  simp only [selected,Fintype.prod_sum_type,factors,vector,←map_prod,roots]
  rw [mul_comm];congr 1;rw [Fintype.prod_prod_type,scalars]
  apply Finset.prod_congr rfl;intro i _;rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl;intro j _;exact components d m i j r s x
end AdS4CFT3.D4FluxMatchedMagneticBlocks
#print axioms AdS4CFT3.D4FluxMatchedMagneticBlocks.resolved
