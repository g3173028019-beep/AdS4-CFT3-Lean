import AdS4CFT3.D4FluxMatchedMagneticBlocks

/-! # Splitting disjoint magnetic spectra without assuming regularity

Concatenate arbitrary cocharacter lists with disjoint sets of
magnetic eigenvalues. The actual threshold scalar polynomial and
the two zero-cost vector numerators each factor across the two
subspaces. The subspaces may have different rank, repeated
eigenvalues, or no eigenvalues. Both statements retain the chosen
inherited angles and do not take the Weyl integral in advance. -/
noncomputable section
namespace AdS4CFT3.D4FluxDisjointResidualColorBlocks
open D4FluxIndexHaarProjection (Holonomy)
open D4FluxAnyRankResidualWeylIntegral (Color)
open D4FluxNonabelianOrdinaryIndexShell (Flux)
open D4FluxMatchedMagneticBlocks (matrixPair rootPair numerator scalars resolved)
open D4FluxSaturatedMagneticDeterminant (selected)
def l {n:ℕ} (t:ℕ) (i:Fin n):Fin (n+t):=finSumFinEquiv (.inl i)
def r (n:ℕ) {t:ℕ} (i:Fin t):Fin (n+t):=finSumFinEquiv (.inr i)
def join {n t:ℕ} (m:Flux n) (v:Flux t):Flux (n+t):=Sum.elim m v ∘ finSumFinEquiv.symm
def split {n t:ℕ} (m:Flux n) (v:Flux t):Prop:=∀i j,m i≠v j
def restrict {a b:ℕ} (p:Fin a→Fin b) (x:Holonomy (Color b)):Holonomy (Color a):=fun u=>x (u.1,p u.2)
theorem left_flux {n t:ℕ} (m:Flux n) (v:Flux t) (i:Fin n):join m v (l t i)=m i:=by simp [join,l]
theorem right_flux {n t:ℕ} (m:Flux n) (v:Flux t) (i:Fin t):join m v (r n i)=v i:=by simp [join,r]
theorem same_left {n t:ℕ} (i j:Fin n):l t i=l t j ↔i=j:=by simp [l]
theorem same_right {n t:ℕ} (i j:Fin t):r n i=r n j ↔i=j:=by simp [r]
theorem different {n t:ℕ} (i:Fin n) (j:Fin t):l t i≠r n j:=by
  intro e;have H:Sum.inl i=(Sum.inr j:Fin n⊕Fin t):=finSumFinEquiv.injective e;cases H
theorem product {n t:ℕ} {A:Type*} [CommMonoid A] (f:Fin (n+t)→A):
    (∏i,f i)=(∏i,f (l t i))*(∏j,f (r n j)) := by
  rw [←Equiv.prod_comp finSumFinEquiv f,Fintype.prod_sum_type];rfl
theorem sum {n t:ℕ} {A:Type*} [AddCommMonoid A] (f:Fin (n+t)→A):
    (∑i,f i)=(∑i,f (l t i))+(∑j,f (r n j)) := by
  rw [←Equiv.sum_comp finSumFinEquiv f,Fintype.sum_sum_type];rfl
theorem rectangular {n t:ℕ} {A:Type*} [CommMonoid A] (f:Fin (n+t)→Fin (n+t)→A)
    (L:∀i j,f (l t i) (r n j)=1) (R:∀i j,f (r n i) (l t j)=1):
    (∏i,∏j,f i j)=(∏i,∏j,f (l t i) (l t j))*(∏i,∏j,f (r n i) (r n j)) := by
  have hl (i:Fin n):(∏j,f (l t i) j)=(∏j,f (l t i) (l t j)):=by rw [product];simp [L]
  have hr (i:Fin t):(∏j,f (r n i) j)=(∏j,f (r n i) (r n j)):=by rw [product];simp [R]
  rw [product (fun i=>∏j,f i j)];simp only [hl,hr]
theorem matter {n t:ℕ} (d:ℕ) (m:Flux n) (v:Flux t) (D:split m v) (a b:ℂ) (x:Holonomy (Color (n+t))):
    scalars d (join m v) a b x=scalars d m a b (restrict (l t) x)*scalars d v a b (restrict (r n) x) := by
  let F:=fun i j=>matrixPair d a b (join m v i) (join m v j) (x (false,i)) (x (true,j))
  have L (i:Fin n) (j:Fin t):F (l t i) (r n j)=1:=by simp [F,matrixPair,left_flux,right_flux,D i j]
  have R (i:Fin t) (j:Fin n):F (r n i) (l t j)=1:=by simp [F,matrixPair,left_flux,right_flux,Ne.symm (D j i)]
  simpa only [F,scalars,restrict,left_flux,right_flux] using rectangular F L R
theorem vector {n t:ℕ} (m:Flux n) (v:Flux t) (D:split m v) (x:Holonomy (Color (n+t))):
    numerator (join m v) x=numerator m (restrict (l t) x)*numerator v (restrict (r n) x) := by
  classical
  unfold numerator;rw [←Finset.prod_mul_distrib];apply Finset.prod_congr rfl;intro b _
  let F:=fun i j=>if i≠j then rootPair (join m v i) (join m v j) (x (b,i)) (x (b,j)) else 1
  have L (i:Fin n) (j:Fin t):F (l t i) (r n j)=1:=by simp [F,rootPair,left_flux,right_flux,D i j]
  have R (i:Fin t) (j:Fin n):F (r n i) (l t j)=1:=by simp [F,rootPair,left_flux,right_flux,Ne.symm (D j i)]
  simpa only [F,restrict,left_flux,right_flux,ne_eq,same_left,same_right] using rectangular F L R
theorem polynomial {n t:ℕ} (d:ℕ) (m:Flux n) (v:Flux t) (D:split m v) (a b:ℂ) (x:Holonomy (Color (n+t))):
    selected (d:=d) (join m v) (join m v) a b x=
      selected (d:=d) m m a b (restrict (l t) x)*selected (d:=d) v v a b (restrict (r n) x) := by
  rw [resolved,resolved,resolved,matter d m v D,vector m v D,map_mul];ring
theorem scalar_vacuum {n:ℕ} (d:ℕ) (a b:ℂ) (x:Holonomy (Color n)):
    scalars d (0:Flux n) a b x=1:=by simp [scalars,matrixPair]
theorem vector_vacuum {n:ℕ} (x:Holonomy (Color n)):numerator (0:Flux n) x=D4FluxAnyRankResidualWeylIntegral.density x := by
  rw [←D4FluxMatchedMagneticBlocks.roots]
  apply Finset.prod_congr rfl;intro a _
  simp [rootPair,D4FluxAnyRankResidualWeylIntegral.root,D4FluxIndexHaarProjection.at_edge]
theorem spectator {n t:ℕ} (d:ℕ) (m:Flux n) (Z:∀i,m i≠0) (a b:ℂ) (x:Holonomy (Color (n+t))):
    selected (d:=d) (join m (0:Flux t)) (join m 0) a b x=
    Polynomial.C (D4FluxAnyRankResidualWeylIntegral.density (restrict (r n) x))*selected (d:=d) m m a b (restrict (l t) x) := by
  rw [polynomial d m 0 (fun i _=>Z i),resolved d (0:Flux t),scalar_vacuum,vector_vacuum,mul_one,mul_comm]
end AdS4CFT3.D4FluxDisjointResidualColorBlocks
#print axioms AdS4CFT3.D4FluxDisjointResidualColorBlocks.spectator
