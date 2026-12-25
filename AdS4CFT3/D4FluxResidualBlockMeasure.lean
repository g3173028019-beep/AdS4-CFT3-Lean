import AdS4CFT3.D4FluxDisjointResidualColorBlocks
import AdS4CFT3.D4FluxCompleteIndexVacuum

/-! # The CS character, Weyl divisor and angular probability for disjoint blocks

Alongside factorization of the selected oscillators, the bare
Chern–Simons phase, residual centralizer order and the actual
product-circle measure all split under concatenation of cocharacters
with disjoint magnetic spectra. Counting both Weyl factors here
is essential: simply deleting vacuum gauge angles before projection
would leave an incorrect (t!)² spectator factor. -/
noncomputable section
namespace AdS4CFT3.D4FluxResidualBlockMeasure
open MeasureTheory
open D4FluxIndexHaarProjection (Holonomy character probability)
open D4FluxAnyRankResidualWeylIntegral (Color)
open D4FluxNonabelianOrdinaryIndexShell (Flux singletPhase)
open D4FluxNonabelianHolonomyShell (stabilizer division)
open D4FluxNonabelianMagneticWindow (size)
open D4FluxDisjointResidualColorBlocks (join l r restrict split left_flux right_flux)
def colors (n t:ℕ):Color n⊕Color t≃Color (n+t):=
  (Equiv.prodSumDistrib Bool (Fin n) (Fin t)).symm.trans (Equiv.prodCongr (Equiv.refl Bool) finSumFinEquiv)
theorem color_l {n t:ℕ} (a:Color n):colors n t (.inl a)=(a.1,l t a.2):=rfl
theorem color_r {n t:ℕ} (a:Color t):colors n t (.inr a)=(a.1,r n a.2):=rfl
theorem integral {n t:ℕ} (f:Holonomy (Color n)→ℂ) (g:Holonomy (Color t)→ℂ):
    (∫x:Holonomy (Color (n+t)),f (restrict (l t) x)*g (restrict (r n) x) ∂probability (Color (n+t)))=
    (∫x,f x ∂probability (Color n))*(∫x,g x ∂probability (Color t)):=D4FluxGaugeBlockFubini.split (colors n t) f g
theorem cs {n t:ℕ} (k:ℕ) (m:Flux n) (v:Flux t) (x:Holonomy (Color (n+t))):
    character (singletPhase k (join m v) (join m v)) x=
      character (singletPhase k m m) (restrict (l t) x)*character (singletPhase k v v) (restrict (r n) x) := by
  unfold character;rw [←Equiv.prod_comp (colors n t) (fun a=>RankOneBF.ch (singletPhase k (join m v) (join m v) a) (x a)),Fintype.prod_sum_type]
  simp only [color_l,color_r,singletPhase,restrict,left_flux,right_flux]
theorem budget {n t:ℕ} (m:Flux n) (v:Flux t):size (join m v)=size m+size v := by
  unfold size;rw [D4FluxDisjointResidualColorBlocks.sum];simp only [left_flux,right_flux]
def values {n:ℕ} (m:Flux n):Finset ℤ:=Finset.univ.image m
def count {n:ℕ} (m:Flux n) (a:ℤ):ℕ:=(Finset.univ.filter (fun i=>m i=a)).card
theorem mem_values {n:ℕ} (m:Flux n) (a:ℤ):a∈values m ↔∃i,m i=a:=by simp [values]
theorem none {n:ℕ} (m:Flux n) (a:ℤ) (H:a∉values m):count m a=0:=by
  have N:∀i,m i≠a:=by intro i e;exact H ((mem_values m a).2 ⟨i,e⟩)
  simp [count,N]
theorem spectra {n t:ℕ} (m:Flux n) (v:Flux t):values (join m v)=values m∪values v := by
  ext a;rw [Finset.mem_union,mem_values,mem_values,mem_values]
  constructor
  · rintro ⟨i,E⟩;obtain ⟨c,rfl⟩:=finSumFinEquiv.surjective i;rcases c with j|j
    · exact Or.inl ⟨j,(left_flux m v j).symm.trans E⟩
    · exact Or.inr ⟨j,(right_flux m v j).symm.trans E⟩
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨l t i,left_flux m v i⟩
    · exact ⟨r n j,right_flux m v j⟩
theorem disjoint {n t:ℕ} (m:Flux n) (v:Flux t) (D:split m v):Disjoint (values m) (values v) := by
  rw [Finset.disjoint_left];intro a h h';obtain ⟨i,rfl⟩:=(mem_values m a).mp h
  obtain ⟨j,e⟩:=(mem_values v _).mp h';exact D i j e.symm
theorem multiplicity {n t:ℕ} (m:Flux n) (v:Flux t) (a:ℤ):count (join m v) a=count m a+count v a := by
  have P {s:ℕ} (w:Flux s):count w a=∑i,if w i=a then (1:ℕ) else 0:=by simp [count]
  rw [P,P,P,D4FluxDisjointResidualColorBlocks.sum];simp only [left_flux,right_flux]
theorem centralizers {n t:ℕ} (m:Flux n) (v:Flux t) (D:split m v):stabilizer (join m v)=stabilizer m*stabilizer v := by
  let X:=disjoint m v D
  change (∏a∈values (join m v),(count (join m v) a).factorial)=(∏a∈values m,(count m a).factorial)*(∏a∈values v,(count v a).factorial)
  rw [spectra,Finset.prod_union X];congr 1
  · apply Finset.prod_congr rfl;intro a h;simp [multiplicity,none v a (Finset.disjoint_left.mp X h)]
  · apply Finset.prod_congr rfl;intro a h;simp [multiplicity,none m a (Finset.disjoint_left.mp X.symm h)]
theorem divided {n t:ℕ} (m:Flux n) (v:Flux t) (D:split m v):
    division (join m v) (join m v)=division m m*division v v := by
  simp [division,centralizers m v D];ring
end AdS4CFT3.D4FluxResidualBlockMeasure
#print axioms AdS4CFT3.D4FluxResidualBlockMeasure.centralizers
