import AdS4CFT3.D4FluxIndexWeylRelabel
import AdS4CFT3.D4FluxIndexPerturbativeWindow

/-! # Actual two-node index descends to a pair of magnetic Weyl orbits

The variable substitution permutes coordinates of the product Haar
measure. It preserves the signed determinant, both CS characters,
the residual centralizer orders and the bare Casimir exponent.
Sorting selects a unique representative, including repeated flux
entries; uniqueness concerns the vector, not the permutation
inside an unbroken unitary factor. -/
noncomputable section
namespace AdS4CFT3.D4FluxIndexWeylChamberIntegral
open MeasureTheory
open D4FluxIndexWeylRelabel (Weyl colors determinant cs)
open D4FluxNonabelianOrdinaryIndexShell (Flux loop singletPhase)
open D4FluxNonabelianHolonomyShell (stabilizer division projected)
open D4FluxIndexHaarProjection (Holonomy probability character)
open D4FluxAnyRankResidualWeylIntegral (Color)
open D4FluxBareCasimirCuts (pair roots epsilon root_pair)
open D4FluxCompleteIndexFiniteSum (atDegree)
theorem haar {C:Type*} [Fintype C] (e:Equiv.Perm C) (F:Holonomy C→ℂ):
    (∫x,F (x ∘ e) ∂probability C)=∫x,F x ∂probability C:=by
  let E:=MeasurableEquiv.piCongrLeft (fun _:C=>RankOneBF.T) e.symm
  have coe (x:Holonomy C):E x=x ∘ e:=by
    funext i;simpa [E] using (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:C=>RankOneBF.T) e.symm x (e i))
  have mp:MeasurePreserving E (probability C) (probability C):=measurePreserving_piCongrLeft (fun _:C=>RankOneBF.μ) e.symm
  simpa only [coe] using mp.integral_comp' F
theorem image {n:ℕ} (p:Weyl n) (m:Flux n):
    Finset.univ.image (m ∘ p)=Finset.univ.image m := by
  ext v;simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro ⟨a,h⟩;exact ⟨p a,h⟩
  · rintro ⟨a,h⟩;exact ⟨p.symm a,by simpa using h⟩
theorem multiplicity {n:ℕ} (p:Weyl n) (m:Flux n) (v:ℤ):
    (Finset.univ.filter (fun i=>(m ∘ p) i=v)).card=(Finset.univ.filter (fun i=>m i=v)).card := by
  simpa using Equiv.sum_comp p (fun i=>if m i=v then (1:ℕ) else 0)
theorem residual {n:ℕ} (p:Weyl n) (m:Flux n):stabilizer (m ∘ p)=stabilizer m := by
  unfold stabilizer;rw [image];simp_rw [multiplicity]
theorem coefficients {n:ℕ} (d k:ℕ) (p r:Weyl n) (m t:Flux n) (l s:ℂ):
    projected d k (m ∘ p) (t ∘ r) l s=projected d k m t l s := by
  have Z:division (m ∘ p) (t ∘ r)=division m t:=by simp only [division,residual]
  unfold projected;rw [Z];apply congrArg (fun z:ℂ=>division m t*z)
  rw [←haar (colors p r) (fun x=>character (singletPhase k (m ∘ p) (t ∘ r)) x*(loop d (m ∘ p) (t ∘ r) l s x).coeff d)]
  simp only [cs,determinant]
theorem pair_energy {n:ℕ} (p r:Weyl n) (m t:Flux n):pair (m ∘ p) (t ∘ r)=pair m t := by
  unfold pair;simp only [Function.comp_apply]
  calc
    _=∑i,∑j,|m (p i)-t j|:=by apply Finset.sum_congr rfl;intro i _;exact Equiv.sum_comp r (fun j=>|m (p i)-t j|)
    _=_:=Equiv.sum_comp p (fun i=>∑j,|m i-t j|)
theorem node_energy {n:ℕ} (p:Weyl n) (m:Flux n):roots (m ∘ p)=roots m := by
  have E:=pair_energy p p m m;rw [root_pair,root_pair] at E;omega
theorem vacuum_energy {n:ℕ} (p r:Weyl n) (m t:Flux n):epsilon (m ∘ p) (t ∘ r)=epsilon m t := by
  unfold epsilon;rw [pair_energy,node_energy,node_energy]
theorem at_degree {n:ℕ} (D k:ℕ) (p r:Weyl n) (m t:Flux n) (l s:ℂ):
    atDegree D k (m ∘ p) (t ∘ r) l s=atDegree D k m t l s := by
  simp only [atDegree,vacuum_energy,coefficients]
def chamber {n:ℕ} (m:Flux n):Flux n:=m ∘ Tuple.sortDesc m
theorem ordered {n:ℕ} (m:Flux n):Antitone (chamber m):=Tuple.antitone_sortDesc m
theorem canonical {n:ℕ} (m:Flux n) (p:Weyl n):chamber (m ∘ p)=chamber m := by
  let e:Weyl n:=(Tuple.sortDesc (m ∘ p)).trans p
  have E:Antitone (m ∘ e):=ordered (m ∘ p)
  exact Tuple.unique_antitone E (ordered m)
theorem restrict_to_chamber {n:ℕ} (D k:ℕ) (m t:Flux n) (l s:ℂ):
    atDegree D k (chamber m) (chamber t) l s=atDegree D k m t l s:=at_degree _ _ _ _ _ _ _ _
end AdS4CFT3.D4FluxIndexWeylChamberIntegral
#print axioms AdS4CFT3.D4FluxIndexWeylChamberIntegral.restrict_to_chamber
