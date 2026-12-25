import AdS4CFT3.TwistedABJMActualSplitFiniteAssembly
/-! # Sorting the true chemical potentials must also relabel magnetic fluxes
The independent physical chamber originally lists the larger member
first in each doublet. Our continuum a,b,c,d are instead ascending.
Swapping both doublets keeps the two chirality factors and reverses
each intradoublet magnetic source. The exact equality below is for
the original finite complex Ramond products, not just their moduli. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.MagneticLattice
open Finset Complex
open AdS4CFT3.Twisted.CyclicSector.IndependentDisk

def reverseDoublets:Equiv.Perm (Fin 4):=
  (Equiv.swap 0 1).trans (Equiv.swap 2 3)
def originalOrderChemical (α β η:ℝ):Fin 4→ℝ:=
    ![Real.pi/2+η+α,Real.pi/2+η-α,Real.pi/2-η+β,Real.pi/2-η-β]

theorem reverse_doublets_entries:
    reverseDoublets 0=1 ∧ reverseDoublets 1=0 ∧ reverseDoublets 2=3 ∧ reverseDoublets 3=2:=by
  decide

theorem chirality_preserved_by_sorting (a:Fin 4):chirality (reverseDoublets a)=chirality a:=by
  fin_cases a <;>decide
theorem sorted_chemical_relabels (α β η:ℝ)(a:Fin 4):
    originalOrderChemical α β η a=physicalChemical α β η (reverseDoublets a):=by
  have ⟨a0,a1,a2,a3⟩:=reverse_doublets_entries
  fin_cases a <;>simp [originalOrderChemical,physicalChemical,a0,a1,a2,a3]

theorem sorted_magnetic_weights_relabel (α β η:ℝ)(v:ℂ)(a:Fin 4):
    physicalWeight (fun a=>(originalOrderChemical α β η a:ℂ)) v a=
      physicalWeight (fun a=>(physicalChemical α β η a:ℂ)) v (reverseDoublets a):=by
  unfold physicalWeight
  dsimp
  rw [chirality_preserved_by_sorting,sorted_chemical_relabels]

theorem sorted_fluxResponse_reindex (W:Fin 4→ℂ)(δ:FluxVector):
    fluxResponse (fun a=>W (reverseDoublets a)) δ=
      fluxResponse W (fun a=>δ (reverseDoublets.symm a)):=by
  unfold fluxResponse
  exact Fintype.prod_equiv reverseDoublets _ _ (by intro a;simp)

theorem sorted_split_sign (b:Bool)(a:Fin 4):
    magneticSplitDir b (reverseDoublets.symm a)= -(magneticSplitDir b a):=by
  cases b <;>fin_cases a <;>decide

theorem original_order_pair_flux (α β η:ℝ)(v:ℂ)(b:Bool):
    fluxResponse (physicalWeight (fun a=>(originalOrderChemical α β η a:ℂ)) v) (magneticSplitDir b)=
      (fluxResponse (physicalWeight (fun a=>(physicalChemical α β η a:ℂ)) v) (magneticSplitDir b))⁻¹:=by
  simp only [show (physicalWeight (fun a=>(originalOrderChemical α β η a:ℂ)) v)=
      (fun a=>physicalWeight (fun a=>(physicalChemical α β η a:ℂ)) v (reverseDoublets a))
      from funext (sorted_magnetic_weights_relabel α β η v),sorted_fluxResponse_reindex,sorted_split_sign]
  unfold fluxResponse
  rw [←Finset.prod_inv_distrib]
  apply prod_congr rfl;intro a _
  dsimp
  rw [neg_neg,zpow_neg,inv_inv]

theorem original_order_all_pair_weight {n:ℕ}(α β η:ℝ)(r x:Fin n→ℝ)(a:Fin 4):
    productWeights (fun i j=>physicalWeight (fun a=>(originalOrderChemical α β η a:ℂ))
      (physicalPairHolonomy η (x i+x j) (r j-r i))) a=
      actualPairWeights α β η r x (reverseDoublets a):=by
  unfold productWeights actualPairWeights
  apply prod_congr rfl;intro i _
  apply prod_congr rfl;intro j _
  exact sorted_magnetic_weights_relabel α β η _ a

theorem original_order_entire_split_response {n:ℕ}(α β η:ℝ)(r x:Fin n→ℝ)(b:Bool):
    fluxResponse (productWeights (fun i j=>physicalWeight (fun a=>(originalOrderChemical α β η a:ℂ))
      (physicalPairHolonomy η (x i+x j) (r j-r i)))) (magneticSplitDir b)=
      (fluxResponse (actualPairWeights α β η r x) (magneticSplitDir b))⁻¹:=by
  rw [show (productWeights (fun i j=>physicalWeight (fun a=>(originalOrderChemical α β η a:ℂ))
      (physicalPairHolonomy η (x i+x j) (r j-r i))))=
      (fun a=>actualPairWeights α β η r x (reverseDoublets a)) from
      funext (original_order_all_pair_weight α β η r x)]
  rw [sorted_fluxResponse_reindex]
  simp only [sorted_split_sign]
  unfold fluxResponse
  rw [←Finset.prod_inv_distrib]
  apply prod_congr rfl;intro a _
  dsimp
  rw [neg_neg,zpow_neg,inv_inv]

#print axioms original_order_entire_split_response
end AdS4CFT3.Twisted.CyclicSector.MagneticLattice

