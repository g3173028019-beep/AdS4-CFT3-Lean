import AdS4CFT3.D4FluxTwoNodeFourierFactorization
import Mathlib.MeasureTheory.Integral.Prod

/-! # Exact decoupling of arbitrary residual gauge-angle blocks

A magnetic ground determinant may partition the compact color
variables into occupied and spectator blocks, of unequal sizes.
The probability measure is the original finite product of circle
Haar measures. Relabelling, taking an arbitrary disjoint block
split, and integrating tensor-separated observable insertions
factorize exactly. Unlike the earlier exponential-packet rule,
the integrands need not already have a finite Fourier expansion. -/
noncomputable section
namespace AdS4CFT3.D4FluxGaugeBlockFubini
open MeasureTheory
open RankOneBF (T μ)
open D4FluxIndexHaarProjection (Holonomy probability)
open D4FluxAnyRankResidualWeylIntegral (Color)
variable {A B C:Type*} [Fintype A] [Fintype B] [Fintype C]
theorem transport (e:A≃C) (F:Holonomy A→ℂ):
    (∫x:Holonomy C,F (x ∘ e) ∂probability C)=∫x,F x ∂probability A := by
  let M:=MeasurableEquiv.piCongrLeft (fun _:A=>T) e.symm
  have eq (x:Holonomy C):M x=x ∘ e:=by
    funext i;simpa [M] using (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:A=>T) e.symm x (e i))
  have mp:MeasurePreserving M (probability C) (probability A):=measurePreserving_piCongrLeft (fun _:A=>μ) e.symm
  simpa only [eq] using mp.integral_comp' F
theorem sum_factors (f:Holonomy A→ℂ) (g:Holonomy B→ℂ):
    (∫x:Holonomy (A⊕B),f (x ∘ Sum.inl)*g (x ∘ Sum.inr) ∂probability (A⊕B))=
    (∫x,f x ∂probability A)*(∫x,g x ∂probability B) := by
  let M:=MeasurableEquiv.sumPiEquivProdPi (fun _:A⊕B=>T)
  have mp:MeasurePreserving M (probability (A⊕B)) ((probability A).prod (probability B)):=
    measurePreserving_sumPiEquivProdPi (fun _:A⊕B=>μ)
  have e:=mp.integral_comp' (fun q:Holonomy A×Holonomy B=>f q.1*g q.2)
  exact e.trans (integral_prod_mul f g)
theorem split (e:(A⊕B)≃C) (f:Holonomy A→ℂ) (g:Holonomy B→ℂ):
    (∫x:Holonomy C,f (fun i=>x (e (.inl i)))*g (fun j=>x (e (.inr j))) ∂probability C)=
    (∫x,f x ∂probability A)*(∫x,g x ∂probability B) := by
  exact (transport e (fun x=>f (x ∘ Sum.inl)*g (x ∘ Sum.inr))).trans (sum_factors f g)
def twoColors (n:ℕ):(Fin n⊕Fin n)≃Color n where
  toFun:=Sum.elim (fun i=>(false,i)) (fun i=>(true,i))
  invFun:=fun q=>if q.1 then .inr q.2 else .inl q.2
  left_inv u:=by cases u <;>rfl
  right_inv u:=by rcases u with ⟨b,i⟩;cases b <;>rfl
theorem nodes {n:ℕ} (f g:Holonomy (Fin n)→ℂ):
    (∫x:Holonomy (Color n),f (fun i=>x (false,i))*g (fun i=>x (true,i)) ∂probability (Color n))=
    (∫x,f x ∂probability (Fin n))*(∫x,g x ∂probability (Fin n)) := split (twoColors n) f g
end AdS4CFT3.D4FluxGaugeBlockFubini
#print axioms AdS4CFT3.D4FluxGaugeBlockFubini.nodes
