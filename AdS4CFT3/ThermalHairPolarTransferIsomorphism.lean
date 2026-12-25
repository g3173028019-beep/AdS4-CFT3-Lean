import AdS4CFT3.ThermalHairPolarExteriorCauchy

/-!
# Bidirectional exterior Cauchy transfer as an actual linear isomorphism

The inverse is evolution from the final radius back to the initial one.
The composition law follows from uniqueness on a shared slab, including
when the intermediate radius is outside the two endpoints. This separates
regular finite-radius transfer from prospective horizon or UV singularities.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton.Series
open Set Filter
open scoped Topology

variable {A : ℝ→Op} {R c r t : ℝ}

theorem evolution_add (ac : ContinuousOn A (Ioi R)) (hc : R<c) (hr : R<r) (v w : Vec) :
    evolution A c (v+w) r=evolution A c v r+evolution A c w r := by
  apply evolution_unique ac hc (fun x e=>evolution_jet ac hc _ e) (g:=fun x=>evolution A c v x+evolution A c w x) _ _ hr
  · intro x e
    simpa only [map_add] using (evolution_jet ac hc v e).fun_add (evolution_jet ac hc w e)
  · simp [evolution_initial]

theorem evolution_smul (ac : ContinuousOn A (Ioi R)) (hc : R<c) (hr : R<r) (a : ℂ) (v : Vec) :
    evolution A c (a • v) r=a • evolution A c v r := by
  apply evolution_unique ac hc (fun x e=>evolution_jet ac hc _ e) (g:=fun x=>a • evolution A c v x) _ _ hr
  · intro x e;rw [map_smul];apply hasDerivAt_pi.mpr;intro i
    exact (hasDerivAt_pi.mp (evolution_jet ac hc v e) i).const_mul a
  · simp [evolution_initial]

theorem evolution_comp (ac : ContinuousOn A (Ioi R)) (hc : R<c) (ht : R<t) (hr : R<r) (v : Vec) :
    evolution A t (evolution A c v t) r=evolution A c v r := by
  exact evolution_unique ac ht (fun x e=>evolution_jet ac ht _ e) (fun x e=>evolution_jet ac hc v e)
    (evolution_initial A t _) hr

def transfer (ac : ContinuousOn A (Ioi R)) (hc : R<c) (hr : R<r) : Vec≃ₗ[ℂ]Vec where
  toFun v:=evolution A c v r
  invFun v:=evolution A r v c
  left_inv v:=(evolution_comp ac hc hr hc v).trans (evolution_initial A c v)
  right_inv v:=(evolution_comp ac hr hc hr v).trans (evolution_initial A r v)
  map_add' v w:=evolution_add ac hc hr v w
  map_smul' a v:=evolution_smul ac hc hr a v

theorem compose_transfer (ac : ContinuousOn A (Ioi R)) (hc : R<c) (ht : R<t) (hr : R<r) :
    (transfer ac hc ht).trans (transfer ac ht hr)=transfer ac hc hr := by
  apply LinearEquiv.ext;intro v;exact evolution_comp ac hc ht hr v

theorem transfer_inverse (ac : ContinuousOn A (Ioi R)) (hc : R<c) (hr : R<r) :
    (transfer ac hc hr).symm=transfer ac hr hc := by ext;rfl

#print axioms transfer
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton.Series
