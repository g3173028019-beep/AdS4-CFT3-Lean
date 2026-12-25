import AdS4CFT3.D4FluxActualBargmannOrbitBasisNorm
import Mathlib.Data.Fintype.Perm

/-! # Exact orbit-stabilizer multiplicity of actual color assignments

The distinct ordered assignments of a row multiset form the
true Weyl orbit. Every fiber of the map from physical color
permutations to that orbit is a left translate of the exact
stabilizer of the representative. Construct the equivalence
of these fibers explicitly, including coincidences and empty
rows. Hence orbit cardinal times stabilizer cardinal is
exactly N!, without treating repeated rows as distinct states.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOrbitStabilizerCardinality
open D4FluxActualResidualHomogeneousOrbitLabels (Assignment Label label label_eq_iff label_permute permute)
open D4FluxActualResidualHilbertSpace (representative representative_label)
open D4FluxActualBargmannOrbitBasisNorm (fiber mem_fiber)
variable {N k d:ℕ} [NeZero k]
abbrev G (N:ℕ):=Equiv.Perm (Fin N)
theorem permute_one (t:Assignment N k d):permute (1:G N) t=t:=by
  apply Subtype.ext
  funext i
  rfl
theorem permute_mul (π τ:G N) (t:Assignment N k d):
    permute (π*τ) t=permute π (permute τ t):=by
  apply Subtype.ext
  funext i
  rfl
abbrev Orbit (s:Label N k d):Type:={t:Assignment N k d//t∈fiber s}
abbrev Stabilizer (t:Assignment N k d):Type:={π:G N//permute π t=t}
instance (t:Assignment N k d):Fintype (Stabilizer t):=Fintype.ofFinite _
def orbitMap (s:Label N k d) (π:G N):Orbit s:=
  ⟨permute π (representative s),(mem_fiber ..).mpr ((label_permute ..).trans (representative_label s))⟩
theorem orbit_surjective (s:Label N k d):Function.Surjective (orbitMap s):=by
  intro u
  have H:label u.val=label (representative s):=((mem_fiber ..).mp u.property).trans (representative_label s).symm
  obtain ⟨π,E⟩:=(label_eq_iff _ _).mp H
  exact ⟨π,Subtype.ext E.symm⟩
def chosen (s:Label N k d) (u:Orbit s):G N:=Classical.choose (orbit_surjective s u)
theorem chosen_eq (s:Label N k d) (u:Orbit s):orbitMap s (chosen s u)=u:=
  Classical.choose_spec (orbit_surjective s u)
theorem chosen_action (s:Label N k d) (u:Orbit s):
    permute (chosen s u) (representative s)=u.val:=congrArg Subtype.val (chosen_eq s u)
abbrev Fiber (s:Label N k d) (u:Orbit s):={π:G N//orbitMap s π=u}
instance (s:Label N k d) (u:Orbit s):Fintype (Fiber s u):=Fintype.ofFinite _
def fiberToStab (s:Label N k d) (u:Orbit s) (σ:Fiber s u):Stabilizer (representative s):=
  ⟨(chosen s u)⁻¹*σ.val,by
    rw [permute_mul]
    have E:permute σ.val (representative s)=u.val:=congrArg Subtype.val σ.property
    rw [E,←chosen_action s u,←permute_mul,inv_mul_cancel,permute_one]⟩
def stabToFiber (s:Label N k d) (u:Orbit s) (τ:Stabilizer (representative s)):Fiber s u:=
  ⟨chosen s u*τ.val,Subtype.ext (by
    change permute (chosen s u*τ.val) (representative s)=u.val
    rw [permute_mul,τ.property,chosen_action])⟩
def orbitFiberEquiv (s:Label N k d) (u:Orbit s):Fiber s u≃Stabilizer (representative s) where
  toFun:=fiberToStab s u
  invFun:=stabToFiber s u
  left_inv σ:=by
    apply Subtype.ext
    change chosen s u*((chosen s u)⁻¹*σ.val)=σ.val
    simp [mul_assoc]
  right_inv τ:=by
    apply Subtype.ext
    change (chosen s u)⁻¹*(chosen s u*τ.val)=τ.val
    simp [mul_assoc]
theorem exact_orbit_stabilizer (s:Label N k d):
    (fiber s).card*Fintype.card (Stabilizer (representative s))=N.factorial:=by
  classical
  have C:=Fintype.card_congr (Equiv.sigmaFiberEquiv (orbitMap s))
  change Fintype.card (Σu:Orbit s,Fiber s u)=Fintype.card (G N) at C
  rw [Fintype.card_sigma,Fintype.card_perm,Fintype.card_fin] at C
  have E(u:Orbit s):Fintype.card (Fiber s u)=Fintype.card (Stabilizer (representative s)):=
    Fintype.card_congr (orbitFiberEquiv s u)
  simp_rw [E] at C
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at C
  change Fintype.card ↥(fiber s)*Fintype.card (Stabilizer (representative s))=_ at C
  rwa [Fintype.card_coe] at C
end AdS4CFT3.D4FluxActualOrbitStabilizerCardinality
#print axioms AdS4CFT3.D4FluxActualOrbitStabilizerCardinality.exact_orbit_stabilizer
