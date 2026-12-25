import AdS4CFT3.HopfWeightedDensity
/-! Uniform density by actual harmonic representatives in every residual
character, not just weighted polynomial approximants. The r²-lowering
step is the already proved Fischer split; the character projector is derived. -/
noncomputable section
namespace AdS4CFT3.HopfChargedHarmonics
open Gravity ABJM SpherePolynomialDensity LensReynolds LensFischer SpinorWeightCoordinates HopfWeightedDensity MvPolynomial
open scoped BigOperators
local instance : MulAction Circle SevenSphere:=inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
local instance (k:ℕ) [NeZero k]:Fintype (HopfGroup k):=hopfFinite k

def tower (k:ℕ) (m:ℤ):Submodule ℂ SFun:=Submodule.span ℂ {f|∃(d:ℕ) (p:MixedPolynomial),p.IsHomogeneous d ∧ mixedTrace p=0 ∧ Charged k m p ∧ f=spherePoly p}
def charMean (k:ℕ) [NeZero k] (v:ℤ):ℂ:=𝔼 g:HopfGroup k,weight v g

theorem wsub {k:ℕ} (r m:ℤ) (g:HopfGroup k):weight (r-m) g=weight m g⁻¹*weight r g:=by
  rw [winv];simp [weight,zpow_sub₀ (Circle.coe_ne_zero _),div_eq_mul_inv,mul_comm]

theorem identity (k:ℕ) [NeZero k] (r m:ℤ) (h:HopfGroup k):
    charMean k (r-m)*weight r h=weight m h*charMean k (r-m):=by
  have e:charMean k (r-m)*weight (r-m) h=charMean k (r-m):=by
    unfold charMean;rw [Finset.expect_mul]
    apply Fintype.expect_equiv (Equiv.mulRight h);intro g;exact (wmul _ g h).symm
  rw [wsub,winv] at e
  field_simp [wne] at e;linear_combination e

theorem on_biform (k:ℕ) [NeZero k] (m:ℤ) {a b:ℕ} {p:MixedPolynomial} (hb:p∈biSpace a b):
    proj k m (spherePoly p)=charMean k ((a:ℤ)-b-m) • spherePoly p:=by
  ext u
  change (𝔼 g:HopfGroup k,weight m g⁻¹*spherePoly p (g • u))=charMean k ((a:ℤ)-b-m)*spherePoly p u
  have e (g:HopfGroup k):spherePoly p (g • u)=weight ((a:ℤ)-b) g*spherePoly p u:=by
    rw [spherePoly_apply,spherePoly_apply];exact mixed_hopf_transform hb _ _
  simp_rw [e,←mul_assoc,←wsub,←Finset.expect_mul];rfl

theorem harmonic (k:ℕ) [NeZero k] (m:ℤ) {a b:ℕ} {p:MixedPolynomial} (hb:p∈biSpace a b) (hz:mixedTrace p=0):
    proj k m (spherePoly p)∈tower k m:=by
  let c:=charMean k ((a:ℤ)-b-m)
  apply Submodule.subset_span
  refine ⟨a+b,c • p,biform_homogeneous ((biSpace a b).smul_mem c hb),by rw [map_smul,hz,smul_zero],?_,?_⟩
  · intro g;rw [map_smul,mixedPhase_biform _ hb,smul_smul,smul_smul];congr 1;exact identity k ((a:ℤ)-b) m g
  · rw [map_smul,on_biform k m hb]

theorem biform (k:ℕ) [NeZero k] (m:ℤ) {a b:ℕ} {p:MixedPolynomial} (hb:p∈biSpace a b):proj k m (spherePoly p)∈tower k m:=by
  induction a generalizing b p with
  | zero=>exact harmonic k m hb (mixed_axis_trace_zero hb (Or.inl rfl))
  | succ a ih=>
    cases b with
    | zero=>exact harmonic k m hb (mixed_axis_trace_zero hb (Or.inr rfl))
    | succ b=>
      obtain ⟨q,hq,hz⟩:=fischer_split hb
      have hh:=harmonic k m ((biSpace _ _).sub_mem hb (mixed_raise_mem hq)) hz
      rw [map_sub,map_mul,sphere_radius_one,one_mul,map_sub] at hh
      simpa only [sub_add_cancel] using (tower k m).add_mem hh (ih hq)

theorem every (k:ℕ) [NeZero k] (m:ℤ) (p:MixedPolynomial):proj k m (spherePoly p)∈tower k m:=by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e c=>apply biform k m (a:=(Finsupp.weight biWeight e).1) (b:=(Finsupp.weight biWeight e).2);exact isWeightedHomogeneous_monomial biWeight e c rfl
  | add p q h g=>rw [map_add,map_add];exact (tower _ _).add_mem h g

theorem uniform (k:ℕ) [NeZero k] (m:ℤ):sector k m≤(tower k m).topologicalClosure:=by
  intro f hf
  apply closure_mono _ (projected_dense hf)
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩;exact every k m p

end AdS4CFT3.HopfChargedHarmonics
#print axioms AdS4CFT3.HopfChargedHarmonics.uniform
