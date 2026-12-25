import AdS4CFT3.D4FluxActualHopfSphereRotation

/-! # True pullback group on the actual round-sphere angular L² space

The simultaneous Hopf rotation is measure preserving for the actual
sphere angular measure of the TT spectral construction. Pullback is
a linear isometry on equivalence classes, and on continuous test
fields agrees with genuine pointwise composition. Group law,
identity and 2π periodicity descend independently of any polynomial
mode ansatz or assumed completion. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHopfL2Rotation
open D4FluxActualHopfSphereRotation (hopf preserving)
open D4FluxRealSphereAngularMeasure (HilbScalar angular embed)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open MeasureTheory
def turn (t:ℝ):HilbScalar→ₗᵢ[ℂ] HilbScalar:=
  Lp.compMeasurePreservingₗᵢ ℂ (hopf t) (preserving t)
def pull (t:ℝ) (f:C(Sphere,ℂ)):C(Sphere,ℂ):=f.comp (hopf t).toContinuousMap
theorem turn_embed (t:ℝ) (f:C(Sphere,ℂ)):turn t (embed f)=embed (pull t f):=by
  apply Lp.ext
  have h₁:=Lp.coeFn_compMeasurePreserving (embed f) (preserving t)
  have h₂:=(preserving t).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) angular f)
  exact h₁.trans (h₂.trans (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) angular (pull t f)).symm)
theorem turn_zero (v:HilbScalar):turn 0 v=v:=by
  have E:(hopf 0:Sphere→Sphere)=id:=funext D4FluxActualHopfSphereRotation.zero
  change Lp.compMeasurePreserving (hopf 0) (preserving 0) v=v
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving v (preserving 0)).trans
    (Filter.EventuallyEq.of_eq (by rw [E,Function.comp_id]))
theorem turn_add (t s:ℝ) (v:HilbScalar):turn t (turn s v)=turn (t+s) v:=by
  have E:(hopf s:Sphere→Sphere) ∘ (hopf t:Sphere→Sphere)=hopf (t+s):=by
    funext n
    rw [Function.comp_apply,D4FluxActualHopfSphereRotation.additive,add_comm]
  change Lp.compMeasurePreserving (hopf t) (preserving t)
    (Lp.compMeasurePreserving (hopf s) (preserving s) v)=_
  rw [←Lp.compMeasurePreserving_comp_apply v (preserving s) (preserving t)]
  apply Lp.ext
  have h₁:=Lp.coeFn_compMeasurePreserving v ((preserving s).comp (preserving t))
  have h₂:=Lp.coeFn_compMeasurePreserving v (preserving (t+s))
  exact h₁.trans ((Filter.EventuallyEq.of_eq (congrArg (fun f:Sphere→Sphere=>v ∘ f) E)).trans h₂.symm)
theorem turn_period (t:ℝ) (v:HilbScalar):turn (t+2*Real.pi) v=turn t v:=by
  have E:(hopf (t+2*Real.pi):Sphere→Sphere)=hopf t:=funext (D4FluxActualHopfSphereRotation.periodic t)
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving v (preserving (t+2*Real.pi))).trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun f:Sphere→Sphere=>v ∘ f) E)).trans
      (Lp.coeFn_compMeasurePreserving v (preserving t)).symm)
end D4FluxActualHopfL2Rotation
#print axioms AdS4CFT3.D4FluxActualHopfL2Rotation.turn_embed
#print axioms AdS4CFT3.D4FluxActualHopfL2Rotation.turn_add
