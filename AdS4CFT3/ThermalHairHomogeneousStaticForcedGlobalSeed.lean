import AdS4CFT3.ThermalHairHomogeneousStaticAffineExhaustion
import AdS4CFT3.ThermalHairHomogeneousStaticSourcePrimitive

/-!
# Global inhomogeneous static master seed

For a regular complex source Q and actual homogeneous load U,
the true nonextremal radial equation integrates to the affine
Volterra problem
    h(r)=a+∫_R^r (1/p) ∫_R^t (U h+Q).
The already checked homogeneous radial kernel is reused through
its affine drive translation. We obtain one entire physical
exterior solution, continuous at the tip with arbitrary scalar
seed a, and unique in this exact integral solution class.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Jost
open scoped Topology Interval

structure ForcedStaticVolterraSeed (R:ℝ) (U Q:ℝ→ℂ) (p:ℝ→ℝ) (a:ℂ) (h:ℝ→ℂ):Prop where
  continuous : Continuous h
  horizon : h R=a
  slab : ∀b,R<b→∀r∈Icc R b,h r=a+
    Jost.integral R b (fun _=>1) U p h r+Jost.integral R b (fun _=>1) Q p (fun _=>1) r

theorem forcedStaticVolterra_seed_exist
    {R:ℝ} {U Q:ℝ→ℂ} {p:ℝ→ℝ}
    (A:Jost.Admissible R (fun _=>1) U p) (B:Jost.Admissible R (fun _=>1) Q p) (a:ℂ):
    ∃h,ForcedStaticVolterraSeed R U Q p a h:=by
  let g:=fun r=>a+staticSourcePrimitive R (fun _=>1) Q p r
  have G:Continuous g:=continuous_const.add (staticSourcePrimitive_continuous B)
  obtain ⟨h,H⟩:=affineVolterra_global_seed A G
  refine ⟨h,H.continuous,?_,?_⟩
  · simpa only [g,staticSourcePrimitive_horizon,add_zero] using H.horizon
  · intro b rb r hr
    have e:=(H.slab b rb).equation r hr
    unfold g at e
    rw [staticSourcePrimitive_exterior_slab rb hr] at e
    calc
      h r = (a+Jost.integral R b (fun _=>1) Q p (fun _=>1) r)+Jost.integral R b (fun _=>1) U p h r:=e
      _ = _ :=by ring

theorem forcedStaticVolterra_affine_seed
    {R:ℝ} {U Q:ℝ→ℂ} {p:ℝ→ℝ} {a:ℂ} {h:ℝ→ℂ}
    (H:ForcedStaticVolterraSeed R U Q p a h):
    AffineExteriorSeed R (fun _=>1) U p (fun r=>a+staticSourcePrimitive R (fun _=>1) Q p r) h:=by
  refine ⟨H.continuous,?_,?_⟩
  · simpa only [staticSourcePrimitive_horizon,add_zero] using H.horizon
  · intro b rb
    refine ⟨H.continuous,?_⟩
    intro r hr
    rw [staticSourcePrimitive_exterior_slab rb hr,H.slab b rb r hr]
    ring

theorem forcedStaticVolterra_seed_unique
    {R:ℝ} {U Q:ℝ→ℂ} {p:ℝ→ℝ}
    (A:Jost.Admissible R (fun _=>1) U p) (B:Jost.Admissible R (fun _=>1) Q p)
    {a:ℂ} {f h:ℝ→ℂ} (F:ForcedStaticVolterraSeed R U Q p a f)
    (H:ForcedStaticVolterraSeed R U Q p a h):
    EqOn f h (Ici R):=
  affineVolterra_exterior_unique A (continuous_const.add (staticSourcePrimitive_continuous B))
    (forcedStaticVolterra_affine_seed F) (forcedStaticVolterra_affine_seed H)

#print axioms forcedStaticVolterra_seed_exist
#print axioms forcedStaticVolterra_seed_unique
end AdS4CFT3.Scalar.Thermal.Homogeneous
