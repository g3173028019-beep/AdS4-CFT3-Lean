import AdS4CFT3.ThermalHairHomogeneousStaticAffineVolterra
import AdS4CFT3.ThermalHairJostExhaustion

/-!
# Global affine Volterra solution on the entire nonextremal exterior

For a single actual continuous affine driver g, shortened slab
solutions satisfy the same affine integral equation. Uniqueness
identifies the overlapping physical solutions. A locally
consistent exhaustion produces one global continuous field
with the prescribed horizon value g(R), not independent
finite-cutoff response fields. The source is subsequently
constructed from the true nonzero conserved thermal charge.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Jost
open scoped Topology Interval

variable {R u b:ℝ} {w V:ℝ→ℂ} {p:ℝ→ℝ} {g h:ℝ→ℂ}

theorem affineVolterra_shorten (H:AffineVolterraSolves R b w V p g h) (ub:u≤b):
    AffineVolterraSolves R u w V p g h:=by
  refine ⟨H.continuous,?_⟩
  intro r e
  rw [Jost.integral_agrees ub e]
  exact H.equation r ⟨e.1,e.2.trans ub⟩

theorem affineVolterra_overlap (Q:Jost.Admissible R w V p) (G:Continuous g)
    {f h:ℝ→ℂ} (ur:R<u) (br:R<b)
    (F:AffineVolterraSolves R u w V p g f) (H:AffineVolterraSolves R b w V p g h)
    {x:ℝ} (xr:R≤x) (xu:x≤u) (xb:x≤b):f x=h x:=by
  obtain ⟨_,_,A⟩:=Q (min u b) (lt_min ur br)
  exact affineVolterra_unique_on_slab A G
    (affineVolterra_shorten F (min_le_left ..)) (affineVolterra_shorten H (min_le_right ..))
    ⟨xr,le_min xu xb⟩

structure AffineExteriorSeed (R:ℝ) (w V:ℝ→ℂ) (p:ℝ→ℝ) (g h:ℝ→ℂ):Prop where
  continuous : Continuous h
  horizon : h R=g R
  slab : ∀b,R<b→AffineVolterraSolves R b w V p g h

theorem affineVolterra_global_seed (Q:Jost.Admissible R w V p) (G:Continuous g):
    ∃h,AffineExteriorSeed R w V p g h:=by
  classical
  have finite(t:ℝ)(ht:R<t):∃f,AffineVolterraSolves R t w V p g f:=by
    obtain ⟨_,_,A⟩:=Q t ht
    exact affineVolterra_exists_slab A g G
  choose f F using finite
  let q(x:ℝ):=max R x
  have qC:Continuous q:=continuous_const.max continuous_id
  have qb(x:ℝ):R<q x+1:=(le_max_left R x).trans_lt (lt_add_one _)
  let h(x:ℝ):=f (q x+1) (qb x) (q x)
  have coincide(t:ℝ)(ht:R<t)(x:ℝ)(e:q x≤t):h x=f t ht (q x):=
    affineVolterra_overlap Q G (qb x) ht (F _ _) (F _ _) (le_max_left ..) (le_of_lt (lt_add_one _)) e
  have hc:Continuous h:=by
    apply continuous_iff_continuousAt.mpr
    intro x
    let t:=q x+1
    have xl:q x<t:=lt_add_one _
    have ht:R<t:=qb x
    apply ((F t ht).continuous.comp qC).continuousAt.congr_of_eventuallyEq
    filter_upwards [qC.continuousAt (x:=x) (Iio_mem_nhds xl)] with y v
    exact coincide t ht y (show q y<t from v).le
  have slab(t:ℝ)(j:R<t):AffineVolterraSolves R t w V p g h:=by
    have e:EqOn h (f t j) (Icc R t):=by
      intro x hx
      simpa only [q,max_eq_right hx.1] using coincide t j x (by simpa only [q,max_eq_right hx.1] using hx.2)
    refine ⟨hc,?_⟩
    intro x hx
    rw [Jost.integral_local (w:=w) (V:=V) (p:=p) (e.mono Ioc_subset_Icc_self),e hx]
    exact (F t j).equation x hx
  have h0: h R=g R:=by
    simpa only [Jost.integral,intervalIntegral.integral_same,add_zero] using
      (slab (R+1) (lt_add_one _)).equation R ⟨le_rfl,(lt_add_one R).le⟩
  exact ⟨h,hc,h0,slab⟩

theorem affineVolterra_exterior_unique (Q:Jost.Admissible R w V p) (G:Continuous g)
    {f h:ℝ→ℂ} (F:AffineExteriorSeed R w V p g f) (H:AffineExteriorSeed R w V p g h):
    EqOn f h (Ici R):=by
  intro x hx
  have j:R<x+1:=(show R≤x from hx).trans_lt (lt_add_one _)
  obtain ⟨_,_,A⟩:=Q (x+1) j
  exact affineVolterra_unique_on_slab A G (F.slab _ j) (H.slab _ j) ⟨hx,(lt_add_one _).le⟩

#print axioms affineVolterra_global_seed
#print axioms affineVolterra_exterior_unique
end AdS4CFT3.Scalar.Thermal.Homogeneous
