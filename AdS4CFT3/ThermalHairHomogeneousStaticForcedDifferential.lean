import AdS4CFT3.ThermalHairHomogeneousStaticForcedGlobalSeed
import AdS4CFT3.ThermalHairJostFieldEquation

/-!
# Genuine inhomogeneous static second-order equation from the constructed seed

Differentiate both masked source primitives in the interior.
The two true inner currents add, giving
    (p h')'=U h+Q
with no unverified differentiability assumption on the
selected global field. The exact radial momentum p h'
has limit zero at the horizon, as follows from the two
finite actual inner primitives. This is not the z=0
homogeneous master of the nonstatic constrained sector.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Jost
open scoped Topology Interval

theorem forcedStaticVolterra_field_jet
    {R b c M c' M':ℝ} {U Q:ℝ→ℂ} {p:ℝ→ℝ} {a:ℂ} {h:ℝ→ℂ}
    (A:Jost.Patch R b c M (fun _=>1) U p)
    (B:Jost.Patch R b c' M' (fun _=>1) Q p)
    (H:ForcedStaticVolterraSeed R U Q p a h) {r:ℝ} (hr:r∈Ioo R b):
    HasDerivAt h
      ((Jost.inner R b (fun _=>1) U h r+Jost.inner R b (fun _=>1) Q (fun _=>1) r)/(p r:ℂ)) r:=by
  have D:=((A.integral_jet H.continuous hr).const_add a).fun_add (B.integral_jet (h:=fun _=>1) continuous_const hr)
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · simp only [one_mul];ring
  · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact H.slab b A.width x ⟨hx.1.le,hx.2.le⟩

theorem forcedStaticVolterra_momentum_value
    {R b c M c' M':ℝ} {U Q:ℝ→ℂ} {p:ℝ→ℝ} {a:ℂ} {h:ℝ→ℂ}
    (A:Jost.Patch R b c M (fun _=>1) U p)
    (B:Jost.Patch R b c' M' (fun _=>1) Q p)
    (H:ForcedStaticVolterraSeed R U Q p a h) {r:ℝ} (hr:r∈Ioo R b):
    Jost.momentum p h r=Jost.inner R b (fun _=>1) U h r+Jost.inner R b (fun _=>1) Q (fun _=>1) r:=by
  unfold Jost.momentum
  rw [(forcedStaticVolterra_field_jet A B H hr).deriv]
  field_simp [Complex.ofReal_ne_zero.mpr (A.positive ⟨hr.1,hr.2.le⟩).ne']

theorem forcedStaticVolterra_momentum_jet
    {R b c M c' M':ℝ} {U Q:ℝ→ℂ} {p:ℝ→ℝ} {a:ℂ} {h:ℝ→ℂ}
    (A:Jost.Patch R b c M (fun _=>1) U p)
    (B:Jost.Patch R b c' M' (fun _=>1) Q p)
    (H:ForcedStaticVolterraSeed R U Q p a h) {r:ℝ} (hr:r∈Ioo R b):
    HasDerivAt (Jost.momentum p h) (U r*h r+Q r) r:=by
  have D:=(A.inner_jet H.continuous hr).fun_add (B.inner_jet (h:=fun _=>1) continuous_const hr)
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · simp only [one_mul,mul_one]
  · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact forcedStaticVolterra_momentum_value A B H hx

structure ForcedStaticDifferential (R:ℝ) (U Q:ℝ→ℂ) (p:ℝ→ℝ) (h:ℝ→ℂ):Prop where
  field : ∀r>R,DifferentiableAt ℝ h r
  momentum : ∀r>R,HasDerivAt (Jost.momentum p h) (U r*h r+Q r) r

theorem forcedStaticVolterra_differential
    {R:ℝ} {U Q:ℝ→ℂ} {p:ℝ→ℝ}
    (A:Jost.Admissible R (fun _=>1) U p) (B:Jost.Admissible R (fun _=>1) Q p)
    {a:ℂ} {h:ℝ→ℂ} (H:ForcedStaticVolterraSeed R U Q p a h):
    ForcedStaticDifferential R U Q p h:=by
  constructor
  · intro r hr
    obtain ⟨_,_,C⟩:=A (r+1) (hr.trans (lt_add_one r))
    obtain ⟨_,_,D⟩:=B (r+1) (hr.trans (lt_add_one r))
    exact (forcedStaticVolterra_field_jet C D H ⟨hr,lt_add_one r⟩).differentiableAt
  · intro r hr
    obtain ⟨_,_,C⟩:=A (r+1) (hr.trans (lt_add_one r))
    obtain ⟨_,_,D⟩:=B (r+1) (hr.trans (lt_add_one r))
    exact forcedStaticVolterra_momentum_jet C D H ⟨hr,lt_add_one r⟩

theorem forcedStaticVolterra_momentum_tip_zero
    {R:ℝ} {U Q:ℝ→ℂ} {p:ℝ→ℝ}
    (A:Jost.Admissible R (fun _=>1) U p) (B:Jost.Admissible R (fun _=>1) Q p)
    {a:ℂ} {h:ℝ→ℂ} (H:ForcedStaticVolterraSeed R U Q p a h):
    Tendsto (Jost.momentum p h) (𝓝[>]R) (𝓝 0):=by
  obtain ⟨_,_,C⟩:=A (R+1) (lt_add_one R)
  obtain ⟨_,_,D⟩:=B (R+1) (lt_add_one R)
  have G:Continuous (fun r=>Jost.inner R (R+1) (fun _=>1) U h r+
      Jost.inner R (R+1) (fun _=>1) Q (fun _=>1) r):=
    (C.inner_continuous H.continuous).add (D.inner_continuous continuous_const)
  have L:Tendsto (fun r=>Jost.inner R (R+1) (fun _=>1) U h r+
      Jost.inner R (R+1) (fun _=>1) Q (fun _=>1) r) (𝓝[>]R) (𝓝 0):=by
    simpa only [Jost.inner,intervalIntegral.integral_same,add_zero] using
      G.continuousAt.tendsto.mono_left (show 𝓝[>]R≤𝓝 R from nhdsWithin_le_nhds)
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one R)] with r hr
  exact (forcedStaticVolterra_momentum_value C D H hr).symm

#print axioms forcedStaticVolterra_differential
#print axioms forcedStaticVolterra_momentum_tip_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous
