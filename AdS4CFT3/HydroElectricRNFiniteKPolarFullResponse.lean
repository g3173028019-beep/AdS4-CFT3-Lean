import AdS4CFT3.HydroElectricRNFiniteKPolarFullWard
import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinalAnalytic
/-!
# True response for the full source vector in polar RN-AdS4

The six independent longitudinal boundary source components
are reduced to two invariant combinations; all six normal
coefficients are then determined by the true master solutions,
including the affine-in-invariants local contact terms. The
frequency uses the same retarded s convention as the radial
proof (s=−i μ w). The spatial momentum is k=μ q and a=μ² in
the conventional horizon units. The full UV constraint claim
is at the EJL normal-coefficient level, not a derivation of
the original six coupled bulk radial component equations.
-/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

structure PhysicalFamily where
  μ : ℝ
  q : ℝ
  μpos : 0<μ
  hot : μ^2<3
  q0 : q≠0

def PhysicalFamily.a (F:PhysicalFamily):ℝ:=F.μ^2
def PhysicalFamily.K (F:PhysicalFamily):ℝ:=(F.μ*F.q)^2
lemma PhysicalFamily.apos (F:PhysicalFamily):0<F.a:=sq_pos_of_pos F.μpos
lemma PhysicalFamily.Kpos (F:PhysicalFamily):0<F.K:=
  sq_pos_of_ne_zero (mul_ne_zero F.μpos.ne' F.q0)
def PhysicalFamily.w (F:PhysicalFamily) (s:ℂ):ℂ:=I*s/(F.μ:ℂ)
def PhysicalFamily.h (F:PhysicalFamily) (M:MetricSources) (s:ℂ):ℂ:=
  invMetric F.a F.q (F.w s) M
def PhysicalFamily.z (F:PhysicalFamily) (A:ElectricSources) (s:ℂ):ℂ:=
  invElectric F.a F.q (F.w s) A

lemma PhysicalFamily.ν_eq (F:PhysicalFamily):(F.a:ℂ)/(F.μ:ℂ)=(F.μ:ℂ):=by
  unfold PhysicalFamily.a
  push_cast
  rw [pow_two,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr F.μpos.ne')]
lemma PhysicalFamily.K_eq (F:PhysicalFamily):(F.K:ℂ)=(F.a:ℂ)*(F.q:ℂ)^2:=by
  unfold PhysicalFamily.K PhysicalFamily.a
  push_cast
  ring

lemma PhysicalFamily.frequency (F:PhysicalFamily) (s:ℂ):
    -I*(F.μ:ℂ)*F.w s=s:=by
  unfold PhysicalFamily.w
  field_simp [ofReal_ne_zero.mpr F.μpos.ne']
  linear_combination (norm:=ring) -s*I_sq

def PhysicalFamily.densities (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight):Readout:=
  densityResponse F.apos.le F.hot F.Kpos S F.μ

def PhysicalFamily.normal (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (A:ElectricSources):NormalCoefficients:=
  wardReadout F.a F.q (F.w s) M A
    (fullEnergy F.a (F.densities S) M (F.h M s) (F.z A s))
    (fullCharge F.a F.K F.μ (F.densities S) M (F.h M s) (F.z A s))

/-- Actual physical master source graph together with all UV Ward rows. -/
structure PhysicalUVGraph (F:PhysicalFamily) (s:ℂ) (M:MetricSources)
    (A:ElectricSources) (P:NormalCoefficients) (Y D X Q:ℝ→ℂ):Prop where
  plusRegular:Regular F.a F.K (rootP F.a F.K) s Y D
  minusRegular:Regular F.a F.K (rootM F.a F.K) s X Q
  plusRobin:robin F.K (rootP F.a F.K) s Y D=sourcePlus F.a F.K F.μ (F.h M s) (F.z A s)
  minusRobin:robin F.K (rootM F.a F.K) s X Q=sourceMinus F.a F.K F.μ (F.h M s) (F.z A s)
  plusTrace:Y 0=fullTrace F.a F.K F.μ (rootP F.a F.K) M P.tt P.a_t
  minusTrace:X 0=fullTrace F.a F.K F.μ (rootM F.a F.K) M P.tt P.a_t
  ward:UVWard F.a F.q (F.w s) M A P

set_option maxHeartbeats 400000 in
theorem PhysicalFamily.actual_full_normal (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (A:ElectricSources):
    ∃Y D X Q:ℝ→ℂ,PhysicalUVGraph F s M A (F.normal S M A) Y D X Q:=by
  obtain ⟨Y,D,X,Q,p,m,pr,mr,pt,mt⟩:=actual_full_sources F.apos F.hot F.Kpos F.μpos.ne'
    S M (F.h M s) (F.z A s)
  refine ⟨Y,D,X,Q,p,m,pr,mr,pt,mt,?_⟩
  unfold PhysicalFamily.normal
  exact ward_readout_spec (ofReal_ne_zero.mpr F.q0) _ _ _ _

set_option maxHeartbeats 400000 in
theorem PhysicalFamily.normal_unique (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (A:ElectricSources) (P:NormalCoefficients)
    {Y D X Q:ℝ→ℂ} (G:PhysicalUVGraph F s M A P Y D X Q):P=F.normal S M A:=by
  have h:=full_readout_unique F.apos F.hot F.Kpos F.μpos.ne' S M (F.h M s) (F.z A s)
    P.tt P.a_t G.plusRegular G.minusRegular G.plusRobin G.minusRobin G.plusTrace G.minusTrace
  have W:=ward_readout_unique (ofReal_ne_zero.mpr F.q0) M A P G.ward
  rw [W,h.1,h.2]
  rfl

/-- On pure boundary gauge directions the response has only
the explicit UV contact terms, and no nonlocal master source. -/
theorem PhysicalFamily.gauge_contact (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (M:MetricSources) (A:ElectricSources)
    (ξt ξx σ χ:ℂ):
    let M₂:=metricShift M F.q (F.w s) ξt ξx σ
    let A₂:=electricShift A F.q (F.w s) χ
    (F.normal S M₂ A₂).tt-(F.normal S M A).tt=(1+(F.a:ℂ))*2*σ ∧
    (F.normal S M₂ A₂).a_t-(F.normal S M A).a_t=
      (F.a:ℂ)/(F.μ:ℂ)*(σ+I*F.w s*ξt):=by
  dsimp only
  have inv:=invariant_source_shifts (F.a:ℂ) F.q (F.w s) M A ξt ξx σ χ
  unfold PhysicalFamily.normal PhysicalFamily.h PhysicalFamily.z
  rw [inv.1,inv.2]
  simp only [wardReadout,fullEnergy,fullCharge,energyContact,chargeContact,metricShift]
  constructor
  · ring
  · field_simp [ofReal_ne_zero.mpr F.μpos.ne',ofReal_ne_zero.mpr F.Kpos.ne']
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

