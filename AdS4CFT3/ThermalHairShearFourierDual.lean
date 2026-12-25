import AdS4CFT3.ThermalHairJostFieldEquation
import Mathlib.Analysis.Complex.Basic

/-!
# Planar translation reduction and the separated radial master

In radial gauge F_tx=z A_x−iq A_t is invariant under the residual
metric shear. Write P_t=r⁴ A_t′/D, P_x=r² S A_x′, S=DF. The
three projected Killing equations give P_t′=iq r²E/S,
P_x′=z r²E/S and z P_t=iq P_x. Their dual is a single scalar;
the planar Fourier reduction fixes q²D/r⁴. On a compact hyperbolic horizon
q is only a radial label in this file; a global vector harmonic instead
uses q²=λ+2 and the invariant orbit one-form, not this Fourier gauge.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter
open scoped Topology

def iq (q : ℝ) : ℂ := Complex.I*(q:ℂ)
def electric (z : ℂ) (q : ℝ) (At Ax : ℝ→ℂ) (r : ℝ) := z*Ax r-iq q*At r
def shearP (S : ℝ→ℝ) (r : ℝ) := S r/r^2
def timeWeight (S : ℝ→ℝ) (r : ℝ) := (S r*r^2)⁻¹
def waveLoad (D S : ℝ→ℝ) (q : ℝ) (z : ℂ) (r : ℝ) :=
  (q:ℂ)^2*(D r:ℂ)/(r:ℂ)^4+z^2*(timeWeight S r:ℂ)

def flux (S : ℝ→ℝ) (ψ : ℝ→ℂ) := Jost.momentum (shearP S) ψ

lemma gauge_invariant (z : ℂ) (q : ℝ) (t x χ : ℂ) :
    z*(x+iq q*χ)-iq q*(t+z*χ)=z*x-iq q*t := by ring

lemma density_components {D S r : ℝ} (d : D≠0) (s : S≠0) (p : r≠0) :
    D*r^4*(S/D)*(-(D*S)⁻¹)= -(r^4/D) ∧
    D*r^4*(S/D)*(r^2)⁻¹=S*r^2 ∧
    D*r^4*(-(D*S)⁻¹)*(r^2)⁻¹= -(r^2/S) := by
  constructor
  · field_simp [d,s,p] <;> ring
  constructor <;> field_simp [d,s,p] <;> ring

structure Currents (R q : ℝ) (z : ℂ) (D S : ℝ→ℝ) (At Ax Pt Px : ℝ→ℂ) : Prop where
  timeGauge : ∀ r,R<r → HasDerivAt At ((D r:ℂ)/(r:ℂ)^4*Pt r) r
  spaceGauge : ∀ r,R<r → HasDerivAt Ax ((timeWeight S r:ℂ)*Px r) r
  timeLaw : ∀ r,R<r → HasDerivAt Pt (iq q*((r:ℂ)^2/(S r:ℂ))*electric z q At Ax r) r
  spaceLaw : ∀ r,R<r → HasDerivAt Px (z*((r:ℂ)^2/(S r:ℂ))*electric z q At Ax r) r
  constraint : ∀ r,R<r → z*Pt r=iq q*Px r

structure Master (R q : ℝ) (z : ℂ) (D S : ℝ→ℝ) (ψ : ℝ→ℂ) : Prop where
  field : ∀ r,R<r → DifferentiableAt ℝ ψ r
  wave : ∀ r,R<r → HasDerivAt (flux S ψ) (waveLoad D S q z r*ψ r) r

def dual (z : ℂ) (Px : ℝ→ℂ) (r : ℝ) := Px r/z

variable {R q : ℝ} {z : ℂ} {D S : ℝ→ℝ} {At Ax Pt Px ψ : ℝ→ℂ}

lemma Currents.dual_slope (C : Currents R q z D S At Ax Pt Px) (nz : z≠0) {r : ℝ} (e : R<r) :
    HasDerivAt (dual z Px) ((r:ℂ)^2/(S r:ℂ)*electric z q At Ax r) r := by
  apply ((C.spaceLaw r e).div_const z).congr_deriv; field_simp [nz]

lemma Currents.dual_flux (C : Currents R q z D S At Ax Pt Px) (nz : z≠0) {r : ℝ} (e : R<r)
    (p : r≠0) (s : S r≠0) : flux S (dual z Px) r=electric z q At Ax r := by
  rw [flux,Jost.momentum,(C.dual_slope nz e).deriv]
  unfold shearP; push_cast; field_simp [Complex.ofReal_ne_zero.mpr p,Complex.ofReal_ne_zero.mpr s]

lemma Currents.dual_currents (C : Currents R q z D S At Ax Pt Px) (nz : z≠0) {r : ℝ} (e : R<r) :
    Pt r=iq q*dual z Px r ∧ Px r=z*dual z Px r := by
  unfold dual; constructor <;> field_simp [nz]
  · linear_combination C.constraint r e

theorem Currents.master (C : Currents R q z D S At Ax Pt Px) (nz : z≠0) (R0 : 0<R) (sp : ∀ r,R<r → 0<S r) :
    Master R q z D S (dual z Px) := by
  refine ⟨fun r e=>(C.dual_slope nz e).differentiableAt,?_⟩
  intro r e
  have j:=((C.spaceGauge r e).const_mul z).fun_sub ((C.timeGauge r e).const_mul (iq q))
  apply (j.congr_of_eventuallyEq ?_).congr_deriv
  · obtain ⟨t,x⟩:=C.dual_currents nz e
    rw [t,x]; unfold waveLoad iq
    linear_combination -(q:ℂ)^2*((D r:ℂ)/(r:ℂ)^4)*(dual z Px r)*Complex.I_sq
  · filter_upwards [Ioi_mem_nhds e] with v hv using
      C.dual_flux nz hv (R0.trans hv).ne' (sp v hv).ne'

/-- Reconstruct a radial gauge from the dual scalar and the one
primitive needed for A_t. Its additive constant is residual gauge. -/
def reconstructedX (z : ℂ) (q : ℝ) (S : ℝ→ℝ) (ψ At : ℝ→ℂ) (r : ℝ) :=
  (flux S ψ r+iq q*At r)/z

lemma reconstructed_electric (nz : z≠0) (S : ℝ→ℝ) (ψ At : ℝ→ℂ) (q r : ℝ) :
    electric z q At (reconstructedX z q S ψ At) r=flux S ψ r := by
  unfold electric reconstructedX; field_simp [nz]; ring

theorem Master.reconstruct (L : Master R q z D S ψ) (nz : z≠0) (R0 : 0<R) (sp : ∀ r,R<r → 0<S r)
    (prim : ∀ r,R<r → HasDerivAt At ((D r:ℂ)/(r:ℂ)^4*(iq q*ψ r)) r) :
    Currents R q z D S At (reconstructedX z q S ψ At) (fun r=>iq q*ψ r) (fun r=>z*ψ r) := by
  have v (r : ℝ) (e : R<r) : (r:ℂ)^2/(S r:ℂ)*flux S ψ r=deriv ψ r:=by
    unfold flux Jost.momentum shearP; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (R0.trans e).ne',Complex.ofReal_ne_zero.mpr (sp r e).ne']
  refine ⟨prim,?_,?_,?_,fun _ _=>by ring⟩
  · intro r e
    apply (((L.wave r e).fun_add ((prim r e).const_mul (iq q))).div_const z).congr_deriv
    unfold waveLoad iq
    apply (div_eq_iff nz).mpr
    linear_combination (q:ℂ)^2*((D r:ℂ)/(r:ℂ)^4)*ψ r*Complex.I_sq
  · intro r e; rw [reconstructed_electric nz, mul_assoc,v r e]
    exact (L.field r e).hasDerivAt.const_mul _
  · intro r e; rw [reconstructed_electric nz,mul_assoc,v r e]
    exact (L.field r e).hasDerivAt.const_mul _

#print axioms Currents.master
#print axioms Master.reconstruct
end AdS4CFT3.Scalar.Thermal.Shear
