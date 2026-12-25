import AdS4CFT3.ThermalHairShearIngoing
import AdS4CFT3.ThermalHairShearUVHeight
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Canonical power for a nonuniform metric shear at complex frequency

The positive q²D/r⁴ contribution and the redshifted time weight appear
with no scalar-hair potential of indefinite sign. Multiplying the
canonical current by conjugate z controls the whole closed right
half-plane at once. Positivity holds relative to the *ingoing*
normalization and does not rely on the optical phase having a limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter
open scoped Topology ComplexConjugate

def power (z : ℂ) (S : ℝ→ℝ) (ψ : ℝ→ℂ) (r : ℝ) :=
  (star z*star (ψ r)*flux S ψ r).re
def realLoad (q : ℝ) (D : ℝ→ℝ) (r : ℝ) := q^2*D r/r^4

lemma power_algebra (z u v : ℂ) (p d w : ℝ) :
    (star z*star v*((p:ℂ)*v)+star z*star u*(((d:ℂ)+z^2*(w:ℂ))*u)).re=
      z.re*(p*Complex.normSq v+(d+Complex.normSq z*w)*Complex.normSq u) := by
  simp [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,pow_two]; ring

variable {R q : ℝ} {D S : ℝ→ℝ} {ψ : ℝ→ℂ} {z : ℂ}

theorem Master.power_jet (H : Master R q z D S ψ) {r : ℝ} (e : R<r) :
    HasDerivAt (power z S ψ) (z.re*(shearP S r*Complex.normSq (deriv ψ r)+
      (realLoad q D r+Complex.normSq z*timeWeight S r)*Complex.normSq (ψ r))) r := by
  have d:=(((H.field r e).hasDerivAt.star.const_mul (star z)).fun_mul (H.wave r e))
  have p:HasDerivAt (power z S ψ) ((star z*star (deriv ψ r)*flux S ψ r+
    star z*star (ψ r)*(waveLoad D S q z r*ψ r)).re) r:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r d
  apply p.congr_deriv
  convert power_algebra z (ψ r) (deriv ψ r) (shearP S r) (realLoad q D r) (timeWeight S r) using 2 <;>
    simp [flux,Jost.momentum,realLoad,waveLoad]

theorem Master.power_monotone (H : Master R q z D S ψ) (R0 : 0<R) (Z : 0≤z.re)
    (positive : ∀ r,R<r → 0<S r) (d : ∀ r,R<r → 0≤D r) : MonotoneOn (power z S ψ) (Ioi R) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
    (fun r e=>(H.power_jet e).continuousAt.continuousWithinAt)
  · intro r e; rw [interior_Ioi] at e; exact (H.power_jet e).differentiableAt.differentiableWithinAt
  · intro r e; rw [interior_Ioi] at e; rw [(H.power_jet e).deriv]
    have p:=R0.trans e
    have U:0≤realLoad q D r:=div_nonneg (mul_nonneg (sq_nonneg _) (d r e)) (pow_nonneg p.le 4)
    have W:0≤timeWeight S r:=inv_nonneg.mpr (mul_nonneg (positive r e).le (sq_nonneg _))
    exact mul_nonneg Z (add_nonneg (mul_nonneg (shearP_pos R0 positive e).le (Complex.normSq_nonneg _))
      (mul_nonneg (add_nonneg U (mul_nonneg (Complex.normSq_nonneg _) W)) (Complex.normSq_nonneg _)))

lemma Master.power_conserved (H : Master R q z D S ψ) (Z : z.re=0) {r s : ℝ} (p : R<r) (v : R<s) :
    power z S ψ r=power z S ψ s := by
  have d (x : ℝ) (e : R<x) : HasDerivAt (power z S ψ) 0 x:=by simpa only [Z,zero_mul] using H.power_jet e
  exact (convex_Ioi R).is_const_of_fderivWithin_eq_zero
    (fun x e=>(d x e).differentiableAt.differentiableWithinAt)
    (fun x e=>by rw [(d x e).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi R x e)]; simp) p v

variable {k D0 : ℝ} {τ : ℝ→ℝ}

def tipCredit (z : ℂ) (S : ℝ→ℝ) (h : ℝ→ℂ) (r : ℝ) :=
  (star z*star (h r)*((shearP S r:ℂ)*deriv h r+z/(r:ℂ)^2*h r)).re

lemma factorized_power (G : ArealData R k D0 D S τ) {h : ℝ→ℂ} {r : ℝ} (e : R<r)
    (diff : DifferentiableAt ℝ h r) :
    power z S (Jost.staticField z τ h) r=Complex.normSq (Jost.clockFactor z τ r)*tipCredit z S h r := by
  have f:=((Jost.clockFactor_jet (z:=z) G.optical e).fun_mul diff.hasDerivAt).deriv
  have sn:=Complex.ofReal_ne_zero.mpr (G.optical.positive r e).ne'
  have rn:=Complex.ofReal_ne_zero.mpr (G.optical.radius.trans e).ne'
  have E:flux S (Jost.staticField z τ h) r=Jost.clockFactor z τ r*
      ((shearP S r:ℂ)*deriv h r+z/(r:ℂ)^2*h r):=by
    unfold flux Jost.momentum Jost.staticField; rw [f]; unfold shearP; push_cast
    field_simp [sn,rn] <;> ring
  unfold power; rw [E]; unfold Jost.staticField tipCredit
  simp [Complex.star_def,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

#print axioms Master.power_jet
#print axioms factorized_power
end AdS4CFT3.Scalar.Thermal.Shear
