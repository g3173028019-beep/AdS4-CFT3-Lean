import AdS4CFT3.HydroSpectralGlobalRNPolarPort
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The real polar energy identity on the closed retarded half-plane

After the algebraically special factor is removed, the true Neumann
port admits a signed horizon flux and nonnegative bulk dissipation.
The multiplier is the conjugate frequency except at zero, where the
static elliptic multiplier is one and keeps the potential energy.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
open Real Complex Set Filter
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN

def multiplier (s : ℂ) := if s=0 then 1 else conj s
def rateCoeff (s : ℂ) := if s=0 then (1:ℝ) else s.re
def powerPair (c Z P : ℂ) := (c*conj Z*P).re

def dissipation (s : ℂ) (r v : ℝ) (Z P : ℂ) :=
  rateCoeff s*(r*Complex.normSq P+(r*Complex.normSq s+v)*Complex.normSq Z)

theorem dissipation_nonnegative {s : ℂ} (hs : 0≤s.re) {r v : ℝ}
    (rr : 0≤r) (vv : 0≤v) (Z P : ℂ) : 0≤dissipation s r v Z P := by
  have g : 0≤rateCoeff s := by
    unfold rateCoeff
    split
    · norm_num
    · exact hs
  exact mul_nonneg g (add_nonneg (mul_nonneg rr (Complex.normSq_nonneg _))
    (mul_nonneg (add_nonneg (mul_nonneg rr (Complex.normSq_nonneg _)) vv) (Complex.normSq_nonneg _)))

theorem static_dissipation {r v : ℝ} (r0 : 0≤r) (v0 : 0<v) {Z : ℂ} (zn : Z≠0) (P : ℂ) :
    0<dissipation 0 r v Z P := by
  simp only [dissipation,rateCoeff,ite_true,Complex.normSq_zero,mul_zero,zero_add,one_mul]
  exact add_pos_of_nonneg_of_pos (mul_nonneg r0 (Complex.normSq_nonneg _))
    (mul_pos v0 (Complex.normSq_pos.mpr zn))

theorem energy_algebra (r b v : ℝ) (s Z P : ℂ) :
    powerPair (multiplier s) ((r:ℂ)*(P+s*Z)) P+
    powerPair (multiplier s) Z (((r:ℂ)*s+(b:ℂ))*P+((r:ℂ)*s^2+(v:ℂ))*Z)=
      (2*s.re*r+b)*powerPair (multiplier s) Z P+dissipation s r v Z P := by
  by_cases z : s=0
  · subst s; simp [multiplier,powerPair,dissipation,rateCoeff,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  · simp only [multiplier,rateCoeff,ite_eq_right z,powerPair,dissipation,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      pow_two,Complex.normSq_apply]
    ring

def attenuation (a k m : ℝ) (s : ℂ) (u : ℝ) :=
  Real.exp (-2*s.re*DC.depth a u)/(affine k m u)^2

theorem attenuation_positive {a k m u : ℝ} (s : ℂ) (d : affine k m u≠0) :
    0<attenuation a k m s u := div_pos (Real.exp_pos _) (sq_pos_of_ne_zero d)

theorem attenuationD {a k m u : ℝ} (ha : a<3) (s : ℂ) (h : u∈Ico (0:ℝ) 1)
    (dn : affine k m u≠0) : HasDerivAt (attenuation a k m s)
    (-(2*s.re*fluxCoeff a u+driftCoeff k m u)*attenuation a k m s u) u := by
  have t:=((DC.depthD ha h.1 h.2).const_mul (-2*s.re)).exp
  apply (t.fun_div ((affineD k m u).pow 2) (pow_ne_zero 2 dn)).congr_deriv
  simp only [Pi.pow_apply]; unfold attenuation driftCoeff fluxCoeff; field_simp [dn,(Planar.positive ha h.1 h.2).ne']; ring

def power {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) (u : ℝ) :=
  powerPair (multiplier s) (amplitude ha k m hs u) (port ha k m hs u)

def energy {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) (u : ℝ) :=
  attenuation a k m s u*power ha k m hs u

def bulkDensity {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) (u : ℝ) :=
  attenuation a k m s u*dissipation s (fluxCoeff a u) (massCoeff k m u)
    (amplitude ha k m hs u) (port ha k m hs u)

theorem pairD {Z P : ℝ → ℂ} {z p : ℂ} {u : ℝ} (c : ℂ) (d : HasDerivAt Z z u)
    (e : HasDerivAt P p u) : HasDerivAt (fun x=>powerPair c (Z x) (P x))
      (powerPair c z (P u)+powerPair c (Z u) p) u := by
  have D:HasDerivAt (fun v=>conj (Z v)) (conj z) u := d.star
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u ((D.const_mul c).fun_mul e))

theorem energyD {a k m : ℝ} (ha : a<3) (sh : Sheet a k m) {s : ℂ} (hs : 0≤s.re)
    {u : ℝ} (h : u∈Ico (0:ℝ) 1) (dn : affine k m u≠0) :
    HasDerivAt (energy ha k m hs) (bulkDensity ha k m hs u) u := by
  obtain ⟨d,p⟩:=port_dynamics ha sh hs h dn
  apply ((attenuationD ha s h dn).fun_mul (pairD (multiplier s) d p)).congr_deriv
  rw [energy_algebra]
  unfold bulkDensity; ring

theorem bulk_nonnegative {a k m : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re)
    {u : ℝ} (h : u∈Ico (0:ℝ) 1) (d : 0<affine k m u) : 0≤bulkDensity ha k m hs u :=
  mul_nonneg (attenuation_positive s d.ne').le (dissipation_nonnegative hs
    (inv_nonneg.mpr (Planar.positive ha h.1 h.2).le) (div_nonneg (sq_nonneg k) d.le) _ _)

theorem energy_monotone {a k m : ℝ} (ha : a<3) (sh : Sheet a k m)
    {s : ℂ} (hs : 0≤s.re) (d : ∀u∈Icc (0:ℝ) 1, 0<affine k m u) :
    MonotoneOn (energy ha k m hs) (Ico 0 1) := by
  have D (u:ℝ) (h:u∈Ico (0:ℝ) 1) := energyD ha sh hs h (d u ⟨h.1,h.2.le⟩).ne'
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    (fun u h=>(D u h).continuousAt.continuousWithinAt)
    (f':=bulkDensity ha k m hs)
  · intro u h; exact (D u (interior_subset h)).hasDerivWithinAt
  · intro u H; have h:=interior_subset H; exact bulk_nonnegative ha hs h (d u ⟨h.1,h.2.le⟩)

theorem power_at_horizon {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) :
    Tendsto (power ha k m hs) (𝓝[<](1:ℝ)) (𝓝 (-(Complex.normSq s)*(affine k m 1)^2)) := by
  obtain ⟨z,p⟩:=port_limit ha k m hs
  have c : Continuous (fun x : ℂ × ℂ =>powerPair (multiplier s) x.1 x.2) := by unfold powerPair; fun_prop
  have V:=(c.tendsto (((affine k m 1:ℝ):ℂ),-s*(affine k m 1:ℂ))).comp (z.prodMk_nhds p)
  have eq : powerPair (multiplier s) (affine k m 1:ℂ) (-s*(affine k m 1:ℂ))=
      -(Complex.normSq s)*(affine k m 1)^2 := by
    by_cases e:s=0
    · simp [e,powerPair]
    · simp [multiplier,e,powerPair,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]; ring
  exact eq ▸ V

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
