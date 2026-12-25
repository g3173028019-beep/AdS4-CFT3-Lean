import AdS4CFT3.D4FluxChargedQuadrupoleLensMoment

/-! # An interacting non-extremal charged ABJM tree coefficient

Use the canonical quadratic/cubic Bastianelli–Zucchini single-particle
action (hep-th/9907047, eqs. 13,14,20), with the L=1 degree-4 values
A₄=28/3, g₄₄₄=1680, boundary leg 1/π² and the ordinary Δ=2 contact
integral π²/4 times the conformal position factor. Unlike a round
angular tensor, the absolute answer includes all three two-point
normalizations, the polarized 11d vertex, the AdS radial/position
integral and the flux quantization of the action. Charged legs are
z₁⁴ and its conjugate, so k must divide 4. The neutral leg is the
degree-(2,2) quadrupole, not the Δ=1 stress multiplet moment map.
Standard tree supergravity input, not a claim about all finite-N OPEs. -/
noncomputable section
namespace AdS4CFT3.D4FluxChargedQuadrupoleCubic
open Gravity HarmonicNorm MeasureTheory Real
open scoped ComplexConjugate
open D4FluxChargedQuadrupoleLensMoment (charged quadrupole)
def actionScale (L G:ℝ):ℝ:=486*L^2/(8*π*G)
def kinetic:ℝ:=28/3
def coupling:ℝ:=1680
def leg:ℝ:=(π^2)⁻¹
def contact:ℝ:=π^2/4
def normZ:ℝ:=1/35
def normY:ℝ:=3/7
def two (P w:ℝ):ℝ:=P*kinetic*w*leg
def source (P w:ℝ):ℝ:=(sqrt (two P w))⁻¹
theorem charged_two (P:ℝ):two P normZ=4*P/(15*π^2):=by
  unfold two kinetic normZ leg;ring
theorem neutral_two (P:ℝ):two P normY=4*P/π^2:=by
  unfold two kinetic normY leg;ring
theorem unit_source {P w:ℝ} (hP:0<P) (hw:0<w):source P w^2*two P w=1:=by
  have e:0<two P w:=by unfold two kinetic leg;positivity
  rw [source,inv_pow,sq_sqrt e.le,inv_mul_cancel₀ e.ne']
theorem charged_source {P:ℝ} (hP:0<P):source P normZ^2=15*π^2/(4*P):=by
  rw [source,charged_two,inv_pow,sq_sqrt (by positivity),inv_div]
theorem neutral_source {P:ℝ} (hP:0<P):source P normY^2=π^2/(4*P):=by
  rw [source,neutral_two,inv_pow,sq_sqrt (by positivity),inv_div]
/-- Polarize S₃=(P g/3)∫Φ³ in three independently sourced fields.
All lower source monomials cancel; the factor is 2P g, not P g/3. -/
def mixed (g:ℝ) (x y z:ℂ):ℂ:=(g:ℂ)/3*((x+y+z)^3-(x+y)^3-(x+z)^3-(y+z)^3+x^3+y^3+z^3)
theorem mixed_eq (g:ℝ) (x y z:ℂ):mixed g x y z=2*(g:ℂ)*x*y*z:=by unfold mixed;ring
def strip (P:ℝ):ℝ:=2*P*coupling*(source P normZ*leg)^2*(source P normY*leg)*normZ
def ope (P:ℝ):ℝ:=strip P*contact
theorem stripped (P:ℝ):ope P=24*P/π^4*(source P normZ)^2*source P normY := by
  unfold ope strip coupling normZ leg contact;field_simp [pi_ne_zero] <;>ring
theorem coefficient_sq {P:ℝ} (hP:0<P):ope P^2=2025/(π^2*P):=by
  rw [stripped,charged_source hP,mul_pow,neutral_source hP]
  field_simp [hP.ne',pi_ne_zero] <;>ring
theorem positive {P:ℝ} (hP:0<P):0<ope P:=by
  unfold ope strip contact coupling source two kinetic leg normZ normY;positivity
theorem scale_flux {k N:ℕ} {R ell:ℝ} (hk:0<k) (hr:0<R) (he:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N):
    actionScale (R/2) (reducedNewton ell R k)=81/(2*π)*sqrt (2*(k:ℝ)*(N:ℝ)^3) := by
  have e:=m2_classical_coefficient hk hr he F
  have g:=(reducedNewton_pos he hr hk).ne'
  unfold actionScale;field_simp [g,pi_ne_zero] at e ⊢;nlinarith only [e]
theorem quantized {k N:ℕ} {R ell:ℝ} (hk:0<k) (hN:0<N) (hr:0<R) (he:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N):
    ope (actionScale (R/2) (reducedNewton ell R k))^2=50/(π*sqrt (2*(k:ℝ)*(N:ℝ)^3)) := by
  rw [scale_flux hk hr he F,coefficient_sq (by positivity)]
  have n:0<sqrt (2*(k:ℝ)*(N:ℝ)^3):=by positivity
  field_simp [pi_ne_zero,n.ne'] <;>ring
variable {Z:Type*} [MeasurableSpace Z]
/-- The three bulk-to-boundary kernels and invariant AdS volume density
are left as actual functions, not scalars folded into the answer. -/
def tree (k:ℕ) [NeZero k] (K:k∣4) (P:ℝ) (μ:Measure Z) (w a b c:Z→ℝ):ℂ:=
  ∫z,((w z:ℝ):ℂ)*(∫x,mixed (P*coupling)
    (((source P normZ*leg*a z:ℝ):ℂ)*charged k 4 K x)
    (((source P normZ*leg*b z:ℝ):ℂ)*conj (charged k 4 K x))
    (((source P normY*leg*c z:ℝ):ℂ)*quadrupole k x) ∂lensProbability k) ∂μ
theorem factor (k:ℕ) [NeZero k] (K:k∣4) (P:ℝ) (μ:Measure Z) (w a b c:Z→ℝ):
    tree k K P μ w a b c=((strip P*∫z,w z*a z*b z*c z ∂μ:ℝ):ℂ) := by
  have inner (z:Z):
      (∫x,mixed (P*coupling) (((source P normZ*leg*a z:ℝ):ℂ)*charged k 4 K x)
        (((source P normZ*leg*b z:ℝ):ℂ)*conj (charged k 4 K x))
        (((source P normY*leg*c z:ℝ):ℂ)*quadrupole k x) ∂lensProbability k)=
        ((strip P*a z*b z*c z:ℝ):ℂ):=by
    let v:=2*P*coupling*(source P normZ*leg)^2*(source P normY*leg)*a z*b z*c z
    have e (x:Lens k):mixed (P*coupling) (((source P normZ*leg*a z:ℝ):ℂ)*charged k 4 K x)
        (((source P normZ*leg*b z:ℝ):ℂ)*conj (charged k 4 K x))
        (((source P normY*leg*c z:ℝ):ℂ)*quadrupole k x)=
        (v:ℂ)*(quadrupole k x*(charged k 4 K x*conj (charged k 4 K x))):=by
      rw [mixed_eq];dsimp [v];push_cast;ring
    simp_rw [e];rw [integral_const_mul,(D4FluxChargedQuadrupoleLensMoment.quartic k K).1]
    dsimp [v,strip,normZ];push_cast;ring
  rw [tree];simp_rw [inner]
  have e (z:Z):((w z:ℝ):ℂ)*((strip P*a z*b z*c z:ℝ):ℂ)=(strip P:ℂ)*((w z*a z*b z*c z:ℝ):ℂ):=by push_cast;ring
  simp_rw [e];rw [integral_const_mul,integral_complex_ofReal,Complex.ofReal_mul]
theorem separated (k:ℕ) [NeZero k] (K:k∣4) (P:ℝ) (μ:Measure Z) (w a b c:Z→ℝ)
    (position:ℝ) (D:(∫z,w z*a z*b z*c z ∂μ)=contact*position):
    tree k K P μ w a b c=((ope P*position:ℝ):ℂ):=by
  rw [factor,D,ope];push_cast;ring
end AdS4CFT3.D4FluxChargedQuadrupoleCubic
#print axioms AdS4CFT3.D4FluxChargedQuadrupoleCubic.separated
#print axioms AdS4CFT3.D4FluxChargedQuadrupoleCubic.quantized
