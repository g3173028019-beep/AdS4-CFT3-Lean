import AdS4CFT3.D4FluxChargedQuadrupoleCubic
import AdS4CFT3.D4FluxKKTraceFluxScalarMixing
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # An infinite family of unit-normalized charged chiral tree three-points

Take Z_q=z₁^q, its conjugate and the neutral (2,2) traceless quadrupole
Y₄. The quotient condition is k∣q (not k∣4); q≥4 excludes the BF and
extremal endpoints. Both even and odd q, hence half-integer dimensions,
are included. Start with the independent 11d Bastianelli–Zucchini
quadratic and cubic action (hep-th/9907047, (14),(20)); include the
actual lens harmonic matrix element, three boundary kernel constants,
the scalar AdS D_{ΔΔ2} contact coefficient, and both independent external
two-point norms. The Γ factors cancel before the large-rank flux
substitution. This is a leading tree prediction for this particular
polarization, not an assertion of exact three-point functions or a
finite-N multiplet-summed OPE coefficient. -/
noncomputable section
namespace AdS4CFT3.D4FluxChargedQuadrupoleTower
open Real Gravity MeasureTheory
open scoped ComplexConjugate
open HarmonicNorm (lensProbability)
open D4FluxChargedQuadrupoleLensMoment (charged quadrupole beta)
open D4FluxChargedQuadrupoleCubic (source normY leg actionScale)
open D4FluxKKTraceFluxScalarMixing (kinetic)
def dim (q:ℕ):ℝ:=(q:ℝ)/2
def angular (q:ℕ):ℝ:=6*(q:ℝ)*(q-1)/((q+4)*(q+5))
/-- BZ (20) in unit AdS length, three degrees (q,q,4).
Keeping the unsimplified triangle factors makes the origin of the
zero at the extremal edge q=2 apparent. -/
def vertex (q:ℕ):ℝ:=
  let d:=dim q
  let t:=d+d+2
  6*((d+2-d)/(2*d+2))*((d+2-d)/(2*d+2))*((d+d-2)/6)*
    (t+2)*(t^2-1)*(t^2-9)
def piVol:ℝ:=π^(3/2:ℝ)
def kernel (d:ℝ):ℝ:=Gamma d/(piVol*Gamma (d-3/2))
def D (d:ℝ):ℝ:=piVol/2*(Gamma (d-1/2)*Gamma (d-1))/(Gamma d)^2
def twoZ (P:ℝ) (q:ℕ):ℝ:=P*kinetic q*beta q*(2*dim q-3)*kernel (dim q)
theorem admissible {q:ℕ} (Q:4≤q):2≤dim q:=by
  have l:(4:ℝ)≤q:=by exact_mod_cast Q
  unfold dim;linarith
theorem beta_pos (q:ℕ):0<beta q:=by unfold beta;positivity
theorem kernel_pos {d:ℝ} (h:2≤d):0<kernel d:=by
  unfold kernel piVol;exact div_pos (Gamma_pos_of_pos (by linarith)) (mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by linarith)))
theorem twoZ_pos {P:ℝ} {q:ℕ} (Pp:0<P) (Q:4≤q):0<twoZ P q:=by
  have h:=admissible Q;have k:0<kinetic q:=(D4FluxKKTraceFluxScalarMixing.active q).mpr (by omega)
  unfold twoZ;exact mul_pos (mul_pos (mul_pos (mul_pos Pp k) (beta_pos q)) (by linarith)) (kernel_pos h)
/-- The noninteger Γ factors in the normalized propagator and contact
integral cancel without a special value of Γ at half-integers. -/
theorem gamma_cancel {d:ℝ} (h:2≤d):
    kernel d*D d=(2*d-3)/(4*(d-1)) :=by
  have a:0<d-3/2:=by linarith
  have b:0<d-1:=by linarith
  have ga:Gamma (d-3/2)≠0:=(Gamma_pos_of_pos a).ne'
  have gb:Gamma (d-1)≠0:=(Gamma_pos_of_pos b).ne'
  have g:Gamma d≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have G:Gamma (d-1/2)=(d-3/2)*Gamma (d-3/2):=by
    rw [show d-1/2=(d-3/2)+1 by ring,Gamma_add_one a.ne']
  have H:Gamma d=(d-1)*Gamma (d-1):=by
    calc Gamma d=Gamma ((d-1)+1):=by congr 1;ring
         _=_:=Gamma_add_one b.ne'
  have p:piVol≠0:=(rpow_pos_of_pos pi_pos _).ne'
  rw [kernel,D,G,H]
  generalize ha:Gamma (d-3/2)=a0 at ga ⊢
  generalize hb:Gamma (d-1)=b0 at gb ⊢
  field_simp [ga,gb,b.ne',p] <;>ring
theorem neutral_source {P:ℝ} (h:0<P):source P normY=π/(2*sqrt P) :=by
  have a:0≤source P normY:=by unfold source;positivity
  apply (sq_eq_sq₀ a (by positivity)).mp
  rw [D4FluxChargedQuadrupoleCubic.neutral_source h,div_pow,mul_pow,sq_sqrt h.le];ring
/-- Strip only the universal CFT position tensor. The compact factor
is still the integral of three *functions on the lens*. The 1/twoZ
accounts for the two quadratically normalized charged legs. -/
def raw (P:ℝ) (q:ℕ):ℝ:=2*P*vertex q*(kernel (dim q))^2*leg*source P normY*D (dim q)/twoZ P q
def amplitude (k q:ℕ) [NeZero k] (K:k∣q) (P:ℝ):ℂ:=
  (raw P q:ℂ)*∫x,quadrupole k x*(charged k q K x*conj (charged k q K x)) ∂lensProbability k
def polarized (P:ℝ) (q:ℕ):ℝ:=raw P q*beta q*angular q
theorem actual (k q:ℕ) [NeZero k] (K:k∣q) (P:ℝ):
    amplitude k q K P=(polarized P q:ℂ) :=by
  rw [amplitude,D4FluxChargedQuadrupoleLensMoment.triple];unfold polarized angular;push_cast;ring
theorem radial {P:ℝ} {q:ℕ} (h:0<P) (Q:4≤q):
    polarized P q=vertex q*angular q/(4*π*sqrt P*kinetic q*(dim q-1)) :=by
  let d:=dim q;have d2:2≤d:=admissible Q
  have Dp:0<2*d-3:=by linarith
  have Dn:d-1≠0:=by linarith
  have K:kernel d≠0:=(kernel_pos d2).ne'
  have A:kinetic q≠0:=((D4FluxKKTraceFluxScalarMixing.active q).mpr (by omega)).ne'
  have B:beta q≠0:=(beta_pos q).ne'
  have S:sqrt P≠0:=(sqrt_pos.mpr h).ne'
  have eq:=gamma_cancel d2
  calc
    polarized P q=vertex q*angular q/(π*sqrt P*kinetic q)*(kernel d*D d)/(2*d-3):=by
      unfold polarized raw twoZ leg;rw [neutral_source h]
      change 2*P*vertex q*(kernel d)^2*(π^2)⁻¹*(π/(2*sqrt P))*D d/
        (P*kinetic q*beta q*(2*d-3)*kernel d)*beta q*angular q=_
      field_simp [h.ne',pi_ne_zero,S,A,B,K,Dp.ne'] <;>ring
    _=_:=by rw [eq];change _=vertex q*angular q/(4*π*sqrt P*kinetic q*(d-1))
            field_simp [pi_ne_zero,S,A,Dp.ne',Dn] <;>ring
/-- All triangle and kinetic factors simplify to the rational charge
dependence. This polynomial identity is independent of the AdS integral. -/
theorem algebra {q:ℕ} (Q:4≤q):
    vertex q*angular q/(4*kinetic q*(dim q-1))=18*((q:ℝ)^2-1)/(q+2) :=by
  have L:(4:ℝ)≤q:=by exact_mod_cast Q
  have d2:=admissible Q
  have a:0<kinetic q:=(D4FluxKKTraceFluxScalarMixing.active q).mpr (by omega)
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) a.ne') (by linarith)) (by positivity)).mpr
  unfold vertex angular dim kinetic
  field_simp <;>ring
theorem closed_form {P:ℝ} {q:ℕ} (h:0<P) (Q:4≤q):
    polarized P q=18*((q:ℝ)^2-1)/((q+2)*π*sqrt P) :=by
  rw [radial h Q,show 4*π*sqrt P*kinetic q*(dim q-1)=
    (4*kinetic q*(dim q-1))*(π*sqrt P) by ring,←div_div,algebra Q,div_div]
  congr 1;ring
theorem quantized {k n q:ℕ} (K:0<k) (N:0<n) (Q:4≤q) {R ell:ℝ} (U:0<R) (E:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*n):
    (polarized (actionScale (R/2) (reducedNewton ell R k)) q)^2=
      8*((q:ℝ)^2-1)^2/((q+2)^2*π*sqrt (2*(k:ℝ)*(n:ℝ)^3)) :=by
  rw [D4FluxChargedQuadrupoleCubic.scale_flux K U E F,closed_form (by positivity) Q,div_pow]
  simp only [mul_pow,sq_sqrt (by positivity : 0≤81/(2*π)*sqrt (2*(k:ℝ)*(n:ℝ)^3))]
  have v:0<sqrt (2*(k:ℝ)*(n:ℝ)^3):=by positivity
  field_simp [pi_ne_zero,v.ne'] <;>ring
end AdS4CFT3.D4FluxChargedQuadrupoleTower
#print axioms AdS4CFT3.D4FluxChargedQuadrupoleTower.quantized
