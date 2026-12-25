import AdS4CFT3.D4FluxActualScalarWeakLensTower
import AdS4CFT3.D4FluxKKTraceFluxScalarMixing

/-! # Actual scalar angular tower in the standard local 11D KK equations

Every genuine nonzero weak scalar lens eigenvector has a
true harmonic polynomial representative. Its true positive
angular derivative supplies the mass in the standard local
external spin-two residual (in R₇=1 units) and the original non-diagonal
internal trace/six-form scalar residuals. The latter are
diagonalized by the prechecked Bastianelli--Zucchini local
equations; their kinetic exclusion of ℓ=0,1 light modes
and BPS selection of boundary quantization are explicit.
This is not a derivation of the full nonlinear 11D action.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualScalarKKPhysicalJoin
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarHaar_rep)
open D4FluxActualScalarWeakLensTower
open D4FluxActualHaarDeckProjection (equivariant)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxKKTraceFluxScalarMixing (light heavy ms mt kinetic traceResidual formResidual active)
open MvPolynomial

def spinTwoResidual (f:P) (a boxa:ℝ):H 0:=
  -(boxa:ℂ) • scalarRep f+(a:ℂ) • scalarRep (angularPositive f)
theorem spinTwo_exact {n:ℕ} {f:P} (hf:scalarHarmonic n f) (a boxa:ℝ)
    (hn:scalarRep f≠0):
    spinTwoResidual f a boxa=0↔boxa=eigen n*a:=by
  rw [spinTwoResidual,true_eigen hf,smul_smul,←add_smul,smul_eq_zero]
  simp only [hn,or_false]
  have E:-(boxa:ℂ)+(a:ℂ)*(eigen n:ℂ)=((-(boxa)+a*eigen n:ℝ):ℂ):=by push_cast;ring
  rw [E,Complex.ofReal_eq_zero]
  constructor <;>intro h <;>linarith

def traceResidualActual (f:P) (h b x:ℝ):H 0:=
  ((x-72*h:ℝ):ℂ) • scalarRep f+
    ((28*b/3-h:ℝ):ℂ) • scalarRep (angularPositive f)
def formResidualActual (f:P) (h b y:ℝ):H 0:=
  ((y+108*h/7:ℝ):ℂ) • scalarRep f-(b:ℂ) • scalarRep (angularPositive f)
theorem traceProjection {n:ℕ} {f:P} (hf:scalarHarmonic n f) (h b x:ℝ):
    traceResidualActual f h b x=(traceResidual n h b x:ℂ) • scalarRep f:=by
  rw [traceResidualActual,true_eigen hf,smul_smul,←add_smul]
  unfold traceResidual eigen D4FluxKKTraceFluxScalarMixing.eigen
  push_cast
  congr 1
  ring
theorem formProjection {n:ℕ} {f:P} (hf:scalarHarmonic n f) (h b y:ℝ):
    formResidualActual f h b y=(formResidual n h b y:ℂ) • scalarRep f:=by
  rw [formResidualActual,true_eigen hf,smul_smul,←sub_smul]
  unfold formResidual eigen D4FluxKKTraceFluxScalarMixing.eigen
  push_cast
  congr 1
  ring
theorem scalar_mode_equiv {n:ℕ} {f:P} (hf:scalarHarmonic n f) (hn:scalarRep f≠0)
    (h b x y:ℝ):
    (traceResidualActual f h b x=0∧formResidualActual f h b y=0)↔
      (light n x y=ms n*light n h b∧heavy n x y=mt n*heavy n h b):=by
  rw [traceProjection hf,formProjection hf]
  simp only [smul_eq_zero,hn,or_false,Complex.ofReal_eq_zero]
  exact D4FluxKKTraceFluxScalarMixing.original_iff n h b x y
theorem external_spinTwo_boundary (n:ℕ) (d:ℝ) (h:3/2≤d):
    d*(d-3)=eigen n/4↔d=3+(n:ℝ)/2:=
  D4FluxActualTensorFreundRubinMass.boundary_iff n d h
theorem trace_flux_boundary (n:ℕ) (d:ℝ):
    (d*(d-3)=ms n/4↔d=(n:ℝ)/2∨d=3-(n:ℝ)/2)∧
    (d*(d-3)=mt n/4↔d=6+(n:ℝ)/2∨d= -3-(n:ℝ)/2):=
  D4FluxKKTraceFluxScalarMixing.dimensions n d
theorem light_BF (n:ℕ):ms n/4+9/4=((n:ℝ)-3)^2/4:=
  D4FluxKKTraceFluxScalarMixing.BF n
theorem full_local_angular_dictionary (k:ℕ) (m:ℤ) (hk:0<k) (lam:ℝ) (v:H 0)
    (hv:v∈equivariant 0 k m) (he:weakLensEigen k m lam v) (hn:v≠0):
    ∃n:ℕ,∃f:P,scalarHarmonic n f∧scalarRep f=v∧lam=eigen n∧
      (∀a x:ℝ,spinTwoResidual f a x=0↔x=eigen n*a)∧
      (∀h b x y:ℝ,traceResidualActual f h b x=0∧formResidualActual f h b y=0↔
        light n x y=ms n*light n h b∧heavy n x y=mt n*heavy n h b)∧
      (0<kinetic n ↔ 2≤n):=by
  obtain ⟨n,E,hN⟩:=exact_scalar_lens_spectrum k m hk lam v hv he hn
  obtain ⟨f,hf,F⟩:=(scalarHaar_rep n v).mp hN.1
  have H:scalarRep f≠0:=by rwa [F]
  exact ⟨n,f,hf,F,E,fun a x=>spinTwo_exact hf a x H,
    fun h b x y=>scalar_mode_equiv hf H h b x y,active n⟩
end D4FluxActualScalarKKPhysicalJoin
#print axioms AdS4CFT3.D4FluxActualScalarKKPhysicalJoin.full_local_angular_dictionary
