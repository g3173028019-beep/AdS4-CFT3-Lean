import AdS4CFT3.D4FluxKKTraceFluxScalarMixing
import AdS4CFT3.D4FluxSpinTwoLensHarmonics

/-! # Apply the original coupled 11d scalar equations to a genuine lens harmonic

The h₂,b reduction is normally written after replacing the internal Laplacian
by an eigenvalue. Here first apply the ambient quadratic SO(8) Casimir to
the underlying traceless polynomial. Only the *proved* spherical eigenfunction
equation reduces the two polynomial residuals to the mixed scalar equations.
An observed nonzero function on the physical lens space, not an arbitrarily
chosen formal Gauss mode, is required to cancel the angular factor. -/
noncomputable section
namespace AdS4CFT3.D4FluxKKSphereTraceFluxEquations
open ABJM (totalModes AmbientPolynomial sphereCasimir)
open D4FluxKKTraceFluxScalarMixing (eigen ms mt traceResidual formResidual light heavy)
open D4FluxSpinTwoLensHarmonics (angular angular_equation)
def inject (a:ℝ):AmbientPolynomial:=MvPolynomial.C (a:ℂ)
theorem add (u v:ℝ):inject (u+v)=inject u+inject v:=by simp [inject]
theorem mul (u v:ℝ):inject (u*v)=inject u*inject v:=by simp [inject]
theorem null (u:ℝ):inject u=0 ↔u=0:=by simp [inject]
theorem eigenvalue (n:ℕ):inject (eigen n)=((n*(n+6):ℕ):AmbientPolynomial):=by
  have c:(MvPolynomial.C (6:ℂ):AmbientPolynomial)=(6:AmbientPolynomial):=map_ofNat _ _
  simp [inject,eigen,c]
/-- R₇² times the coupled residual before harmonic projection.
The eigenvalue convention is Casimir = −R₇²∇². -/
def trace11 (h b x:ℝ) (Y:AmbientPolynomial):AmbientPolynomial:=
  inject (x-72*h)*Y+inject (28*b/3-h)*sphereCasimir Y
def form11 (h b y:ℝ) (Y:AmbientPolynomial):AmbientPolynomial:=
  inject (y+108*h/7)*Y+inject (-b)*sphereCasimir Y
theorem trace_projection {k n:ℕ} (p:totalModes k n) (h b x:ℝ):
    trace11 h b x (angular p)=inject (traceResidual n h b x)*angular p :=by
  have e:traceResidual n h b x=(x-72*h)+(28*b/3-h)*eigen n:=by unfold traceResidual;ring
  rw [trace11,angular_equation,←eigenvalue,e,add,mul];ring
theorem form_projection {k n:ℕ} (p:totalModes k n) (h b y:ℝ):
    form11 h b y (angular p)=inject (formResidual n h b y)*angular p :=by
  have e:formResidual n h b y=(y+108*h/7)+(-b)*eigen n:=by unfold formResidual;ring
  rw [form11,angular_equation,←eigenvalue,e];simp only [add,mul];ring
theorem physical {k n:ℕ} (p:totalModes k n) (N:ABJM.totalLensRestriction k n p≠0) (h b x y:ℝ):
    trace11 h b x (angular p)=0 ∧form11 h b y (angular p)=0 ↔
    light n x y=ms n*light n h b ∧heavy n x y=mt n*heavy n h b :=by
  have nz:=D4FluxSpinTwoLensHarmonics.nonzero p ((D4FluxSpinTwoLensHarmonics.measured_nonzero p).mp N)
  rw [trace_projection,form_projection,mul_eq_zero,mul_eq_zero,or_iff_left nz,or_iff_left nz,null,null]
  exact D4FluxKKTraceFluxScalarMixing.original_iff n h b x y
/-- Recover the actual internal metric trace and six-form scalar of a
pure chiral-mode solution on the same compact wave. -/
theorem pure_light {k n:ℕ} (p:totalModes k n) (s:ℝ):
    let h:=D4FluxKKTraceFluxScalarMixing.tracePart n s 0
    let b:=D4FluxKKTraceFluxScalarMixing.formPart s 0
    trace11 h b (ms n*h) (angular p)=0 ∧form11 h b (ms n*b) (angular p)=0 :=by
  dsimp only
  rw [trace_projection,form_projection]
  unfold traceResidual formResidual D4FluxKKTraceFluxScalarMixing.tracePart D4FluxKKTraceFluxScalarMixing.formPart ms eigen
  have l:ms n= (n:ℝ)*(n-6):=rfl
  ring_nf;simp [inject]
end AdS4CFT3.D4FluxKKSphereTraceFluxEquations
#print axioms AdS4CFT3.D4FluxKKSphereTraceFluxEquations.physical
