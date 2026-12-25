import Mathlib.Tactic

/-! # Original trace/six-form mixing and the two scalar KK towers

Specialize the *non-diagonal* linearized eleven-dimensional Einstein and
form equations of Bastianelli–Zucchini, hep-th/9907047 (5)–(6), to the
AdS₄×S⁷ Freund–Rubin solution. h is the trace of the internal metric
perturbation; the internal six-form potential obeys a₆ ∝ ⋆db. Work in
units R₇=1, use □S⁷Y=−n(n+6)Y, and R₇² e²=18 in their convention.
Derive the two decoupled field equations, including the *inverse* map,
the BF endpoint, alternate branch at n=2, and absence of the apparent
n=0,1 light propagating modes from their off-shell kinetic coefficient.
The eigenvalues, eigenvectors and simultaneous equivalence are conclusions,
not supplied in a mass table. -/
noncomputable section
namespace AdS4CFT3.D4FluxKKTraceFluxScalarMixing
def eigen (n:ℕ):ℝ:=(n:ℝ)*(n+6)
def ms (n:ℕ):ℝ:=(n:ℝ)*(n-6)
def mt (n:ℕ):ℝ:=((n:ℝ)+6)*(n+12)
def traceResidual (n:ℕ) (h b hbox:ℝ):ℝ:=hbox-(eigen n+72)*h+(28/3)*eigen n*b
def formResidual (n:ℕ) (h b bbox:ℝ):ℝ:=bbox-eigen n*b+(108/7)*h
def count (n:ℕ):ℝ:=2*(n:ℝ)+6
def light (n:ℕ) (h b:ℝ):ℝ:=(h/42+((n:ℝ)+6)*b/54)/count n
def heavy (n:ℕ) (h b:ℝ):ℝ:=(h/42-(n:ℝ)*b/54)/count n
def tracePart (n:ℕ) (s t:ℝ):ℝ:=42*((n:ℝ)*s+((n:ℝ)+6)*t)
def formPart (s t:ℝ):ℝ:=54*(s-t)
theorem denom (n:ℕ):count n≠0:=by unfold count;positivity
theorem inverse (n:ℕ) (h b:ℝ):
    tracePart n (light n h b) (heavy n h b)=h ∧formPart (light n h b) (heavy n h b)=b :=by
  have d:=denom n;unfold tracePart light heavy formPart;constructor <;>field_simp [d] <;>unfold count <;>ring
theorem independent (n:ℕ) (s t:ℝ):
    light n (tracePart n s t) (formPart s t)=s ∧heavy n (tracePart n s t) (formPart s t)=t :=by
  have d:=denom n;unfold tracePart light heavy formPart;constructor <;>field_simp [d] <;>unfold count <;>ring
/-- Project the original non-diagonal equations themselves; this works
off shell and determines the coefficient multiplying both independent sources. -/
theorem residuals (n:ℕ) (h b x y:ℝ):
    light n (traceResidual n h b x) (formResidual n h b y)=light n x y-ms n*light n h b ∧
    heavy n (traceResidual n h b x) (formResidual n h b y)=heavy n x y-mt n*heavy n h b :=by
  unfold light heavy traceResidual formResidual eigen ms mt
  constructor <;>ring
theorem original_iff (n:ℕ) (h b x y:ℝ):
    traceResidual n h b x=0 ∧formResidual n h b y=0 ↔
      light n x y=ms n*light n h b ∧heavy n x y=mt n*heavy n h b :=by
  obtain ⟨s,t⟩:=residuals n h b x y
  constructor
  · rintro ⟨a,d⟩
    have l:light n 0 0=0:=by simp [light]
    have r:heavy n 0 0=0:=by simp [heavy]
    rw [a,d,l] at s;rw [a,d,r] at t;exact ⟨sub_eq_zero.mp s.symm,sub_eq_zero.mp t.symm⟩
  · rintro ⟨a,d⟩;rw [a,sub_self] at s;rw [d,sub_self] at t
    obtain ⟨j,k⟩:=inverse n (traceResidual n h b x) (formResidual n h b y)
    rw [s,t] at j k;simp only [tracePart,formPart,mul_zero,add_zero,sub_self] at j k
    exact ⟨j.symm,k.symm⟩
variable {X:Type*}
def combine (u v:ℝ) (h b:X→ℝ):X→ℝ:=u • h + v • b
theorem commutes (box:(X→ℝ)→ₗ[ℝ](X→ℝ)) (u v:ℝ) (h b:X→ℝ):
    box (combine u v h b)=combine u v (box h) (box b):=by simp [combine]
theorem lightFun (n:ℕ) (h b:X→ℝ):
    (fun x=>light n (h x) (b x))=combine (1/(42*count n)) (((n:ℝ)+6)/(54*count n)) h b:=by
  funext x;unfold light combine;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
theorem heavyFun (n:ℕ) (h b:X→ℝ):
    (fun x=>heavy n (h x) (b x))=combine (1/(42*count n)) (-(n:ℝ)/(54*count n)) h b:=by
  funext x;unfold heavy combine;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
theorem field_equations (n:ℕ) (box:(X→ℝ)→ₗ[ℝ](X→ℝ)) (h b:X→ℝ):
    (∀x,traceResidual n (h x) (b x) (box h x)=0 ∧formResidual n (h x) (b x) (box b x)=0) ↔
    (∀x,box (fun a=>light n (h a) (b a)) x=ms n*light n (h x) (b x) ∧
       box (fun a=>heavy n (h a) (b a)) x=mt n*heavy n (h x) (b x)) :=by
  rw [lightFun,heavyFun,commutes,commutes,←lightFun,←heavyFun]
  exact forall_congr' fun x=>original_iff n _ _ _ _
/-- The internal radius is twice the AdS radius. This gives both roots
for the light field and the unique positive heavy root. The BPS boundary
condition selects Δ=n/2; masses alone cannot select alternate quantization. -/
theorem dimensions (n:ℕ) (Δ:ℝ):
    (Δ*(Δ-3)=ms n/4 ↔Δ=(n:ℝ)/2 ∨Δ=3-(n:ℝ)/2) ∧
    (Δ*(Δ-3)=mt n/4 ↔Δ=6+(n:ℝ)/2 ∨Δ= -3-(n:ℝ)/2) :=by
  constructor
  · have h:(Δ-(n:ℝ)/2)*(Δ-(3-(n:ℝ)/2))=Δ*(Δ-3)-ms n/4:=by unfold ms;ring
    rw [←sub_eq_zero,←h,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  · have h:(Δ-(6+(n:ℝ)/2))*(Δ-(-3-(n:ℝ)/2))=Δ*(Δ-3)-mt n/4:=by unfold mt;ring
    rw [←sub_eq_zero,←h,mul_eq_zero,sub_eq_zero,sub_eq_zero]
theorem BF (n:ℕ):ms n/4+9/4=((n:ℝ)-3)^2/4:=by unfold ms;ring
def kinetic (n:ℕ):ℝ:=(n:ℝ)*(n-1)*(2*(n:ℝ)+6)/(3*(n:ℝ)+6)
theorem active (n:ℕ):0<kinetic n ↔2≤n:=by
  rcases n with _|n
  · norm_num [kinetic]
  rcases n with _|n
  · norm_num [kinetic]
  · have e:0<kinetic (n+2):=by
      unfold kinetic;push_cast
      have g:0≤(n:ℝ):=by positivity
      have h:0<(n:ℝ)+2-1:=by linarith
      positivity
    exact ⟨fun _=>by omega,fun _=>e⟩
/-- A pure lowest tower wave has a fixed nonzero form component:
retaining only the internal metric trace is never a propagating n≥2 solution. -/
theorem no_metric_only (n:ℕ) (h x:ℝ) (e:formResidual n h 0 0=0):h=0:=by unfold formResidual at e;linarith
theorem rank_four (s:ℝ):
    tracePart 4 s 0=168*s ∧formPart s 0=54*s ∧ms 4/4= -2 ∧kinetic 4=28/3 :=by
  norm_num [tracePart,formPart,ms,kinetic] <;>ring
end AdS4CFT3.D4FluxKKTraceFluxScalarMixing
#print axioms AdS4CFT3.D4FluxKKTraceFluxScalarMixing.field_equations
