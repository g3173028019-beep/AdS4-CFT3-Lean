import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! # Planar AdS₄ charge transport: true inverse EF metric, flux and Maxwell divergence
L=r_h=1. The Lorentzian chart is ds²=u⁻²(−f dv²−2dvdu+dx²+dy²).
It is regular at the future horizon f(1)=0. The Kubo electric field is
−∂ᵥ Aₓ; the inward radial coordinate fixes the outward variation current
as +√−g Fᵘˣ/g₄². Frequencies are angular e^(−iωv). -/
noncomputable section
namespace AdS4CFT3.Planar
open Complex Real Filter Set
open scoped Topology
abbrev I4:=Fin 4
def f(a u:ℝ):=1-(1+a)*u^3+a*u^4
def fp(a u:ℝ):= -3*(1+a)*u^2+4*a*u^3
def normF(a u:ℝ):=1+u+u^2-a*u^3
lemma fac(a u:ℝ):f a u=(1-u)*normF a u:=by unfold f normF;ring
@[simp] lemma f0(a:ℝ):f a 0=1:=by simp [f]
@[simp] lemma f1(a:ℝ):f a 1=0:=by simp [f]
lemma fD(a u:ℝ):HasDerivAt (f a) (fp a u) u:=by
  apply (((hasDerivAt_const u (1:ℝ)).fun_sub (((hasDerivAt_id' u).fun_pow 3).const_mul (1+a))).fun_add (((hasDerivAt_id' u).fun_pow 4).const_mul a)).congr_deriv;unfold fp;ring
/-- Simple-horizon bound uniform all the way to u=1 (possibly small near extremality). -/
lemma lower {a u:ℝ}(ha:a<3)(hp:0≤u)(h1:u≤1):min 1 (3-a)≤normF a u:=by
  have u2:u^2≤u:=by nlinarith [mul_nonneg hp (sub_nonneg.mpr h1)]
  have u3:u^3≤u^2:=by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h1)]
  have p:0≤u^3:=pow_nonneg hp _
  unfold normF;by_cases c:a≤2
  · apply (min_le_left _ _).trans;nlinarith [mul_nonneg (sub_nonneg.mpr c) p]
  · apply (min_le_right _ _).trans
    have h:a≥2:=by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤1-u^3 by linarith)]
lemma positive {a u:ℝ}(ha:a<3)(hp:0≤u)(hu:u<1):0<f a u:=by
  rw [fac];exact mul_pos (sub_pos.mpr hu) ((lt_min (by norm_num:0<(1:ℝ)) (sub_pos.mpr ha)).trans_le (lower ha hp hu.le))
def met(F u:ℝ)(i j:I4):ℝ:=if i=0 ∧ j=0 then -F/u^2 else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then -1/u^2
  else if i=j ∧ (i=2 ∨ i=3) then 1/u^2 else 0
def up(F u:ℝ)(i j:I4):ℝ:=if i=1 ∧ j=1 then F*u^2 else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then -u^2
  else if i=j ∧ (i=2 ∨ i=3) then u^2 else 0
def density(u:ℝ):=1/u^4
theorem inverse {u:ℝ}(hu:u≠0)(F:ℝ)(i j:I4):
    (∑k:I4,up F u i k*met F u k j)=(if i=j then 1 else 0):=by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four,met,up] <;> field_simp [hu] <;> ring
lemma measure {u:ℝ}(hu:u≠0)(F:ℝ):
    Real.sqrt (-(met F u 0 0*met F u 1 1-met F u 0 1*met F u 1 0)*met F u 2 2*met F u 3 3)=density u:=by
  have eq:-(met F u 0 0*met F u 1 1-met F u 0 1*met F u 1 0)*met F u 2 2*met F u 3 3=(density u)^2:=by
    norm_num [met,density];ring
  rw [eq,Real.sqrt_sq (by unfold density;positivity)]
def wave(ω:ℂ)(v:ℝ):=Complex.exp (-Complex.I*ω*v)
lemma waveD(ω:ℂ)(v:ℝ):HasDerivAt (wave ω) (-Complex.I*ω*wave ω v) v:=by
  apply (((hasDerivAt_id' v).ofReal_comp.const_mul (-Complex.I*ω)).cexp).congr_deriv;unfold wave;norm_num;ring
def form(ω a p:ℂ)(v:ℝ)(i j:I4):ℂ:=
  if i=0 ∧ j=2 then -Complex.I*ω*wave ω v*a else if i=2 ∧ j=0 then Complex.I*ω*wave ω v*a
  else if i=1 ∧ j=2 then wave ω v*p else if i=2 ∧ j=1 then -wave ω v*p else 0
def flux(F u:ℝ)(ω a p:ℂ)(v:ℝ)(i j:I4):ℂ:=(density u:ℂ)*∑b:I4,∑c:I4,
  (up F u i b:ℂ)*(up F u j c:ℂ)*form ω a p v b c
def conserved(F:ℝ)(ω a p:ℂ)(v:ℝ)(i j:I4):ℂ:=
  if i=0 ∧ j=2 then -wave ω v*p else if i=2 ∧ j=0 then wave ω v*p
  else if i=1 ∧ j=2 then wave ω v*((F:ℂ)*p+Complex.I*ω*a)
  else if i=2 ∧ j=1 then -wave ω v*((F:ℂ)*p+Complex.I*ω*a) else 0
theorem raised {u:ℝ}(u0:u≠0)(F:ℝ)(ω a p:ℂ)(v:ℝ)(i j:I4):flux F u ω a p v i j=conserved F ω a p v i j:=by
  have nz:(u:ℂ)≠0:=by exact_mod_cast u0
  fin_cases i <;> fin_cases j <;> norm_num [flux,density,Fin.sum_univ_four,form,up,conserved] <;> push_cast <;> field_simp [nz] <;> ring
def J(a:ℝ)(ω:ℂ)(B:ℝ→ℂ)(v u:ℝ)(i j:I4):=flux (f a u) u ω (B u) (deriv B u) v i j
def divergence(a:ℝ)(ω:ℂ)(B:ℝ→ℂ)(v u:ℝ)(j:I4):=
  deriv (fun t=>J a ω B t u 0 j) v+deriv (fun t=>J a ω B v t 1 j) u
theorem maxwell {a u v:ℝ}(u0:u≠0){ω:ℂ}{B:ℝ→ℂ}{b:ℂ}(h:DifferentiableAt ℝ B u)
    (d:HasDerivAt (fun t=>(f a t:ℂ)*deriv B t) b u)(j:I4):
    divergence a ω B v u j=if j=2 then wave ω v*(b+2*Complex.I*ω*deriv B u) else 0:=by
  have er:(fun t=>J a ω B v t 1 j)=ᶠ[𝓝 u] (fun t=>conserved (f a t) ω (B t) (deriv B t) v 1 j):=
    (eventually_ne_nhds u0).mono (fun _ ht=>raised ht _ _ _ _ _ _ _)
  have et:(fun t=>J a ω B t u 0 j)=(fun t=>conserved (f a u) ω (B u) (deriv B u) t 0 j):=funext (fun t=>raised u0 _ _ _ _ _ _ _)
  unfold divergence;rw [er.deriv_eq,et];fin_cases j <;> norm_num [conserved]
  rw [(waveD ω v).deriv,(d.fun_add (h.hasDerivAt.const_mul (Complex.I*ω))).deriv];ring
end AdS4CFT3.Planar
