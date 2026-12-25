import AdS4CFT3.HorizonIncomingSelect
/-! # A nonsingular Darboux map from shear to sound for the neutral AdS₄ brane
Ω=K²−6s is the algebraically-special factor. Our un-divided even master
and both UV data are regular polynomials even when K+3u vanishes.
This identity does not assume that the sound boundary Green functions or
their zeros and poles are continuous in the parameters. -/
noncomputable section
open Set Real MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hor.Darboux
open Master Incoming SoundK
def special(K:ℝ):=K^2/6
def x(s K:ℝ):=s-special K
def delta(K:ℝ):=K+3
def shear(K s u V P B:ℝ):=ff u*B+(-3*u^2-2*s)*P-(K-3*u)*V
def even(K s u V P:ℝ):=den K u*ff u*P-((s+special K)*den K u+3*ff u)*V
def one(K s u V P:ℝ):=x s K*(den K u*P-3*V)
def two(K s u B:ℝ):=x s K*den K u*B
structure Odd(K s:ℝ)(Z P B:ℝ→ℝ):Prop where
  zd:∀u∈Ico (0:ℝ) 1,HasDerivAt Z (P u) u
  pd:∀u∈Ico (0:ℝ) 1,HasDerivAt P (B u) u
  eq:∀u∈Ico (0:ℝ) 1,shear K s u (Z u) (P u) (B u)=0
theorem intertwiner{K s:ℝ}{Z P B:ℝ→ℝ}(o:Odd K s Z P B):
    Equation K s (fun u=>even K s u (Z u) (P u)) (fun u=>one K s u (Z u) (P u)) (fun u=>two K s u (B u)):=by
  have dd(u:ℝ):HasDerivAt (den K) 3 u:=by unfold den;apply ((hasDerivAt_const u K).fun_add ((hasDerivAt_id' u).const_mul 3)).congr_deriv;ring
  constructor
  · intro u h
    apply ((((dd u).fun_mul (ffD u)).fun_mul (o.pd u h)).fun_sub
      ((((dd u).const_mul (s+special K)).fun_add ((ffD u).const_mul 3)).fun_mul (o.zd u h))).congr_deriv
    have e:=o.eq u h;simp only [one,x,special,den,ff,shear] at e ⊢;linear_combination (norm:=ring) (K+3*u)*e
  · intro u h
    apply ((((dd u).fun_mul (o.pd u h)).fun_sub ((o.zd u h).const_mul 3)).const_mul (x s K)).congr_deriv
    unfold two;ring
  · intro u h;have e:=o.eq u h
    unfold reduced even one two omega x special shear at *
    unfold den ff at *;linear_combination (norm:=ring) (s-K^2/6)*(K+3*u)^2*e
lemma horizon(K s H P:ℝ):even K s 1 H P= -(s+special K)*delta K*H:=by unfold even ff den delta;ring
lemma uvP(K s V P:ℝ):one K s 0 V P=x s K*(K*P-3*V):=by simp [one,den]
/-- Integrating the exact derivative gives A=−2sδ+x[KΦ(0)+6∫Φ]; only
*continuous* parameter-dependent odd data will be needed to locate the
actual pole/zero directions. -/
theorem uvA{K s:ℝ}{Z P B:ℝ→ℝ}(o:Odd K s Z P B)(z1:Z 1=1)
    (zC:ContinuousOn Z (Icc (0:ℝ) 1))(pC:ContinuousOn P (Icc (0:ℝ) 1)):
  even K s 0 (Z 0) (P 0)= -2*s*delta K+x s K*(K*Z 0+6*(∫t in (0:ℝ)..1,Z t)):=by
  let Q:=fun u:ℝ=> even K s u (Z u) (P u)-x s K*den K u*Z u
  have d(u:ℝ)(h:u∈Ioo (0:ℝ) 1):HasDerivAt Q (-(6*x s K)*Z u) u:=by
    have denD:HasDerivAt (den K) 3 u:=by unfold den;apply ((hasDerivAt_const u K).fun_add ((hasDerivAt_id' u).const_mul 3)).congr_deriv;ring
    apply (((intertwiner o).yd u ⟨h.1.le,h.2⟩).fun_sub ((denD.const_mul (x s K)).fun_mul (o.zd u ⟨h.1.le,h.2⟩))).congr_deriv
    unfold one;ring
  have c:ContinuousOn Q (Icc (0:ℝ) 1):=by unfold Q even ff den;fun_prop
  have zi:IntervalIntegrable Z volume 0 1:=zC.intervalIntegrable_of_Icc zero_le_one
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=Q) (f':=fun t=> -(6*x s K)*Z t) zero_le_one c (fun u hu=>d u hu) (zi.const_mul _)
  rw [intervalIntegral.integral_const_mul] at e
  dsimp only [Q] at e
  rw [horizon,z1] at e;unfold den delta x special at *;linear_combination (norm:=ring) e
end AdS4CFT3.Planar.Hor.Darboux
