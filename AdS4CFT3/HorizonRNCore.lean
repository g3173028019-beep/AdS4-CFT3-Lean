import AdS4CFT3.HorizonChargedChannels
/-! # An exact nonvanishing charged incoming seed at the chaos point
The RN radius a is fixed, 0≤a<3. Dividing by the seed turns arbitrarily
large odd radial potentials into a perturbation small in frequency and
momentum at *each* nonextremal charge, including the exceptional charge. -/
noncomputable section
open Set Real MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hor.RN.Core
def h(a u:ℝ):=2-a+(1-a)*u-a*u^2
def hp(a u:ℝ):=1-a-2*a*u
def gp(a u:ℝ):=1+2*u-3*a*u^2
def beta(a u:ℝ):=h a u/normF a u
def bp(a u:ℝ):=(hp a u*normF a u-h a u*gp a u)/normF a u^2
lemma gpos{a u:ℝ}(ha:a<3)(hu:u∈Icc (0:ℝ) 1):0<normF a u:=
 (lt_min zero_lt_one (sub_pos.mpr ha)).trans_le (lower ha hu.1 hu.2)
lemma hD(a u:ℝ):HasDerivAt (h a) (hp a u) u:=by
 apply (((hasDerivAt_const u (2-a)).fun_add ((hasDerivAt_id' u).const_mul (1-a))).fun_sub ((hasDerivAt_pow 2 u).const_mul a)).congr_deriv
 unfold hp;ring
lemma gD(a u:ℝ):HasDerivAt (normF a) (gp a u) u:=by
 apply ((((hasDerivAt_const u (1:ℝ)).fun_add (hasDerivAt_id' u)).fun_add (hasDerivAt_pow 2 u)).fun_sub ((hasDerivAt_pow 3 u).const_mul a)).congr_deriv
 unfold gp;ring
lemma betaD{a u:ℝ}(ha:a<3)(hu:u∈Icc (0:ℝ) 1):HasDerivAt (beta a) (bp a u) u:=by
 apply ((hD a u).fun_div (gD a u) (gpos ha hu).ne').congr_deriv;unfold bp;ring
def β(a u:ℝ):=beta a (DC.clip u)
lemma βC{a:ℝ}(ha:a<3):Continuous (β a):=by
 apply continuous_iff_continuousAt.mpr;intro u
 exact (betaD ha (DC.clip u).property).continuousAt.comp (f:=fun x:ℝ=>(DC.clip x:ℝ)) (continuous_subtype_val.comp DC.clipC).continuousAt
def mode(a u:ℝ):=Real.exp (∫v in (1:ℝ)..u,β a v)
lemma mode_pos(a u:ℝ):0<mode a u:=Real.exp_pos _
@[simp] lemma mode1(a:ℝ):mode a 1=1:=by simp [mode]
lemma modeC{a:ℝ}(ha:a<3):Continuous (mode a):=by
 apply continuous_iff_continuousAt.mpr;intro u
 exact (((βC ha).integral_hasStrictDerivAt 1 u).hasDerivAt.exp).continuousAt
lemma modeD{a u:ℝ}(ha:a<3)(hu:u∈Icc (0:ℝ) 1):HasDerivAt (mode a) (mode a u*beta a u) u:=by
 apply (((βC ha).integral_hasStrictDerivAt 1 u).hasDerivAt.exp).congr_deriv
 simp only [mode,β,DC.clip_val hu]
def P(a u:ℝ):=mode a u*beta a u
def Z(a u:ℝ):=mode a u*(beta a u^2+bp a u)
lemma PD{a u:ℝ}(ha:a<3)(hu:u∈Icc (0:ℝ) 1):HasDerivAt (P a) (Z a u) u:=by
 apply ((modeD ha hu).fun_mul (betaD ha hu)).congr_deriv;unfold Z;ring
theorem central_odd{a u:ℝ}(ha:a<3)(hu:u∈Icc (0:ℝ) 1):
 Planar.f a u*Z a u+(Planar.fp a u-chi a)*P a u-
 (-(chi a)-(chi a)*u+4*a*u^2)*mode a u=0:=by
 have ng: normF a u≠0:=(gpos ha hu).ne'
 unfold Z P beta bp;field_simp [ng]
 unfold Planar.f Planar.fp normF gp h hp chi;ring
theorem critical_flux(a:ℝ):
 -(chi a)*P a 0-(chi a)*mode a 0= -(chi a)^2*mode a 0:=by
 unfold P beta h normF chi;simp;ring
theorem flux_negative{a:ℝ}(ha:a<3):-(chi a)*P a 0-(chi a)*mode a 0<0:=by
 rw[critical_flux];have c:0<chi a:=sub_pos.mpr ha
 have:=mul_pos (sq_pos_of_pos c) (mode_pos a 0);linarith
end AdS4CFT3.Planar.Hor.RN.Core
