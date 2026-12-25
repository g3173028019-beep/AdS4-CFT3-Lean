import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
/-! # Magnetic ABJM index: three-chamber continuum Bethe saddle at k=1
Benini–Hristov–Zaffaroni, arXiv:1511.04085v2, (2.65)–(2.75). The
large-N continuum Bethe equations and their tail prescription are explicit
physical inputs. We solve them, rather than assuming the multiplier μ or
the square-root index. Work in density variables r=ρ, w=ρ δv. -/
noncomputable section
namespace AdS4CFT3.Twisted
open MeasureTheory
structure Charges where
  a:ℝ
  b:ℝ
  c:ℝ
  d:ℝ
namespace Charges
def positive (D:Charges):Prop:=0<D.a ∧ 0<D.b ∧ 0<D.c ∧ 0<D.d
def ordered (D:Charges):Prop:=D.a≤D.b ∧ D.c≤D.d
def sum (D:Charges):ℝ:=D.a+D.b+D.c+D.d
def prod (D:Charges):ℝ:=D.a*D.b*D.c*D.d
def e (D:Charges):ℝ:=D.a*D.b-D.c*D.d
def T (D:Charges):ℝ:=D.a*D.b*D.c+D.a*D.b*D.d+D.a*D.c*D.d+D.b*D.c*D.d
def den (D:Charges):ℝ:=(D.a+D.c)*(D.b+D.c)*(D.a+D.d)*(D.b+D.d)
theorem det_saddle (D:Charges):D.sum*D.T+D.e^2=D.den:=by unfold sum T e den;ring
theorem den_pos {D:Charges}(H:D.positive):0<D.den:=by rcases H with ⟨ha,hb,hc,hd⟩;unfold den;positivity
end Charges
open Charges
def g (s π' u:ℝ):ℝ:=u^3/6-s*π'*u^2/2+π'^2*u/3
def bethePoly (D:Charges)(v:ℝ):ℝ:=g 1 Real.pi (v+D.c)+g 1 Real.pi (v+D.d)-
  g (-1) Real.pi (v-D.a)-g (-1) Real.pi (v-D.b)
theorem bethe_quadratic (D:Charges)(hs:D.sum=2*Real.pi)(v:ℝ):
    bethePoly D v= -D.sum*v^2/2+D.e*v+D.T/2 := by
  have hpi:Real.pi=D.sum/2:=by linarith
  unfold bethePoly g;rw [hpi];unfold Charges.sum e T;ring
def firstBAE (D:Charges)(μ t r w:ℝ):Prop:=
  μ*r=t*w-D.sum*w^2+2*D.e*r*w+D.T*r^2
def residual (D:Charges)(t r w:ℝ):ℝ:=t+D.e*r-D.sum*w
def innerR (D:Charges)(μ t:ℝ):ℝ:=(D.sum*μ-D.e*t)/D.den
def innerW (D:Charges)(μ t:ℝ):ℝ:=(D.e*μ+D.T*t)/D.den
theorem inner_linear {D:Charges}(H:D.positive)(μ t:ℝ):
    D.sum*innerW D μ t-D.e*innerR D μ t=t ∧
    D.e*innerW D μ t+D.T*innerR D μ t=μ := by
  have dd:=(den_pos H).ne';have hd:=D.det_saddle
  unfold innerR innerW;constructor <;>field_simp [dd] <;>
    nlinarith only [congrArg (fun x:ℝ=>x*t) hd,congrArg (fun x:ℝ=>x*μ) hd]
theorem interior_bae {D:Charges}(H:D.positive)(μ t:ℝ):
    firstBAE D μ t (innerR D μ t) (innerW D μ t) ∧
    residual D t (innerR D μ t) (innerW D μ t)=0:=by
  obtain ⟨ht,hm⟩:=inner_linear H μ t
  let r:=innerR D μ t;let w:=innerW D μ t
  change D.sum*w-D.e*r=t at ht
  change D.e*w+D.T*r=μ at hm
  change μ*r=t*w-D.sum*w^2+2*D.e*r*w+D.T*r^2 ∧ t+D.e*r-D.sum*w=0
  constructor
  · nlinarith only [congrArg (fun x:ℝ=>x*r) hm,congrArg (fun x:ℝ=>x*w) ht]
  · linarith
theorem interior_unique {D:Charges}(H:D.positive){μ t r w:ℝ}(hr:r≠0)
    (h₁:firstBAE D μ t r w)(h₂:residual D t r w=0):
    r=innerR D μ t ∧ w=innerW D μ t:=by
  unfold firstBAE at h₁;unfold residual at h₂
  have hh:r*(μ-D.e*w-D.T*r)=0:=by nlinarith only [h₁,congrArg (fun x:ℝ=>w*x) h₂]
  have h₃:μ-D.e*w-D.T*r=0:=(mul_eq_zero.mp hh).resolve_left hr
  unfold innerR innerW
  have dd:=(den_pos H).ne'
  constructor <;>apply (eq_div_iff dd).2 <;>rw [←D.det_saddle]
  · nlinarith only [congrArg (fun x:ℝ=>D.sum*x) h₃,congrArg (fun x:ℝ=>D.e*x) h₂]
  · nlinarith only [congrArg (fun x:ℝ=>D.e*x) h₃,congrArg (fun x:ℝ=>D.T*x) h₂]
/-- Coordinates where the two inequalities on δv become saturated. -/
def tA (D:Charges)(μ:ℝ):ℝ:= -μ/D.c
def tB (D:Charges)(μ:ℝ):ℝ:= -μ/D.d
def tC (D:Charges)(μ:ℝ):ℝ:=μ/D.b
def tD (D:Charges)(μ:ℝ):ℝ:=μ/D.a
def L (D:Charges)(μ:ℝ):ℝ:=μ/(D.d*(D.a+D.c)*(D.b+D.c))
def R (D:Charges)(μ:ℝ):ℝ:=μ/(D.b*(D.a+D.c)*(D.a+D.d))
def mix (x y u:ℝ):ℝ:=(1-u)*x+u*y
/-- Affine chart coordinates on each of the three intervals; even when a
tail collapses the representation has no inverse difference of fugacities. -/
def leftCell (D:Charges)(μ u:ℝ):ℝ×ℝ×ℝ×ℝ:=
  (mix (tA D μ) (tB D μ) u,mix 0 (L D μ) u,mix 0 (-D.c*L D μ) u,mix (μ/D.c) 0 u)
def midCell (D:Charges)(μ u:ℝ):ℝ×ℝ×ℝ:=
  (mix (tB D μ) (tC D μ) u,mix (L D μ) (R D μ) u,mix (-D.c*L D μ) (D.a*R D μ) u)
def rightCell (D:Charges)(μ u:ℝ):ℝ×ℝ×ℝ×ℝ:=
  (mix (tC D μ) (tD D μ) u,mix (R D μ) 0 u,mix (D.a*R D μ) 0 u,mix 0 (μ/D.a) u)
theorem chamber_order {D:Charges}(H:D.positive)(ho:D.ordered){μ:ℝ}(hm:0<μ):
    tA D μ≤tB D μ ∧ tB D μ<tC D μ ∧ tC D μ≤tD D μ:=by
  rcases H with ⟨ha,hb,hc,hd⟩;rcases ho with ⟨h₁,h₂⟩
  unfold tA tB tC tD
  constructor
  · rw [div_le_div_iff₀ hc hd];nlinarith only [mul_le_mul_of_nonneg_left h₂ hm.le]
  constructor
  · exact lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hm) hd) (div_pos hm hb)
  · rw [div_le_div_iff₀ hb ha];exact mul_le_mul_of_nonneg_left h₁ hm.le
theorem cell_positive {D:Charges}(H:D.positive){μ:ℝ}(hm:0<μ){u:ℝ}(h0:0<u)(h1:u<1):
    0<(leftCell D μ u).2.1 ∧ 0<(midCell D μ u).2.1 ∧ 0<(rightCell D μ u).2.1:=by
  rcases H with ⟨ha,hb,hc,hd⟩;have hl:0<L D μ:=by unfold L;positivity
  have hr:0<R D μ:=by unfold R;positivity
  simp only [leftCell,midCell,rightCell,mix,mul_zero,zero_add,add_zero];exact ⟨by positivity,by positivity,by positivity⟩
#print axioms interior_unique
#print axioms chamber_order
end AdS4CFT3.Twisted
