import AdS4CFT3.TwistedExtremum
import AdS4CFT3.TwistedUniversal
/-! # Complete flat critical locus for the universal magnetic flavor functional
The continuum four-flavor STU/ABJM entropy polynomial is not Morse at the
equal-chemical-potential point. On the entire positive normalized
three-simplex its critical points are precisely the three two-pair branches
(up to interchange of equal fluxes); all have the same value. This is an
extremization theorem, not a global-solution classification of the 4d
Einstein equations. See arXiv:0911.4926 (attractor flat directions),
arXiv:1707.04257 (universal negative-curvature twist), arXiv:1511.04085
(ABJM index functional). -/
noncomputable section
namespace AdS4CFT3.Twisted.UniversalFlavor
open Charges Filter Real
open scoped Topology
def halves:Charges:=equalCharges (1/2)
def twoPairs (x:Charges):Prop:=(x.a=x.b ∧ x.c=x.d) ∨ (x.a=x.c ∧ x.b=x.d) ∨ (x.a=x.d ∧ x.b=x.c)
private theorem root_pair {s x y:ℝ}(h:s≠0)(e:s*x*(2*x-1)=s*y*(2*y-1)):x=y ∨ x+y=1/2:=by
  have p:s*((x-y)*(2*(x+y)-1))=0:=by linear_combination e
  rcases mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_left h) with z|z
  · exact Or.inl (sub_eq_zero.mp z)
  · right;linarith
theorem necessary {x:Charges}(H:x.positive)(hn:x.sum=1)(stat:Stationary x halves):twoPairs x:=by
  let s:=-(weighted x halves)/2
  obtain ⟨A,B,C,D⟩:=boundary_flux_law H hn stat
  change (1:ℝ)/2=s*x.a*(2*x.a-1) at A
  change (1:ℝ)/2=s*x.b*(2*x.b-1) at B
  change (1:ℝ)/2=s*x.c*(2*x.c-1) at C
  change (1:ℝ)/2=s*x.d*(2*x.d-1) at D
  have sn:s≠0:=by intro h;rw [h] at A;norm_num at A
  have ab:=root_pair sn (A.symm.trans B)
  have ac:=root_pair sn (A.symm.trans C)
  have cd:=root_pair sn (C.symm.trans D)
  change x.a+x.b+x.c+x.d=1 at hn
  rcases ab with h|h
  · left;refine ⟨h,?_⟩
    rcases cd with d|d
    · exact d
    · rcases ac with a|a <;>linarith
  · rcases ac with a|a
    · right;left;exact ⟨a,by linarith⟩
    · right;right;exact ⟨by linarith,by linarith⟩
private theorem flat_gradient {x:Charges}(H:x.positive)(pair:twoPairs x):∃v:ℝ,Grad x halves=equalCharges v:=by
  obtain ⟨a,b,c,d⟩:=x
  change (a=b ∧ c=d) ∨ (a=c ∧ b=d) ∨ (a=d ∧ b=c) at pair
  change 0<a ∧ 0<b ∧ 0<c ∧ 0<d at H
  rcases H with ⟨a0,b0,c0,d0⟩
  rcases pair with ⟨ab,cd⟩|⟨ac,bd⟩|⟨ad,bc⟩
  · subst b;subst d;refine ⟨1/(2*a*c),?_⟩;unfold Grad halves equalCharges weighted;simp only [Charges.mk.injEq];refine ⟨?_,?_,?_,?_⟩ <;>field_simp [a0.ne',c0.ne'] <;>ring
  · subst c;subst d;refine ⟨1/(2*a*b),?_⟩;unfold Grad halves equalCharges weighted;simp only [Charges.mk.injEq];refine ⟨?_,?_,?_,?_⟩ <;>field_simp [a0.ne',b0.ne'] <;>ring
  · subst d;subst c;refine ⟨1/(2*a*b),?_⟩;unfold Grad halves equalCharges weighted;simp only [Charges.mk.injEq];refine ⟨?_,?_,?_,?_⟩ <;>field_simp [a0.ne',b0.ne'] <;>ring
theorem critical_iff {x:Charges}(H:x.positive)(hn:x.sum=1):Stationary x halves↔twoPairs x:=by
  refine ⟨necessary H hn,?_⟩;intro pair v hv
  obtain ⟨g,eq⟩:=flat_gradient H pair
  have d:=grad_d x halves H v
  rw [eq,show dot4 (equalCharges g) v=g*v.sum by unfold dot4 equalCharges sum;ring,hv,mul_zero,mul_zero] at d;exact d
private theorem pair_value {u v:ℝ}(hu:0<u)(hv:0<v):
    Real.sqrt (u^2*v^2)*((1:ℝ)/u+1/v)=u+v:=by
  rw [←mul_pow,Real.sqrt_sq (mul_pos hu hv).le];field_simp;ring
theorem flat_value {x:Charges}(H:x.positive)(hn:x.sum=1)(pair:twoPairs x):trial x halves=1/2:=by
  obtain ⟨a,b,c,d⟩:=x
  change (a=b ∧ c=d) ∨ (a=c ∧ b=d) ∨ (a=d ∧ b=c) at pair
  change 0<a ∧ 0<b ∧ 0<c ∧ 0<d at H
  change a+b+c+d=1 at hn
  rcases H with ⟨a0,b0,c0,d0⟩;unfold trial halves equalCharges weighted Charges.prod
  rcases pair with ⟨ab,cd⟩|⟨ac,bd⟩|⟨ad,bc⟩
  · subst b;subst d
    convert (pair_value a0 c0).trans (show a+c=1/2 by linarith) using 1 <;>congr 1 <;>ring
  · subst c;subst d
    convert (pair_value a0 b0).trans (show a+b=1/2 by linarith) using 1 <;>congr 1 <;>ring
  · subst d;subst c
    convert (pair_value a0 b0).trans (show a+b=1/2 by linarith) using 1 <;>congr 1 <;>ring
theorem same_genus_three_leading {x:Charges}(H:x.positive)(hn:x.sum=1)(stat:Stationary x halves)(N:ℕ):
    (-2)*leadingIndex (scale x (2*Real.pi)) halves N=genusThreeSaddle N:=by
  rw [normalized_trial H hn (show halves.sum=2 by norm_num [halves,equalCharges,sum]),flat_value H hn (necessary H hn stat),genus_three_integrated];ring
#print axioms critical_iff
#print axioms same_genus_three_leading
end AdS4CFT3.Twisted.UniversalFlavor
