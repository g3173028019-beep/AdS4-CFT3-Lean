import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # Elimination of spurious half-row sign sectors at N=k=2
At equal fugacities the two Cartan rows at each node are exact squares.
Their square-root signs are physical root labels, not freely summable
new vacua. Distinct eigenvalues and genuine matter regularity forbid
all patterns except one positive and one negative sign at each node.
This is algebra on the original two-by-two edge equations. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex

def Row (w l a Q T:ℂ):Prop:=(a-l)*(a^2-Q)=w*T*a*(a+l)

/-- The unexpanded half-row equations, with P/Q supplied by multiplying
the two signed rows at each node. -/
structure Signs (a A b B l L u U:ℂ) :Prop where
  a_ne:a≠0
  A_ne:A≠0
  b_ne:b≠0
  B_ne:B≠0
  sep:a≠A
  tep:b≠B
  edge:a^2+b^2≠0
  ls:l^2=1
  Ls:L^2=1
  us:u^2=1
  Us:U^2=1
  lower:Row I l a (b*B) (b+B)
  lower':Row I L A (b*B) (b+B)
  upper:Row (-I) u b (a*A) (a+A)
  upper':Row (-I) U B (a*A) (a+A)
  phase:(a*A)*(u*U)=(b*B)*(l*L)

private theorem cubic_pair {a A c₁ c₂ c₀:ℂ}(ne:a≠A)
    (p:a^3+c₂*a^2+c₁*a+c₀=0)(q:A^3+c₂*A^2+c₁*A+c₀=0):
    c₁=a*A-(a+A)*(c₂+(a+A)) ∧ c₀=a*A*(c₂+(a+A)):=by
  have e:(a-A)*(a^2+a*A+A^2+c₂*(a+A)+c₁)=0:=by linear_combination p-q
  have f:=(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
  constructor
  · linear_combination f
  · linear_combination p-a*f

theorem uniform_pair {a A Q T w l q:ℂ}(an:a≠0)(bn:A≠0)(sep:a≠A)(mult:Q=q*(a*A))
    (p:Row w l a Q T)(s:Row w l A Q T):
    a+A=(1+q)*l+w*T ∧ a*A+Q=q*l*(a+A)-w*l*T:=by
  unfold Row at p s
  have f(x:ℂ)(r:(x-l)*(x^2-Q)=w*T*x*(x+l)):x^3+(-(l+w*T))*x^2+(-Q-w*l*T)*x+l*Q=0:=by
    linear_combination r
  obtain ⟨v1,v0⟩:=cubic_pair sep (f _ p) (f _ s)
  have quot:-(l+w*T)+(a+A)=q*l:=by
    apply mul_left_cancel₀ (mul_ne_zero an bn)
    linear_combination -v0+l*mult
  constructor
  · linear_combination quot
  · rw [quot] at v1;linear_combination -v1

private theorem mixed_impossible {a A b B l w:ℂ}(an:a≠0)(An:A≠0)(sep:a≠A)(ln:l≠0)
    (ww:w^2= -1)(edge:a^2+b^2≠0)(mult:b*B= -(a*A))
    (p:Row w l a (b*B) (b+B))(s:Row w l A (b*B) (b+B)):False:=by
  obtain ⟨x,v⟩:=uniform_pair (q:= -1) an An sep (by rw [mult,neg_one_mul]) p s
  have wne:w≠0:=by intro e;rw [e] at ww;norm_num at ww
  have zero:l*(2*w)*(b+B)=0:=by linear_combination v-mult-l*x
  have t:b+B=0:=(mul_eq_zero.mp zero).resolve_left (mul_ne_zero ln (mul_ne_zero (by norm_num) wne))
  have x0:a+A=0:=by rw [t] at x;linear_combination x
  apply edge
  linear_combination a*x0+b*t-mult

theorem only_split_signs {a A b B l L u U:ℂ}(s:Signs a A b B l L u U):
    L= -l ∧ U= -u ∧ a*A=b*B:=by
  have lc:L=l ∨ L= -l:=sq_eq_sq_iff_eq_or_eq_neg.mp (s.Ls.trans s.ls.symm)
  have uc:U=u ∨ U= -u:=sq_eq_sq_iff_eq_or_eq_neg.mp (s.Us.trans s.us.symm)
  have ln:l≠0:=by intro e;have a:=s.ls;rw [e] at a;norm_num at a
  have un:u≠0:=by intro e;have a:=s.us;rw [e] at a;norm_num at a
  have phase:=s.phase
  have negI:(-I)^2= -1:=by rw [neg_sq,Complex.I_sq]
  rcases lc with lo|lo <;>rcases uc with hi|hi
  · rw [lo,hi,←sq,←sq,s.ls,s.us,mul_one,mul_one] at phase
    have x:= (uniform_pair (q:=1) s.a_ne s.A_ne s.sep (by rw [one_mul,phase]) s.lower (lo ▸ s.lower')).1
    have t:= (uniform_pair (q:=1) s.b_ne s.B_ne s.tep (by rw [one_mul,phase]) s.upper (hi ▸ s.upper')).1
    have e:u=I*l:=by linear_combination (norm:=ring_nf) (Complex.I/2)*x-(1/2)*t+((b+B)/2)*Complex.I_sq
    have bad:=s.us;rw [e,mul_pow,Complex.I_sq,s.ls] at bad;norm_num at bad
  · have m:b*B= -(a*A):=by
      rw [lo,hi,mul_neg,←sq,←sq,s.us,s.ls] at phase;linear_combination -phase
    exact False.elim (mixed_impossible s.a_ne s.A_ne s.sep ln Complex.I_sq s.edge m s.lower (lo ▸ s.lower'))
  · have m:a*A= -(b*B):=by
      rw [lo,hi,mul_neg,←sq,←sq,s.us,s.ls] at phase;linear_combination phase
    exact False.elim (mixed_impossible s.b_ne s.B_ne s.tep un negI (by simpa only [add_comm] using s.edge)
      m s.upper (hi ▸ s.upper'))
  · refine ⟨lo,hi,?_⟩
    simp only [lo,hi,mul_neg,←sq,s.us,s.ls,mul_one] at phase;linear_combination -phase

#print axioms only_split_signs
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
