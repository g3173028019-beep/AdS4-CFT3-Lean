import AdS4CFT3.MellinEvenKKR4Physical
/-! # Position-space D-bar coefficients as genuine Mellin line integrals

ACR 2107.10274 Appendix A specifies the D-bar logarithmic series. At its
first shell the radial double pole is evaluated independently of the
angular contour. Positive Barnes parameters may require a contour
shift even for half-integer D-bar indices. This module certifies both. -/
namespace AdS4CFT3.MellinEvenKKDbAngular
open MeasureTheory BarnesFirst Real MellinTwistFourOPE Filter Set
open scoped Topology
noncomputable section
structure Term where
  a:ℕ      -- 2r₁
  b:ℕ      -- 2r₂
  s:ℕ      -- r₁+r₂+r₃−r₄
  L:ℕ      -- (r₁+r₂−r₃−r₄)/2
  e:ℚ      -- outside factor V^(−e)
  c:ℚ      -- rational coefficient after stripping π^(−2)
  root:ℕ   -- further division by sqrt(π)^root
  axis:ℚ   -- Re(t/2) on the Barnes line
def U (t:Term):ℕ:=t.a+t.b-t.s
def q (r:ℕ):ℚ:=if r%2=0 then ((r/2-1).factorial:ℚ) else hf (r/2)
theorem gamma (r:ℕ)(h:0<r):Gamma ((r:ℝ)/2)=(q r:ℝ)*(sqrt π)^(r%2):=by
  by_cases e:r%2=0
  · have H:r=2*(r/2-1+1):=by omega
    rw [q,if_pos e,e,pow_zero,mul_one]
    apply MellinEvenKKR4Physical.gf (r/2-1)
    have c:((r:ℝ))=2*((r/2-1:ℕ)+1:ℝ):=by exact_mod_cast H
    linarith
  · have u:r%2=1:=by omega
    rw [q,if_neg e,u,pow_one];convert halfG (r/2) using 1
    congr 1;have n:r=2*(r/2)+1:=by omega
    have c:(r:ℝ)=2*((r/2:ℕ):ℝ)+1:=by exact_mod_cast n
    linarith
def Good (t:Term):Prop:=0<t.a ∧ 0<t.b ∧ 0<t.s ∧ t.s<t.a+t.b ∧
    0<(t.b:ℚ)/2+t.axis ∧ 0<(t.s:ℚ)/2+t.axis ∧ t.axis<0 ∧
    0<((t.a:ℚ)-t.s)/2-t.axis ∧ t.a%2+t.b%2+t.s%2+(U t)%2=(t.a+t.b)%2+t.root
instance (t:Term):Decidable (Good t):=inferInstanceAs (Decidable (_∧_∧_∧_∧_∧_∧_∧_∧_))
def kernel (t:Term)(n:ℕ):ℝ→ℂ:=P ((t.b:ℝ)/2+t.axis) ((t.s:ℝ)/2+t.axis)
    (-(t.axis:ℝ)+n) (((t.a:ℝ)-t.s)/2-t.axis)
def integral (t:Term)(n:ℕ):ℂ:=(t.c:ℂ)*(-1)^(t.L+1)*B (kernel t n)/
    ((sqrt π:ℂ)^t.root*n.factorial*t.L.factorial)
def num (t:Term)(n:ℕ):ℚ:=t.c*(-1)^(t.L+1)*q (t.b+2*n)*q t.a*q (U t)*q (t.s+2*n)/
    (n.factorial*t.L.factorial*q (t.a+t.b+2*n))
/-- The external factor at the first common pole (variable z=−s/2).
The clockwise Mellin residue then contributes −1 times this coefficient. -/
theorem radial (L:ℕ):Tendsto (fun z:ℂ=>z^2*Complex.Gamma z*Complex.Gamma (z-L)) (𝓝[≠] 0)
    (𝓝 ((-1:ℂ)^L/L.factorial)):=by
  have h:=Complex.tendsto_self_mul_Gamma_nhds_zero.mul (MellinEvenKKPole.primary L)
  rw [one_mul] at h
  apply h.congr';filter_upwards with z;ring
theorem angular (t:Term)(g:Good t)(n:ℕ):Integrable (kernel t n) ∧ integral t n=(num t n:ℂ):=by
  rcases g with ⟨ha,hb,hs,hu,hl,hm,hr,hv,par⟩
  have castpos (a:ℚ)(h:0<a):0<(a:ℝ):=by exact_mod_cast h
  have x:=castpos _ hl;have y:=castpos _ hm;have w:=castpos _ hv;push_cast at x y w
  have z:0< -(t.axis:ℝ)+n:=by
    have l:(t.axis:ℝ)<0:=by exact_mod_cast hr
    have h:0≤(n:ℝ):=Nat.cast_nonneg _;linarith
  refine ⟨BarnesFirst.integrable x y z w,?_⟩
  unfold integral num kernel;rw [BarnesFirst.barnes x y z w];unfold BarnesFirst.val
  rw [show (t.b:ℝ)/2+t.axis+(-(t.axis:ℝ)+n)=((t.b+2*n:ℕ):ℝ)/2 by push_cast;ring,
    show (t.s:ℝ)/2+t.axis+(((t.a:ℝ)-t.s)/2-t.axis)=(t.a:ℝ)/2 by ring,
    show (t.b:ℝ)/2+t.axis+(((t.a:ℝ)-t.s)/2-t.axis)=(U t:ℝ)/2 by unfold U;rw [Nat.cast_sub hu.le];push_cast;ring,
    show (t.s:ℝ)/2+t.axis+(-(t.axis:ℝ)+n)=((t.s+2*n:ℕ):ℝ)/2 by push_cast;ring,
    show (t.b:ℝ)/2+t.axis+((t.s:ℝ)/2+t.axis)+(-(t.axis:ℝ)+n)+(((t.a:ℝ)-t.s)/2-t.axis)=((t.a+t.b+2*n:ℕ):ℝ)/2 by push_cast;ring,
    gamma _ (by omega),gamma _ ha,gamma _ (by unfold U;omega),gamma _ (by omega),gamma _ (by omega)]
  have pow (a m:ℕ):(a+2*m)%2=a%2:=by omega
  simp only [pow]
  push_cast
  let v:ℂ:=(sqrt π:ℝ)
  have vn:v≠0:=by dsimp [v];exact_mod_cast (sqrt_pos.mpr pi_pos).ne'
  have acc:v^(t.b%2)*v^(t.a%2)*v^((U t)%2)*v^(t.s%2)=v^((t.a+t.b)%2)*v^t.root:=by
    repeat rw [←pow_add]
    congr 1;omega
  change _=_
  simp only [div_eq_mul_inv,mul_inv_rev]
  have H (a b:ℂ):v^(t.b%2)*v^(t.a%2)*v^((U t)%2)*v^(t.s%2)*(v^((t.a+t.b)%2))⁻¹*(v^t.root)⁻¹*a=b ↔ a=b:=by
    rw [acc];field_simp [vn]
  symm;apply (H _ _).mp
  dsimp [v];ring
#print axioms angular
end
end AdS4CFT3.MellinEvenKKDbAngular
