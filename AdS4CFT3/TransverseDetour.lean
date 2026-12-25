import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
/-! A small transverse perturbation of a based complex coordinate.
Any continuous loop in the complex plane based at zero can be
uniformly approximated, keeping its endpoints, by one whose only
zeros are its endpoints. Weierstrass is used on its real part only;
the resulting finite root set is avoided by a single imaginary tilt. -/
noncomputable section
namespace AdS4CFT3.TransverseDetour
open Complex Polynomial
open scoped unitInterval Polynomial Topology

theorem endpoint_polynomial (f:C(I,ℝ)) (h0:f 0=0) (h1:f 1=0):
    ∃P:ℝ[X],P≠0 ∧ P.eval 0=0 ∧ P.eval 1=0 ∧ ∀t:I,|P.eval (t:ℝ)-f t|<1/4:=by
  obtain ⟨p,near⟩:=exists_polynomial_near_continuousMap 0 1 f (1/32) (by norm_num)
  have all (t:I):|p.eval (t:ℝ)-f t|<1/32:=lt_of_le_of_lt ((p.toContinuousMapOn _-f).norm_coe_le_norm t) near
  have z0:|p.eval 0|<1/32:=by simpa [h0] using all 0
  have z1:|p.eval 1|<1/32:=by simpa [h1] using all 1
  let q:=p-(1-X)*C (p.eval 0)-X*C (p.eval 1)
  have E (t:ℝ):q.eval (t:ℝ)=p.eval (t:ℝ)-(1-t)*p.eval 0-t*p.eval 1:=by simp [q] <;>ring
  have B (t:I):|q.eval (t:ℝ)-f t|<1/8:=by
    rw [E]
    have b0:|(1-(t:ℝ))*p.eval 0|≤|p.eval 0|:=by rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr t.property.2)];nlinarith [abs_nonneg (p.eval 0),t.property.1]
    have b1:|(t:ℝ)*p.eval 1|≤|p.eval 1|:=by rw [abs_mul,abs_of_nonneg t.property.1];nlinarith [abs_nonneg (p.eval 1),t.property.2]
    have A:=abs_add_le (p.eval (t:ℝ)-f t) (-((1-(t:ℝ))*p.eval 0))
    have J:=abs_add_le ((p.eval (t:ℝ)-f t)+ -((1-(t:ℝ))*p.eval 0)) (-((t:ℝ)*p.eval 1))
    simp only [abs_neg] at A J
    rw [show p.eval (t:ℝ)-(1-(t:ℝ))*p.eval 0-(t:ℝ)*p.eval 1-f t=(p.eval (t:ℝ)-f t+ -((1-(t:ℝ))*p.eval 0))+ -((t:ℝ)*p.eval 1) by ring]
    linarith [all t]
  by_cases h:q=0
  · let P:ℝ[X]:=C (1/32)*X*(1-X)
    have F (t:ℝ):P.eval (t:ℝ)=(1/32)*t*(1-t):=by simp [P]
    refine ⟨P,?_,by simp [F],by simp [F],?_⟩
    · intro e;have z:=F (1/2);rw [e] at z;norm_num at z
    · intro t;have J:=B t;simp [h] at J
      rw [F];have A:=abs_sub (1/32*(t:ℝ)*(1-t)) (f t)
      have v:0≤(t:ℝ)*(1-t):=mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
      have w:(t:ℝ)*(1-t)≤1:=by nlinarith [t.property.2,sq_nonneg (t:ℝ)]
      rw [abs_of_nonneg (show 0≤1/32*(t:ℝ)*(1-t) by linarith)] at A;linarith
  · exact ⟨q,h,by simp [E],by simp [E],fun t=>(B t).trans (by norm_num)⟩
def bump (t:I):ℝ:=(t:ℝ)*(1-t)
theorem bump_nonneg (t:I):0≤bump t:=mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
theorem bump_le (t:I):bump t≤1:=by unfold bump;nlinarith [t.property.2,sq_nonneg (t:ℝ)]
theorem bump_pos {t:I} (h0:t≠0) (h1:t≠1):0<bump t:=by
  have A:(t:ℝ)≠0:=fun z=>h0 (Subtype.ext z)
  have B:(t:ℝ)≠1:=fun z=>h1 (Subtype.ext z)
  exact mul_pos (lt_of_le_of_ne t.property.1 A.symm) (sub_pos.mpr (lt_of_le_of_ne t.property.2 B))
theorem detour (f:C(I,ℂ)) (h0:f 0=0) (h1:f 1=0):
    ∃g:C(I,ℂ),g 0=0 ∧ g 1=0 ∧ (∀t:I,t≠0→t≠1→g t≠0) ∧ (∀t:I,‖g t-f t‖<1/2):=by
  let r:C(I,ℝ):=⟨fun t=>(f t).re,Complex.continuous_re.comp f.continuous⟩
  obtain ⟨P,np,P0,P1,err⟩:=endpoint_polynomial r (by simp [r,h0]) (by simp [r,h1])
  let Z:Set I:={t | P.IsRoot (t:ℝ)}
  have finiteZ:Z.Finite:=(Polynomial.finite_setOfPred_isRoot np).preimage Subtype.val_injective.injOn
  let bad (t:I):ℝ:= -(f t).im/bump t
  obtain ⟨c,hc,avoid⟩:∃c,c∈Set.Ioo (0:ℝ) (1/16) ∧ c∉bad '' Z:=(Set.Ioo_infinite (by norm_num : (0:ℝ)<1/16)).exists_notMem_finite (finiteZ.image bad)
  let g:C(I,ℂ):=⟨fun t=>⟨P.eval (t:ℝ),(f t).im+c*bump t⟩,by simp only [Complex.mk_eq_add_mul_I];unfold bump;fun_prop⟩
  refine ⟨g,by apply Complex.ext <;>simp [g,P0,h0,bump],by apply Complex.ext <;>simp [g,P1,h1,bump],?_,?_⟩
  · intro t t0 t1 z;have a:=congrArg Complex.re z;have b:=congrArg Complex.im z
    change P.eval (t:ℝ)=0 at a;change (f t).im+c*bump t=0 at b
    apply avoid;refine ⟨t,a,?_⟩;unfold bad;apply (div_eq_iff (bump_pos t0 t1).ne').2;linarith
  · intro t;have A:=Complex.norm_le_abs_re_add_abs_im (g t-f t)
    change ‖g t-f t‖≤|P.eval (t:ℝ)-(f t).re|+|(f t).im+c*bump t-(f t).im| at A
    rw [add_sub_cancel_left,abs_of_nonneg (mul_nonneg hc.1.le (bump_nonneg t))] at A
    have C:c*bump t≤c:=by nlinarith [bump_le t,hc.1]
    have H:=err t;change |P.eval (t:ℝ)-(f t).re|<1/4 at H;linarith [hc.2]
end AdS4CFT3.TransverseDetour
#print axioms AdS4CFT3.TransverseDetour.detour
