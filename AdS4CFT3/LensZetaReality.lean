import AdS4CFT3.LensUnsignedZeta
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
/-! Schwarz reflection for the continued absolute Dirac zeta. This proves
that exp(-zeta'_|D|(0)) is a positive real determinant modulus, rather
than assigning a possibly complex prefactor that hides an extra phase. -/
noncomputable section
namespace AdS4CFT3.LensZetaReality
open LensUnsignedZeta LensUnsignedSeries LensUnsignedMellin SphereSevenSpinZeta HurwitzZeta RPSevenMellinSum Set Filter
open scoped ComplexConjugate Topology

def mirror (f:ℂ→ℂ):ℂ→ℂ:=conj ∘ f ∘ conj
theorem power (a:ℝ) (h:0<a) (s:ℂ):conj ((a:ℂ)^(conj s))=(a:ℂ)^s:=by
  have e:=Complex.conj_cpow (a:ℂ) s (by rw [Complex.arg_ofReal_of_nonneg h.le];exact Ne.symm Real.pi_ne_zero)
  simpa using e.symm

private theorem extend (f:ℂ→ℂ) (U:Set ℂ) (ho:IsOpen U) (hc:IsPreconnected U)
    (hr:∀z∈U,conj z∈U) (hd:∀z∈U,DifferentiableAt ℂ f z) {p:ℂ}
    (hp:p∈U) (hl:mirror f =ᶠ[𝓝 p] f):EqOn (mirror f) f U:=by
  have ha:=DifferentiableOn.analyticOnNhd (fun z hz=>(hd z hz).differentiableWithinAt) ho
  have hb:AnalyticOnNhd ℂ (mirror f) U:=by
    apply DifferentiableOn.analyticOnNhd _ ho;intro z hz
    exact (differentiableAt_conj_conj_iff.mpr (hd _ (hr z hz))).differentiableWithinAt
  exact hb.eqOn_of_preconnected_of_eventuallyEq ha hc hp hl

theorem H_bar {s:ℂ} (hne:s≠1):mirror H s=H s:=by
  apply extend H ({1}:Set ℂ)ᶜ isOpen_compl_singleton (isConnected_compl_singleton_of_one_lt_rank (by simp) (1:ℂ)).isPreconnected
      (by intro z hz h;apply hz;change conj z=1 at h;simpa using congrArg (fun v:ℂ=>conj v) h) (fun z hz=>differentiableAt_hurwitzZetaEven half hz) (p:=2) (by norm_num) _ hne
  have hU:{z:ℂ|1<z.re}∈𝓝 (2:ℂ):=(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hU] with z hz
  have h:=Complex.hasSum_conj'.mpr (half_sum (s:=conj z) (by simpa using hz))
  have h':HasSum (fun n:ℕ=>1/(w n)^z) (mirror H z):=by
    apply h.congr_fun;intro n;rw [map_div₀,map_one]
    have q:=power ((n:ℝ)+1/2) (by positivity) z;simpa [w] using congrArg (fun v:ℂ=>1/v) q.symm
  exact h'.unique (half_sum hz)

theorem correction_bar (k:ℕ) [NeZero k] (t:ℤ) {s:ℂ} (hs:-1<s.re):mirror (corrZ k t) s=corrZ k t s:=by
  let U:Set ℂ:={z|-1<z.re}
  have ho:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  apply extend (corrZ k t) U ho (convex_halfSpace_re_gt (-1)).isPreconnected (by intro z hz;exact hz)
      (fun z hz=>SignedMellinContinuation.regular (data k t) hz) (p:=8) (by norm_num [U]) _ hs
  have hU:{z:ℂ|7<z.re}∈𝓝 (8:ℂ):=(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hU] with z hz
  have csum (s:ℂ) (hh:7<s.re):HasSum (fun n:ℕ=>correction k t n*(1/(mass n:ℂ))^s) (corrZ k t s):=SignedMellinContinuation.dirichlet (data k t) hh
  have h:=Complex.hasSum_conj'.mpr (csum (conj z) (by simpa using hz))
  have h':HasSum (fun n:ℕ=>correction k t n*(1/(mass n:ℂ))^z) (mirror (corrZ k t) z):=by
    apply h.congr_fun;intro n
    change _=conj (correction k t n*(1/(mass n:ℂ))^(conj z))
    have e:conj (correction k t n)=correction k t n:=by unfold correction model;simp only [map_div₀,map_sub,map_natCast,map_mul,map_ofNat]
    rw [map_mul,e];congr 1
    simpa using (power (1/mass n) (one_div_pos.mpr (mass_pos n)) z).symm
  exact h'.unique (csum z hz)

theorem sphere_bar {s:ℂ} (hs:s.re<1):mirror sphereZ s=sphereZ s:=by
  have q (j:ℕ):conj (H (conj s-(j:ℂ)))=H (s-j):=by
    have hn:s-(j:ℂ)≠1:=by intro e;have a:=congrArg Complex.re e;simp at a;linarith [Nat.cast_nonneg (α:=ℝ) j]
    simpa [mirror] using H_bar hn
  have h:s≠1:=by rintro rfl;norm_num at hs
  have e:conj (H (conj s))=H s:=H_bar h
  change conj (sphereZ (conj s))=sphereZ s
  unfold sphereZ;simp only [map_div₀,map_sub,map_add,map_mul,map_ofNat]
  have a:=q 6;have b:=q 4;have c:=q 2;norm_num at a b c;rw [a,b,c,e]

theorem real_derivative (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (hr:0<R):
    deriv (Z k t R) 0=((deriv (Z k t R) 0).re:ℂ):=by
  have ht:mirror (Z k t R) =ᶠ[𝓝 (0:ℂ)] Z k t R:=by
    have hL:{z:ℂ|-1<z.re}∈𝓝 (0:ℂ):=(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    have hR:{z:ℂ|z.re<1}∈𝓝 (0:ℂ):=(isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by norm_num)
    filter_upwards [hL,hR] with z hl hh
    change conj (Z k t R (conj z))=Z k t R z;unfold Z;simp only [map_div₀,map_add,map_mul,map_natCast,map_ofNat]
    rw [power R hr,show conj (sphereZ (conj z))=sphereZ z from sphere_bar hh,show conj (corrZ k t (conj z))=corrZ k t z from correction_bar k t hl]
  have e:=ht.deriv_eq
  change deriv (conj ∘ (Z k t R) ∘ conj) 0=_ at e
  rw [deriv_conj_conj] at e
  have a:=congrArg Complex.im e;simp at a
  apply Complex.ext <;> simp <;> linarith

end AdS4CFT3.LensZetaReality
#print axioms AdS4CFT3.LensZetaReality.real_derivative
