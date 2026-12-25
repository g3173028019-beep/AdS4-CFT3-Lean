import AdS4CFT3.RenyiHolography
/-! # Ordinary spherical Rényi entropy: neutral rather than BPS hyperbolic filling
Spherical replica periods are the same, but no compensating R connection
is turned on. The entanglement limits agree and their first slopes do not. -/
noncomputable section
namespace AdS4CFT3.Renyi.Ordinary
open Real Filter Set MeasureTheory
open scoped Topology
def root(q:ℝ):=(1+sqrt (1+3*q^2))/(3*q)
def mass(R:ℝ):=(R^3-R)/2
def F(q F₁:ℝ):=q*((root q)^3+root q)/2*F₁
def S(q F₁:ℝ):= -(root q*((root q)^2+root q+2))/(3*root q+1)*F₁
lemma root_pos {q:ℝ}(hq:0<q):0<root q:=by unfold root;positivity
lemma root_eq {q:ℝ}(hq:0<q):q*(3*(root q)^2-1)=2*root q:=by
  have h:=sq_sqrt (show 0≤1+3*q^2 by positivity)
  unfold root;field_simp [hq.ne'];nlinarith only [h,sq_sqrt (show 0≤1+q^2*3 by positivity)]
lemma root_one:root 1=1:=by norm_num [root,show sqrt 4=2 by norm_num]
lemma root_ne {q:ℝ}(hq:0<q)(h1:q≠1):root q≠1:=by intro he;have h:=root_eq hq;rw [he] at h;apply h1;linarith
theorem smooth {q:ℝ}(hq:0<q):
    f (mass (root q)) 0 (root q)=0 ∧ 4*π/deriv (f (mass (root q)) 0) (root q)=2*π*q ∧
    ∀r,root q<r→0<f (mass (root q)) 0 r:=by
  let R:=root q
  have hp:0<R:=root_pos hq
  have he:q*(3*R^2-1)=2*R:=root_eq hq
  have p:0<3*R^2-1:=pos_of_mul_pos_right (by rw [he];positivity) hq.le
  change f (mass R) 0 R=0 ∧ 4*π/deriv (f (mass R) 0) R=2*π*q ∧ _
  refine ⟨?_,?_,?_⟩
  · unfold f mass;field_simp [hp.ne'] <;> ring
  · rw [(f_deriv _ _ hp.ne').deriv]
    have hfp:fp (mass R) 0 R=(3*R^2-1)/R:=by unfold fp mass;field_simp [hp.ne'];ring
    rw [hfp];field_simp [hp.ne',p.ne'];linear_combination -2*he
  · intro r hr;have hr':0<r:=hp.trans hr
    have hfac:f (mass R) 0 r=(r-R)*(r^2+r*R+R^2-1)/r:=by unfold f mass;field_simp;ring
    have hpos:0<r^2+r*R+R^2-1:=by nlinarith only [p,mul_pos (sub_pos.mpr hr) (show 0<r+2*R by linarith)]
    rw [hfac];exact div_pos (mul_pos (sub_pos.mpr hr) hpos) hr'
def actualCut(q L G:ℝ)(p:ℝ×ℝ):=2*π*q*Harea p.2*L^2/(8*π*G)*regulated (mass (root q)) 0 (root q) p.1
theorem neutral_action {q:ℝ}(hq:0<q)(L G:ℝ):
    Tendsto (actualCut q L G) (atTop ×ˢ atTop) (𝓝 (F q (roundF L G))):=by
  have hB:=cutoff_limit (mass (root q)) 0 (root_pos hq)
  have hA:Tendsto (fun p:ℝ×ℝ=>Harea p.2) (atTop ×ˢ atTop) (𝓝 (-2*π)):=Harea_limit.comp tendsto_snd
  have hR:Tendsto (fun p:ℝ×ℝ=>regulated (mass (root q)) 0 (root q) p.1) (atTop ×ˢ atTop) _:=hB.comp tendsto_fst
  have H:=((hA.const_mul (2*π*q)).mul_const (L^2)).div_const (8*π*G) |>.mul hR
  have he:2*π*q*(-2*π)*L^2/(8*π*G)*(-(root q)^3+mass (root q)+0^2/root q)=F q (roundF L G):=by unfold F roundF mass;by_cases hg:G=0 <;> simp [hg];field_simp [pi_ne_zero] <;> ring
  rw [←he];exact H
lemma removable {q:ℝ}(hq:0<q)(h1:q≠1)(F₁:ℝ):
    renyi (fun j=>F j F₁) q=S q F₁:=by
  have hp:=root_pos hq
  have hs:=root_eq hq
  let R:=root q
  have hd:3*R+1≠0:=by dsimp [R];positivity
  have he:(q*(R^3+R)/2-q)/(q-1)= -(R*(R^2+R+2))/(3*R+1):=by
    apply (div_eq_div_iff (sub_ne_zero.mpr h1) hd).2
    change q*(3*R^2-1)=2*R at hs
    linear_combination ((R^2+R+2)/2)*hs
  have hround:F 1 F₁=F₁:=by rw [F,root_one];ring
  calc
    _ = (q*(R^3+R)/2-q)/(q-1)*F₁:=by change (q*(R^3+R)/2*F₁-q*F 1 F₁)/(q-1)=_;rw [hround];ring
    _ = _ :=by rw [he];rfl
lemma root_prime:HasDerivAt root (-(1/2)) 1:=by
  have hs:=((((hasDerivAt_id' (1:ℝ)).fun_pow 2).const_mul 3).const_add 1).sqrt (by norm_num)
  have hd:=((hs.const_add 1).fun_div ((hasDerivAt_id' (1:ℝ)).const_mul 3) (by norm_num))
  apply hd.congr_deriv;norm_num
theorem slope(F₁:ℝ):HasDerivAt (fun q=>S q F₁) (F₁/2) 1:=by
  have r:=root_prime
  have den:=((r.const_mul 3).add_const 1)
  have num:=(r.fun_mul (((r.fun_pow 2).fun_add r).add_const 2)).neg
  apply ((num.fun_div den (by norm_num [root_one])).mul_const F₁).congr_deriv
  simp [root_one];ring
theorem supersymmetric_slope(F₁:ℝ):HasDerivAt (fun q=>finitePart q F₁) (F₁/4) 1:=by
  have x:=hasDerivAt_id' (1:ℝ)
  apply (((((x.const_mul 3).add_const 1).neg).fun_div (x.const_mul 4) (by norm_num)).mul_const F₁).congr_deriv
  norm_num;ring
end AdS4CFT3.Renyi.Ordinary
