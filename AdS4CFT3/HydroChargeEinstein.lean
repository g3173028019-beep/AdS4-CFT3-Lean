import AdS4CFT3.HydroChargePole
import AdS4CFT3.PlanarKubo
/-! # An independent isobaric susceptibility and the finite-density Einstein relation
Here L=1 and the general horizon radius is r. The thermodynamic force is
T δ(μ/T), not δμ at fixed T. We differentiate the charged RN equation of
state along the exact isobaric tangent; the diffusion constant comes from
the actual source-free radial mode and the conductivity from the independent
optical horizon/Kubo calculation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Charge.Thermo
def dr(Q r:ℝ):= -2*Q*r/(3*(1+Q^2))
def rPath(Q r t:ℝ):=r+t*dr Q r
def press(Q r:ℝ):=(1+Q^2)*r^3
def rho(Q r g:ℝ):=2*Q*r^2/g^2
def chemical(Q r:ℝ):=2*Q*r
def temp(Q r:ℝ):=r*(3-Q^2)/(4*Real.pi)
def force(Q r t:ℝ):=temp Q r*(8*Real.pi*(Q+t)/(3-(Q+t)^2))
def susceptibility(Q r g:ℝ):=r*(3-Q^2)^2/(3*(1+Q^2)*(3+Q^2)*g^2)
lemma def_force{Q r t:ℝ}(rn:rPath Q r t≠0)(tn:3-(Q+t)^2≠0):
 force Q r t=temp Q r*(chemical (Q+t) (rPath Q r t)/temp (Q+t) (rPath Q r t)):=by
 unfold force chemical temp;field_simp[rn,tn,Real.pi_ne_zero] <;> ring
lemma radD(Q r:ℝ):HasDerivAt (rPath Q r) (dr Q r) 0:=by
 apply (((hasDerivAt_id' (0:ℝ)).mul_const (dr Q r)).const_add r).congr_deriv;ring
lemma r0(Q r:ℝ):rPath Q r 0=r:=by simp[rPath]
theorem isobaric{Q r g:ℝ}(rp:0<r)(gn:g≠0)(hot:Q^2<3):
 HasDerivAt (fun t=>press (Q+t) (rPath Q r t)) 0 0 ∧
 HasDerivAt (fun t=>rho (Q+t) (rPath Q r t) g) (2*r^2*(3-Q^2)/(3*(1+Q^2)*g^2)) 0 ∧
 HasDerivAt (force Q r) (2*r*(3+Q^2)/(3-Q^2)) 0:=by
 have qi:HasDerivAt (fun t:ℝ=>Q+t) 1 0:=(hasDerivAt_id' (0:ℝ)).const_add Q
 have si:=qi.fun_pow 2;have rd:=radD Q r
 have one:1+Q^2≠0:=by positivity
 have tempN:3-Q^2≠0:=(sub_pos.mpr hot).ne'
 constructor
 · apply (((si.const_add 1).fun_mul (rd.fun_pow 3))).congr_deriv
   rw[r0];unfold dr;field_simp[one] <;> ring
 constructor
 · apply (((qi.const_mul 2).fun_mul (rd.fun_pow 2)).div_const _).congr_deriv
   rw[r0];unfold dr;field_simp[one,gn] <;> ring
 · have den:(3-(Q+0)^2:ℝ)≠0:=by simpa using tempN
   apply (((qi.const_mul (8*Real.pi)).fun_div ((hasDerivAt_const (0:ℝ) (3:ℝ)).fun_sub si) den).const_mul (temp Q r)).congr_deriv
   unfold temp;simp only[add_zero];field_simp[Real.pi_ne_zero,tempN] <;> ring
theorem susceptibility_is_measured{Q r g:ℝ}(rp:0<r)(gn:g≠0)(hot:Q^2<3):
 deriv (fun t=>rho (Q+t) (rPath Q r t) g) 0/deriv (force Q r) 0=susceptibility Q r g ∧ 0<susceptibility Q r g:=by
 obtain ⟨_,d,f⟩:=isobaric rp gn hot;rw[d.deriv,f.deriv];unfold susceptibility
 have np:3+Q^2≠0:=by positivity
 have op:1+Q^2≠0:=by positivity
 constructor
 · field_simp[rp.ne',gn,op,np,(sub_pos.mpr hot).ne'] <;> ring
 · exact div_pos (mul_pos rp (sq_pos_of_pos (sub_pos.mpr hot))) (by positivity)
theorem einstein_relation{Q r g:ℝ}(qp:0<Q)(rp:0<r)(gn:g≠0)(hot:Q^2<3):
 (dc (Q^2)/r)*susceptibility Q r g=(DC.h (Q^2))^2/g^2 ∧
 Tendsto (fun ω:ℝ=>DC.optical (sq_nonneg Q) hot g ω-Complex.I*((2*(Q:ℂ))^2/((g:ℂ)^2*DC.enthalpy (Q^2)))/ω)
 (𝓝[≠]0) (𝓝 (((dc (Q^2)/r)*susceptibility Q r g:ℝ):ℂ)):=by
 have f:(dc (Q^2)/r)*susceptibility Q r g=(DC.h (Q^2))^2/g^2:=by
   rw[dc_formula (sq_pos_of_pos qp)];unfold susceptibility DC.h
   field_simp[rp.ne',gn,show 1+Q^2≠0 by positivity,show 3+Q^2≠0 by positivity] <;> ring
 refine ⟨f,?_⟩
 have q:(2*Q)^2=4*(Q^2):=by ring
 have op:=DC.pole_subtracted (sq_nonneg Q) hot (g:=g) q
 have hid:DC.h (Q^2)=DC.entropy*DC.temp (Q^2)/DC.enthalpy (Q^2):=(DC.thermodynamics (sq_nonneg Q) q).2.2
 rw[←hid,←f] at op;push_cast at op ⊢;exact op
end AdS4CFT3.Planar.Hydro.Charge.Thermo
