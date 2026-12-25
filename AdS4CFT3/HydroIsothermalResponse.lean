import AdS4CFT3.HydroDensityStatic
/-! # Isothermal thermodynamics from the strict static sourced RN correlator
The independently differentiated isotherm has a larger susceptibility than
the charge/heat pole alone. The difference is exactly the part carried by
sound. The project convention measures π_t, so −r_h π_t/g² is positive. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Charge.Thermo
open Sound Density
def rt(Q r t:ℝ):=r*(3-Q^2)/(3-(Q+t)^2)
def chiT(Q r g:ℝ):=r*3*(1+Q^2)/((3+Q^2)*g^2)
lemma isotherm{Q r t:ℝ}(th:3-(Q+t)^2≠0):temp (Q+t) (rt Q r t)=temp Q r:=by unfold temp rt;field_simp[th,Real.pi_ne_zero]
lemma rt0{Q:ℝ}(hot:Q^2<3)(r:ℝ):rt Q r 0=r:=by unfold rt;rw[add_zero];field_simp[(sub_pos.mpr hot).ne']
theorem variations{Q r g:ℝ}(hot:Q^2<3)(gn:g≠0):
 HasDerivAt (fun t=>rho (Q+t) (rt Q r t) g) (6*r^2*(1+Q^2)/((3-Q^2)*g^2)) 0 ∧
 HasDerivAt (fun t=>chemical (Q+t) (rt Q r t)) (2*r*(3+Q^2)/(3-Q^2)) 0 ∧
 ∀ᶠt in 𝓝 0,temp (Q+t) (rt Q r t)=temp Q r:=by
 have n:3-Q^2≠0:=(sub_pos.mpr hot).ne'
 have q:HasDerivAt (fun t:ℝ=>Q+t) 1 0:=(hasDerivAt_id' _).const_add _
 have dd:=(hasDerivAt_const (0:ℝ) (3:ℝ)).fun_sub (q.fun_pow 2)
 have nn:(3-(Q+0)^2:ℝ)≠0:=by simpa only[add_zero] using n
 have rd:HasDerivAt (rt Q r) (2*r*Q/(3-Q^2)) 0:=by
   apply ((hasDerivAt_const (0:ℝ) (r*(3-Q^2))).fun_div dd nn).congr_deriv;simp only[add_zero];field_simp[n] <;> ring
 refine ⟨?_,?_,(dd.continuousAt.tendsto.eventually_ne nn).mono (fun _ nz=>isotherm nz)⟩
 · apply (((q.const_mul 2).fun_mul (rd.fun_pow 2)).div_const (g^2)).congr_deriv;rw[rt0 hot];simp only[add_zero];field_simp[n,gn] <;> ring
 · apply ((q.const_mul 2).fun_mul rd).congr_deriv;rw[rt0 hot];simp only[add_zero];field_simp[n] <;> ring
theorem independently_measured{Q r g:ℝ}(rp:0<r)(hot:Q^2<3)(gn:g≠0):
 deriv (fun t=>rho (Q+t) (rt Q r t) g) 0/deriv (fun t=>chemical (Q+t) (rt Q r t)) 0=chiT Q r g:=by
 obtain ⟨d,m,_⟩:=variations (r:=r) hot gn;rw[d.deriv,m.deriv];unfold chiT
 field_simp[rp.ne',gn,(sub_pos.mpr hot).ne',show 3+Q^2≠0 by positivity] <;> ring
theorem sound_and_incoherent{Q r g:ℝ}(qp:0<Q)(rp:0<r)(gn:g≠0)(hot:Q^2<3):
 chiT Q r g=2*r*DC.b (Q^2)/g^2+susceptibility Q r g ∧
 susceptibility Q r g<chiT Q r g:=by
 have d:chiT Q r g=2*r*DC.b (Q^2)/g^2+susceptibility Q r g:=by
  unfold chiT DC.b susceptibility;field_simp[gn,show 1+Q^2≠0 by positivity,show 3+Q^2≠0 by positivity] <;> ring
 refine ⟨d,?_⟩;rw[d];have b:0<DC.b (Q^2):=by unfold DC.b;positivity
 linarith [div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) rp) b) (sq_pos_of_ne_zero gn)]
theorem actual_isothermal_limit{Q r g:ℝ}(qp:0<Q)(rp:0<r)(gn:g≠0)(hot:Q^2<3){ν:ℂ}(nn:ν≠0):
 Tendsto (fun x:ℂ=> -(r:ℂ)/(g:ℂ)^2*(drive hot ν (Charge.Iso.pp (sq_pos_of_pos qp) hot (stat x)) (0,1)).2)
 (𝓝[≠]0) (𝓝 ((deriv (fun t=>rho (Q+t) (rt Q r t) g) 0/deriv (fun t=>chemical (Q+t) (rt Q r t)) 0:ℝ):ℂ)):=by
 let h:=sq_pos_of_pos qp
 have br:=(static_response h hot nn ((0,1):E)).1
 have bd:=(continuous_snd.tendsto _).comp br
 rw[independently_measured rp hot gn]
 have tr:-(r:ℂ)/(g:ℂ)^2*(Density.shape (Q^2) ν ((0,1):E) 2 (-(DC.h (Q^2):ℂ)^2/(dc (Q^2):ℂ))).2=(chiT Q r g:ℂ):=by
   unfold Density.shape lin;dsimp only;rw[←split_eq h,dc_formula h];unfold chiT;push_cast
   field_simp[nn,Complex.ofReal_ne_zero.mpr gn,show 1+(Q:ℂ)^2≠0 by exact_mod_cast (show 1+Q^2≠0 by positivity),show 3+(Q:ℂ)^2≠0 by exact_mod_cast (show 3+Q^2≠0 by positivity)] <;> ring
 exact tr ▸ bd.const_mul (-(r:ℂ)/(g:ℂ)^2)
end AdS4CFT3.Planar.Hydro.Charge.Thermo
