import AdS4CFT3.ThermalRobinPolygamma
import AdS4CFT3.ThermalGammaSeries

/-! Explicit critical relaxation on hyperbolic AdS₄: a convergent positive
shifted p-series in the full BF window, and D=4G/π at m²L²=−2, where G is
Catalan's constant, expressed as its absolutely convergent paired series. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology BigOperators
noncomputable section

lemma psi_reflection {s:ℝ}(S:0<s)(U:s<1):psiGap s=Real.pi*Real.tan (Real.pi*s/2):=by
  let x:=abscissa s 0;have X:0<x:=by unfold x abscissa;linarith
  have H:x<1:=by unfold x abscissa;linarith
  have A:gammaAnchor s 0=(x:ℂ):=by simp [gammaAnchor,x]
  have V:∀m:ℤ,(x:ℂ)≠(m:ℂ):=by
    intro m C;have Y:=congrArg Complex.re C;rw[Complex.ofReal_re,Complex.intCast_re] at Y
    rw[Y] at X H;have B:0<m:=by exact_mod_cast X
    have C:m<1:=by exact_mod_cast H
    omega
  have Y:(x:ℂ)+(s:ℂ)=1-(x:ℂ):=by unfold x abscissa;push_cast;ring
  rw[psiGap,A,Y,Complex.digamma_one_sub V,add_sub_cancel_left,←Complex.ofReal_mul,←Complex.ofReal_cot,←Complex.ofReal_mul,Complex.ofReal_re]
  have K:Real.pi*x=Real.pi/2-Real.pi*s/2:=by unfold x abscissa;ring
  rw[K,Real.cot_eq_cos_div_sin,Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub,Real.tan_eq_sin_div_cos]

lemma transfer_angleLog {s:ℝ}(S:0<s)(U:s<1)(t:ℝ):
    Real.log (euclidRobin s t 0/criticalRobin s)=angleLog (abscissa s 0) (t/2)-angleLog (abscissa s 0+s) (t/2):=by
  let x:=abscissa s 0;let y:=t/2;let m:=mixedPref s
  have X:0<x:=by unfold x abscissa;linarith
  have M:m≠0:=(mixedPref_neg S U).ne
  let N:=fun a b:ℝ=>‖Complex.Gamma (vertical a b)‖
  have P(a b:ℝ)(H:0<a):0<N a b:=norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by rwa[vertical_re]))
  have R(a b:ℝ):‖ratioC s (vertical a b)‖=N (a+s) b/N a b:=by rw[ratioC,norm_div,vertical_add]
  have F:ratioR s x=N (x+s) 0/N x 0:=by rw[←ratio_vertical_zero S X,R]
  rw[euclidRobin,shifted_vert,criticalRobin];change Real.log ((m*‖ratioC s (vertical x y)‖^2)/(m*(ratioR s x)^2))=_
  rw[R,F,mul_div_mul_left _ _ M,angleLog,angleLog]
  change Real.log ((N (x+s) y/N x y)^2/(N (x+s) 0/N x 0)^2)=Real.log (N x 0^2/N x y^2)-Real.log (N (x+s) 0^2/N (x+s) y^2)
  rw[←Real.log_div (by positivity [P x 0 X,P x y X]) (by positivity [P (x+s) 0 (add_pos X S),P (x+s) y (add_pos X S)])]
  congr 1;field_simp [(P x 0 X).ne',(P x y X).ne',(P (x+s) 0 (add_pos X S)).ne',(P (x+s) y (add_pos X S)).ne'] <;> ring
lemma half_angle_limit {x:ℝ}(X:0<x):Tendsto (fun t:ℝ=>angleLog x (t/2)/t^2) (𝓝[≠]0) (𝓝 ((∑' j:ℕ,invSquare x j)/4)):=by
  have V:Tendsto (fun t:ℝ=>t/2) (𝓝[≠]0) (𝓝[≠]0):=tendsto_nhdsWithin_iff.mpr ⟨by simpa using (continuous_id.div_const 2).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ) (a:=(0:ℝ))),by filter_upwards [self_mem_nhdsWithin] with t h using div_ne_zero (show t≠0 from h) (by norm_num)⟩
  apply (((angleLog_limit X).comp V).div_const 4).congr;intro t;change angleLog x (t/2)/(t/2)^2/4=angleLog x (t/2)/t^2;ring
lemma critical_log_slope {s:ℝ}(S:0<s)(U:s<1):
    Tendsto (fun t:ℝ=>Real.log (euclidRobin s t 0/criticalRobin s)/t^2) (𝓝[≠]0) (𝓝 (triGap s/4)):=by
  let c:=criticalRobin s;let F:=fun t=>euclidRobin s t 0
  have N:c≠0:=(critical_neg S U).ne
  have H:F 0=c:=euclid_edge s 0
  have C:Tendsto (fun t:ℝ=>F t/c) (𝓝[≠]0) (𝓝 1):=by
    have G:=(euclid_xi_cont S U 0 (le_refl 0)).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ)) |>.div_const c
    change Tendsto (fun t:ℝ=>F t/c) (𝓝[≠]0) (𝓝 (F 0/c)) at G
    rwa[H,div_self N] at G
  have V:=parabolic_transfer S U 0;simp only[zero_mul,sub_zero,bend_trigamma S U] at V
  have Q:=(V.div_const c).mul (logDS_one.tendsto.comp C);rw[logDS_value,mul_one] at Q
  have L:criticalRobin s*triGap s/4/c=triGap s/4:=by change c*triGap s/4/c=_;field_simp[N]
  rw[L] at Q;apply Q.congr;intro t;change (F t-c)/t^2/c*dslope Real.log 1 (F t/c)=Real.log (F t/c)/t^2
  have J:=sub_smul_dslope Real.log 1 (F t/c);rw[smul_eq_mul,Real.log_one,sub_zero] at J
  rw[←J];field_simp[N] <;> ring
theorem triGap_series {s:ℝ}(S:0<s)(U:s<1):triGap s=(∑' j:ℕ,invSquare (abscissa s 0) j)-(∑' j:ℕ,invSquare (abscissa s 0+s) j):=by
  have X:0<abscissa s 0:=by unfold abscissa;linarith
  have V:=critical_log_slope S U;have H:=(half_angle_limit X).sub (half_angle_limit (add_pos X S))
  have Q:triGap s/4=(∑' j:ℕ,invSquare (abscissa s 0) j)/4-(∑' j:ℕ,invSquare (abscissa s 0+s) j)/4:=by
    apply tendsto_nhds_unique V;apply H.congr;intro t;rw[transfer_angleLog S U,sub_div]
  linarith only [Q]

def catalanG:ℝ:=∑' j:ℕ,(1/(4*(j:ℝ)+1)^2-1/(4*(j:ℝ)+3)^2)
lemma conformal_triGap:triGap (1/2)=16*catalanG:=by
  rw[triGap_series (by norm_num:0<(1/2:ℝ)) (by norm_num)]
  have A:abscissa (1/2) 0=(1/4:ℝ):=by norm_num [abscissa]
  rw[A,show (1/4:ℝ)+1/2=3/4 by norm_num,←(invSquare_sum (1/4)).tsum_sub (invSquare_sum (3/4)),catalanG,←tsum_mul_left]
  apply tsum_congr;intro j;unfold invSquare
  have P:0≤(j:ℝ):=by positivity
  field_simp [show 0<4*(j:ℝ)+1 by positivity,show 0<4*(j:ℝ)+3 by positivity,show 0<(1/4:ℝ)+j by positivity,show 0<(3/4:ℝ)+j by positivity] <;> ring

/-- The paired constant is exactly the ordinary alternating odd-integer
Dirichlet beta series β(2), not a definition made from the bulk coefficient. -/
lemma catalan_eq_dirichlet: catalanG=∑' n:ℕ,(-1:ℝ)^n/(2*(n:ℝ)+1)^2:=by
  let f:=fun n:ℕ=>(-1:ℝ)^n/(2*(n:ℝ)+1)^2
  let h:=fun a:ℝ=>fun j:ℕ=>1/(4*(j:ℝ)+a)^2
  have S(a:ℝ)(A:0<a):Summable (h a):=by
    apply ((invSquare_sum (a/4)).div_const 16).congr;intro j;unfold invSquare h
    field_simp [show 0<a/4+(j:ℝ) by positivity,show 0<4*(j:ℝ)+a by positivity] <;> ring
  have E:(fun j:ℕ=>f (2*j))=h 1:=by
    funext j;unfold f h;rw[pow_mul];push_cast;norm_num;ring
  have O:(fun j:ℕ=>f (2*j+1))=fun j=> -(h 3 j):=by
    funext j;unfold f h;rw[pow_succ,pow_mul];push_cast;norm_num;ring
  have P:=(tsum_even_add_odd (f:=f) (E ▸ S 1 one_pos) (O ▸ (S 3 (by norm_num)).neg))
  rw[E,O,tsum_neg] at P;rw[←P,catalanG];change (∑' j:ℕ,(h 1 j-h 3 j))=_
  rw[(S 1 one_pos).tsum_sub (S 3 (by norm_num))];ring

/-- In units with temperature 1/(2π) and H² curvature radius one. -/
theorem conformal_relaxation_exact:relaxD (1/2)=4*catalanG/Real.pi:=by
  rw[relaxation_polygamma (by norm_num:0<(1/2:ℝ)) (by norm_num),psi_reflection (by norm_num) (by norm_num),conformal_triGap,
    show Real.pi*(1/2)/2=Real.pi/4 by ring,Real.tan_pi_div_four,mul_one];ring

#print axioms conformal_relaxation_exact
end
end AdS4CFT3.Scalar.Thermal
