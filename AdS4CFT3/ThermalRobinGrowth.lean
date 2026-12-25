import AdS4CFT3.ThermalRobinStable

/-! The sharp threshold is attained by a static generalized ξ=0 edge mode.
Below it the real mixed boundary condition has growing ingoing solutions
on an OPEN interval of H² momenta, not merely the continuous-spectrum edge. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology ComplexConjugate
noncomputable section

def imaginaryMode (γ:ℝ):ℂ:=I*(γ:ℂ)
def shiftedPoint (s xi γ:ℝ):ℂ:=(abscissa s γ:ℂ)+I*(xi:ℂ)/2
def euclidRobin (s xi γ:ℝ):ℝ:=mixedPref s*‖ratioC s (shiftedPoint s xi γ)‖^2
lemma imaginary_im (γ:ℝ):(imaginaryMode γ).im=γ:=by simp [imaginaryMode,Complex.mul_im]
lemma shift_re (s xi γ:ℝ):(shiftedPoint s xi γ).re=abscissa s γ:=by simp [shiftedPoint,Complex.mul_re,Complex.div_re]
lemma euclid_product (s xi γ:ℝ):green s xi (imaginaryMode γ)=(euclidRobin s xi γ:ℂ):=by
  have H:aMode s xi (imaginaryMode γ)=shiftedPoint s xi γ:=by
    unfold aMode imaginaryMode gaussA horizonExp betaMinus shiftedPoint abscissa;push_cast;linear_combination -((γ:ℂ)/2)*Complex.I_sq
  have K:bMode s xi (imaginaryMode γ)=conj (shiftedPoint s xi γ):=by
    unfold bMode imaginaryMode gaussB horizonExp betaMinus shiftedPoint abscissa;push_cast;simp only[map_add,map_div₀,map_mul,Complex.conj_ofReal,map_ofNat,Complex.conj_I,map_sub,map_one];linear_combination -((γ:ℂ)/2)*Complex.I_sq
  rw[green_product,H,K,ratioC_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,euclidRobin,Complex.ofReal_mul]
lemma ratio_at_real (s x:ℝ):ratioC s (x:ℂ)=(ratioR s x:ℂ):=by
  unfold ratioC ratioR;rw[←Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.ofReal_div]
lemma euclid_edge (s γ:ℝ):euclidRobin s 0 γ=mixedPref s*(ratioR s (abscissa s γ))^2:=by
  rw[euclidRobin,shiftedPoint];simp only[Complex.ofReal_zero,mul_zero,zero_div,add_zero,ratio_at_real,Complex.norm_real,Real.norm_eq_abs,sq_abs]
lemma static_critical (s:ℝ):green s 0 0=(criticalRobin s:ℂ):=by
  have H:=euclid_product s 0 0;simpa only[imaginaryMode,Complex.ofReal_zero,mul_zero,euclid_edge,criticalRobin] using H
lemma gamma_right_cont {z:ℂ}(Z:0<z.re):ContinuousAt Complex.Gamma z:=
  (Complex.differentiableAt_Gamma z (fun n E=>by rw[E] at Z;simp at Z;linarith)).continuousAt
lemma ratioC_cont {z:ℂ}{s:ℝ}(Z:0<z.re)(S:0<s):ContinuousAt (ratioC s) z:=by
  have A:0<(z+(s:ℂ)).re:=by simpa only[Complex.add_re,Complex.ofReal_re] using add_pos Z S
  exact ((gamma_right_cont A).comp (f:=fun u:ℂ=>u+(s:ℂ)) (continuousAt_id.add continuousAt_const)).div (gamma_right_cont Z) (Complex.Gamma_ne_zero_of_re_pos Z)
lemma euclid_cont {s:ℝ}(S:0<s)(U:s<1)(xi:ℝ){γ:ℝ}(H:0≤γ):ContinuousAt (euclidRobin s xi) γ:=by
  have A:0<(shiftedPoint s xi γ).re:=by rw[shift_re,abscissa];linarith
  have Q:Continuous (shiftedPoint s xi):=by unfold shiftedPoint abscissa;fun_prop
  exact continuousAt_const.mul (((ratioC_cont A S).comp (f:=shiftedPoint s xi) Q.continuousAt).norm.pow 2)
lemma euclid_xi_cont {s:ℝ}(S:0<s)(U:s<1)(xi:ℝ){γ:ℝ}(H:0≤γ):ContinuousAt (fun k=>euclidRobin s k γ) xi:=by
  have A:0<(shiftedPoint s xi γ).re:=by rw[shift_re,abscissa];linarith
  have Q:Continuous (fun k=>shiftedPoint s k γ):=by unfold shiftedPoint;fun_prop
  exact continuousAt_const.mul (((ratioC_cont A S).comp (f:=fun k=>shiftedPoint s k γ) Q.continuousAt).norm.pow 2)
lemma euclid_top {s:ℝ}(S:0<s)(U:s<1)(xi:ℝ):Tendsto (euclidRobin s xi) atTop atBot:=by
  have A:Tendsto (abscissa s) atTop atTop:=by
    apply Tendsto.atTop_div_const (by norm_num:0<(2:ℝ));exact (tendsto_atTop_add_const_right atTop (1-s) (show Tendsto (fun x:ℝ=>x) atTop atTop from tendsto_id)).congr (fun x=>add_comm _ _)
  have T:=((tendsto_pow_atTop (by norm_num:2≠0)).comp ((ratioR_top S).comp A)).const_mul_atTop_of_neg (mixedPref_neg S U)
  apply tendsto_atBot_mono' atTop _ T
  filter_upwards [eventually_ge_atTop (0:ℝ)] with γ G
  have P:0<abscissa s γ:=by unfold abscissa;linarith
  have Q:=ratioC_mod (z:=shiftedPoint s xi γ) (by rw[shift_re];exact P) S
  rw[shift_re] at Q;exact mul_le_mul_of_nonpos_left (sq_le_sq₀ (ratioR_pos S P).le (norm_nonneg _) |>.mpr Q) (mixedPref_neg S U).le

lemma imaginary_robin_mode {s κ xi:ℝ}(S:0<s)(U:s<1)(K:κ<euclidRobin s xi 0):
    ∃γ:ℝ,0<γ ∧ robinDen s κ xi (imaginaryMode γ)=0:=by
  obtain ⟨T,T0,TK⟩:=((eventually_gt_atTop (0:ℝ)).and ((euclid_top S U xi).eventually_lt_atBot κ)).exists
  obtain ⟨g,hg,E⟩:=intermediate_value_Icc' T0.le (f:=euclidRobin s xi) (fun x H=>(euclid_cont S U xi H.1).continuousWithinAt) (show κ∈Icc (euclidRobin s xi T) (euclidRobin s xi 0) from ⟨TK.le,K.le⟩)
  have P:0<g:=lt_of_le_of_ne hg.1 (by rintro rfl;exact K.ne' E)
  refine ⟨g,P,(robinDen_zero_iff S U (by rwa[imaginary_im])).mpr ?_⟩
  rw[euclid_product,E]
lemma edge_strict {s:ℝ}(S:0<s)(U:s<1):StrictAntiOn (euclidRobin s 0) (Ici 0):=by
  intro x hx y hy H;have X:0<abscissa s x:=by unfold abscissa;linarith [show 0≤x from hx]
  have L:abscissa s x<abscissa s y:=by unfold abscissa;linarith
  rw[euclid_edge,euclid_edge];apply mul_lt_mul_of_neg_left _ (mixedPref_neg S U)
  exact (sq_lt_sq₀ (ratioR_pos S X).le (ratioR_pos S (X.trans L)).le).mpr (ratioR_mono S X L)
theorem unique_edge_growth {s κ:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s):
    ∃!γ:ℝ,0<γ ∧ robinDen s κ 0 (imaginaryMode γ)=0:=by
  obtain ⟨g,G,E⟩:=imaginary_robin_mode (xi:=0) S U (by rwa[euclid_edge])
  refine ⟨g,⟨G,E⟩,?_⟩;rintro t ⟨T,F⟩
  have R:(euclidRobin s 0 g:ℂ)=(κ:ℂ):=by rw[←euclid_product];exact (robinDen_zero_iff S U (by rwa[imaginary_im])).mp E
  have Q:(euclidRobin s 0 t:ℂ)=(κ:ℂ):=by rw[←euclid_product];exact (robinDen_zero_iff S U (by rwa[imaginary_im])).mp F
  exact (edge_strict S U).injOn T.le G.le (Complex.ofReal_injective (Q.trans R.symm))

/-- The global threshold is sharp on a genuine open neighborhood of the
bottom of H²'s continuous spectral parameter, not just an L²-invisible point. -/
theorem unstable_band {s κ:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s):
    ∃δ:ℝ,0<δ ∧ ∀xi:ℝ,|xi|<δ→∃γ:ℝ,0<γ ∧ robinDen s κ xi (imaginaryMode γ)=0:=by
  have Q:κ<euclidRobin s 0 0:=by rwa[euclid_edge]
  have V:∀ᶠ k in 𝓝 (0:ℝ),κ<euclidRobin s k 0:=(euclid_xi_cont S U 0 (le_refl 0)).tendsto.eventually_const_lt Q
  obtain ⟨δ,D,H⟩:=Metric.mem_nhds_iff.mp V
  refine ⟨δ,D,fun k hk=>imaginary_robin_mode S U (H ?_)⟩;simpa [Metric.mem_ball,Real.dist_eq] using hk

#print axioms unstable_band
#print axioms unique_edge_growth
end
end AdS4CFT3.Scalar.Thermal
