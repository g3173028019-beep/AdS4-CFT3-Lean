import AdS4CFT3.ThermalEdgeMajorant

/-! Reconstruct the retarded response as the true iε boundary value from
inside the Wightman strip, in L¹ for the full invariant chart measure.
In particular, no contact distribution was lost by evaluating away from the
cone before integration. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology UpperHalfPlane
noncomputable section

lemma future_pref_bound {ω:ℂ}(hω:0≤ω.im){t:ℝ}(ht:0≤t)(xi v:ℝ):
    ‖causalGeometryPref xi ω t v‖≤Real.exp (-v/2):=by
  have K:‖testH xi v‖=(Real.exp v)^(1/2:ℝ):=by rw[testH,posPower_norm _ (Real.exp_pos _)];simp [horoExp,Complex.mul_re]
  have E:‖Complex.exp (I*ω*(t:ℂ))‖≤1:=by rw[Complex.norm_exp,Real.exp_le_one_iff];simp only[Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,zero_sub];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω) ht
  rw[causalGeometryPref,norm_mul,norm_mul,K,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←Real.exp_mul]
  calc _≤Real.exp (-v)*1*Real.exp (v*(1/2)):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left E (Real.exp_pos _).le) (Real.exp_pos _).le
       _=_:=by rw[mul_one,←Real.exp_add];congr 1;ring

lemma chart_edge_factor (d t v x:ℝ):
    Real.exp (-v/2)*|2*(Real.cosh t-Real.cosh (chartRadius (v,x)))|^(-d)=edgeEnvelope d ((t,v),x):=by
  unfold edgeEnvelope absSlice;dsimp only
  rw[abs_sub_comm (x^2) (coneMass t v),chart_gap,abs_mul (Real.exp v),abs_of_pos (Real.exp_pos _),Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _),←Real.exp_mul,←mul_assoc,←Real.exp_add];congr 2;ring

def regulatedRetarded (d xi:ℝ)(ω:ℂ)(σ:ℝ)(p:(ℝ×ℝ)×ℝ):ℂ:=
  if 0<p.1.1 then causalGeometryPref xi ω p.1.1 p.1.2*
    (I*(stripPrimary d (chartRadius (p.1.2,p.2)) (stripZ p.1.1 σ)-stripPrimary d (chartRadius (p.1.2,p.2)) (stripZ p.1.1 (-σ)))) else 0
lemma at_causal_edge (d xi:ℝ)(ω:ℂ):regulatedRetarded d xi ω Real.pi=causalPosition d xi ω:=rfl
lemma regulated_meas (d xi:ℝ)(ω:ℂ)(σ:ℝ):Measurable (regulatedRetarded d xi ω σ):=by
  have R:Measurable (fun p:(ℝ×ℝ)×ℝ=>chartRadius (p.1.2,p.2)):=chartRadius_cont.measurable.comp (by fun_prop)
  unfold regulatedRetarded;apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) _ measurable_const
  unfold causalGeometryPref testH posPower stripPrimary stripBlock stripCosh stripZ;fun_prop

lemma regulated_bound {d:ℝ}{ω:ℂ}(hd:0<d)(hω:0≤ω.im)(xi σ:ℝ)(p:(ℝ×ℝ)×ℝ)(hp:p.1.1≠chartRadius (p.1.2,p.2)):
    ‖regulatedRetarded d xi ω σ p‖≤2*edgeEnvelope d p:=by
  by_cases T:0<p.1.1
  · let r:=chartRadius (p.1.2,p.2);have R:0≤r:=dist_nonneg;let t:=p.1.1
    have J:t+r≠0:=(add_pos_of_pos_of_nonneg T R).ne';have K:t-r≠0:=sub_ne_zero.mpr hp
    have L:=primary_edge_envelope hd J K σ;have U:=primary_edge_envelope hd J K (-σ)
    rw[regulatedRetarded,if_pos T,norm_mul,norm_mul,Complex.norm_I,one_mul]
    calc _≤Real.exp (-p.1.2/2)*(‖stripPrimary d r (stripZ t σ)‖+‖stripPrimary d r (stripZ t (-σ))‖):=mul_le_mul (future_pref_bound hω T.le xi _) (norm_sub_le _ _) (norm_nonneg _) (Real.exp_pos _).le
         _≤Real.exp (-p.1.2/2)*(2*|2*(Real.cosh t-Real.cosh r)|^(-d)):=mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
         _=2*edgeEnvelope d p:=by rw[←chart_edge_factor];unfold t r;ring
  · rw[regulatedRetarded,if_neg T,norm_zero];exact mul_nonneg (by norm_num) (envelope_nonneg d _)

lemma regulator_cont_at_edge {d xi:ℝ}{ω:ℂ}(p:(ℝ×ℝ)×ℝ)(hp:p.1.1≠chartRadius (p.1.2,p.2)):
    ContinuousAt (fun σ:ℝ=>regulatedRetarded d xi ω σ p) Real.pi:=by
  by_cases T:0<p.1.1
  · let r:=chartRadius (p.1.2,p.2);let t:=p.1.1
    have J:t+r≠0:=(add_pos_of_pos_of_nonneg T (dist_nonneg :0≤r)).ne';have K:t-r≠0:=sub_ne_zero.mpr hp
    have A:=fixed_edge_continuity J d;have B:=fixed_edge_continuity K d
    have H(y:ℝ):stripPrimary d r (stripZ t y)=stripBlock d (stripZ (t+r) y)*stripBlock d (stripZ (t-r) y):=by rw[stripPrimary,(shifted_args t y r).1,(shifted_args t y r).2]
    simp only[regulatedRetarded,if_pos T]
    change ContinuousAt (fun σ:ℝ=>causalGeometryPref xi ω t p.1.2*(I*(stripPrimary d r (stripZ t σ)-stripPrimary d r (stripZ t (-σ))))) Real.pi
    simp only[H];exact continuousAt_const.mul (continuousAt_const.mul ((A.1.mul B.1).sub ((A.2.mul B.2).comp (x:=Real.pi) (f:=fun σ:ℝ=>-σ) continuous_neg.continuousAt)))
  · simp only[regulatedRetarded,if_neg T];exact continuousAt_const

/-- Full L¹ boundary limit from inside the strip, not just values at
non-null points. This rules out a hidden cone-supported delta contribution
in this stated range. -/
theorem causal_L1_edge {d:ℝ}{ω:ℂ}(hd:1/2<d)(hD:d<1)(hω:0≤ω.im)(xi:ℝ):
    Tendsto (fun σ:ℝ=>∫p:(ℝ×ℝ)×ℝ,‖regulatedRetarded d xi ω σ p-causalPosition d xi ω p‖ ∂(volume.prod volume).prod volume) (𝓝[<] Real.pi) (𝓝 0):=by
  have D:0<d:=by linarith
  let μ:Measure ((ℝ×ℝ)×ℝ):=(volume.prod volume).prod volume
  have H:Tendsto (fun σ:ℝ=>∫p,‖regulatedRetarded d xi ω σ p-causalPosition d xi ω p‖ ∂μ) (𝓝[<] Real.pi) (𝓝 (∫_:((ℝ×ℝ)×ℝ),(0:ℝ) ∂μ)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun p=>4*edgeEnvelope d p) _ _ ((edge_envelope_integrable hd hD).const_mul 4)
    · filter_upwards [ae_not_null] with p hp
      have C:=(regulator_cont_at_edge (d:=d) (xi:=xi) (ω:=ω) p hp).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio Real.pi))
      simpa [at_causal_edge] using (C.sub (tendsto_const_nhds (x:=causalPosition d xi ω p))).norm
    · filter_upwards with σ;exact ((regulated_meas d xi ω σ).sub (at_causal_edge d xi ω ▸ regulated_meas d xi ω Real.pi)).norm.aestronglyMeasurable
    · filter_upwards with σ;filter_upwards [ae_not_null] with p hp;rw[Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      have A:=regulated_bound D hω xi σ p hp;have B:=regulated_bound D hω xi Real.pi p hp;rw[at_causal_edge] at B
      exact (norm_sub_le _ _).trans (by linarith)
  simpa only[integral_zero] using H

/-- The regulator is kept inside the original invariant three-dimensional
spacetime integral until the limit, then produces the independently derived
ingoing bulk response in the entire upper half-plane. -/
theorem retarded_from_strip {s:ℝ}{ω:ℂ}(h:-1<s)(h':s< -(1/2))(hω:0≤ω.im)(xi:ℝ):
    Tendsto (fun σ:ℝ=>Complex.ofReal (signedPositionNorm s)*(∫p:(ℝ×ℝ)×ℝ,regulatedRetarded (3/2+s) xi ω σ p ∂(volume.prod volume).prod volume)) (𝓝[<] Real.pi) (𝓝 (2*(s:ℂ)*green s xi ω)):=by
  let d:=3/2+s;have hd:1/2<d:=by unfold d;linarith
  have hD:d<1:=by unfold d;linarith
  rw[←physical_retarded_match h h' hω xi];apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun p=>2*edgeEnvelope d p) _ _ ((edge_envelope_integrable hd hD).const_mul 2)
  · filter_upwards [ae_not_null] with p hp;exact (regulator_cont_at_edge (d:=d) (xi:=xi) (ω:=ω) p hp).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards with σ;exact (regulated_meas d xi ω σ).aestronglyMeasurable
  · filter_upwards with σ;filter_upwards [ae_not_null] with p hp;exact regulated_bound (by linarith:0<d) hω xi σ p hp

#print axioms causal_L1_edge
#print axioms retarded_from_strip
end
end AdS4CFT3.Scalar.Thermal
