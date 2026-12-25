import AdS4CFT3.ScalarProfileSlope

/-! Finite-bulk flux reciprocity and positive-energy action throughout the
alternate-quantization window, derived from the Schwinger integral. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

private def H (a b t:ℝ):=t^(a-1)*exp (-t-b/t)
private theorem Hzero {a:ℝ}(ha:0<a):(∫t in Ioi 0,H a 0 t)=Gamma a := by rw[Gamma_eq_integral ha];simp[H,mul_comm]
private theorem Hpos {t:ℝ}(ht:0<t)(a b:ℝ):0≤H a b t := mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le
private theorem Hle {t b:ℝ}(ht:0<t)(hb:0≤b)(a:ℝ):H a b t≤H a 0 t := by
  unfold H;simp only[zero_div,sub_zero];exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_self _ (div_nonneg hb ht.le))) (rpow_nonneg ht.le _)
private theorem Hint {a b:ℝ}(ha:0<a)(hb:0≤b):IntegrableOn (H a b) (Ioi 0) := by
  have hi:IntegrableOn (H a 0) (Ioi 0):=Integrable.of_integral_ne_zero ((Hzero ha) ▸ (Gamma_pos_of_pos ha).ne')
  apply hi.mono' (show Measurable (H a b) by unfold H;fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  rw[Real.norm_of_nonneg (Hpos ht _ _)];exact Hle ht hb a

theorem modeProfile_interior {s:ℝ}(hs:0<s):Tendsto (modeProfile s) atTop (𝓝 0) := by
  have hd:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ))) (l:=atTop)
    (F:=H s) (f:=fun _:ℝ=>(0:ℝ)) (H s 0) (Eventually.of_forall (fun b=>(show Measurable (H s b) by unfold H;fun_prop).aestronglyMeasurable)) (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      rw[Real.norm_of_nonneg (Hpos ht _ _)];exact Hle ht hb s) (Hint hs le_rfl) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      have ht':0<t:=ht
      have harg:Tendsto (fun b:ℝ=>b/t) atTop atTop:=Tendsto.atTop_div_const ht' tendsto_id
      have hE:=(tendsto_exp_neg_atTop_nhds_zero.comp harg).const_mul (t^(s-1)*exp (-t))
      simp only[mul_zero] at hE;apply hE.congr (fun b=>by change _=H s b t;unfold H;rw[show -t-b/t= -t+ -(b/t) by ring,exp_add];dsimp only[Function.comp_apply];ring))
  have HH:=hd.div_const (Gamma s);change Tendsto (fun b:ℝ=>(∫t in Ioi 0,H s b t)/Gamma s) _ _;simpa only[integral_zero,zero_div] using HH

/-- The complementary-order Schwinger identity at finite b>0:
Uₛ′(b)=−b^(s−1) Γ(1−s)/Γ(s) U₁₋ₛ(b). -/
theorem complementary_profile_derivative {s b:ℝ}(hs:0<s)(hs':s<1)(hb:0<b):
    HasDerivAt (modeProfile s) (-(b^(s-1))*(Gamma (1-s)/Gamma s)*modeProfile (1-s) b) b := by
  have ht:0<1-s:=by linarith
  have hi:=(schwinger_inversion hb (H (1-s) b) (Hint ht hb.le)).2
  have hinv (t:ℝ)(hp:0<t): b^(s-1)*(b/t^2*H (1-s) b (b/t))=t^(s-1)*exp (-t-b/t)/t := by
    unfold H;rw [show 1-s-1= -s by ring,Real.div_rpow hb.le hp.le,
      show -(b/t)-b/(b/t)= -t-b/t by field_simp[hb.ne',hp.ne'];ring]
    have he1:b^(s-1)*b*b^(-s)=1 := by rw [←rpow_add_one hb.ne',sub_add_cancel,←rpow_add hb,add_neg_cancel,rpow_zero]
    rw [rpow_neg hp.le,rpow_sub hp s 1,rpow_one]
    field_simp[hp.ne',hb.ne',(rpow_pos_of_pos hp s).ne']
    nlinarith only [he1]
  have hJ:(∫t:ℝ in Ioi 0,t^(s-1)*exp (-t-b/t)/t)=b^(s-1)*(∫t in Ioi 0,H (1-s) b t) := by
    rw [←hi,←integral_const_mul];exact setIntegral_congr_fun measurableSet_Ioi (fun t ht=>(hinv t ht).symm)
  apply (modeProfile_schwinger_derivative hs hb).congr_deriv
  rw[hJ,modeProfile];change -(b^(s-1)*(∫t in Ioi 0,H (1-s) b t))/Gamma s=
    -(b^(s-1))*(Gamma (1-s)/Gamma s)*((∫t in Ioi 0,H (1-s) b t)/Gamma (1-s))
  field_simp[(Gamma_pos_of_pos ht).ne',(Gamma_pos_of_pos hs).ne']

def altProfile (s w z:ℝ):=modeProfile s (w*z^2)
def dtnWeight (s w:ℝ):=2*(Gamma (1-s)/Gamma s)*w^s

theorem dtnWeight_pos {s w:ℝ}(hs:0<s)(hs':s<1)(hw:0<w):0<dtnWeight s w := by
  unfold dtnWeight;exact mul_pos (mul_pos (by norm_num) (div_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos hs))) (rpow_pos_of_pos hw _)

theorem dtnWeight_pair {s w:ℝ}(hs:0<s)(hs':s<1)(hw:0<w):
    dtnWeight s w*dtnWeight (1-s) w=4*w := by
  unfold dtnWeight;rw[show 1-(1-s)=s by ring]
  have hp:w^s*w^(1-s)=w:=by rw [←rpow_add hw,show s+(1-s)=1 by ring,rpow_one]
  field_simp[(Gamma_pos_of_pos hs).ne',(Gamma_pos_of_pos (show 0<1-s by linarith)).ne']
  nlinarith only [hp]

/-- This is a true finite-depth derivative, not an asymptotic identity. -/
theorem altProfile_derivative {s w z:ℝ}(hs:0<s)(hs':s<1)(hw:0<w)(hz:0<z):
    HasDerivAt (altProfile s w) (-dtnWeight s w*z^(2*s-1)*altProfile (1-s) w z) z := by
  have harg:HasDerivAt (fun u:ℝ=>w*u^2) (w*(2*z)) z := by apply ((hasDerivAt_pow 2 z).const_mul w).congr_deriv;norm_num
  apply ((complementary_profile_derivative hs hs' (mul_pos hw (sq_pos_of_pos hz))).comp z harg).congr_deriv
  rw [Real.mul_rpow hw.le (sq_nonneg _),←rpow_natCast z 2,←rpow_mul hz.le];norm_num
  have h1:w^(s-1)*w=w^s := by rw[←rpow_add_one hw.ne',sub_add_cancel]
  have h2:z^(2*(s-1))*z=z^(2*s-1) := by rw[←rpow_add_one hz.ne',show 2*(s-1)+1=2*s-1 by ring]
  unfold dtnWeight altProfile;rw [←h1,←h2];ring

theorem altProfile_flux {s w z:ℝ}(hs:0<s)(hs':s<1)(hw:0<w)(hz:0<z):
    -z^(1-2*s)*deriv (altProfile s w) z=dtnWeight s w*altProfile (1-s) w z := by
  rw [(altProfile_derivative hs hs' hw hz).deriv]
  have hp:z^(1-2*s)*z^(2*s-1)=1:=by rw [←rpow_add hz,show 1-2*s+(2*s-1)=0 by ring,rpow_zero]
  linear_combination (dtnWeight s w*altProfile (1-s) w z)*hp

/-- Radial Euler–Lagrange equation in weighted divergence form. -/
theorem altProfile_weighted_EL {s w z:ℝ}(hs:0<s)(hs':s<1)(hw:0<w)(hz:0<z):
    HasDerivAt (fun t:ℝ=>t^(1-2*s)*deriv (altProfile s w) t)
      (4*w*z^(1-2*s)*altProfile s w z) z := by
  have hF:=(altProfile_derivative (show 0<1-s by linarith) (show 1-s<1 by linarith) hw hz).const_mul (-dtnWeight s w)
  rw[show 1-(1-s)=s by ring,show 2*(1-s)-1=1-2*s by ring] at hF
  have he:(fun t:ℝ=>t^(1-2*s)*deriv (altProfile s w) t)=ᶠ[𝓝 z] fun t:ℝ=> -dtnWeight s w*altProfile (1-s) w t := by
    filter_upwards [lt_mem_nhds hz] with t ht;linear_combination -altProfile_flux hs hs' hw ht
  apply (hF.congr_of_eventuallyEq he).congr_deriv
  rw[←dtnWeight_pair hs hs' hw];ring

/-- Positive rescaled free bulk action on a radial slab. -/
def weightedDirichletDensity (s w:ℝ)(u:ℝ→ℝ)(z:ℝ):=z^(1-2*s)*((deriv u z)^2+4*w*(u z)^2)/2
def weightedModeAction (s w lo hi:ℝ):=∫ z in lo..hi,weightedDirichletDensity s w (altProfile s w) z

private theorem onShellPrimitive {s w z:ℝ}(hs:0<s)(hs':s<1)(hw:0<w)(hz:0<z):
    HasDerivAt (fun t:ℝ=> -dtnWeight s w/2*(altProfile s w t*altProfile (1-s) w t))
      (weightedDirichletDensity s w (altProfile s w) z) z := by
  let u:=altProfile s w;let v:=altProfile (1-s) w;let K:=dtnWeight s w;let L:=dtnWeight (1-s) w
  have hE:=altProfile_derivative hs hs' hw hz
  have hF:=altProfile_derivative (show 0<1-s by linarith) (show 1-s<1 by linarith) hw hz
  rw[show 1-(1-s)=s by ring,show 2*(1-s)-1=1-2*s by ring] at hF
  apply ((hE.mul hF).const_mul (-K/2)).congr_deriv
  have hpair:K*L=4*w:=dtnWeight_pair hs hs' hw
  have hpow:z^(1-2*s)*z^(2*s-1)=1 := by rw [←rpow_add hz,show 1-2*s+(2*s-1)=0 by ring,rpow_zero]
  unfold weightedDirichletDensity;rw[hE.deriv]
  change -K/2*((-K*z^(2*s-1)*v z)*v z+u z*(-L*z^(1-2*s)*u z))=z^(1-2*s)*((-K*z^(2*s-1)*v z)^2+4*w*(u z)^2)/2
  rw[←hpair]
  linear_combination -(K^2*z^(2*s-1)*(v z)^2/2)*hpow

/-- Exact positive-slab bulk action, with both regulator surfaces retained. -/
theorem weightedModeAction_exact {s w lo hi:ℝ}(hs:0<s)(hs':s<1)(hw:0<w)(hl:0<lo)(hh:0<hi):
    weightedModeAction s w lo hi = dtnWeight s w/2*(altProfile s w lo*altProfile (1-s) w lo-
      altProfile s w hi*altProfile (1-s) w hi) := by
  let S:=Set.uIcc lo hi
  have hp (t:ℝ)(ht:t∈S):0<t:=lt_of_lt_of_le (lt_min hl hh) ht.1
  have hU : ContinuousOn (altProfile s w) S :=fun t ht=>(altProfile_derivative hs hs' hw (hp t ht)).continuousAt.continuousWithinAt
  have hV : ContinuousOn (altProfile (1-s) w) S :=fun t ht=>(altProfile_derivative (by linarith) (by linarith) hw (hp t ht)).continuousAt.continuousWithinAt
  have hD : ContinuousOn (deriv (altProfile s w)) S := by
    have hP:ContinuousOn (fun z:ℝ=>z^(2*s-1)) S :=fun t ht=>(continuousAt_rpow_const t _ (Or.inl (hp t ht).ne')).continuousWithinAt
    apply ((continuousOn_const.mul hP).mul hV).congr
    exact fun t ht=>(altProfile_derivative hs hs' hw (hp t ht)).deriv
  have hP:ContinuousOn (fun z:ℝ=>z^(1-2*s)) S :=fun t ht=>(continuousAt_rpow_const t _ (Or.inl (hp t ht).ne')).continuousWithinAt
  have hDensity:ContinuousOn (weightedDirichletDensity s w (altProfile s w)) S :=
    ((hP.mul ((hD.pow 2).add (continuousOn_const.mul (hU.pow 2)))).div_const 2)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>onShellPrimitive hs hs' hw (hp t ht)) hDensity.intervalIntegrable
  unfold weightedModeAction;rw[H];ring

theorem altProfile_IR {s w:ℝ}(hs:0<s)(hw:0<w):Tendsto (altProfile s w) atTop (𝓝 0) :=
  (modeProfile_interior hs).comp ((tendsto_pow_atTop (by decide:2≠0)).const_mul_atTop hw)
theorem altProfile_UV {s w:ℝ}(hs:0<s)(hw:0<w):Tendsto (altProfile s w) (𝓝[>]0) (𝓝 1) :=
  (modeProfile_boundary hs).comp (frequency_cutoff_tendsto hw)

/-- The actual regulated positive bulk action, with independently moving
UV and interior cutoffs, has the quadratic boundary coefficient λ_s(w)/2. -/
theorem weightedModeAction_limit {s w:ℝ}(hs:0<s)(hs':s<1)(hw:0<w):
    Tendsto (fun p:ℝ×ℝ=>weightedModeAction s w p.1 p.2) ((𝓝[>] 0) ×ˢ atTop) (𝓝 (dtnWeight s w/2)) := by
  have H:=(((altProfile_UV hs hw).mul (altProfile_UV (show 0<1-s by linarith) hw)).comp tendsto_fst).sub
    (((altProfile_IR hs hw).mul (altProfile_IR (show 0<1-s by linarith) hw)).comp tendsto_snd)
  have Hd:=H.const_mul (dtnWeight s w/2)
  simp only[mul_one,mul_zero,sub_zero] at Hd
  apply Hd.congr'
  filter_upwards [prod_mem_prod self_mem_nhdsWithin (eventually_gt_atTop (0:ℝ))] with p hp
  exact (weightedModeAction_exact hs hs' hw hp.1 hp.2).symm

#print axioms complementary_profile_derivative
#print axioms weightedModeAction_limit
end
end AdS4CFT3.Scalar
