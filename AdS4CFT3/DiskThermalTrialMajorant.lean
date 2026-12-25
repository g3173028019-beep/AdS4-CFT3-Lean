import AdS4CFT3.DiskThermalTrialUniform
noncomputable section
namespace AdS4CFT3.DiskThermal
open Real Set Filter MeasureTheory
open scoped Topology

def trialSecond (m t:ℝ):ℝ:=
  (sqrt (radial t (trial t) (trialD t) m)-1-m*firstRad t/2)/m^2/t^2

-- The physical surface perturbation is evaluated at the same scaled t.
theorem trial_second_point {t:ℝ}(ht:t∈Ioo 0 1):
    Tendsto (fun m=>trialSecond m t) (𝓝[≠]0)
      (𝓝 (quadratic t (trial t) (trialD t))) := by
  have H:=(sqrt_second t (trial t) (trialD t)).div_const (t^2)
  have eq:((secondRad t (trial t) (trialD t)-(firstRad t/2)^2)/2)/t^2=
    quadratic t (trial t) (trialD t):=by
    unfold secondRad firstRad quadratic kinetic sourceV sourceD constTerm
    field_simp [ht.1.ne'];ring
  rw [eq] at H
  exact H

theorem trial_second_bound :
    ∃ M:ℝ,∀m:ℝ, |m|≤smallMass→m≠0→∀t∈Ioo (0:ℝ) 1, ‖trialSecond m t‖≤M:=by
  obtain ⟨C,C0,B⟩:=uniform_factor_quotient
  refine ⟨(1+C+(2+C)^2)/2,?_⟩
  intro m hm mn t ht
  have ti:t∈Icc (0:ℝ) 1:=Ioo_subset_Icc_self ht
  have pr:=trial_bounds ti
  let v:=trial t
  let p:=trialD t
  let F:=factor t v p m
  let R:=radial t v p m
  let U:ℝ:=(R-1)/(m*t)
  let W:ℝ:=(R-1-m*firstRad t)/(m^2*t^2)
  let V:ℝ:=(sqrt R-1)/(m*t)
  have Q:|(F-1)/m|≤C:=B t ti m hm mn
  have mm:|m|≤1:=hm.trans smallMass_le_one
  have F1:|F-1|≤C:=by
    rw [abs_div] at Q
    have h:|F-1|≤C*|m|:=(div_le_iff₀ (abs_pos.mpr mn)).mp Q
    exact h.trans (by nlinarith [mul_nonneg C0 (sub_nonneg.mpr mm)])
  have F2:|F|≤1+C:=by
    have h:=abs_add_le (F-1) (1:ℝ)
    rw [sub_add_cancel,abs_one] at h
    linarith
  have pp:|p|≤1:=pr.2.trans (pow_le_one₀ ht.1.le ht.2.le)
  have pt:|p/t|≤1:=by
    rw [abs_div,abs_of_pos ht.1]
    apply (div_le_iff₀ ht.1).mpr
    have e:t^2≤t:=by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)]
    linarith [pr.2]
  have pts:(p/t)^2≤1:=by
    have h:=abs_le.mp pt
    nlinarith [mul_nonneg (show 0≤1-p/t by linarith [h.2]) (show 0≤1+p/t by linarith [h.1])]
  have q0:0≤1-t^2:=sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2.le)
  have q1:1-t^2≤1:=by nlinarith
  have a1:0≤firstRad t/t:=by unfold firstRad;exact div_nonneg (mul_nonneg q0 (pow_nonneg ht.1.le _)) ht.1.le
  have a2:firstRad t/t≤1:=by
    unfold firstRad
    rw [show (1-t^2)*t^3/t=(1-t^2)*t^2 by field_simp [ht.1.ne']]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1.le ht.2.le) q0).trans (by linarith)
  have b1:0≤firstRad t/t^2:=by unfold firstRad;exact div_nonneg (mul_nonneg q0 (pow_nonneg ht.1.le _)) (sq_nonneg _)
  have b2:firstRad t/t^2≤1:=by
    unfold firstRad
    rw [show (1-t^2)*t^3/t^2=(1-t^2)*t by field_simp [ht.1.ne']]
    exact (mul_le_mul_of_nonneg_left ht.2.le q0).trans (by linarith)
  have hf:0<shapeBlack m t (m*v):=by have h:=trial_black_bound ti hm;exact lt_of_lt_of_le (by norm_num) h
  have rr:0≤R:=by unfold R radial shapeRadicand;positivity
  have rad:R=1+m^2*(1-t^2)*p^2+m*firstRad t*F:=radial_split hf.ne'
  have u:U=m*(1-t^2)*(p/t)*p+(firstRad t/t)*F:=by
    unfold U;rw [rad];field_simp [mn,ht.1.ne'];ring
  have w:W=(1-t^2)*(p/t)^2+(firstRad t/t^2)*((F-1)/m):=by
    unfold W;rw [rad];field_simp [mn,ht.1.ne'];ring
  have ub:|U|≤2+C:=by
    rw [u]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg q0,abs_of_nonneg a1]
    have n1:|m| *(1-t^2)*|p/t| *|p|≤1:=by
      have l1:|m| *(1-t^2)≤1:=by simpa using mul_le_mul mm q1 q0 (by norm_num : 0≤(1:ℝ))
      have l2:|m| *(1-t^2)*|p/t|≤1:=by simpa using mul_le_mul l1 pt (abs_nonneg _) (by norm_num : 0≤(1:ℝ))
      simpa using mul_le_mul l2 pp (abs_nonneg _) (by norm_num : 0≤(1:ℝ))
    have n2:(firstRad t/t)*|F|≤1+C:=by nlinarith [mul_le_mul a2 F2 (abs_nonneg _) (by norm_num : (0:ℝ)≤1)]
    linarith
  have wb:|W|≤1+C:=by
    rw [w]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (mul_nonneg q0 (sq_nonneg _)),abs_mul,abs_of_nonneg b1]
    have n1:(1-t^2)*(p/t)^2≤1:=by nlinarith [mul_le_mul q1 pts (sq_nonneg _) (by norm_num : (0:ℝ)≤1)]
    have n2:(firstRad t/t^2)*|(F-1)/m|≤C:=by nlinarith [mul_le_mul b2 Q (abs_nonneg _) (by norm_num : (0:ℝ)≤1)]
    linarith
  have vv:V=U/(sqrt R+1):=by
    unfold V U
    have sp:sqrt R+1≠0:=by positivity
    field_simp [mn,ht.1.ne',sp]
    nlinarith [sq_sqrt rr]
  have vb:|V|≤2+C:=by
    rw [vv,abs_div,abs_of_nonneg (by positivity : 0≤sqrt R+1)]
    apply (div_le_iff₀ (by positivity : 0<sqrt R+1)).mpr
    nlinarith [sqrt_nonneg R,mul_nonneg C0 (sqrt_nonneg R)]
  have v2:V^2≤(2+C)^2:=by simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg V) (by linarith : 0≤2+C)).mpr vb
  have eq:trialSecond m t=(W-V^2)/2:=by
    unfold trialSecond W V
    change (sqrt R-1-m*firstRad t/2)/m^2/t^2=((R-1-m*firstRad t)/(m^2*t^2)-((sqrt R-1)/(m*t))^2)/2
    field_simp [mn,ht.1.ne']
    nlinarith [sq_sqrt rr]
  rw [eq,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mpr
  have h:=abs_sub_le W 0 (V^2)
  simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg V)] at h
  linarith

#print axioms trial_second_point
#print axioms trial_second_bound
end AdS4CFT3.DiskThermal
