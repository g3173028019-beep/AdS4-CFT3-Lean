import AdS4CFT3.TwistedVacuumTangents
/-! # Exact zeroth angular moment of the genuine short-range force
The arctangent radial derivative integrates to π independently of angle.
Consequently the exact integrated logarithmic radial force is π·angle,
without a polylogarithm identity or continuum saddle assumption. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Set MeasureTheory Filter
open scoped Topology
theorem A_cont {a:ℝ}(ha:angle a):Continuous (fun s=>A s a):=continuous_iff_continuousAt.mpr (fun s=>(deriv_A_s s ha).continuousAt)
theorem cross_cont {a:ℝ}(ha:angle a):Continuous (fun s=>crossK s a):=by
  unfold crossK;apply Continuous.div (by fun_prop) (by unfold delta;fun_prop) (fun s=>(delta_pos s ha).ne')
theorem pure_cont {a:ℝ}(ha:angle a):Continuous (fun s=>pureK s a):=by
  unfold pureK;apply Continuous.div (by fun_prop) (by unfold delta;fun_prop) (fun s=>(delta_pos s ha).ne')
theorem pure_bound {m a:ℝ}(m0:0<m)(cm:m≤Real.cos a)(ha:angle a)(s:ℝ):pureK s a≤(4/m^2)*Real.exp (-s):=by
  have cosh:=Real.cosh_pos s;have c:=Real.cos_pos_of_mem_Ioo ha
  have id:delta s a=Real.cos a^2*Real.cosh s^2+Real.sin a^2*Real.sinh s^2:=by
    unfold delta;linear_combination -(Real.cosh s)^2*(Real.sin_sq_add_cos_sq a)+(Real.sin a)^2*(Real.cosh_sq_sub_sinh_sq s)
  have h20:m^2*Real.cosh s^2≤delta s a:=by
    rw [id];apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) (sq_nonneg _));gcongr
  have h:pureK s a≤2/(m^2*Real.cosh s):=by
    unfold pureK;apply (div_le_div_iff₀ (delta_pos s ha) (by positivity)).mpr
    calc
      _≤(2*Real.cosh s)*(m^2*Real.cosh s):=mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (mul_nonneg (by norm_num) cosh.le) (Real.cos_le_one a)) (mul_nonneg (sq_nonneg _) cosh.le)
      _=2*(m^2*Real.cosh s^2):=by ring
      _≤_:=by linarith
  have ex:=Real.exp_pos s;have ch:Real.exp s≤2*Real.cosh s:=by rw [Real.cosh_eq];linarith [Real.exp_pos (-s)]
  apply h.trans;rw [Real.exp_neg,←div_eq_mul_inv,div_div];apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left ch (sq_nonneg m)]
theorem A_bound {m a:ℝ}(m0:0<m)(cm:m≤Real.cos a)(ha:angle a)(s:ℝ):|A s a|≤(4/m^2)*Real.exp (-s):=by
  have B:=((integrableOn_exp_neg_Ioi s).const_mul (4/m^2))
  have cBound (x:ℝ):‖crossK x a‖≤4/m^2*Real.exp (-x):=cross_bound m0 cm ha x
  have h:=B.mono' (cross_cont ha).aestronglyMeasurable (Eventually.of_forall cBound)
  have H:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=s) (fun x _=>deriv_A_s x ha) h (A_infty ha)
  have I:=norm_integral_le_of_norm_le B (Eventually.of_forall cBound)
  simpa only [H,zero_sub,norm_neg,Real.norm_eq_abs,integral_const_mul,integral_exp_neg_Ioi] using I
theorem ell_infty {a:ℝ}(ha:angle a):Tendsto (fun s=>ell s a) atTop (𝓝 0):=by
  have E:=Real.tendsto_exp_neg_atTop_nhds_zero.const_mul maj
  apply squeeze_zero (fun s=>(ell_pos s ha).le) (fun s=>ell_exp_bound s ha);simpa only [mul_zero] using E
theorem pure_integral {a:ℝ}(ha:angle a):(∫s:ℝ in Ioi 0,pureK s a)=Real.pi:=by
  have d(s:ℝ):HasDerivAt (fun t=> -ell t a) (pureK s a) s:=by simpa only [Pi.neg_def,neg_neg] using (deriv_ell_s s ha).neg
  have E:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (fun t _=>d t) (fun t _=>(pure_pos t ha).le) (ell_infty ha).neg
  simpa [ell] using E
def forceMass (a:ℝ):ℝ:=∫s:ℝ in Ioi 0,A s a
theorem forceMass_deriv {a:ℝ}(ha:angle a):HasDerivAt forceMass Real.pi a:=by
  let m:=Real.cos a/2;have m0:0<m:=by dsimp [m];linarith [Real.cos_pos_of_mem_Ioo ha]
  let U:=Ioo (-(Real.pi/2)) (Real.pi/2) ∩ {x:ℝ|m<Real.cos x}
  have hU:U∈𝓝 a:=inter_mem (isOpen_Ioo.mem_nhds ha) (isOpen_lt continuous_const Real.continuous_cos |>.mem_nhds (by dsimp [m];linarith [Real.cos_pos_of_mem_Ioo ha]))
  let μ:=volume.restrict (Ioi (0:ℝ));have cm:m≤Real.cos a:=by dsimp [m];linarith [Real.cos_pos_of_mem_Ioo ha]
  have b:Integrable (fun t=>4/m^2*Real.exp (-t)) μ:=(integrableOn_exp_neg_Ioi 0).const_mul _
  have i:Integrable (fun t=>A t a) μ:=b.mono' (A_cont ha).aestronglyMeasurable (Eventually.of_forall (fun t=>A_bound m0 cm ha t))
  have d:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun u t=>A t u) (F':=fun u t=>pureK t u) (bound:=fun t=>4/m^2*Real.exp (-t)) (μ:=μ) hU
    (by filter_upwards [hU] with u hu;exact (A_cont hu.1).aestronglyMeasurable) i (pure_cont ha).aestronglyMeasurable
    (Eventually.of_forall fun t u hu=>by rw [Real.norm_eq_abs,abs_of_pos (pure_pos t hu.1)];exact pure_bound m0 hu.2.le hu.1 t)
    b (Eventually.of_forall fun t u hu=>deriv_A_a t hu.1)
  exact d.2.congr_deriv (pure_integral ha)
theorem angle_zero:angle 0:=by constructor <;>linarith [Real.pi_pos]
theorem eq_on_angle_of_zero {f:ℝ→ℝ}(d:∀x,angle x→HasDerivAt f 0 x){x y:ℝ}(hx:angle x)(hy:angle y):f x=f y:=by
  have eq {u v:ℝ}(hu:angle u)(hv:angle v)(lt:u<v):f u=f v:=by
    have sub:Icc u v⊆Ioo (-(Real.pi/2)) (Real.pi/2):=fun z h=>⟨hu.1.trans_le h.1,h.2.trans_lt hv.2⟩
    obtain ⟨z,hz,E⟩:=exists_hasDerivAt_eq_slope f (fun _=>0) lt (fun z hz=>(d z (sub hz)).continuousAt.continuousWithinAt)
      (fun z h=>d z (sub ⟨h.1.le,h.2.le⟩))
    have e:=(eq_div_iff (sub_ne_zero.mpr lt.ne')).mp E;linarith
  rcases lt_trichotomy x y with l|e|g
  · exact eq hx hy l
  · rw [e]
  · exact (eq hy hx g).symm
theorem force_mass_exact {a:ℝ}(ha:angle a):forceMass a=Real.pi*a:=by
  have d(u:ℝ)(hu:angle u):HasDerivAt (fun x=>forceMass x-Real.pi*x) 0 u:=by
    apply ((forceMass_deriv hu).sub ((hasDerivAt_id' u).const_mul Real.pi)).congr_deriv;ring
  have eq:=eq_on_angle_of_zero d ha angle_zero
  have z:forceMass 0=0:=by unfold forceMass;have e(t:ℝ):A t 0=0:=by simp [A,(Real.cosh_pos t).ne']
                           simp_rw [e];simp
  simp only [z,mul_zero,sub_zero] at eq;linarith
#print axioms force_mass_exact
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

