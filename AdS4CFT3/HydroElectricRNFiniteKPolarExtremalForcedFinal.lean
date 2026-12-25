import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalForcedRefine
/-!
# The final arbitrary-order extremal derivative limit

Once T is bounded, differentiated forcing is bounded and G''
has only the weak x^-2 bound allowed by the true ODE for T'.
The two exact weighted primitives imply
  G−2sT → 0.
Thus finite lower forcing limit immediately fixes the genuine
next derivative for every order n≥2. This result is independent
of the specific rational load and applies to both polar roots
and the polynomial axial channel.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma forced_L_strong {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (s0:s≠0) (A:ForcedControl n s T Td G Gd Gdd):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖forcedL n G Gd x‖≤C*x^(2*n-1):=by
  obtain ⟨M,M0,Mb⟩:=forced_T_bounded n0 S s0 A
  have H:∀x∈Ioo (0:ℝ) 1,x^1*‖T x‖≤M:=by
    intro x X
    rw [pow_one]
    exact (mul_le_mul X.2.le (Mb x X) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact forced_L_weak n0 (r:=1) (by norm_num) (by norm_num) A M0 H

lemma forced_Ld_strong {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (s0:s≠0) (A:ForcedControl n s T Td G Gd Gdd):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖forcedLd n G Gd Gdd x‖≤C*x^(2*n-2):=by
  obtain ⟨B,B0,Bb⟩:=A.gBound
  obtain ⟨D,D0,Db⟩:=forced_Gd_bounded n0 S s0 A
  obtain ⟨E,E0,Eb⟩:=forced_Gdd_weak2 n0 S s0 A
  let C1:ℝ:=(n:ℝ)*((n:ℝ)-1)*6^(n-2)*144
  let C2:ℝ:=(n:ℝ)*6^(n-1)*60
  let C3:ℝ:=2*(n:ℝ)*6^(n-1)*12*D
  have n1:1≤(n:ℝ):=by exact_mod_cast (by omega:1≤n)
  have n1c:1≤(n:ℝ):=n1
  have C10:0≤C1:=by unfold C1;positivity
  have C20:0≤C2:=by unfold C2;positivity
  have C30:0≤C3:=by unfold C3;positivity
  refine ⟨(C1+C2)*B+C3+6^n*E,by positivity,?_⟩
  intro x X
  have hx:0≤x:=X.1.le
  have P1:= (forced_power_bounds (n-1) X).2
  have P2:= (forced_power_bounds (n-2) X).2
  have PD:‖extPD x‖≤12*x:=(extP_norm_bounds X).2.2
  have PDD:=ext_PDD_bound X
  have N:‖(n:ℂ)-1‖=(n:ℝ)-1:=by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr n1)]
  have a:‖(n:ℂ)*((n:ℂ)-1)*(extP x)^(n-2)*(extPD x)^2‖≤C1*x^(2*n-2):=by
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,N,norm_pow (extPD x) 2]
    have p:=mul_le_mul_of_nonneg_left P2 (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr n1))
    have q:=mul_le_mul p (pow_le_pow_left₀ (norm_nonneg _) PD 2) (sq_nonneg _)
      (by positivity)
    apply q.trans_eq
    unfold C1
    calc _=(n:ℝ)*((n:ℝ)-1)*6^(n-2)*144*(x^(2*(n-2))*x^2):=by ring
         _=_:=by rw [←pow_add,show 2*(n-2)+2=2*n-2 by omega]
  have b:‖(n:ℂ)*(extP x)^(n-1)*extPDD x‖≤C2*x^(2*n-2):=by
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    have p:=mul_le_mul_of_nonneg_left P1 (Nat.cast_nonneg n)
    exact (mul_le_mul p PDD (norm_nonneg _) (by positivity)).trans_eq (by
      unfold C2;rw [show 2*(n-1)=2*n-2 by omega];ring)
  have e₁:‖((n:ℂ)*((n:ℂ)-1)*(extP x)^(n-2)*(extPD x)^2+
      (n:ℂ)*(extP x)^(n-1)*extPDD x)*G x‖≤(C1+C2)*B*x^(2*n-2):=by
    rw [norm_mul]
    have p:= (norm_add_le _ _).trans (add_le_add a b)
    exact (mul_le_mul p (Bb x X) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have e₂:‖2*(n:ℂ)*(extP x)^(n-1)*extPD x*Gd x‖≤C3*x^(2*n-2):=by
    simp only [norm_mul,Complex.norm_natCast,show ‖(2:ℂ)‖=2 by norm_num]
    have pd:‖extPD x‖≤12:=PD.trans (by linarith [X.2.le])
    have p:=mul_le_mul_of_nonneg_left P1 (mul_nonneg (by norm_num:0≤(2:ℝ)) (Nat.cast_nonneg n))
    have q:=mul_le_mul p pd (norm_nonneg _) (by positivity)
    exact (mul_le_mul q (Db x X) (norm_nonneg _) (by positivity)).trans_eq (by
      unfold C3;rw [show 2*(n-1)=2*n-2 by omega];ring)
  have e₃:‖(extP x)^n*Gdd x‖≤6^n*E*x^(2*n-2):=by
    rw [norm_mul]
    have H:6^n*x^(2*n)=6^n*x^(2*n-2)*x^2:=by
      rw [mul_assoc,←pow_add,show 2*n-2+2=2*n by omega]
    calc
      _≤6^n*x^(2*n)*‖Gdd x‖:=mul_le_mul_of_nonneg_right (forced_power_bounds n X).2 (norm_nonneg _)
      _=6^n*x^(2*n-2)*(x^2*‖Gdd x‖):=by rw [H];ring
      _≤6^n*x^(2*n-2)*E:=mul_le_mul_of_nonneg_left (Eb x X) (by positivity)
      _=_:=by ring
  unfold forcedLd
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e₁ e₂)) e₃)).trans_eq (by ring)

lemma forced_L2_strong {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (s0:s≠0) (A:ForcedControl n s T Td G Gd Gdd):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖forcedL2 n G Gd Gdd x‖≤C*x^(2*n):=by
  obtain ⟨B,B0,Bb⟩:=forced_L_strong n0 S s0 A
  obtain ⟨D,D0,Db⟩:=forced_Ld_strong n0 S s0 A
  refine ⟨12*B+6*D,by positivity,?_⟩
  intro x X
  have hx:0≤x:=X.1.le
  have pU:‖extP x‖≤6*x^2:=(extP_norm_bounds X).2.1
  have pd:‖extPD x‖≤12*x:=(extP_norm_bounds X).2.2
  unfold forcedL2
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul pd (Bb x X) (norm_nonneg _) (mul_nonneg (by norm_num) X.1.le))
    (mul_le_mul pU (Db x X) (norm_nonneg _) (by positivity))).trans_eq (by
      calc _=12*B*(x*x^(2*n-1))+6*D*(x^2*x^(2*n-2)):=by ring
           _=12*B*x^(2*n)+6*D*x^(2*n):=by
             have h:x*x^(2*n-1)=x^(2*n):=by
               rw [mul_comm,←pow_succ,show 2*n-1+1=2*n by omega]
             have k:x^2*x^(2*n-2)=x^(2*n):=by rw [←pow_add,show 2+(2*n-2)=2*n by omega]
             rw [h,k]
           _=_:=by ring)

lemma forced_L_tip {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (s0:s≠0) (A:ForcedControl n s T Td G Gd Gdd):
    Tendsto (forcedL n G Gd) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨C,C0,Cb⟩:=forced_L_strong n0 S s0 A
  apply squeeze_zero_norm' (a:=fun x=>C*x^(2*n-1))
  · exact Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) (fun x X=>Cb x X)
  · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (show 2*n-1≠0 by omega),mul_zero] using (t.pow (2*n-1)).const_mul C

lemma forced_residual2_tip {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (s0:s≠0) (A:ForcedControl n s T Td G Gd Gdd):
    Tendsto (forcedResidual2 n s T G Gd) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have L:=forced_L_tip n0 S s0 A
  have P:Tendsto extP (𝓝[>](0:ℝ)) (𝓝 0):=by
    have C:ContinuousAt extP 0:=(extPD_actual 0).continuousAt
    simpa [extP,p,f] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have B:Tendsto (fun x=>extP x*forcedL n G Gd x) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [mul_zero] using P.mul L
  have R:=forced_residual_tip n0 S A
  unfold forcedResidual2
  simpa only [mul_zero,sub_zero] using (ext_weight_mul_zero S B).sub (R.const_mul (2*s))

lemma forced_L_div_tip {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (s0:s≠0) (A:ForcedControl n s T Td G Gd Gdd):
    Tendsto (fun x=>forcedL n G Gd x/(extP x)^(n-1)) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨C,C0,Cb⟩:=forced_L_strong n0 S s0 A
  apply squeeze_zero_norm' (a:=fun x=>C*x)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    have p:0<‖(extP x)^(n-1)‖:=norm_pos_iff.mpr
      (pow_ne_zero _ (ext_p_nonzero ⟨X.1,X.2.le⟩))
    rw [norm_div]
    apply (div_le_iff₀ p).mpr
    exact (Cb x X).trans (calc
      _=(C*x)*x^(2*(n-1)):=by rw [←show 2*(n-1)+1=2*n-1 by omega,pow_succ];ring
      _≤_:=mul_le_mul_of_nonneg_left (forced_power_bounds (n-1) X).1 (mul_nonneg C0 X.1.le))
  · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using t.const_mul C

lemma forced_residual2_scaled_tip {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (s0:s≠0) (A:ForcedControl n s T Td G Gd Gdd):
    Tendsto (fun x=>forcedL n G Gd x/(extP x)^(n-1)-2*s*(G x-2*s*T x))
      (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨C,C0,Cb⟩:=forced_L2_strong n0 S s0 A
  apply squeeze_zero_norm' (a:=fun x=>C*x)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
    have W:=weighted_primitive_bound (s:=w 3 s) (F:=forcedResidual2 n s T G Gd)
      (G:=forcedL2 n G Gd Gdd) (n:=2*n) X C0
      ((ext_weight_order S).mono Ioo_subset_Ioc_self)
      (fun y U=>forced_residual2D n0 A.jet U) Cb (forced_residual2_tip n0 S s0 A)
    have eq:forcedResidual2 n s T G Gd x=w 3 s x*(extP x)^n*
      (forcedL n G Gd x/(extP x)^(n-1)-2*s*(G x-2*s*T x)):=by
      unfold forcedResidual2 forcedResidual forcedWeighted
      rw [forced_pow_step (by omega:1≤n)]
      field_simp [p0] <;>ring
    rw [eq,norm_mul,norm_mul] at W
    have p:= (forced_power_bounds n X).1
    have w0:0<‖w 3 s x‖:=norm_pos_iff.mpr (w_nonzero 3 s x)
    have bound:x^(2*n)*‖forcedL n G Gd x/(extP x)^(n-1)-2*s*(G x-2*s*T x)‖≤C*x^(2*n+1):=by
      apply le_of_mul_le_mul_left ?_ w0
      calc
        _=(‖w 3 s x‖*x^(2*n))*‖forcedL n G Gd x/(extP x)^(n-1)-2*s*(G x-2*s*T x)‖:=by ring
        _≤_:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p w0.le) (norm_nonneg _)).trans (W.trans_eq (by ring))
    apply le_of_mul_le_mul_left ?_ (pow_pos X.1 (2*n))
    exact bound.trans_eq (by rw [pow_succ];ring)
  · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using t.const_mul C

theorem forced_extremal_limit {n:ℕ} {s H:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (s0:s≠0) (A:ForcedControl n s T Td G Gd Gdd)
    (G0:Tendsto G (𝓝[>](0:ℝ)) (𝓝 H)):
    Tendsto T (𝓝[>](0:ℝ)) (𝓝 (H/(2*s))):=by
  have R:=forced_residual2_scaled_tip n0 S s0 A
  have L:=forced_L_div_tip n0 S s0 A
  have W:=((L.sub R).div_const (2*s))
  have F:Tendsto (fun x=>G x-2*s*T x) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [sub_zero,zero_div] using W.congr' (Eventually.of_forall (fun x=>by field_simp [s0] <;>ring))
  have U:=((G0.sub F).div_const (2*s))
  simpa only [sub_zero] using U.congr' (Eventually.of_forall (fun x=>by field_simp [s0] <;>ring))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
