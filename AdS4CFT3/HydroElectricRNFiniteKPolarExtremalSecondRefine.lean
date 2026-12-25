import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSecondNorms
/-!
# Two successive refinements of the actual second derivative

The weighted p² primitive has a vanishing endpoint despite the
possibly oscillatory phase. A forcing bound multiplied by x^n
(n=2 or 1) gives a residual bound of order x^(5−n). Dividing
by the true p²~x^4 improves x^n |Y''| to x^(n−1)|Y''|.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma ext_P_tip:Tendsto extP (𝓝[>](0:ℝ)) (𝓝 0):=by
  have d:ContinuousAt extP 0:=(extPD_actual 0).continuousAt
  simpa [extP,p,f] using d.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
lemma ext_PD_tip:Tendsto extPD (𝓝[>](0:ℝ)) (𝓝 0):=by
  have d:ContinuousAt extPD 0:=(ext_pDD 0).continuousAt
  have e:extPD 0=0:=by norm_num [extPD,fp]
  simpa only [e] using d.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

lemma ext_ZF_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extZF K c s Y) (𝓝[>](0:ℝ))
      (𝓝 (extVD K c 0*H+(loadP 3 K c 0-extPDD 0)*(loadP 3 K c 0*H/(2*s)))):=by
  have Yt:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 H):=by
    rw [←A.horizon];exact A.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have V:ContinuousAt (loadP 3 K c) 0:=(ext_VD K0 rt (by norm_num)).continuousAt
  have Vd:ContinuousAt (extVD K c) 0:=(ext_VDD K0 rt (by norm_num)).continuousAt
  have P2:ContinuousAt extPDD 0:=(ext_pDDD 0).continuousAt
  have Q:=ext_slope_limit K0 rt S s0 A
  unfold extZF
  exact ((Vd.tendsto.mono_left nhdsWithin_le_nhds).mul Yt).add
    (((V.tendsto.mono_left nhdsWithin_le_nhds).sub
      (P2.tendsto.mono_left nhdsWithin_le_nhds)).mul Q)

lemma ext_P2Z_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (fun x=>(extP x)^2*extZ K c s Y x) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have Q:=ext_slope_limit K0 rt S s0 A
  have F:=ext_F_tip K0 rt A
  have E:=F.sub (((ext_PD_tip.add_const (2*s))).mul Q)
  have T:=ext_P_tip.mul E
  simp only [zero_mul] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
  have e:=ext_Z_equation K c s Y X
  linear_combination (norm:=ring) -extP x*e

lemma ext_ZResidual_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extZResidual K c s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have F:=ext_ZF_tip K0 rt S s0 A
  have Z:=ext_P2Z_tip K0 rt S s0 A
  have T: Tendsto (fun x=>(extP x)^2*extZF K c s Y x-2*s*((extP x)^2*extZ K c s Y x))
      (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [zero_pow (by decide:2≠0),zero_mul,mul_zero,sub_zero] using
      ((ext_P_tip.pow 2).mul F).sub (Z.const_mul (2*s))
  apply (ext_weight_mul_zero S T).congr'
  filter_upwards [] with x
  unfold extZResidual extZWeighted
  ring

lemma ext_ZSource_weak {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} {n:ℕ} {M:ℝ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    (n1:1≤n) (n2:n≤2) (M0:0≤M)
    (Zb:∀x∈Ioo (0:ℝ) 1,x^n*‖extZ K c s Y x‖≤M):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖extZSource K c s Y x‖≤C*x^(4-n):=by
  obtain ⟨B,B1,Bd⟩:=ext_Z_coeff_bounds K0 rt S s0 A
  obtain ⟨U,U0,Ub⟩:=ext_ZFD_scaled K0 rt S s0 A M0 Zb
  have B0:0≤B:=by linarith
  refine ⟨432*B^2+36*U,by positivity,?_⟩
  intro x X
  obtain ⟨Yb,Qb,Vb,V1,V2,V3,P1,P2,P3,P4,Sb⟩:=Bd x X
  obtain ⟨pL,pU,pD⟩:=extP_norm_bounds X
  have F:=ext_ZF_norm B0 Yb Qb Vb V1 P2
  have h0:0≤x^n:=pow_nonneg X.1.le _
  have h1:x^n≤x:=by
    have N:n=1∨n=2:=by omega
    rcases N with rfl|rfl
    · simp
    · nlinarith [mul_nonneg X.1.le (sub_nonneg.mpr X.2.le)]
  have b₁:‖2*extP x*extPD x*extZF K c s Y x‖≤432*B^2*x^3:=by
    simp only [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
    have h:=mul_le_mul_of_nonneg_left pU (by norm_num:0≤(2:ℝ))
    have k:=mul_le_mul h pD (norm_nonneg _) (by positivity)
    exact (mul_le_mul k F (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) (mul_nonneg (by norm_num:0≤(6:ℝ)) (sq_nonneg x))) (mul_nonneg (by norm_num:0≤(12:ℝ)) X.1.le))).trans_eq (by ring)
  have b₂:x^n*‖(extP x)^2*extZFD K c s Y x‖≤36*U*x^4:=by
    rw [norm_mul,norm_pow,show x^n*(‖extP x‖^2*‖extZFD K c s Y x‖)=
      ‖extP x‖^2*(x^n*‖extZFD K c s Y x‖) by ring]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) pU 2) (Ub x X) (by positivity)
      (by positivity)).trans_eq (by ring)
  have e:x^n*‖extZSource K c s Y x‖≤(432*B^2+36*U)*x^4:=by
    unfold extZSource
    calc
      _≤x^n*(‖2*extP x*extPD x*extZF K c s Y x‖+
          ‖(extP x)^2*extZFD K c s Y x‖):=mul_le_mul_of_nonneg_left (norm_add_le _ _) h0
      _=x^n*‖2*extP x*extPD x*extZF K c s Y x‖+
          x^n*‖(extP x)^2*extZFD K c s Y x‖:=by ring
      _≤x*(432*B^2*x^3)+36*U*x^4:=add_le_add (mul_le_mul h1 b₁ (norm_nonneg _) X.1.le) b₂
      _=_:=by ring
  apply le_of_mul_le_mul_left ?_ (pow_pos X.1 n)
  exact e.trans_eq (by
    calc (432*B^2+36*U)*x^4=(432*B^2+36*U)*x^(n+(4-n)):=by rw [show n+(4-n)=4 by omega]
         _=_:=by rw [pow_add];ring)

lemma ext_Z_weak_refine {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} {n:ℕ} {M:ℝ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y)
    (n1:1≤n) (n2:n≤2) (M0:0≤M)
    (Zb:∀x∈Ioo (0:ℝ) 1,x^n*‖extZ K c s Y x‖≤M):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,x^(n-1)*‖extZ K c s Y x‖≤C:=by
  obtain ⟨B,B1,Bd⟩:=ext_Z_coeff_bounds K0 rt S s0 A
  obtain ⟨C,C0,Cb⟩:=ext_ZSource_weak K0 rt S s0 A n1 n2 M0 Zb
  have B0:0≤B:=by linarith
  have sN:0<‖s‖:=norm_pos_iff.mpr s0
  refine ⟨(3*B^2+C)/(2*‖s‖),by positivity,?_⟩
  intro x X
  have T:=weighted_primitive_bound (s:=w 3 s) (F:=extZResidual K c s Y)
    (G:=extZSource K c s Y) (n:=4-n) X C0
    ((ext_weight_order S).mono Ioo_subset_Ioc_self)
    (fun y V=>ext_ZResidualD K0 rt S s0 A V) Cb (ext_ZResidual_tip K0 rt S s0 A)
  have w0:0<‖w 3 s x‖:=norm_pos_iff.mpr (w_nonzero 3 s x)
  have eq:extZResidual K c s Y x=w 3 s x*(extP x)^2*
      (extZF K c s Y x-2*s*extZ K c s Y x):=by unfold extZResidual extZWeighted;ring
  rw [eq,norm_mul,norm_mul,norm_pow] at T
  have p:=pow_le_pow_left₀ (sq_nonneg x) (extP_norm_bounds X).1 2
  have bound: x^4*‖extZF K c s Y x-2*s*extZ K c s Y x‖≤C*x^(4-n+1):=by
    apply le_of_mul_le_mul_left ?_ w0
    calc
      _=(‖w 3 s x‖*(x^2)^2)*‖extZF K c s Y x-2*s*extZ K c s Y x‖:=by ring
      _≤(‖w 3 s x‖*‖extP x‖^2)*‖extZF K c s Y x-2*s*extZ K c s Y x‖:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p w0.le) (norm_nonneg _)
      _≤_:=by simpa only [mul_assoc] using T
  have R:x^(n-1)*‖extZF K c s Y x-2*s*extZ K c s Y x‖≤C:=by
    apply le_of_mul_le_mul_left ?_ (pow_pos X.1 4)
    calc
      _=x^(n-1)*(x^4*‖extZF K c s Y x-2*s*extZ K c s Y x‖):=by ring
      _≤x^(n-1)*(C*x^(4-n+1)):=mul_le_mul_of_nonneg_left bound (pow_nonneg X.1.le _)
      _=x^4*C:=by rw [←mul_assoc,mul_comm (x^(n-1)) C,mul_assoc,←pow_add,
        show n-1+(4-n+1)=4 by omega,mul_comm]
  obtain ⟨Yb,Qb,Vb,V1,V2,V3,P1,P2,P3,P4,Sb⟩:=Bd x X
  have F:=ext_ZF_norm B0 Yb Qb Vb V1 P2
  have Fn:x^(n-1)*‖extZF K c s Y x‖≤3*B^2:=by
    simpa only [one_mul] using mul_le_mul (pow_le_one₀ X.1.le X.2.le) F (norm_nonneg _) zero_le_one
  have e:=norm_sub_le (extZF K c s Y x) (extZF K c s Y x-2*s*extZ K c s Y x)
  rw [show extZF K c s Y x-(extZF K c s Y x-2*s*extZ K c s Y x)=2*s*extZ K c s Y x by ring,
    norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at e
  apply (le_div_iff₀ (mul_pos (by norm_num) sN)).mpr
  calc
    _=x^(n-1)*(2*‖s‖*‖extZ K c s Y x‖):=by ring
    _≤x^(n-1)*(‖extZF K c s Y x‖+‖extZF K c s Y x-2*s*extZ K c s Y x‖):=
      mul_le_mul_of_nonneg_left e (pow_nonneg X.1.le _)
    _≤_:=by rw [mul_add];exact add_le_add Fn R

theorem ext_Z_bounded {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖extZ K c s Y x‖≤C:=by
  obtain ⟨B,B0,Bd⟩:=ext_Z_weak2 K0 rt S s0 A
  obtain ⟨C,C0,Cd⟩:=ext_Z_weak_refine K0 rt S s0 A (n:=2) (by norm_num) (by norm_num) B0 Bd
  obtain ⟨D,D0,Dd⟩:=ext_Z_weak_refine K0 rt S s0 A (n:=1) (by norm_num) (by norm_num) C0 Cd
  exact ⟨D,D0,by simpa using Dd⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
