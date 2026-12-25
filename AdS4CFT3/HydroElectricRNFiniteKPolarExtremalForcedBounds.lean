import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalForcedCore
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSecondNorms
/-!
# Uniform endpoint control for arbitrary differentiated light order

The input consists of a true forced differential equation,
a bounded lower-derivative forcing, an initial x²|T| bound
from the previous equation, and linear bounds on G',G'' in
T,T'. This is precisely the hierarchy obtained by successive
differentiation of the physical linear master equation.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

structure ForcedControl (n:ℕ) (s:ℂ) (T Td G Gd Gdd:ℝ→ℂ):Prop where
  jet:ForcedJet n s T Td G Gd Gdd
  gBound:∃B:ℝ,0≤B∧∀x∈Ioo (0:ℝ) 1,‖G x‖≤B
  weak2:∃B:ℝ,0≤B∧∀x∈Ioo (0:ℝ) 1,x^2*‖T x‖≤B
  gdBound:∃B:ℝ,0≤B∧∀x∈Ioo (0:ℝ) 1,‖Gd x‖≤B*(1+‖T x‖)
  gddBound:∃B:ℝ,0≤B∧∀x∈Ioo (0:ℝ) 1,‖Gdd x‖≤B*(1+‖T x‖+‖Td x‖)

lemma forced_power_bounds (n:ℕ) {x:ℝ} (X:x∈Ioo (0:ℝ) 1):
    x^(2*n)≤‖(extP x)^n‖ ∧ ‖(extP x)^n‖≤6^n*x^(2*n):=by
  rw [norm_pow]
  obtain ⟨L,U,_⟩:=extP_norm_bounds X
  constructor
  · rw [pow_mul];exact pow_le_pow_left₀ (sq_nonneg x) L _
  · rw [pow_mul,←mul_pow];exact pow_le_pow_left₀ (norm_nonneg _) U _

lemma forced_scale_gd {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (A:ForcedControl n s T Td G Gd Gdd) {r:ℕ} {M:ℝ} (M0:0≤M)
    (B:∀x∈Ioo (0:ℝ) 1,x^r*‖T x‖≤M):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,x^r*‖Gd x‖≤C:=by
  obtain ⟨C,C0,Cb⟩:=A.gdBound
  refine ⟨C*(1+M),by positivity,?_⟩
  intro x X
  have x0:0≤x^r:=pow_nonneg X.1.le _
  have x1:x^r≤1:=pow_le_one₀ X.1.le X.2.le
  calc
    _≤x^r*(C*(1+‖T x‖)):=mul_le_mul_of_nonneg_left (Cb x X) x0
    _=C*(x^r+x^r*‖T x‖):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (add_le_add x1 (B x X)) C0

lemma forced_pnT_tip {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (A:ForcedControl n s T Td G Gd Gdd):
    Tendsto (fun x=>(extP x)^n*T x) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨B,B0,Bd⟩:=A.weak2
  apply squeeze_zero_norm' (a:=fun x=>6^n*B*x^(2*n-2))
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    have hx:0≤x:=X.1.le
    rw [norm_mul]
    have U:‖(extP x)^n‖≤6^n*x^(2*n):=(forced_power_bounds n X).2
    have e: 6^n*x^(2*n)=6^n*x^(2*n-2)*x^2:=by
      rw [mul_assoc,←pow_add,show 2*n-2+2=2*n by omega]
    calc
      _≤6^n*x^(2*n)*‖T x‖:=mul_le_mul_of_nonneg_right U (norm_nonneg _)
      _=6^n*x^(2*n-2)*(x^2*‖T x‖):=by rw [e];ring
      _≤6^n*x^(2*n-2)*B:=mul_le_mul_of_nonneg_left (Bd x X) (by positivity)
      _=_:=by ring
  · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (show 2*n-2≠0 by omega),mul_zero] using (t.pow (2*n-2)).const_mul (6^n*B:ℝ)

lemma forced_pnG_tip {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:1≤n) (A:ForcedControl n s T Td G Gd Gdd):
    Tendsto (fun x=>(extP x)^n*G x) (𝓝[>](0:ℝ)) (𝓝 0):=by
  obtain ⟨B,B0,Bd⟩:=A.gBound
  apply squeeze_zero_norm' (a:=fun x=>6^n*B*x^(2*n))
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    have hx:0≤x:=X.1.le
    rw [norm_mul]
    exact (mul_le_mul (forced_power_bounds n X).2 (Bd x X) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (show 2*n≠0 by omega),mul_zero] using (t.pow (2*n)).const_mul (6^n*B:ℝ)

lemma forced_residual_tip {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (A:ForcedControl n s T Td G Gd Gdd):
    Tendsto (forcedResidual n s T G) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have T0:=forced_pnT_tip n0 A
  have G0:=forced_pnG_tip (by omega:1≤n) A
  have B:Tendsto (fun x=>(extP x)^n*G x-2*s*((extP x)^n*T x)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [mul_zero,sub_zero] using G0.sub (T0.const_mul (2*s))
  apply (ext_weight_mul_zero S B).congr'
  filter_upwards [] with x
  unfold forcedResidual forcedWeighted
  ring

lemma forced_L_weak {n r:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ} {M:ℝ}
    (n0:2≤n) (r1:1≤r) (r2:r≤2) (A:ForcedControl n s T Td G Gd Gdd)
    (M0:0≤M) (B:∀x∈Ioo (0:ℝ) 1,x^r*‖T x‖≤M):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖forcedL n G Gd x‖≤C*x^(2*n-r):=by
  obtain ⟨U,U0,Ub⟩:=A.gBound
  obtain ⟨V,V0,Vb⟩:=forced_scale_gd A M0 B
  refine ⟨(n:ℝ)*6^(n-1)*12*U+6^n*V,by positivity,?_⟩
  intro x X
  have hx:0≤x:=X.1.le
  have pU:‖(extP x)^(n-1)‖≤6^(n-1)*x^(2*(n-1)):=(forced_power_bounds (n-1) X).2
  have pD:‖extPD x‖≤12*x:=(extP_norm_bounds X).2.2
  have h1:x^r≤x:=by
    have h:r=1∨r=2:=by omega
    rcases h with rfl|rfl
    · simp
    · nlinarith [mul_nonneg X.1.le (sub_nonneg.mpr X.2.le)]
  have h0:0≤x^r:=pow_nonneg X.1.le _
  have a:‖(n:ℂ)*(extP x)^(n-1)*extPD x*G x‖≤
      (n:ℝ)*6^(n-1)*12*U*x^(2*n-1):=by
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast]
    have h:=mul_le_mul_of_nonneg_left pU (Nat.cast_nonneg n)
    have j:=mul_le_mul h pD (norm_nonneg _) (by positivity)
    have k:=mul_le_mul j (Ub x X) (norm_nonneg _) (by positivity)
    apply k.trans_eq
    calc
      _=(n:ℝ)*6^(n-1)*12*U*(x^(2*(n-1))*x):=by ring
      _=_:=by rw [←pow_succ,show 2*(n-1)+1=2*n-1 by omega]
  have b:x^r*‖(extP x)^n*Gd x‖≤6^n*V*x^(2*n):=by
    rw [norm_mul,show x^r*(‖(extP x)^n‖*‖Gd x‖)=‖(extP x)^n‖*(x^r*‖Gd x‖) by ring]
    exact (mul_le_mul (forced_power_bounds n X).2 (Vb x X) (by positivity)
      (by positivity)).trans_eq (by ring)
  have e:x^r*‖forcedL n G Gd x‖≤((n:ℝ)*6^(n-1)*12*U+6^n*V)*x^(2*n):=by
    unfold forcedL
    calc
      _≤x^r*(‖(n:ℂ)*(extP x)^(n-1)*extPD x*G x‖+‖(extP x)^n*Gd x‖):=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) h0
      _=x^r*‖(n:ℂ)*(extP x)^(n-1)*extPD x*G x‖+x^r*‖(extP x)^n*Gd x‖:=by ring
      _≤x*((n:ℝ)*6^(n-1)*12*U*x^(2*n-1))+6^n*V*x^(2*n):=
        add_le_add (mul_le_mul h1 a (norm_nonneg _) X.1.le) b
      _=_:=by
        have h:x^(2*n)=x^(2*n-1)*x:=by rw [←pow_succ,show 2*n-1+1=2*n by omega]
        rw [h];ring
  apply le_of_mul_le_mul_left ?_ (pow_pos X.1 r)
  exact e.trans_eq (by
    calc _=((n:ℝ)*6^(n-1)*12*U+6^n*V)*x^(r+(2*n-r)):=by rw [show r+(2*n-r)=2*n by omega]
         _=_:=by rw [pow_add];ring)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
