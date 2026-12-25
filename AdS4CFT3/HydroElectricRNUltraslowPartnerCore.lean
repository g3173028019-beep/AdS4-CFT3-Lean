import AdS4CFT3.HydroElectricRNCausalAffineNorm
/-!
# Uniformly bounded inverse and ultraslow Darboux response
With b=K²/(2p), H=G−p/K, the exact partner equation is
(bH−s²)P=b−H. If H has bounded inverse on the physical
path while b→0 and s²/b→0, then K²P→−2p₀.
This argument allows arbitrary relative rate s/K²,
so no interchange of static and dynamic limits is used.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

theorem bounded_factor_zero_limit {ι:Type*} {l:Filter ι} {x y:ι→ℂ} {B:ℝ}
    (X:Tendsto x l (𝓝 0)) (Y:∀ᶠ i in l,‖y i‖≤B):
    Tendsto (fun i=>x i*y i) l (𝓝 0):=by
  apply squeeze_zero_norm' (a:=fun i=>‖x i‖*B)
  · filter_upwards [Y] with i I
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left I (norm_nonneg _)
  · have N:= (continuous_norm.tendsto (0:ℂ)).comp X
    simpa only [norm_zero,zero_mul,Function.comp_def] using N.mul_const B

theorem gap_inverse_eventually_bounded {ι:Type*} {l:Filter ι}
    {p q:ℝ} (P:0<p) (Q:0<q) {I B z U H:ι→ℂ}
    (IL:Tendsto I l (𝓝 (p:ℂ))) (BL:Tendsto B l (𝓝 (q:ℂ)))
    (Z:∀ᶠ i in l,0≤(z i).re) {d:ℂ} (UL:Tendsto U l (𝓝 d))
    (U0:∀ᶠ i in l,U i≠0)
    (E:∀ᶠ i in l,H i= -(I i+B i*z i)/U i):
    (∀ᶠ i in l,H i≠0)∧
    ∀ᶠ i in l,‖(H i)⁻¹‖≤(‖d‖+1)/(p/4):=by
  obtain ⟨A,B'⟩:=causal_affine_inverse_eventually_bounded P Q IL BL Z UL
  constructor
  · filter_upwards [A,U0,E] with i A U0 E
    rw [E]
    exact div_ne_zero (neg_ne_zero.mpr A) U0
  · filter_upwards [A,U0,E,B'] with i A U0 E B'
    rw [E,inv_div,div_neg,norm_neg]
    exact B'

lemma ultraslow_partner_scaled_exact {k p b H v P:ℂ} (h0:H≠0)
    (B:2*p*b=k^2) (EQ:b*(H-v)*P=b-H):
    (1-v*H⁻¹)*(k^2*P)= -2*p*(1-b*H⁻¹):=by
  have T:=congrArg (fun x=>2*p*x) EQ
  rw [←div_eq_mul_inv,←div_eq_mul_inv]
  field_simp [h0]
  linear_combination (norm:=ring) T-(H-v)*P*B

lemma ultraslow_partner_rewrite {k p b g s P:ℂ} (k0:k≠0)
    (B:2*p*b=k^2) (EQ:(b*g-k/2-s^2)*P=b+p/k-g):
    b*((g-p/k)-2*p*(s/k)^2)*P=b-(g-p/k):=by
  have E:b*(p/k)=k/2:=by
    field_simp [k0]
    linear_combination B
  have F:b*(2*p*(s/k)^2)=s^2:=by
    field_simp [k0]
    linear_combination s^2*B
  rw [mul_sub,mul_sub,E,F]
  linear_combination (norm:=ring) EQ

theorem ultraslow_partner_scaled_limit {ι:Type*} {l:Filter ι} {c:ℂ}
    {k p b H v P:ι→ℂ} {C:ℝ}
    (PL:Tendsto p l (𝓝 c)) (BL:Tendsto b l (𝓝 0)) (VL:Tendsto v l (𝓝 0))
    (HN:∀ᶠ i in l,H i≠0) (HB:∀ᶠ i in l,‖(H i)⁻¹‖≤C)
    (B:∀ᶠ i in l,2*p i*b i=k i^2) (E:∀ᶠ i in l,b i*(H i-v i)*P i=b i-H i):
    Tendsto (fun i=>k i^2*P i) l (𝓝 (-2*c)):=by
  have X:Tendsto (fun i=>b i*(H i)⁻¹) l (𝓝 0):=bounded_factor_zero_limit BL HB
  have Y:Tendsto (fun i=>v i*(H i)⁻¹) l (𝓝 0):=bounded_factor_zero_limit VL HB
  have D:Tendsto (fun i=>1-v i*(H i)⁻¹) l (𝓝 1):=by
    simpa only [sub_zero] using tendsto_const_nhds.sub Y
  have N:Tendsto (fun i=> -2*p i*(1-b i*(H i)⁻¹)) l (𝓝 (-2*c)):=by
    have S:Tendsto (fun i=>1-b i*(H i)⁻¹) l (𝓝 1):=by
      simpa only [sub_zero] using tendsto_const_nhds.sub X
    simpa only [mul_one] using (PL.const_mul (-2)).mul S
  have T:=N.div D one_ne_zero
  simp only [div_one,Pi.div_apply] at T
  apply T.congr'
  filter_upwards [HN,B,E,D.eventually_ne one_ne_zero] with i H B E D
  apply (div_eq_iff D).mpr
  rw [mul_comm]
  exact (ultraslow_partner_scaled_exact H B E).symm

end AdS4CFT3.Planar.Hydro.FiniteKStability
