import AdS4CFT3.HydroElectricRNDyonicTensorAnalyticSource
import AdS4CFT3.HydroElectricRNDyonicTensorUniformPowers
import AdS4CFT3.HydroElectricRNDyonicTensorForcedDecay
/-!
# Uniform charged-brane UV coefficients for bounded complex frequency

The true dyonic outer phase and its inverse are bounded uniformly in
bounded z. Retain this estimate when dividing the scalar field by the
lapse or differentiating its dressed momentum. The non-vacuum forcing
of the subtracted field also has a uniform r⁻² bound, not just its
frequency-by-frequency limit. These give the quantitative coefficient
control necessary for analyticity of the actual UV stress readout.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
open Flow

lemma compact_weight (h n b R:ℝ) (r0:0≤R):
    ∀ᶠr:ℝ in atTop,∀z:ℂ,‖z‖≤R→‖weight h n b z r‖≤Real.exp (2*R) ∧‖(weight h n b z r)⁻¹‖≤Real.exp (2*R):=by
  have v0:primitive h n b 0=0:=by simp [primitive]
  have L:Tendsto (fun r:ℝ=>primitive h n b r⁻¹) atTop (𝓝 0):=by
    rw [←v0];exact (primitiveD h n b 0).continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have N:=L.norm;rw [norm_zero] at N
  filter_upwards [N.eventually_lt_const zero_lt_one] with r c
  intro z Z
  have cap:‖2*z*(primitive h n b r⁻¹:ℂ)‖≤2*R:=by
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left Z (by norm_num)) c.le (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have A:∀x:ℂ,‖x‖≤2*R→‖Complex.exp x‖≤Real.exp (2*R):=fun x x0=>(Complex.norm_exp_le_exp_norm x).trans (Real.exp_le_exp.mpr x0)
  refine ⟨A _ cap,?_⟩
  unfold weight;rw [←Complex.exp_neg];exact A _ (by simpa only [norm_neg] using cap)

theorem outer_controls (h n b R:ℝ) (r0:0≤R):
    ∃C:ℝ,0<C ∧∀ᶠr:ℝ in atTop,∀z:ℂ,‖z‖≤R→∀H:ℝ→ℂ,
      ‖Jprime h n b z H r‖≤C*r^(1:ℝ)*‖H r‖ ∧‖deriv H r‖≤C*r^(-4:ℝ)*‖J h n b z H r‖:=by
  let A:=Real.exp (2*R);have a:0<A:=Real.exp_pos _
  let C:=2*(R+1)*A
  have c:0<C:=by dsimp [C];positivity
  refine ⟨C,c,?_⟩
  filter_upwards [compact_weight h n b R r0,eventually_regular h n b] with r W geo
  intro z Z H;obtain ⟨up,down⟩:=W z Z
  have rp:=geo.1;have el:0<lapsePoly h n b r⁻¹:=lt_trans (by norm_num) geo.2.1
  have lift:((r:ℂ)^4*deriv H r)=((weight h n b z r)⁻¹*(lapsePoly h n b r⁻¹:ℂ)⁻¹)*J h n b z H r:=by
    unfold J;rw [polynomial _ _ _ rp.ne'];push_cast
    field_simp [Complex.ofReal_ne_zero.mpr el.ne',show weight h n b z r≠0 from Complex.exp_ne_zero _] <;>ring
  constructor
  · unfold Jprime;simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,Complex.norm_ofNat,Real.rpow_one]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc 2*‖z‖*r*‖weight h n b z r‖ ≤ 2*R*r*A :=
           mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Z (by norm_num)) rp.le) up (norm_nonneg _) (by positivity)
         _ ≤ C*r := by dsimp only [C];nlinarith only [mul_nonneg a.le rp.le]
  · have cap:‖(lapsePoly h n b r⁻¹:ℂ)⁻¹‖≤2:=by
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos el,←one_div]
      apply (div_le_iff₀ el).mpr;linarith [geo.2.1]
    have D:=congrArg (fun v:ℂ=>‖v‖) lift
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at D
    have C0:A*2≤C:=by dsimp only [C];nlinarith only [mul_nonneg r0 a.le]
    have U:‖(weight h n b z r)⁻¹‖*‖(lapsePoly h n b r⁻¹:ℂ)⁻¹‖≤C:=
      (mul_le_mul down cap (norm_nonneg _) a.le).trans C0
    rw [show (-4:ℝ)= -(4:ℝ) by norm_num,Real.rpow_neg rp.le,show (4:ℝ)=(4:ℕ) from rfl,Real.rpow_natCast]
    calc ‖deriv H r‖ ≤ (C*‖J h n b z H r‖)/r^4 :=
            (le_div_iff₀ (pow_pos rp 4)).mpr (by rw [mul_comm, D];exact mul_le_mul_of_nonneg_right U (norm_nonneg _))
         _ = _ := by ring

theorem geometry_envelope (h n b:ℝ):
    Envelope (fun r:ℝ=>(U1 h n b r:ℂ)-2*r) (-2):=by
  have i:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have M:=(i.const_mul ((n^2+b^2)/2)).const_sub (mass h n b)
  simp only [mul_zero,sub_zero] at M
  have A:=M.norm.eventually_lt_const (by linarith : ‖mass h n b‖<‖mass h n b‖+1)
  refine ⟨‖mass h n b‖+1,by positivity,?_⟩
  filter_upwards [A,eventually_gt_atTop (0:ℝ)] with r cap rp
  rw [←metricRemainder rp.ne' h n b,norm_mul,Real.norm_eq_abs,abs_of_pos (sq_pos_of_pos rp)] at cap
  rw [show (-2:ℝ)= -(2:ℝ) by norm_num,Real.rpow_neg rp.le,Real.rpow_two,←div_eq_mul_inv]
  have v:‖(U1 h n b r:ℂ)-2*r‖=‖U1 h n b r-2*r‖:=by
    rw [←Complex.norm_real (U1 h n b r-2*r)];push_cast;rfl
  rw [v];exact (le_div_iff₀ (sq_pos_of_pos rp)).mpr (by rw [mul_comm];exact cap.le)

theorem uniform_forcing (h n b:ℝ) {R B:ℝ} (r0:0≤R) (b0:0≤B) {W:Set ℂ} {s:ℂ→ℂ}
    (freq:∀z∈W,‖z‖≤R) (source:∀z∈W,‖s z‖≤B):
    UniformPower W (fun z=>forcing h n b z (s z)) (-2):=by
  obtain ⟨M,m,U⟩:=geometry_envelope h n b
  let C:=(R*B*Real.exp (2*R)+1)*M
  have c:0<C:=by dsimp only [C];positivity
  refine ⟨C,c,?_⟩
  filter_upwards [U,compact_weight h n b R r0,eventually_gt_atTop (0:ℝ)] with r V weight pos
  intro z Z
  unfold forcing;simp only [norm_mul,norm_neg]
  have B1:=mul_le_mul (mul_le_mul (freq z Z) (source z Z) (norm_nonneg _) r0)
    (weight z (freq z Z)).1 (norm_nonneg _) (mul_nonneg r0 b0)
  have B2:=mul_le_mul B1 V (norm_nonneg _) (mul_nonneg (mul_nonneg r0 b0) (Real.exp_pos _).le)
  exact B2.trans (by dsimp only [C];nlinarith only [mul_nonneg m.le (Real.rpow_nonneg pos.le (-2))])

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
