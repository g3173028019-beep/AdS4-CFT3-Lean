import AdS4CFT3.HydroElectricRNShearRelaxationMoment
import AdS4CFT3.HydroElectricRNHotRelaxationLimit
/-!
# Cross-checking the stress spectral budgets along the charged finite-temperature branch

The pressure sum and the area-subtracted inverse moment are genuinely
different CFT measurements. The former stays finite towards extremality;
the latter tracks the known logarithmic hydrodynamic relaxation layer.
No zero-temperature state is substituted under either integral.
-/
noncomputable section
set_option maxHeartbeats 330000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open HydroGerm Relax.ChargeCoefficient

theorem neutral_benchmarks:
    let hot:(0:ℝ)<3:=by norm_num
    (∫ω in Ioi (0:ℝ),spectralWeight hot ω)=3*Real.pi/8 ∧
    (∫ω in Ioi (0:ℝ),inverseMoment hot ω)=Real.pi/2*(1-Real.log 3/2+Real.pi/(6*Real.sqrt 3)):=by
  dsimp only
  constructor
  · rw [(physical_shear_sum (a:=0) le_rfl (by norm_num)).2];unfold DC.energy;ring
  · rw [transport_inverse_sum (a:=0) le_rfl (by norm_num),at_neutral];rfl

theorem two_charged_budgets {e:ℝ} (ep:0<e) (es:e≤1):
    let hot:3-e<3:=by linarith
    (∫ω in Ioi (0:ℝ),spectralWeight hot ω)=3*Real.pi*(4-e)/8 ∧
    |(∫ω in Ioi (0:ℝ),inverseMoment hot ω)+Real.pi/3*(Real.log (6+e)-Real.log e)|≤128*Real.pi:=by
  dsimp only;have a:0≤3-e:=by linarith
  have h:3-e<3:=by linarith
  constructor
  · rw [(physical_shear_sum a h).2];unfold DC.energy;ring
  · rw [transport_inverse_sum a h,show Real.pi/2*Relax.ChargeCoefficient.value (3-e)+Real.pi/3*(Real.log (6+e)-Real.log e)=
        Real.pi/2*(Relax.ChargeCoefficient.value (3-e)+(2/3)*(Real.log (6+e)-Real.log e)) by ring,
      abs_mul,abs_of_pos (half_pos Real.pi_pos)]
    exact (mul_le_mul_of_nonneg_left (Relax.LowTemperature.logarithmic_layer ep es) (half_pos Real.pi_pos).le).trans_eq (by ring)

theorem hot_branch_negative : ∀ᶠ e:ℝ in 𝓝[>]0,Relax.ChargeCoefficient.value (3-e)<0:=by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-400)] with e he L
  have bound:=le_of_abs_le (Relax.LowTemperature.logarithmic_layer he.1 he.2.le)
  have p:=Real.log_nonneg (by linarith only [he.1] : 1≤6+e)
  linarith only [bound,L,p]

theorem weight_limit {a:ℝ} (an:0≤a) (hot:a<3):Tendsto (spectralWeight hot) atTop (𝓝 0):=by
  have h:=(spectral_signed_charge an hot).mul ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2)
  simp only [zero_pow (by decide : 2≠0),mul_zero] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with ω p
  change ω^2*spectralWeight hot ω*(ω⁻¹)^2=spectralWeight hot ω
  field_simp [p.ne']

theorem negative_time_requires_excess {a:ℝ} (an:0≤a) (hot:a<3) (neg:Relax.ChargeCoefficient.value a<0):
    ∃ω>0,1<spectralWeight hot ω ∧ ∃u>ω,spectralWeight hot u=1:=by
  have hi:∃ω>0,1<spectralWeight hot ω:=by
    by_contra h;push_neg at h
    have p:0≤∫ω in Ioi (0:ℝ),inverseMoment hot ω:=by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      exact div_nonneg (sub_nonneg.mpr (h x hx)) (sq_nonneg x)
    rw [transport_inverse_sum an hot] at p
    exact (mul_neg_of_pos_of_neg (half_pos Real.pi_pos) neg).not_ge p
  obtain ⟨ω,wp,peak⟩:=hi
  obtain ⟨r,gt,dip⟩:=((eventually_gt_atTop ω).and ((weight_limit an hot).eventually_lt_const zero_lt_one)).exists
  obtain ⟨u,H,eq⟩:=intermediate_value_Icc' gt.le (weight_continuous hot).continuousOn (show 1∈Icc (spectralWeight hot r) (spectralWeight hot ω) from ⟨dip.le,peak.le⟩)
  refine ⟨ω,wp,peak,u,?_,eq⟩
  exact H.1.lt_of_ne (fun e=>peak.ne' (e ▸ eq))

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
