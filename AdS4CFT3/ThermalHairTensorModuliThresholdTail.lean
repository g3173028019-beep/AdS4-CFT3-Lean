import AdS4CFT3.ThermalHairTensorModuliTransfer

/-!
# Uniform exterior control near the gapless tensor frequency

In the removable singularity of the dual dictionary it is not enough
to know that the unscaled readouts are continuous. The actual tensor
satisfies H′=R²zΨ/(r²S). An AdS tail estimate, uniform as z approaches
zero through the closed retarded half-plane, preserves the factor z.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open Set Filter MeasureTheory
open scoped Topology Interval
variable {R k D0 : ℝ} {D S τ : ℝ→ℝ}

def thresholdEnvelope (R : ℝ) (D S : ℝ→ℝ) (r : ℝ) :=
  ‖Shear.betaUV R 0 1 D S r‖

theorem uniform_dual_bound (G : Shear.ArealData R k D0 D S τ) (U : Shear.AdSEnd R D S) :
    ∃ d K : ℝ,R<d ∧ 0≤K ∧ IntegrableOn (thresholdEnvelope R D S) (Ioi d) ∧
      (∀ r,d≤r → 1≤Shear.height R S r) ∧
      ∀ᶠ z in 𝓝[Jost.retardedDomain]0,∀ r,d≤r →
        ‖Shear.Y R S (Shear.staticShear G 0 1 z) r‖≤K := by
  let Ω:=Jost.edgeWindow 0
  obtain ⟨b,cap,rb,F,C,I,M⟩:=Shear.shear_spectral_envelope G U 0 (Jost.edge_window_bound 0)
  obtain ⟨u,ru,B⟩:=U.transfer (Shear.zero_master R 0 1 D S)
  have T:Tendsto (fun d : ℝ=>∫ x in Ioi d,cap x) atTop (𝓝 0):=tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨_,hTop⟩:=Shear.height_boundary U.radius U.speed U.positive U.unit
  obtain ⟨v,H⟩:=eventually_atTop.mp (hTop.eventually (eventually_ge_atTop 1))
  obtain ⟨d,db,du,dv,small⟩:=((eventually_gt_atTop b).and ((eventually_ge_atTop u).and
    ((eventually_ge_atTop v).and (T.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)))))).exists
  let ψ:=Shear.staticShear G 0 1
  let atD:=fun z=>Jost.state (Shear.Y R S (ψ z)) (Shear.J R S (ψ z)) d
  have At:ContinuousWithinAt atD Jost.retardedDomain 0:=(Shear.finite_transfer_frequency G 0 (rb.trans db)).1 _ (by simp [Jost.retardedDomain])
  let K:=‖atD 0‖+1
  have k0:0<K:=by dsimp [K];positivity
  have bounds:∀ᶠ z in 𝓝[Jost.retardedDomain]0, ‖atD z‖<K:=
    At.norm.tendsto.eventually (Iio_mem_nhds (lt_add_one _))
  refine ⟨d,2*K,rb.trans db,by positivity,(B.intB.mono_set (Ioi_subset_Ioi du)).norm,fun r e=>H r (dv.trans e),?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (0:ℂ) zero_lt_one),bounds] with z h ball bound
  intro r e
  have zΩ:z∈Ω:=⟨h,ball⟩
  have m:‖Jost.state (Shear.Y R S (ψ z)) (Shear.J R S (ψ z)) r‖≤2*‖atD z‖:=
    (F z zΩ).bounded_given_tail db C (I.mono_set (Ioi_subset_Ioi db.le))
      (fun x p=>M z zΩ x (db.trans p)) small.le r e
  exact (le_max_left _ _).trans (m.trans (by gcongr))

lemma dual_derivative_bound (G : Shear.ArealData R k D0 D S τ) {z : ℂ} (p : 0≤z.re) (n : z≠0)
    {r K : ℝ} (e : R<r) (fh : 1≤Shear.height R S r)
    (bound : ‖Shear.Y R S (Shear.staticShear G 0 1 z) r‖≤K) :
    ‖deriv (incoming G z) r‖ ≤ (R^2*‖z‖*K)*thresholdEnvelope R D S r := by
  let f:=Shear.height R S r
  let ψ:=Shear.staticShear G 0 1 z
  let s:=S r
  have rn:0<r:=G.optical.radius.trans e;have sn:0<s:=G.optical.positive r e
  have fp:0<f:=zero_lt_one.trans_le fh
  have V:=dual_momentum (Shear.incoming_master G 0 1 p) n e rn.ne' sn.ne'
  have dr:deriv (incoming G z) r=(R:ℂ)^2*z*ψ r/((r:ℂ)^2*(s:ℂ)):=by
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr rn.ne'))
      (Complex.ofReal_ne_zero.mpr sn.ne'))).mpr
    change _=(R:ℂ)^2*z*ψ r
    simpa [momentum,incoming,dual,ψ,s,mul_comm] using V
  have beta:Shear.betaUV R 0 1 D S r=((f^2/(r^2*s):ℝ):ℂ):=by
    unfold Shear.betaUV Shear.waveLoad Shear.timeWeight f s
    push_cast;field_simp [Complex.ofReal_ne_zero.mpr rn.ne',Complex.ofReal_ne_zero.mpr sn.ne'] <;> ring
  have ψb:‖ψ r‖≤K*f:=by
    change ‖ψ r/(f:ℂ)‖≤K at bound
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos fp] at bound
    exact (div_le_iff₀ fp).mp bound
  rw [dr,thresholdEnvelope,beta]
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos G.optical.radius,
    abs_of_pos rn,abs_of_pos sn,abs_of_pos fp,abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos (sq_pos_of_pos rn) sn).le)]
  have k0:0≤K:=(norm_nonneg _).trans bound
  have kg:K*f≤K*f^2:=mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr fh) fp.le]) k0
  calc
    _≤R^2*‖z‖*(K*f^2)/(r^2*s):=by gcongr;exact ψb.trans kg
    _=_:=by ring

#print axioms uniform_dual_bound
end AdS4CFT3.Scalar.Thermal.TensorModuli
