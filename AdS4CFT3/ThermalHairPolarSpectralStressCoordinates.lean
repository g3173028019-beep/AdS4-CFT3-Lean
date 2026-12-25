import AdS4CFT3.ThermalHairPolarSpectralMomentumLimit

/-!
# Identifying the analytic longitudinal momentum with the physical metric coefficient

The density-weighted subtraction is convenient for the conservation
law but is not the boundary definition: the shift coefficient is
lim[r² J−2 z r m∞]. The difference is a genuine boundary normalization
issue. The first inverse-radius speed rate and refined source estimate
make it vanish; merely knowing S/r²→1 and m(r)→m∞ would not suffice.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real UniformBoundary
open scoped Topology

variable {Ω : Set ℂ} {q : ℝ→Geo} {γ lam : ℂ} {y : ℂ→ℝ→Cell}

theorem MetricWindow.area_gain {d A : ℝ} (N : MetricWindow Ω d A q γ lam y) {z : ℂ} (h : z∈Ω) :
    Tendsto (fun r : ℝ=>(r:ℂ)*(angularTrace y r z-terminal (angularTrace y) z)) atTop (𝓝 0) := by
  have tail:∀ᶠ r : ℝ in atTop,‖(r:ℂ)*(angularTrace y r z-terminal (angularTrace y) z)‖≤(4*A/7)/r^(3/4:ℝ):=by
    filter_upwards [eventually_ge_atTop d] with r hr;have rp:=zero_lt_one.trans (N.cutoff.trans_le hr)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    apply (mul_le_mul_of_nonneg_left (N.strong_metric_error h hr).2 rp.le).trans_eq
    rw [show (7/4:ℝ)=1+3/4 by norm_num,Real.rpow_add rp,Real.rpow_one];field_simp [rp.ne'] <;> ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) tail
  simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
    (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4))).const_mul (4*A/7)

theorem GeometricRates.inverse_speed_jet {D S Z φ p : ℝ→ℝ} (F : GeometricRates D S Z φ p) :
    let σ:=fun r : ℝ=>S r/r^2
    Tendsto D atTop (𝓝 1) ∧ Tendsto σ atTop (𝓝 1) ∧
    Tendsto (fun r : ℝ=>r*((σ r)⁻¹-1)) atTop (𝓝 0) := by
  let σ:=fun r : ℝ=>S r/r^2
  have dp:Tendsto D atTop (𝓝 1):=by simpa only [zero_add,sub_add_cancel] using (remove_radius F.lapse).add_const 1
  have sp:Tendsto σ atTop (𝓝 1):=by simpa only [zero_add,sub_add_cancel] using (remove_radius F.speed).add_const 1
  have k:=F.speed.neg.div sp one_ne_zero
  have nz:=sp.eventually_ne one_ne_zero
  refine ⟨dp,sp,?_⟩
  apply (show Tendsto (fun r=> -(r*(σ r-1))/σ r) atTop (𝓝 0) by simpa only [σ,Pi.div_def,neg_zero,zero_div] using k).congr'
  filter_upwards [nz] with r n
  change -(r*(σ r-1))/σ r=r*((σ r)⁻¹-1)
  field_simp [n] <;> ring

theorem dimensional_shift_identity {r D S : ℂ} (rn : r≠0) (dn : D≠0) (sn : S≠0) (z J m val : ℂ) :
    r^2*J-2*z*r*val=
      (D*S*J-2*z*r*D*m)/(D*(S/r^2))+2*z*(r*(m-val)/(S/r^2)+val*r*((S/r^2)⁻¹-1)) := by
  field_simp [rn,dn,sn];ring

theorem actual_coordinate_momentum {a b d A K g γ lam : ℝ} {D S Z φ p : ℝ→ℝ}
    (G : ArealDensity a γ D S Z p) (F : GeometricRates D S Z φ p)
    (N : MetricWindow Ω d A (actualGeo D S Z φ p g) γ lam y)
    (J : CommonNormal Ω b (momentumCut D S y) (momentumVelocity D (actualGeo D S Z φ p g) γ lam y) (fun r=>K*r^(-(7/4):ℝ)))
    {z : ℂ} (hz : z∈Ω) :
    Tendsto (fun r : ℝ=>(r:ℂ)^2*y z r 1-2*z*(r:ℂ)*terminal (angularTrace y) z) atTop (𝓝 (terminal (momentumCut D S y) z)) := by
  let σ:=fun r : ℝ=>S r/r^2;let t:=terminal (momentumCut D S y) z;let v:=terminal (angularTrace y) z
  obtain ⟨ds,ss,sr⟩:=F.inverse_speed_jet
  have dx:Tendsto (fun r=>(D r:ℂ)) atTop (𝓝 (1:ℂ)):=by simpa only [Complex.ofReal_one] using lift_rate ds
  have sx:Tendsto (fun r=>(σ r:ℂ)) atTop (𝓝 (1:ℂ)):=by simpa only [Complex.ofReal_one] using lift_rate ss
  have ex:Tendsto (fun r : ℝ=>(r:ℂ)*((σ r:ℂ)⁻¹-1)) atTop (𝓝 0):=by
    simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_one,Complex.ofReal_zero] using lift_rate sr
  have den:Tendsto (fun r=>(D r:ℂ)*(σ r:ℂ)) atTop (𝓝 1):=by simpa only [one_mul] using dx.mul sx
  have j:=J.has_limit hz
  have j':Tendsto (fun r=>momentumCut D S y r z/((D r:ℂ)*(σ r:ℂ))) atTop (𝓝 t):=by simpa only [Pi.div_def,t,div_one] using j.div den one_ne_zero
  have e':Tendsto (fun r : ℝ=>(r:ℂ)*(angularTrace y r z-v)/(σ r:ℂ)+v*((r:ℂ)*((σ r:ℂ)⁻¹-1))) atTop (𝓝 0):=by
    simpa only [Pi.div_def,v,zero_div,mul_zero,zero_add] using ((N.area_gain hz).div sx one_ne_zero).add (ex.const_mul v)
  apply (show Tendsto (fun r=>momentumCut D S y r z/((D r:ℂ)*(σ r:ℂ))+2*z*((r:ℂ)*(angularTrace y r z-v)/(σ r:ℂ)+v*((r:ℂ)*((σ r:ℂ)⁻¹-1))))
    atTop (𝓝 t) by simpa only [mul_zero,add_zero] using j'.add (e'.const_mul (2*z))).congr'
  filter_upwards [eventually_gt_atTop a,eventually_gt_atTop (0:ℝ)] with r hr rp
  have eq:=dimensional_shift_identity (Complex.ofReal_ne_zero.mpr rp.ne') (Complex.ofReal_ne_zero.mpr (G.lapse r hr).ne')
    (Complex.ofReal_ne_zero.mpr (G.speed r hr).ne') z (y z r 1) (angularTrace y r z) v
  simpa only [momentumCut,σ,angularTrace,v,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,mul_assoc] using eq.symm

#print axioms actual_coordinate_momentum
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
