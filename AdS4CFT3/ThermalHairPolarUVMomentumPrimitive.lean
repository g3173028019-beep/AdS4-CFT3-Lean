import AdS4CFT3.ThermalHairPolarUVLapseSecond
import AdS4CFT3.ThermalHairPolarOrderedMetricNormals

/-!
# Finite longitudinal momentum integration constant, without a UV ansatz

The genuine momentum constraint is (DS J)′=2z D(C+H/2). Subtracting
2zrD(C+H/2) *before* differentiating cancels the undamped source pointwise.
The remaining two terms are integrable by the Einstein lapse gradient
and the improved angular residual. This provides the constant beyond
the fixed rJ→2zm term, including the static case z=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

def terminalMomentum (D S : ℝ→ℝ) (z : ℂ) (w : ℝ→Vec) (r : ℝ) :=
  densityAmplitude D S (fun t=>w t 1) r-2*z*(r:ℂ)*(D r:ℂ)*coordinates w r 2

theorem momentum_terminal_exists {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (Z : ∀r,R<r → 0<qOrbitSlope D S r) {z : ℂ} {w : ℝ→Vec}
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r)
    (K : MomentumConstraints R γ D S (deriv φ) z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3)) :
    Tendsto (terminalMomentum D S z w) atTop (𝓝 (limUnder atTop (terminalMomentum D S z w))) := by
  let y:=coordinates w;let f:=fun r=>remainder g γ lam D S φ z r (y r)
  have B:=true_bounded A F Z W
  have E:=true_metric_force A F Z W
  obtain ⟨c,c1,rc,V,v,cap⟩:=E.tail
  have m:=conformal_source_limit B
  let M:=‖limUnder atTop (fun r=>y r 2)‖+1
  have mp:0≤M:=by dsimp [M];positivity
  let drv:=fun r : ℝ=> -2*z*((r:ℂ)*((deriv D r:ℝ):ℂ)*y r 2+(D r:ℂ)*f r 2)
  have dt (r : ℝ) (e : R<r) : HasDerivAt (terminalMomentum D S z w) (drv r) r:=by
    have yj:HasDerivAt (fun t=>y t 2) ((r:ℂ)⁻¹*f r 2) r:=by
      apply (hasDerivAt_pi.mp (B.velocity r e) 2).congr_deriv;change (r:ℂ)⁻¹*(0+_)=_;rw [zero_add]
    have x:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
    have l:=(((x.const_mul (2*z)).fun_mul (A.lapseSmooth r e).hasDerivAt.ofReal_comp).fun_mul yj)
    apply ((K.time r e).fun_sub l).congr_deriv
    dsimp [drv,y,coordinates,jordan,chart,rescale]
    field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'] <;> ring
  have q:=fast_lapse_gradient A F
  have rlim:∀ᶠ r : ℝ in atTop,‖r^3*deriv D r‖<1:=q.norm.eventually (Iio_mem_nhds (by simp))
  have dlim:∀ᶠ r : ℝ in atTop,‖D r‖<2:=F.lapse.norm.eventually (Iio_mem_nhds (by norm_num))
  have ylim:∀ᶠ r : ℝ in atTop,‖y r 2‖<M:=m.norm.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨b,bH⟩:=eventually_atTop.mp (rlim.and (dlim.and (ylim.and (eventually_ge_atTop c))))
  have cb:c≤b:=(bH b le_rfl).2.2.2
  have bp:=zero_lt_one.trans (c1.trans_le cb)
  let U:=2*‖z‖*(M+2*V)
  have up:0≤U:=by dsimp [U];positivity
  apply (terminal_power bp up (by norm_num : (0:ℝ)<3/4) (fun r e=>dt r (rc.trans_le (cb.trans e))) ?_).1
  intro r br
  obtain ⟨dq,db,yb,cr⟩:=bH r br
  have rp:=bp.trans_le br;have r1:=c1.le.trans cr
  have dsmall:r*‖deriv D r‖≤1/r^(7/4:ℝ):=by
    have dq0:=dq.le
    rw [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos rp] at dq0
    have bound:r*‖deriv D r‖≤1/r^2:=by
      apply (le_div_iff₀ (sq_pos_of_pos rp)).mpr
      calc
        _=r^3*‖deriv D r‖:=by ring
        _≤1:=dq0
    apply bound.trans
    apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos rp _)
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le r1 (by norm_num : (7/4:ℝ)≤2)
  have fbound:= (cap r cr).2.1
  dsimp only [drv]
  simp only [norm_mul,norm_neg,Complex.norm_ofNat]
  calc
    _ ≤ 2*‖z‖*(‖(r:ℂ)*((deriv D r:ℝ):ℂ)*y r 2‖+‖(D r:ℂ)*f r 2‖):=by
      simpa only [Complex.norm_ofNat] using mul_le_mul_of_nonneg_left (norm_add_le ..) (show 0≤2*‖z‖ by positivity)
    _ ≤ 2*‖z‖*((1/r^(7/4:ℝ))*M+2*(V/r^(7/4:ℝ))):=by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
      apply mul_le_mul_of_nonneg_left _ (by positivity);apply add_le_add
      · exact mul_le_mul dsmall yb.le (norm_nonneg _) (by positivity)
      · exact mul_le_mul db.le fbound (norm_nonneg _) (by norm_num)
    _ = U*r^(-1-3/4:ℝ):=by
      rw [show (-1-3/4:ℝ)= -(7/4) by norm_num,Real.rpow_neg rp.le];dsimp [U];ring

theorem second_shift_readout {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (Z : ∀r,R<r → 0<qOrbitSlope D S r) {z : ℂ} {w : ℝ→Vec}
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r)
    (K : MomentumConstraints R γ D S (deriv φ) z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3))
    {m h : ℂ} (M : MetricNormals w z m h) :
    let j:=limUnder atTop (terminalMomentum D S z w)
    Tendsto (fun r : ℝ=>(D r:ℂ)*(S r:ℂ)*w r 1-2*z*(r:ℂ)*m) atTop (𝓝 j) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)^2*w r 1-2*z*(r:ℂ)*m) atTop (𝓝 j) := by
  let y:=coordinates w
  have b:=true_bounded A F Z W;have f:=true_metric_force A F Z W
  have n:=metric_normals b f;have yc:=conformal_source_limit b
  have Y:Tendsto (fun r=>y r 2) atTop (𝓝 m):=by
    have hv:=((all_transients b).vanish (by decide : (0:Fin 5)≠2))
    apply (show Tendsto (fun r=>w r 2+(coordinates w r 0)/2) atTop (𝓝 m) by
      simpa only [zero_div,add_zero] using M.angular.add (hv.div_const 2)).congr'
    filter_upwards with r;dsimp [y,coordinates,jordan,chart,rescale]
  have ym:limUnder atTop (fun r=>y r 2)=m:=tendsto_nhds_unique yc Y
  have mrem:Tendsto (fun r : ℝ=>(r:ℂ)*(y r 2-m)) atTop (𝓝 0):=by simpa only [←ym] using n.2.1
  have d:=FirstJet.ofReal F.lapse F.lapseFast
  have Tr:=momentum_terminal_exists A F Z W K
  have D0:Tendsto (fun r : ℝ=>(D r:ℂ)*(S r:ℂ)*w r 1-2*z*(r:ℂ)*m) atTop (𝓝 (limUnder atTop (terminalMomentum D S z w))):=by
    apply (show Tendsto (fun r : ℝ=>terminalMomentum D S z w r+2*z*(((r:ℂ)*((D r:ℂ)-1))*y r 2+(r:ℂ)*(y r 2-m))) atTop
      (𝓝 (limUnder atTop (terminalMomentum D S z w))) by
      simpa only [Complex.ofReal_one,Complex.ofReal_zero,zero_mul,zero_add,mul_zero,add_zero] using
        Tr.add (((d.rate.mul Y).add mrem).const_mul (2*z))).congr'
    filter_upwards with r;dsimp [terminalMomentum,densityAmplitude,y];ring
  refine ⟨D0,?_⟩
  apply (show Tendsto (fun r : ℝ=> ((D r:ℂ)*(S r:ℂ)*w r 1-2*z*(r:ℂ)*m)-
    ((r:ℂ)*(normRed D S r-1))*((r:ℂ)*w r 1)) atTop (𝓝 (limUnder atTop (terminalMomentum D S z w))) by
    simpa only [zero_mul,sub_zero] using D0.sub ((redshift_first F).1.rate.mul M.mixed)).congr'
  filter_upwards [eventually_gt_atTop R] with r e
  dsimp [normRed];field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'] <;> ring

#print axioms momentum_terminal_exists
#print axioms second_shift_readout
end AdS4CFT3.Scalar.Thermal.Polar.UV
