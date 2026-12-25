import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticBVP
/-!
# Sharp extremal static IR ordinary-derivative threshold

The plus root has an actual low-momentum decaying IR power
below one precisely for 0<K<24 in the project's dimensionless
radial momentum convention. The minus root exceeds one for
every positive K. A nonzero normalized plus-root source in
that interval therefore cannot be extended as C¹ by imposing
an ordinary finite horizon derivative. The correct physical
static class is the decaying field and momentum class proved
in the preceding BVP.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ExtremeOuter

lemma ext_plus_root_momentum_threshold {K:ℝ} (K0:0<K):
    K<rootP 3 K ↔ K<24:=by
  let c:=rootP 3 K
  have eq:= (roots (by norm_num:0≤(3:ℝ)) K0.le).1
  have c12:12≤c:=by
    have C: c0 3≤rootP 3 K:=(roots_order (by norm_num:0≤(3:ℝ)) K0.le).2.1
    norm_num [c0] at C
    exact C
  have P:0<K+c-12:=by linarith
  have E:(K-c)*(K+c-12)=K*(K-24):=by
    unfold rootEq c0 at eq
    change rootP 3 K^2-(3*(1+3))*rootP 3 K-4*3*K=0 at eq
    dsimp [c]
    linear_combination (norm:=ring) -eq
  change K<c ↔ K<24
  constructor
  · intro T
    have A:K*(K-24)<0:=E ▸ mul_neg_of_neg_of_pos (sub_neg.mpr T) P
    exact sub_neg.mp (neg_of_mul_neg_right A K0.le)
  · intro T
    have A:(K-c)*(K+c-12)<0:=E.symm ▸ mul_neg_of_pos_of_neg K0 (sub_neg.mpr T)
    exact sub_neg.mp (neg_of_mul_neg_left A P.le)

theorem ext_plus_static_exponent_lt_one {K:ℝ} (K0:0<K):
    lp K<1 ↔ K<24:=by
  have L:=lp_pos K0
  have mass:=lp_mass K0
  have e:V 3 K (rootP 3 K) 1<12 ↔ lp K<1:=by
    rw [mass]
    constructor
    · intro h
      by_contra n
      have d:0≤lp K-1:=sub_nonneg.mpr (le_of_not_gt n)
      nlinarith [mul_nonneg d (show 0≤lp K+2 by linarith)]
    · intro h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0<lp K+2 by linarith)]
  rw [←e,←ext_plus_root_momentum_threshold K0]
  unfold V
  norm_num

theorem ext_minus_static_exponent_gt_one {K:ℝ} (K0:0<K):1<lm K:=by
  have m:=lm_mass K0
  have R:rootM 3 K≤0:=(roots_order (by norm_num:0≤(3:ℝ)) K0.le).1
  have L:=lm_pos K0
  have h:12<V 3 K (rootM 3 K) 1:=by unfold V;norm_num;linarith
  rw [m] at h
  by_contra n
  have p:0≤1-lm K:=sub_nonneg.mpr (le_of_not_gt n)
  nlinarith [mul_nonneg p (show 0≤lm K+2 by linarith)]

/-- If the actual nonzero leading static IR amplitude has
power 0<l<1, an ordinary finite left derivative at u=1 is
impossible after filling the field by zero there. -/
theorem static_sublinear_no_horizon_derivative {Y:ℝ→ℂ} {l:ℝ} {C:ℂ}
    (l0:0<l) (l1:l<1) (C0:C≠0) (Y1:Y 1=0)
    (L:Tendsto (fun u=>Y u/((1-u)^l:ℝ)) (𝓝[<](1:ℝ)) (𝓝 C)):
    ∀d:ℂ,¬HasDerivWithinAt Y d (Iic 1) 1:=by
  intro d D
  have Q: Tendsto (fun u=>Y u/(1-(u:ℂ))) (𝓝[<](1:ℝ)) (𝓝 (-d)):=by
    have T:=(hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Iio : (1:ℝ)∉Iio 1)).mp
      (D.mono Iio_subset_Iic_self)
    apply T.neg.congr'
    filter_upwards [self_mem_nhdsWithin] with u U
    simp [slope,Y1,Complex.real_smul,sub_eq_add_neg,div_eq_mul_inv]
    rw [show (u:ℂ)+(-1)= -(1+(-(u:ℂ))) by ring,inv_neg]
    ring
  have Z:Tendsto (fun x:ℝ=>x^(1-l)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have Z0:ContinuousAt (fun x:ℝ=>x^(1-l)) 0:=Real.continuousAt_rpow_const 0 (1-l) (Or.inr (sub_nonneg.mpr l1.le))
    simpa only [Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt l1))] using
      Z0.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have T:Tendsto (fun u=>((1-u)^(1-l):ℝ)) (𝓝[<](1:ℝ)) (𝓝 0):=Z.comp distance_tip
  have P:Tendsto (fun u:ℝ=>(((1-u)^(1-l):ℝ):ℂ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
    have C0':ContinuousAt (fun x:ℝ=>(x:ℂ)) 0:=Complex.continuous_ofReal.continuousAt
    have P0:=C0'.tendsto.comp T
    rw [ofReal_zero] at P0
    apply P0.congr'
    filter_upwards [] with u
    rfl
  have H:Tendsto (fun u=>Y u/((1-u)^l:ℝ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
    have R:=Q.mul P
    simp only [mul_zero] at R
    apply R.congr'
    filter_upwards [self_mem_nhdsWithin] with u U
    have p:0<1-u:=sub_pos.mpr U
    have E:(((1-u)^l:ℝ):ℂ)*(((1-u)^(1-l):ℝ):ℂ)=1-(u:ℂ):=by
      rw [←Complex.ofReal_mul,←Real.rpow_add p,show l+(1-l)=1 by ring,Real.rpow_one]
      push_cast
      ring
    have N:1-(u:ℂ)≠0:=by exact_mod_cast p.ne'
    have M:(((1-u)^l:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (Real.rpow_pos_of_pos p _).ne'
    field_simp [N,M]
    linear_combination (norm:=ring) Y u*E
  exact C0 (tendsto_nhds_unique L H)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
