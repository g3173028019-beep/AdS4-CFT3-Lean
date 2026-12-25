import AdS4CFT3.TwistedSpiralRow
/-! # Two-species first-order finite-arm expansion at an interior quantile
The exponentially distant ends are negligible even after removing the √N
rescaling. The opposite spiral rotations are kept exact. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Filter Set
open scoped Topology
def armCount (left:Bool)(N i:ℕ):ℕ:=if left then i else neighbours N i
def armK (left:Bool):ℝ:=if left then -(Real.pi/2) else Real.pi/2
def residue (θ:ℝ):ℂ:=2*(unitLi θ-unitLi (θ+Real.pi))
def armCorr (p left:Bool)(N i:ℕ):ℝ:=
  (arm (twoSpecies (pickLog p)) left N i+scaleN N/2*twoSpecies (pickLog p) (center N i) 0+
    pickPart p (residue (center N i)/slope symSpacing (armK left*scaleN N)))/scaleN N
private theorem fraction {t:ℝ}(ht:t∈Ioo 0 1)(left:Bool):
    Tendsto (fun N=>scaleN N*scaleN N*(armCount left N (bin N t):ℝ)) atTop (𝓝 (if left then t else 1-t)):=by
  have hi:t∈Ico 0 1:=⟨ht.1.le,ht.2⟩
  cases left
  · have h:=((tendsto_const_nhds (x:=(1:ℝ))).sub (origin_limit hi)).sub
        ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    simp only [sub_zero] at h
    exact h.congr' ((eventually_gt_atTop (0:ℕ)).mono fun N hN=>(scaled_width hN (bin_bounds hN hi).1).symm)
  · apply (origin_limit hi).congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    change (bin N t:ℝ)/N=(Real.sqrt N)⁻¹*(Real.sqrt N)⁻¹*(bin N t:ℝ)
    rw [←mul_inv,←sq,Real.sq_sqrt (Nat.cast_nonneg _)];ring
theorem arm_tail {t D:ℝ}(ht:t∈Ioo 0 1)(hD:0<D)(left:Bool):
    Tendsto (fun N=>Real.exp (-D*((armCount left N (bin N t):ℝ)*scaleN N))/scaleN N) atTop (𝓝 0):=by
  let c:ℝ:=(if left then t else 1-t)/2
  have hc:0<c:=by cases left <;>simp only [c,if_false,if_true,Bool.false_eq_true] <;>linarith [ht.1,ht.2]
  have hs:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hv:Tendsto (fun N:ℕ=>(D*c)*Real.sqrt N) atTop atTop:=hs.const_mul_atTop (mul_pos hD hc)
  have he:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hv
  have hzero:Tendsto (fun N:ℕ=>Real.sqrt N*Real.exp (-D*(c*Real.sqrt N))) atTop (𝓝 0):=by
    have H:=he.div_const (D*c);simp only [zero_div,Function.comp_def,pow_one] at H
    exact H.congr (fun N=>by rw [show -D*(c*Real.sqrt N) = -(D*c*Real.sqrt N) by ring];field_simp)
  apply squeeze_zero' _ _ hzero
  · exact Eventually.of_forall (fun N=>div_nonneg (Real.exp_pos _).le (by unfold scaleN;positivity))
  · have hf:=fraction ht left
    have hv':c<(if left then t else 1-t):=by dsimp only [c] at hc ⊢;linarith
    filter_upwards [hf.eventually (Ioi_mem_nhds hv'),eventually_gt_atTop (0:ℕ)] with N hfrac hN
    have hsN:0<Real.sqrt (N:ℝ):=by positivity
    change c<scaleN N*scaleN N*(armCount left N (bin N t):ℝ) at hfrac
    have e:c*Real.sqrt N≤(armCount left N (bin N t):ℝ)*scaleN N:=by
      have H:=mul_le_mul_of_nonneg_right hfrac.le hsN.le
      unfold scaleN at *;convert H using 1;field_simp
    change Real.exp (-D*((armCount left N (bin N t):ℝ)*scaleN N))/(Real.sqrt N)⁻¹≤_
    rw [div_inv_eq_mul,mul_comm];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left e (neg_nonpos.mpr hD.le))) hsN.le
private theorem cos_open {θ:ℝ}(H:θ∈Ioo 0 (2*Real.pi)):Real.cos θ<1:=by
  have hs:=Real.sin_pos_of_pos_of_lt_pi (x:=θ/2) (by linarith [H.1]) (by linarith [H.2])
  have he:=Real.cos_two_mul (θ/2);rw [show 2*(θ/2)=θ by ring] at he
  nlinarith [Real.sin_sq_add_cos_sq (θ/2),sq_pos_of_pos hs]
private theorem part_residue (p:Bool)(s:ℝ)(v:ℂ):
    pickPart p (residue s/v)=2*(pickPart p (unitLi s/v)-pickPart p (unitLi (s+Real.pi)/v)):=by
  rw [show residue s/v=(2:ℝ) • (unitLi s/v-unitLi (s+Real.pi)/v) by unfold residue;rw [Complex.real_smul];push_cast;ring,map_smul,map_sub,smul_eq_mul]
theorem arm_corrected {t:ℝ}(ht:t∈Ioo 0 1)(p left:Bool):
    Tendsto (fun N=>armCorr p left N (bin N t)) atTop (𝓝 0):=by
  have hD:0<symSpacing:=by unfold symSpacing;positivity
  let M:=fun N=>armCount left N (bin N t)
  let Ψ:=fun N=>center N (bin N t)
  have hm:Tendsto (fun N=>(M N:ℝ)*scaleN N) atTop atTop:=by simpa only [M,armCount,mul_comm (scaleN _)] using arm_width ht left
  have B (a:ℝ)(ha:Real.cos (Real.pi*t+a)<1):Tendsto (fun N=>(shiftedArm (pickLog p) left a N (bin N t)+
      scaleN N/2*pickLog p (Ψ N+a) 0+pickPart p (unitLi (Ψ N+a)/slope symSpacing (armK left*scaleN N)))/scaleN N)
      atTop (𝓝 0):=by
    exact first_row p hD ha ((center_limit ⟨ht.1.le,ht.2⟩).add_const a) scaleN_limit hm (arm_tail ht hD left)
  have hs:0<Real.pi*t:=mul_pos Real.pi_pos ht.1
  have hu:Real.pi*t<Real.pi:=by simpa using mul_lt_mul_of_pos_left ht.2 Real.pi_pos
  have H:=((B 0 (cos_open ⟨by linarith,by linarith [Real.pi_pos]⟩)).sub (B Real.pi
    (cos_open ⟨by linarith [Real.pi_pos],by linarith⟩))).const_mul 2
  simp only [sub_zero,mul_zero,add_zero] at H
  exact H.congr (fun N=>by unfold armCorr;rw [arm_two,part_residue];unfold twoSpecies;dsimp only [Ψ];ring)
theorem residue_re {s:ℝ}(hs:s∈Icc 0 Real.pi):(residue s).re=Real.pi^2/2-Real.pi*s:=by
  have A:=unitLi_re (show s∈Icc 0 (2*Real.pi) from ⟨hs.1,by linarith [hs.2,Real.pi_pos]⟩)
  have B:=unitLi_re (show s+Real.pi∈Icc 0 (2*Real.pi) from ⟨by linarith [hs.1,Real.pi_pos],by linarith [hs.2]⟩)
  unfold residue;rw [Complex.mul_re,Complex.sub_re,A,B];simp only [Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero];unfold gp;ring
#print axioms arm_corrected
#print axioms residue_re
end AdS4CFT3.Twisted.RadialBethe
