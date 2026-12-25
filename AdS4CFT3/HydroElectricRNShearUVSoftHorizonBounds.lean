import AdS4CFT3.HydroElectricRNShearUVSoftCut
/-!
# The soft-horizon dual bound and the cost of closing a true wave

The true static flux can calibrate every compact interior interval.
Arbitrary trial paths have a fixed amplitude bound and a positive
remaining horizon action, so their lower bound remains valid as the
inner regulator tends to the tip even when the physical slope diverges.
The complementary primal trial closes the actual wave with a linear
cap; its cost is bounded by a constant times the squared tip amplitude.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

theorem interior_lower {a k δ E:ℝ} (hot:a<3) (kp:0<k) (dp:0<δ) (dh:δ<1)
    (S:InteriorStationary a k δ) (mem:E∈atSource a k δ 1): -S.p δ≤E:=by
  obtain ⟨v,w,e,g,t,A,B,C,rfl⟩:=mem
  let T:Chain a k δ 1 1 0 (e+g+t):=(A.glue B).glue C
  obtain ⟨M,mpos,K⟩:=T.uniform_cuts
  let err:=fun u=>2*|S.p u| *M+|S.p u*S.y u|
  have Z:Tendsto err (𝓝[<]1) (𝓝 0):=by
    have J:=(((S.ptip.abs.const_mul 2).mul_const M).add (S.ptip.mul S.ytip).abs)
    simpa only [abs_zero,mul_zero,zero_mul,add_zero] using J
  have B:∀ᶠ u in 𝓝[<](1:ℝ),-S.p δ-err u≤e+g+t:=by
    filter_upwards [Ioo_mem_nhdsLT dh] with u hu
    obtain ⟨y,F,H,yM,P,L,N⟩:=K u ⟨hu.1.le,hu.2.le⟩
    have inc:Icc δ u⊆Ico δ 1:=fun _ h=>⟨h.1,h.2.trans_lt hu.2⟩
    have Q:ContinuousOn (costate a k S.p S.q) (Icc δ u):=by
      apply (((S.cp.mul S.cd).add (S.cq.mul S.cy)).mono inc).congr
      exact fun z h=>(interior_costs hot kp dp S (inc h)).2
    let C:Calibration a k δ u:=⟨S.p,S.q,S.cp.mono inc,S.cq.mono inc,
      fun z hz=>S.dp z ⟨hz.1,hz.2.trans hu.2⟩,
      fun z hz=>⟨Tensor.black_positive hot ⟨(dp.trans hz.1).le,hz.2.trans hu.2⟩,dp.trans hz.1⟩,Q⟩
    have l:=calibration_on_chain kp C P (le_refl _) (le_refl _)
    change 2*(S.p u*y-S.p δ*1)-(∫z in δ..u,costate a k S.p S.q z)≤F at l
    rw [(inner_pairing hot kp dp S hu.1.le hu.2).2] at l
    have hp:=L.positive (fun z h=>(Tensor.black_positive hot ⟨(dp.trans (hu.1.trans h.1)).le,h.2⟩).le)
    have m:|S.p u*y|≤|S.p u| *M:=by rw [abs_mul];exact mul_le_mul_of_nonneg_left yM (abs_nonneg _)
    have aa:=neg_abs_le (S.p u*y);have bb:=le_abs_self (S.p u*S.y u)
    dsimp [err];linarith only [l,hp,m,aa,bb,N]
  have H:=(tendsto_const_nhds (x:=-S.p δ)).sub Z;rw [sub_zero] at H
  exact le_of_tendsto H B

def tipRegularizer (a z:ℝ):ℝ:=1+z+z^2-a*z^3
def tipY (u v z:ℝ):ℝ:=v*(1-z)/(1-u)
def tipD (u v _z:ℝ):ℝ:= -v/(1-u)
def smoothTipEnergy (a k u v z:ℝ):ℝ:=
  (v/(1-u))^2*(1-z)/z^2*(tipRegularizer a z+k^2/tipRegularizer a z)
def capConstant (a k:ℝ):ℝ:=4*(3+8*k^2/(3-a))

theorem tip_weights {a z:ℝ} (an:0≤a) (hot:a<3) (hz:z∈Icc c 1):
    0<tipRegularizer a z ∧ tipRegularizer a z≤3 ∧
    1/tipRegularizer a z≤8/(3-a) ∧ 1/z^2≤4:=by
  have zn:0<z:=(show 0<c by norm_num [c]).trans_le hz.1
  have q₁:=mul_nonneg (sub_nonneg.mpr hz.2) (show 0≤1+2*z+3*z^2 by positivity)
  have q₂:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0≤c by norm_num [c]) hz.1 3) (sub_pos.mpr hot).le
  have q₃:=mul_nonneg an (pow_nonneg zn.le 3)
  have R:(3-a)/8≤tipRegularizer a z:=by unfold tipRegularizer;norm_num only [c] at q₂;nlinarith only [q₁,q₂]
  have tp:0<tipRegularizer a z:=(div_pos (sub_pos.mpr hot) (by norm_num:(0:ℝ)<8)).trans_le R
  refine ⟨tp,?_,?_,?_⟩
  · unfold tipRegularizer;have z2:=pow_le_pow_left₀ zn.le hz.2 2
    norm_num only [one_pow] at z2;linarith only [q₃,z2,hz.2]
  · exact (div_le_div_iff₀ tp (sub_pos.mpr hot)).mpr (by linarith only [R])
  · apply (div_le_iff₀ (sq_pos_of_pos zn)).mpr
    have p:=pow_le_pow_left₀ (show 0≤c by norm_num [c]) hz.1 2
    norm_num only [c] at p;nlinarith only [p]

theorem exact_tip_cost {a k u v z:ℝ} (an:0≤a) (hot:a<3) (cu:c≤u) (uh:u<1) (h:z∈Icc u 1):
    density a k (tipY u v) (tipD u v) z=smoothTipEnergy a k u v z:=by
  rcases h.2.lt_or_eq with lt|rfl
  · have t:tipRegularizer a z≠0:=(tip_weights an hot ⟨cu.trans h.1,h.2⟩).1.ne'
    have zz:z≠0:=((show 0<c by norm_num [c]).trans_le (cu.trans h.1)).ne'
    have f:Tensor.black a z=(1-z)*tipRegularizer a z:=by unfold Tensor.black tipRegularizer;ring
    unfold density energy tipY tipD smoothTipEnergy
    rw [f];field_simp [t,zz,(sub_pos.mpr lt).ne',(sub_pos.mpr uh).ne'] <;>ring
  · simp [density,energy,tipY,tipD,smoothTipEnergy,Tensor.black]

theorem tip_trial_bound {a k u v:ℝ} (an:0≤a) (hot:a<3) (cu:c≤u) (uh:u<1):
    ∃E,Chain a k u v 1 0 E ∧ E≤capConstant a k*v^2:=by
  have zn (z:ℝ) (h:z∈Icc u 1):0<z:=(show 0<c by norm_num [c]).trans_le (cu.trans h.1)
  have t:Continuous (tipRegularizer a):=by unfold tipRegularizer;fun_prop
  have ct:ContinuousOn (smoothTipEnergy a k u v) (Icc u 1):=by
    have A:Continuous (fun z:ℝ=>(v/(1-u))^2*(1-z)):=by fun_prop
    exact (A.continuousOn.div (continuousOn_id.pow 2) (fun z h=>pow_ne_zero 2 (zn z h).ne')).mul
      (t.continuousOn.add (continuousOn_const.div t.continuousOn (fun z h=>(tip_weights an hot ⟨cu.trans h.1,h.2⟩).1.ne')))
  have de:ContinuousOn (density a k (tipY u v) (tipD u v)) (Icc u 1):=ct.congr (fun z h=>exact_tip_cost an hot cu uh h)
  let y:=tipY u v;let d:=tipD u v
  have sl (z:ℝ):HasDerivAt y (d z) z:=by
    apply ((((hasDerivAt_id' z).const_sub 1).const_mul v).div_const (1-u)).congr_deriv
    unfold d tipD;ring
  let p:Piece a k u 1:=⟨y,d,fun z _=>(sl z).continuousAt.continuousWithinAt,continuousOn_const,
    fun z _=>sl z,de.intervalIntegrable_of_Icc uh.le⟩
  have path:=Chain.single uh.le p
  change Chain a k u (tipY u v u) 1 (tipY u v 1) (∫x in u..1,density a k (tipY u v) (tipD u v) x) at path
  have l:tipY u v u=v:=by unfold tipY;field_simp [(sub_pos.mpr uh).ne']
  rw [l,show tipY u v 1=0 by simp [tipY] ] at path
  let K:=capConstant a k*v^2/(1-u)
  have bound (z:ℝ) (h:z∈Icc u 1):density a k (tipY u v) (tipD u v) z≤K:=by
    rw [exact_tip_cost an hot cu uh h]
    have W:=tip_weights an hot ⟨cu.trans h.1,h.2⟩
    have z0:=zn z h;have un:=sub_pos.mpr uh;have nn:=sub_nonneg.mpr h.2
    have e:k^2/tipRegularizer a z≤k^2*(8/(3-a)):=by
      rw [div_eq_mul_one_div];exact mul_le_mul_of_nonneg_left W.2.2.1 (sq_nonneg k)
    have g:tipRegularizer a z+k^2/tipRegularizer a z≤3+k^2*(8/(3-a)):=add_le_add W.2.1 e
    calc smoothTipEnergy a k u v z=(v/(1-u))^2*((1-z)*(1/z^2))*(tipRegularizer a z+k^2/tipRegularizer a z):=by unfold smoothTipEnergy;ring
         _≤(v/(1-u))^2*((1-u)*4)*(3+k^2*(8/(3-a))):=by
           have X:=mul_le_mul (sub_le_sub_left h.1 1) W.2.2.2 (by positivity) un.le
           exact mul_le_mul (mul_le_mul_of_nonneg_left X (sq_nonneg _)) g
             (add_nonneg W.1.le (div_nonneg (sq_nonneg k) W.1.le)) (by positivity)
         _=K:=by unfold K capConstant;field_simp [un.ne',(sub_pos.mpr hot).ne'] <;>ring
  have H:=intervalIntegral.integral_mono_on uh.le (de.intervalIntegrable_of_Icc (μ:=volume) uh.le)
    (intervalIntegrable_const (c:=K)) bound
  rw [intervalIntegral.integral_const,smul_eq_mul] at H
  exact ⟨_,path,H.trans_eq (by unfold K;field_simp [(sub_pos.mpr uh).ne'])⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
