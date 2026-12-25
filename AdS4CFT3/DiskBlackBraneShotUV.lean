import AdS4CFT3.DiskBlackBraneSlabFlow

/-!
# Uniform ultraviolet control for all subhorizon shooting tips

At fixed q≤q₀<1 the regular charge may grow at most as 1/t along an
axis solution, uniformly in the radial cutoff. This gives the useful
sharper estimate j=O(t), without assuming an anchored conformal
boundary. The square field also yields the exact logarithmic growth
rate of k/t³; this is the candidate physical boundary mass.
-/
noncomputable section
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def chargeCap (Q : ℝ) : ℝ := 3/(2*(1-Q)^2)
def runningMass (A : ℝ→ℝ×ℝ) (x : ℝ) : ℝ := (A x).1/(1-x)^3
def runningRate (t k j : ℝ) : ℝ := 3*(k*t+(1-k)*j*squareNorm t k j)/taper t k

theorem chargeCap_pos {Q : ℝ} (h : Q<1) : 0<chargeCap Q := div_pos (by norm_num)
  (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr h)))

theorem square_norm_bounds {t k j : ℝ} (ht : t∈Ioc (0:ℝ) 1) (hk : k∈Icc (0:ℝ) 1) (hj : j∈Icc (0:ℝ) 1) :
    1≤squareNorm t k j ∧ t*squareNorm t k j≤1 := by
  have G := square_gap_bounds (Ioc_subset_Icc_self ht) hk hj
  have d := (sq_pos_of_pos ht.1).trans_le G.1
  have N := sqrt_pos.mpr (one_div_pos.mpr d)
  have H : (squareNorm t k j)^2=1/squareGap t k j := sq_sqrt (one_div_pos.mpr d).le
  have G1 := G.2.1.trans G.2.2
  have L : 1≤1/squareGap t k j := (le_div_iff₀ d).mpr (by simpa using G1)
  have U : (t*squareNorm t k j)^2≤1 := by rw [mul_pow,H,mul_one_div,div_le_one d]; exact G.1
  exact ⟨by nlinarith [show 0<squareNorm t k j from N],by nlinarith [sq_nonneg (t*squareNorm t k j-1)]⟩

theorem taper_subhorizon {t k Q : ℝ} (ht : t∈Icc (0:ℝ) 1) (hk : 0≤k) (hQ : k≤Q) :
    1-Q≤taper t k := by
  have a : ang t≤1 := by unfold ang; linarith [sq_nonneg t]
  unfold taper; linarith [mul_le_mul_of_nonneg_right a hk]

theorem square_charge_bound {t k j Q : ℝ} (ht : t∈Ioc (0:ℝ) 1) (hk : k∈Icc (0:ℝ) Q)
    (hQ : Q<1) (hj : j∈Icc (0:ℝ) 1) :
    inwardCharge t k j≤chargeCap Q/t^2 := by
  have hkk : k∈Icc (0:ℝ) 1 := ⟨hk.1,hk.2.trans hQ.le⟩
  have g := square_drive_bounds ht hkk hj
  have n := (square_norm_bounds ht hkk hj).1
  have tp := taper_subhorizon (Ioc_subset_Icc_self ht) hk.1 hk.2
  have dp := sub_pos.mpr hQ
  have a : (1-Q)^2≤(taper t k)^2 := pow_le_pow_left₀ dp.le tp 2
  have b : (1-Q)^2≤(taper t k)^2*squareNorm t k j := by
    simpa only [mul_one] using mul_le_mul a n zero_le_one (sq_nonneg _)
  have num : 3*k*(squareDrive t k j)^2≤3 := by
    simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left hkk.2 (by norm_num : (0:ℝ)≤3))
      (pow_le_one₀ g.1 g.2) (sq_nonneg _) (by norm_num : (0:ℝ)≤3*1)
  have ht0 := ht.1
  have n0 := zero_lt_one.trans_le n
  have tp0 := dp.trans_le tp
  unfold inwardCharge chargeCap
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have X := mul_le_mul_of_nonneg_right num (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg (1-Q))) (sq_nonneg t))
  have Y := mul_le_mul_of_nonneg_left b (mul_nonneg (by norm_num : (0:ℝ)≤6) (sq_nonneg t))
  nlinarith only [X,Y]

theorem SlabShot.load_derivative {a q : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a q A) {x : ℝ} (hx : x∈Ioo (0:ℝ) (1-a)) :
    HasDerivAt (fun z=>(A z).1) (rawShot A x).1 x := by
  obtain ⟨K,L⟩ := clipShoot_regular S.floorPositive S.floorLeOne
  let G (s : ℝ) := clipShoot S.floorLeOne (s,A s)
  have cG : Continuous G := Continuous.comp (f:=fun z:ℝ=>(z,A z)) L.continuous (continuous_id.prodMk S.continuous)
  have D := intervalIntegral.integral_hasDerivAt_right (cG.fst.intervalIntegrable 0 x)
    cG.fst.aestronglyMeasurable.stronglyMeasurableAtFilter cG.fst.continuousAt
  rw [←S.original (Ioo_subset_Icc_self hx)]
  apply (D.const_add q).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  exact congrArg Prod.fst (S.flow z (Ioo_subset_Icc_self hz))

theorem SlabShot.charge_tail {a q Q : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a q A) (hq : q≤Q) (hQ : Q<1)
    {x : ℝ} (hx : x∈Icc (0:ℝ) (1-a)) : shotTilt A x≤chargeCap Q*(1-x) := by
  have xp : x<1 := lt_of_le_of_lt hx.2 (by linarith [S.floorPositive])
  have tp := sub_pos.mpr xp
  rcases eq_or_lt_of_le hx.1 with r|pos
  · subst x; simp [shotTilt,S.tip,(chargeCap_pos hQ).le]
  let G (s : ℝ) := clipShoot S.floorLeOne (s,A s)
  obtain ⟨K,L⟩ := clipShoot_regular S.floorPositive S.floorLeOne
  have cG : Continuous G := Continuous.comp (f:=fun z:ℝ=>(z,A z)) L.continuous (continuous_id.prodMk S.continuous)
  have w := weight_pos ⟨pos,xp.le⟩
  have M {z : ℝ} (hz : z∈Icc (0:ℝ) x) : z∈Icc (0:ℝ) (1-a) := ⟨hz.1,hz.2.trans hx.2⟩
  have bound (z : ℝ) (hz : z∈Icc (0:ℝ) x) : axisWeight z*(G z).2≤chargeCap Q/(1-z)^2 := by
    have ss := S.square z (M hz)
    have tz : 1-z∈Ioc (0:ℝ) 1 := ⟨sub_pos.mpr (hz.2.trans_lt xp),by linarith [hz.1]⟩
    have v : (G z).2=inwardCharge (1-z) (A z).1 (shotTilt A z) := congrArg Prod.snd (S.original (M hz))
    rw [v]
    have C := square_charge_bound tz ⟨ss.1,ss.2.1.trans hq⟩ hQ ss.2.2
    have w1 : axisWeight z≤1 := by unfold axisWeight; nlinarith [sq_nonneg (1-z)]
    exact (mul_le_mul_of_nonneg_right w1 (inward_field_sign tz ⟨ss.1,ss.2.1.trans S.tipLoad.2⟩ ss.2.2).2).trans
      (by simpa only [one_mul] using C)
  have cw : Continuous axisWeight := by unfold axisWeight; fun_prop
  have cd : ContinuousOn (fun z:ℝ=>chargeCap Q/(1-z)^2) (Icc 0 x) :=
    continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) (fun z hz=>by change (1-z)^2≠0; exact pow_ne_zero 2 (sub_pos.mpr (hz.2.trans_lt xp)).ne')
  have ic := cd.intervalIntegrable_of_Icc (μ:=volume) pos.le
  have comp := intervalIntegral.integral_mono_on (μ:=volume) pos.le ((cw.mul cG.snd).intervalIntegrable 0 x) ic bound
  have dp (z : ℝ) (hz : z∈uIcc (0:ℝ) x) : HasDerivAt (fun z:ℝ=>chargeCap Q/(1-z)) (chargeCap Q/(1-z)^2) z := by
    rw [uIcc_of_le pos.le] at hz
    apply ((hasDerivAt_const z (chargeCap Q)).fun_div ((hasDerivAt_id' z).const_sub 1) (sub_pos.mpr (hz.2.trans_lt xp)).ne').congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dp ic] at comp
  simp only [sub_zero,div_one] at comp
  have Y := congrArg Prod.snd (S.flow x hx)
  change (A x).2=(∫z in (0:ℝ)..x,axisWeight z*(G z).2)/axisWeight x at Y
  have yy := (eq_div_iff w.ne').mp Y
  dsimp only [Pi.mul_apply] at comp
  rw [←yy] at comp
  have mul := (le_div_iff₀ tp).mp (show (A x).2*axisWeight x+chargeCap Q≤chargeCap Q/(1-x) by linarith)
  have y0 : 0≤(A x).2 := nonneg_of_mul_nonneg_right (S.square x hx).2.2.1 (sq_pos_of_pos tp)
  unfold axisWeight at mul
  have H : (A x).2*(2-x)*(1-x)≤chargeCap Q := by
    apply le_of_mul_le_mul_left (a:=x) _ pos; nlinarith only [mul]
  have tr : 1≤2-x := by linarith
  have H2 : (A x).2*(1-x)≤chargeCap Q := by
    have e := mul_le_mul_of_nonneg_left tr (mul_nonneg y0 tp.le); nlinarith only [H,e]
  unfold shotTilt; nlinarith only [mul_le_mul_of_nonneg_right H2 tp.le]

#print axioms SlabShot.charge_tail
end AdS4CFT3.DiskThermal.BlackBrane
