import AdS4CFT3.DiskBlackBraneShooting

/-!
# A desingularized momentum chart at the axis

Write the canonical momentum as P=(1−t²)Y. The inverse slope and
forcing divided by (1−t²) are smooth functions of (t,u,Y) at a smooth
cap t=1, Y=0, at every prescribed strictly exterior cap height. The
remaining simple axis factor is retained in divergence form; dividing
the differential equation by it would give a singular initial value
problem.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def axisGap (t k Y : ℝ) : ℝ := taper t k-(1-k)*ang t*(t^2*Y)^2
def axisNorm (t k Y : ℝ) : ℝ := sqrt (1/axisGap t k Y)
def axisVelocity (t k Y : ℝ) : ℝ :=
  ((1-k)*t^2*Y*axisNorm t k Y-t*k)/taper t k
def axisSource (t k Y : ℝ) : ℝ :=
  3*k*(1+t*axisVelocity t k Y)^2/(2*t^2*(1-k)^2*axisNorm t k Y)

theorem axis_margin {t k Y : ℝ} (hk : k<1) :
    margin t k (ang t*Y) = ang t/(1-k)*axisGap t k Y := by
  unfold margin coeffA axisGap; field_simp [(sub_pos.mpr hk).ne'] <;> ring

theorem axis_norm_dual {t k Y : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) (d : 0<axisGap t k Y) :
    sqrt (dualGram t k (ang t*Y)) = axisNorm t k Y := by
  unfold dualGram axisNorm
  rw [axis_margin hk]
  congr 1
  field_simp [(ang_pos ht).ne',(sub_pos.mpr hk).ne',d.ne']

theorem axis_velocity_chart {t k Y : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) (d : 0<axisGap t k Y) :
    velocity t k (ang t*Y)=axisVelocity t k Y := by
  unfold velocity axisVelocity
  rw [axis_norm_dual ht hk d]
  unfold coeffA coeffB
  field_simp [(ang_pos ht).ne',(sub_pos.mpr hk).ne',(taper_pos ht hk).ne'] <;> ring

theorem axis_momentum_chart {t k Y : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) (d : 0<axisGap t k Y) :
    momentum t k (axisVelocity t k Y)=ang t*Y := by
  rw [←axis_velocity_chart ht hk d]
  apply momentum_velocity ht hk
  rw [axis_margin hk]
  exact mul_pos (div_pos (ang_pos ht) (sub_pos.mpr hk)) d

theorem axis_force_chart {t k Y : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) (d : 0<axisGap t k Y) :
    force t k (axisVelocity t k Y)=ang t*axisSource t k Y := by
  have M : 0<margin t k (ang t*Y) := by
    rw [axis_margin hk]; exact mul_pos (div_pos (ang_pos ht) (sub_pos.mpr hk)) d
  have G : sqrt (gram t k (axisVelocity t k Y)) = axisNorm t k Y := by
    rw [←axis_velocity_chart ht hk d,gram_velocity ht hk M,axis_norm_dual ht hk d]
  unfold force axisSource
  rw [G]; ring

theorem axis_velocity_value (k : ℝ) : axisVelocity 1 k 0= -k := by simp [axisVelocity,taper,ang]

theorem axis_source_value {k : ℝ} (h : k<1) : axisSource 1 k 0=3*k/2 := by
  rw [axisSource,axis_velocity_value]
  simp only [axisNorm,axisGap,taper,ang,one_pow,sub_self,zero_mul,mul_zero,sub_zero,one_div_one,
    sqrt_one,one_mul,mul_one]
  field_simp [(sub_pos.mpr h).ne'] <;> ring

/-- The independent coordinate is inward distance from the cap, x=1−t.
Its second component is the source for the weighted momentum derivative. -/
def axisField (m : ℝ) (s : Phase) : ℝ×ℝ :=
  let t := 1-s.1
  let k := load m t s.2.1
  (-axisVelocity t k s.2.2,-axisSource t k s.2.2)

theorem axisField_value {m U : ℝ} (h : load m 1 U<1) :
    axisField m (0,U,0)=(load m 1 U,-3*load m 1 U/2) := by
  simp only [axisField,sub_zero,axis_velocity_value,axis_source_value h,neg_neg]
  congr 1; ring

theorem axisField_regular {m U : ℝ} (h : load m 1 U<1) :
    ContDiffAt ℝ 1 (axisField m) (0,U,0) := by
  let x : Phase := (0,U,0)
  let T (s : Phase) := 1-s.1
  let K (s : Phase) := load m (T s) s.2.1
  let A (s : Phase) := ang (T s)
  let B (s : Phase) := taper (T s) (K s)
  let D (s : Phase) := axisGap (T s) (K s) s.2.2
  let N (s : Phase) := axisNorm (T s) (K s) s.2.2
  let V (s : Phase) := axisVelocity (T s) (K s) s.2.2
  have T' : ContDiffAt ℝ 1 T x := by unfold T; fun_prop
  have K' : ContDiffAt ℝ 1 K x := by unfold K load; fun_prop
  have A' : ContDiffAt ℝ 1 A x := by unfold A ang; fun_prop
  have B' : ContDiffAt ℝ 1 B x := contDiffAt_const.sub (A'.mul K')
  have Y' : ContDiffAt ℝ 1 (fun s : Phase=>s.2.2) x := by fun_prop
  have one : ContDiffAt ℝ 1 (fun _ : Phase=>(1:ℝ)) x := contDiffAt_const
  have two : ContDiffAt ℝ 1 (fun _ : Phase=>(2:ℝ)) x := contDiffAt_const
  have three : ContDiffAt ℝ 1 (fun _ : Phase=>(3:ℝ)) x := contDiffAt_const
  have D' : ContDiffAt ℝ 1 D x := B'.sub (((one.sub K').mul A').mul (((T'.pow 2).mul Y').pow 2))
  have den : D x=1 := by simp [D,x,T,K,axisGap,taper,ang]
  have Nx : N x=1 := by change sqrt (1/D x)=1; rw [den]; norm_num
  have N' : ContDiffAt ℝ 1 N x := (one.div D' (by rw [den]; norm_num)).sqrt (by change (1:ℝ)/D x≠0; rw [den]; norm_num)
  have V' : ContDiffAt ℝ 1 V x := (((((one.sub K').mul (T'.pow 2)).mul Y').mul N').sub (T'.mul K')).div B'
    (by simp [B,x,T,K,taper,ang])
  have source' : ContDiffAt ℝ 1 (fun s:Phase=>axisSource (T s) (K s) s.2.2) x :=
    ((three.mul K').mul ((one.add (T'.mul V')).pow 2)).div
      (((two.mul (T'.pow 2)).mul ((one.sub K').pow 2)).mul N') (by
        change 2*(T x)^2*(1-K x)^2*N x≠0
        have t : T x=1 := by simp [T,x]
        have k : K x=load m 1 U := by simp [K,T,x]
        rw [t,k,Nx]; exact (by positivity : 0<2*(1:ℝ)^2*(1-load m 1 U)^2*1).ne')
  exact V'.neg.prodMk source'.neg

#print axioms axis_momentum_chart
#print axioms axis_force_chart
#print axioms axisField_regular
end AdS4CFT3.DiskThermal.BlackBrane
