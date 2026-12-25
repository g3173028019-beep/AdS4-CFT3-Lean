import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusBanachTip
/-!
# Full radial Banach-valued actual analytic axial chart

Extend each of the local series and exterior path continuously
by clamping its radial argument, and subtract the exterior
matching value. These are continuous linear operations on the
actual paths, so the resulting function is holomorphic in the
continuous full radial norm. It agrees with the original
piecewise physical Y,D at every admissible frequency because the
exact exterior trajectory starts at precisely the local end.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer

def tipClamp (r:ℝ):FullRadial:=
  ⟨fun u=>((min (1-(u:ℝ)) r:ℝ):ℂ),
    Complex.continuous_ofReal.comp ((continuous_const.sub continuous_subtype_val).min continuous_const)⟩

lemma tip_clamp_bound {a K c r:ℝ} (R0:0<r) (R:r≤frobRadius a K c) (u:Icc (0:ℝ) 1):
    ‖tipClamp r u‖≤frobRadius a K c:=by
  unfold tipClamp
  change ‖((min (1-(u:ℝ)) r:ℝ):ℂ)‖≤_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_min (by linarith [u.2.2]) R0.le)]
  exact (min_le_right _ _).trans R

def exteriorClamp {r:ℝ} (R:r≤1):C(Icc (0:ℝ) 1,Icc r (1:ℝ)):=
  ⟨fun u=>projIcc r 1 R (1-(u:ℝ)),
    continuous_projIcc.comp (continuous_const.sub continuous_subtype_val)⟩

def exteriorSlot {r:ℝ} (R:r≤1) (i:Fin 5):Traj r 1→L[ℂ]FullRadial:=
  (ContinuousLinearMap.compLeftContinuous ℂ (Icc (0:ℝ) 1) (ContinuousLinearMap.proj i)).comp
    (ContinuousMap.compCLM ℂ (Fin 5→ℂ) (exteriorClamp R))

def exteriorOrigin {r:ℝ} (R:r≤1) (i:Fin 5):Traj r 1→L[ℂ]FullRadial:=
  (ContinuousLinearMap.const ℂ (Icc (0:ℝ) 1)).comp
    ((ContinuousLinearMap.proj i).comp
      (ContinuousMap.evalCLM ℂ ⟨r,⟨le_rfl,R⟩⟩))

lemma exterior_slot_at {r:ℝ} (R:r≤1) (i:Fin 5) (w:Traj r 1) (u:Icc (0:ℝ) 1):
    exteriorSlot R i w u=extRad R w (1-(u:ℝ)) i:=rfl
lemma exterior_origin_at {r:ℝ} (R:r≤1) (i:Fin 5) (w:Traj r 1) (u:Icc (0:ℝ) 1):
    exteriorOrigin R i w u=extRad R w r i:=by
  change w ⟨r,⟨le_rfl,R⟩⟩ i=_
  rw [extRad_at _ ⟨le_rfl,R⟩]

lemma ext_rad_clamped_left {r:ℝ} (R:r≤1) (w:Traj r 1) {x:ℝ} (X:x≤r):
    extRad R w x=extRad R w r:=by
  unfold extRad
  rw [projIcc_of_le_left _ X,projIcc_of_le_left _ le_rfl]

namespace CrossingChart
variable {a:ℝ} {ha:0≤a} {hot:a<3}

def banachY (A:CrossingChart a ha hot) (K c:ℝ) (s:ℂ):FullRadial:=
  banachFrobField a K c (tipClamp A.r) s+
    exteriorSlot A.rlt.le 0 (A.traj (K,c,s))-exteriorOrigin A.rlt.le 0 (A.traj (K,c,s))
def banachD (A:CrossingChart a ha hot) (K c:ℝ) (s:ℂ):FullRadial:=
  -(banachFrobFirst a K c (tipClamp A.r) s+
    exteriorSlot A.rlt.le 1 (A.traj (K,c,s))-exteriorOrigin A.rlt.le 1 (A.traj (K,c,s)))

theorem banach_analytic (A:CrossingChart a ha hot) {K c:ℝ} {s:ℂ} (P:s∈A.incomingDomain K c):
    AnalyticAt ℂ (A.banachY K c) s∧AnalyticAt ℂ (A.banachD K c) s:=by
  obtain ⟨F,G⟩:=banach_frob_analytic hot (tip_clamp_bound A.rpos P.1.le) P.2.1
  have I:IsUnit (1-A.op (K,c,s)):=IsUnit.one_sub_of_norm_lt_one (x:=A.op (K,c,s)) P.2.2
  have T:AnalyticAt ℂ (fun z=>A.traj (K,c,z)) s:=
    incoming_trajectory_analytic ha hot A.rpos A.rlt.le A.σpos P.1 1 P.2.1 I
  exact ⟨(F.add (((exteriorSlot A.rlt.le 0).analyticAt _).comp T)).sub
      (((exteriorOrigin A.rlt.le 0).analyticAt _).comp T),
    ((G.add (((exteriorSlot A.rlt.le 1).analyticAt _).comp T)).sub
      (((exteriorOrigin A.rlt.le 1).analyticAt _).comp T)).neg⟩

theorem banach_values (A:CrossingChart a ha hot) {K c:ℝ} {s:ℂ}
    (P:s∈A.incomingDomain K c) (u:Icc (0:ℝ) 1):
    A.banachY K c s u=A.Y (K,c,s) u∧A.banachD K c s u=A.D (K,c,s) u:=by
  let w:=A.traj (K,c,s)
  obtain ⟨F,G⟩:=banach_frob_values hot (incoming_open_mem P.2.1)
    (tip_clamp_bound A.rpos P.1.le) u
  have I:IsUnit (1-A.op (K,c,s)):=IsUnit.one_sub_of_norm_lt_one (x:=A.op (K,c,s)) P.2.2
  have E:=rnJointTrajectory_actual ha hot A.rpos A.rlt.le A.σpos 1 (K,c,s) I
  have Y:extField A.rlt.le w A.r=frobField a K c s 1 (A.r:ℂ):=E.initialY
  have D:extSlope A.rlt.le w A.r=frobFirst a K c s 1 (A.r:ℂ):=E.initialD
  by_cases X:1-(u:ℝ)≤A.r
  · have X':tipClamp A.r u=((1-(u:ℝ):ℝ):ℂ):=by simp [tipClamp,min_eq_left X]
    rw [X'] at F G
    constructor
    · unfold banachY
      change banachFrobField a K c (tipClamp A.r) s u+exteriorSlot A.rlt.le 0 w u-
        exteriorOrigin A.rlt.le 0 w u=_
      rw [F,exterior_slot_at,exterior_origin_at,ext_rad_clamped_left _ _ X,A.Y_local _ X]
      ring
    · unfold banachD
      change -(banachFrobFirst a K c (tipClamp A.r) s u+exteriorSlot A.rlt.le 1 w u-
        exteriorOrigin A.rlt.le 1 w u)=_
      rw [G,exterior_slot_at,exterior_origin_at,ext_rad_clamped_left _ _ X]
      unfold CrossingChart.D reverseSlope gluedHorizonSlope
      rw [joinRadial_eq_left X]
      unfold horizonSlopeReal
      ring
  · have X0:A.r<1-(u:ℝ):=lt_of_not_ge X
    have X':tipClamp A.r u=(A.r:ℂ):=by simp [tipClamp,min_eq_right X0.le]
    rw [X'] at F G
    constructor
    · unfold banachY
      change banachFrobField a K c (tipClamp A.r) s u+exteriorSlot A.rlt.le 0 w u-
        exteriorOrigin A.rlt.le 0 w u=_
      rw [F,exterior_slot_at,exterior_origin_at,A.Y_exterior _ X0,←Y]
      unfold extField
      ring
    · unfold banachD
      change -(banachFrobFirst a K c (tipClamp A.r) s u+exteriorSlot A.rlt.le 1 w u-
        exteriorOrigin A.rlt.le 1 w u)=_
      rw [G,exterior_slot_at,exterior_origin_at,←D]
      unfold CrossingChart.D reverseSlope gluedHorizonSlope
      rw [joinRadial_eq_right X0]
      unfold extSlope
      ring

end CrossingChart
end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
