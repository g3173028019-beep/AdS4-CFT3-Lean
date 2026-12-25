import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicThresholdAdmittance
/-!
# Complete extremal homogeneous magnetic metric/electric response through DC

All four response outputs of the genuine closed-horizon
homogeneous source graph (laboratory currents and the two
actual cubic metric normals) admit an exact nonsingular
regularized representation for nonzero magnetic angle.
Their whole causal-plane regularity and their actual
zero-frequency limits follow from the checked threshold
partner Green curve, with all metric-current contacts retained.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open HomogeneousOptical ExtremalLab

def extThresholdMetricX (c b:ℝ) (X Y:ℂ) (s:ℂ):ℂ:=
  (-(c:ℂ)*s*X-(b:ℂ)*thresholdOpticalGreen s*Y)/extThresholdDen c b s
def extThresholdMetricY (c b:ℝ) (X Y:ℂ) (s:ℂ):ℂ:=
  ((b:ℂ)*thresholdOpticalGreen s*X-(c:ℂ)*s*Y)/extThresholdDen c b s

lemma ext_threshold_metric_inverse {c b:ℝ} (s:ℂ) (s0:s≠0)
    (V Bx By ex ey:ℂ):
    let σ:=thresholdOpticalSigma s
    let X:=ex-(b:ℂ)*V*By
    let Y:=ey+(b:ℂ)*V*Bx
    dualMetricOrigX σ σ V V c b Bx By ex ey/(-s)=extThresholdMetricX c b X Y s∧
    dualMetricOrigY σ σ V V c b Bx By ex ey/(-s)=extThresholdMetricY c b X Y s:=by
  unfold dualMetricOrigX dualMetricOrigY metricOrigX metricOrigY extThresholdMetricX extThresholdMetricY
  rw [ext_threshold_den_factor s0]
  dsimp only
  unfold thresholdOpticalSigma
  constructor <;>field_simp [s0] <;>ring

structure ThresholdLabOutput where
  jx:ℂ
  jy:ℂ
  mx:ℂ
  my:ℂ

def extThresholdLab (μ c b:ℝ) (Bx By ex ey:ℂ) (s:ℂ):ThresholdLabOutput:=
  let V:=-(μ:ℂ)
  let X:=ex-(b:ℂ)*V*By
  let Y:=ey+(b:ℂ)*V*Bx
  let L:=extThresholdLong c b s
  let H:=extThresholdHall c b s
  let D:=extThresholdInv c b s
  ⟨L*ex+H*ey+(c:ℂ)*V*D*Bx-(b:ℂ)*L*V*By,
    L*ey-H*ex+(b:ℂ)*L*V*Bx+(c:ℂ)*V*D*By,
    (4/3:ℂ)*(μ:ℂ)*extThresholdMetricX c b X Y s,
    (4/3:ℂ)*(μ:ℂ)*extThresholdMetricY c b X Y s⟩

/-- Exact true arbitrary-source bulk and actual metric normal
realization, using the *same* analytic coefficient and not
just a boundary continuation prescription. -/
theorem actual_extremal_threshold_full_graph {μ:ℝ} (μ0:0<μ) (μa:μ^2=3)
    {c b:ℝ} (angle:c^2+b^2=1) {s:ℂ} (S:s∈closedRight) (s0:s≠0) (Bx By ex ey:ℂ):
    let σ:=thresholdOpticalSigma s
    let V:=-(μ:ℂ)
    let x:=dualMetricOrigX σ σ V V c b Bx By ex ey
    let y:=dualMetricOrigY σ σ V V c b Bx By ex ey
    let R:=extThresholdLab μ c b Bx By ex ey s
    ActualHomogeneousLabOptical 3 μ s c b σ Bx By x y ex ey R.jx R.jy∧
      R.mx=(4/3:ℂ)*((μ:ℂ)*x/(-s))∧R.my=(4/3:ℂ)*((μ:ℂ)*y/(-s)):=by
  let σ:=thresholdOpticalSigma s
  let V:=-(μ:ℂ)
  let x:=dualMetricOrigX σ σ V V c b Bx By ex ey
  let y:=dualMetricOrigY σ σ V V c b Bx By ex ey
  let R:=extThresholdLab μ c b Bx By ex ey s
  have A:=actual_extremal_threshold_lab_graph μ0 μa S s0 angle Bx By ex ey
  obtain ⟨L,H,D⟩:=ext_threshold_physical_admittance angle S s0
  have J:R.jx=σ/labDen σ σ c b*ex+labHall σ σ c b*ey+(c:ℂ)*V/labDen σ σ c b*Bx-
      (b:ℂ)*σ*V/labDen σ σ c b*By:=by
    unfold R extThresholdLab
    dsimp only
    rw [L,H,D]
    ring
  have K:R.jy=σ/labDen σ σ c b*ey-labHall σ σ c b*ex+(b:ℂ)*σ*V/labDen σ σ c b*Bx+
      (c:ℂ)*V/labDen σ σ c b*By:=by
    unfold R extThresholdLab
    dsimp only
    rw [L,H,D]
    ring
  obtain ⟨MX,MY⟩:=ext_threshold_metric_inverse (c:=c) (b:=b) s s0 V Bx By ex ey
  have mx:R.mx=(4/3:ℂ)*((μ:ℂ)*x/(-s)):=by
    unfold R extThresholdLab
    dsimp only
    rw [←MX]
    ring
  have my:R.my=(4/3:ℂ)*((μ:ℂ)*y/(-s)):=by
    unfold R extThresholdLab
    dsimp only
    rw [←MY]
    ring
  change ActualHomogeneousLabOptical 3 μ s c b σ Bx By x y ex ey R.jx R.jy∧
    R.mx=(4/3:ℂ)*((μ:ℂ)*x/(-s))∧R.my=(4/3:ℂ)*((μ:ℂ)*y/(-s))
  rw [J,K]
  exact ⟨A,mx,my⟩

lemma ext_threshold_metric_regular {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0) (X Y:ℂ):
    ThresholdCurveRegular (extThresholdMetricX c b X Y)∧ThresholdCurveRegular (extThresholdMetricY c b X Y):=by
  have G:=ext_threshold_green_regular
  have S:=threshold_frequency_regular
  have D:=ext_threshold_den_regular c b
  have N:∀s∈closedRight,extThresholdDen c b s≠0:=fun _ W=>ext_threshold_den_nonzero angle b0 W
  exact ⟨(((S.const_mul (-(c:ℂ))).mul_const X).sub ((G.const_mul (b:ℂ)).mul_const Y)).div D N,
    (((G.const_mul (b:ℂ)).mul_const X).sub ((S.const_mul (c:ℂ)).mul_const Y)).div D N⟩

structure ThresholdLabRegular (F:ℂ→ThresholdLabOutput):Prop where
  jx:ThresholdCurveRegular (fun s=>(F s).jx)
  jy:ThresholdCurveRegular (fun s=>(F s).jy)
  mx:ThresholdCurveRegular (fun s=>(F s).mx)
  my:ThresholdCurveRegular (fun s=>(F s).my)

theorem ext_threshold_lab_regular (μ:ℝ) {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0) (Bx By ex ey:ℂ):
    ThresholdLabRegular (extThresholdLab μ c b Bx By ex ey):=by
  let V:=-(μ:ℂ)
  obtain ⟨L,H,D⟩:=ext_threshold_admittance_regular angle b0
  obtain ⟨X,Y⟩:=ext_threshold_metric_regular angle b0 (ex-(b:ℂ)*V*By) (ey+(b:ℂ)*V*Bx)
  exact ⟨(((L.mul_const ex).add (H.mul_const ey)).add ((D.const_mul ((c:ℂ)*V)).mul_const Bx)).sub
      (((L.const_mul (b:ℂ)).mul_const V).mul_const By),
    (((L.mul_const ey).sub (H.mul_const ex)).add (((L.const_mul (b:ℂ)).mul_const V).mul_const Bx)).add
      ((D.const_mul ((c:ℂ)*V)).mul_const By),
    X.const_mul ((4/3:ℂ)*(μ:ℂ)),Y.const_mul ((4/3:ℂ)*(μ:ℂ))⟩

lemma ext_threshold_metric_zero (c:ℝ) {b:ℝ} (b0:b≠0) (X Y:ℂ):
    extThresholdMetricX c b X Y 0=Y/(b:ℂ)∧extThresholdMetricY c b X Y 0= -X/(b:ℂ):=by
  have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  unfold extThresholdMetricX extThresholdMetricY
  rw [ext_threshold_den_zero,threshold_green_zero]
  constructor <;>field_simp [B] <;>ring

/-- Exact arbitrary-path DC limits. Metric contacts disappear
from the laboratory electric current but enter the metric
normal response. No order-of-limits or zero-temperature
extrapolation is used. -/
theorem actual_extremal_threshold_full_DC (μ:ℝ) {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0) (Bx By ex ey:ℂ):
    let V:=-(μ:ℂ)
    let R:=extThresholdLab μ c b Bx By ex ey
    Tendsto (fun s=>(R s).jx) (𝓝[closedRight] 0) (𝓝 (-(c:ℂ)/(b:ℂ)*ey))∧
    Tendsto (fun s=>(R s).jy) (𝓝[closedRight] 0) (𝓝 ((c:ℂ)/(b:ℂ)*ex))∧
    Tendsto (fun s=>(R s).mx) (𝓝[closedRight] 0) (𝓝 ((4/3:ℂ)*(μ:ℂ)*(ey+(b:ℂ)*V*Bx)/(b:ℂ)))∧
    Tendsto (fun s=>(R s).my) (𝓝[closedRight] 0) (𝓝 (-(4/3:ℂ)*(μ:ℂ)*(ex-(b:ℂ)*V*By)/(b:ℂ))) :=by
  let V:=-(μ:ℂ)
  let R:=extThresholdLab μ c b Bx By ex ey
  obtain ⟨J,K,X,Y⟩:=ext_threshold_lab_regular μ angle b0 Bx By ex ey
  obtain ⟨l,h,d⟩:=ext_threshold_admittance_zero c b0
  obtain ⟨mx,my⟩:=ext_threshold_metric_zero c b0 (ex-(b:ℂ)*V*By) (ey+(b:ℂ)*V*Bx)
  have J0:(R 0).jx=-(c:ℂ)/(b:ℂ)*ey:=by unfold R extThresholdLab;dsimp only;rw [l,h,d];ring
  have K0:(R 0).jy=(c:ℂ)/(b:ℂ)*ex:=by unfold R extThresholdLab;dsimp only;rw [l,h,d];ring
  have X0:(R 0).mx=(4/3:ℂ)*(μ:ℂ)*(ey+(b:ℂ)*V*Bx)/(b:ℂ):=by unfold R extThresholdLab;dsimp only;rw [mx];ring
  have Y0:(R 0).my= -(4/3:ℂ)*(μ:ℂ)*(ex-(b:ℂ)*V*By)/(b:ℂ):=by unfold R extThresholdLab;dsimp only;rw [my];ring
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  have A:Tendsto (fun s=>(R s).jx) (𝓝[closedRight] 0) (𝓝 (R 0).jx):=(J.closed 0 S).tendsto
  have B:Tendsto (fun s=>(R s).jy) (𝓝[closedRight] 0) (𝓝 (R 0).jy):=(K.closed 0 S).tendsto
  have C:Tendsto (fun s=>(R s).mx) (𝓝[closedRight] 0) (𝓝 (R 0).mx):=(X.closed 0 S).tendsto
  have D:Tendsto (fun s=>(R s).my) (𝓝[closedRight] 0) (𝓝 (R 0).my):=(Y.closed 0 S).tendsto
  rw [J0] at A;rw [K0] at B;rw [X0] at C;rw [Y0] at D
  exact ⟨A,B,C,D⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
