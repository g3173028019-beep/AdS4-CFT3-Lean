import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdLabCalibration
/-!
# Actual homogeneous magnetic extremal DC admittance on the full causal plane

The genuine extremal optical canonical response reaches
G(0)=−1 along every closed causal path. The exact dyonic
inversion removes the Drude pole at any nonzero magnetic
angle; regularized coefficients are holomorphic on the
open retarded plane and relatively continuous including
the extremal zero-frequency threshold.
-/
noncomputable section
set_option maxHeartbeats 250000
open Set Complex Real Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open ExtremalLab

def extThresholdDen (c b:ℝ) (s:ℂ):ℂ:=(c:ℂ)^2*s^2+(b:ℂ)^2*(thresholdOpticalGreen s)^2
def extThresholdLong (c b:ℝ) (s:ℂ):ℂ:= -s*thresholdOpticalGreen s/extThresholdDen c b s
def extThresholdHall (c b:ℝ) (s:ℂ):ℂ:=(c:ℂ)*(b:ℂ)*(s^2-(thresholdOpticalGreen s)^2)/extThresholdDen c b s
def extThresholdInv (c b:ℝ) (s:ℂ):ℂ:=s^2/extThresholdDen c b s

lemma ext_threshold_den_zero (c b:ℝ):extThresholdDen c b 0=(b:ℂ)^2:=by
  simp [extThresholdDen,threshold_green_zero]
lemma ext_threshold_den_factor {s:ℂ} (s0:s≠0) (c b:ℝ):
    extThresholdDen c b s=s^2*labDen (thresholdOpticalSigma s) (thresholdOpticalSigma s) c b:=by
  unfold extThresholdDen labDen thresholdOpticalSigma
  field_simp [s0]

theorem ext_threshold_den_nonzero {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0)
    {s:ℂ} (S:s∈closedRight):extThresholdDen c b s≠0:=by
  by_cases E:s=0
  · subst s;rw [ext_threshold_den_zero];exact pow_ne_zero 2 (ofReal_ne_zero.mpr b0)
  · rw [ext_threshold_den_factor E]
    have p:=actual_threshold_optical_sigma_positive S E
    exact mul_ne_zero (pow_ne_zero 2 E) (ext_lab_den_nonzero p p angle)

theorem ext_threshold_physical_admittance {c b:ℝ} (angle:c^2+b^2=1) {s:ℂ}
    (S:s∈closedRight) (s0:s≠0):
    let σ:=thresholdOpticalSigma s
    extThresholdLong c b s=σ/labDen σ σ c b∧
    extThresholdHall c b s=labHall σ σ c b∧
    extThresholdInv c b s=(labDen σ σ c b)⁻¹:=by
  have p:=actual_threshold_optical_sigma_positive S s0
  have d:=ext_lab_den_nonzero p p angle
  unfold extThresholdLong extThresholdHall extThresholdInv labHall
  rw [ext_threshold_den_factor s0]
  dsimp only
  constructor
  · unfold thresholdOpticalSigma
    field_simp [s0]
  constructor
  · unfold thresholdOpticalSigma
    field_simp [s0]
  · field_simp [s0,d]

structure ThresholdCurveRegular (G:ℂ→ℂ):Prop where
  hol:DifferentiableOn ℂ G openRight
  closed:ContinuousOn G closedRight
lemma ThresholdCurveRegular.const (c:ℂ):ThresholdCurveRegular (fun _=>c):=⟨differentiableOn_const c,continuousOn_const⟩
lemma ThresholdCurveRegular.add {G H:ℂ→ℂ} (g:ThresholdCurveRegular G) (h:ThresholdCurveRegular H):
    ThresholdCurveRegular (fun s=>G s+H s):=⟨g.hol.add h.hol,g.closed.add h.closed⟩
lemma ThresholdCurveRegular.sub {G H:ℂ→ℂ} (g:ThresholdCurveRegular G) (h:ThresholdCurveRegular H):
    ThresholdCurveRegular (fun s=>G s-H s):=⟨g.hol.sub h.hol,g.closed.sub h.closed⟩
lemma ThresholdCurveRegular.mul {G H:ℂ→ℂ} (g:ThresholdCurveRegular G) (h:ThresholdCurveRegular H):
    ThresholdCurveRegular (fun s=>G s*H s):=⟨g.hol.mul h.hol,g.closed.mul h.closed⟩
lemma ThresholdCurveRegular.pow {G:ℂ→ℂ} (g:ThresholdCurveRegular G) (n:ℕ):
    ThresholdCurveRegular (fun s=>G s^n):=⟨g.hol.pow n,g.closed.pow n⟩
lemma ThresholdCurveRegular.neg {G:ℂ→ℂ} (g:ThresholdCurveRegular G):
    ThresholdCurveRegular (fun s=> -G s):=⟨g.hol.neg,g.closed.neg⟩
lemma ThresholdCurveRegular.const_mul {G:ℂ→ℂ} (g:ThresholdCurveRegular G) (c:ℂ):
    ThresholdCurveRegular (fun s=>c*G s):=(ThresholdCurveRegular.const c).mul g
lemma ThresholdCurveRegular.mul_const {G:ℂ→ℂ} (g:ThresholdCurveRegular G) (c:ℂ):
    ThresholdCurveRegular (fun s=>G s*c):=g.mul (ThresholdCurveRegular.const c)
lemma ThresholdCurveRegular.div {G H:ℂ→ℂ} (g:ThresholdCurveRegular G) (h:ThresholdCurveRegular H)
    (N:∀s∈closedRight,H s≠0):ThresholdCurveRegular (fun s=>G s/H s):=
  ⟨g.hol.div h.hol (fun s S=>N s (open_closed S)),g.closed.div h.closed N⟩

lemma ext_threshold_green_regular:ThresholdCurveRegular thresholdOpticalGreen:=
  ⟨actual_threshold_optical_Green_regular.1,actual_threshold_optical_Green_regular.2⟩
lemma threshold_frequency_regular:ThresholdCurveRegular (fun s:ℂ=>s):=
  ⟨differentiableOn_id,continuousOn_id⟩
lemma ext_threshold_den_regular (c b:ℝ):ThresholdCurveRegular (extThresholdDen c b):=
  ((threshold_frequency_regular.pow 2).const_mul ((c:ℂ)^2)).add
    ((ext_threshold_green_regular.pow 2).const_mul ((b:ℂ)^2))

theorem ext_threshold_admittance_regular {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0):
    ThresholdCurveRegular (extThresholdLong c b)∧
      ThresholdCurveRegular (extThresholdHall c b)∧ThresholdCurveRegular (extThresholdInv c b):=by
  have d:=ext_threshold_den_regular c b
  have N:∀s∈closedRight,extThresholdDen c b s≠0:=fun _ S=>ext_threshold_den_nonzero angle b0 S
  exact ⟨(threshold_frequency_regular.neg.mul ext_threshold_green_regular).div d N,
    (((threshold_frequency_regular.pow 2).sub (ext_threshold_green_regular.pow 2)).const_mul ((c:ℂ)*(b:ℂ))).div d N,
    (threshold_frequency_regular.pow 2).div d N⟩

theorem ext_threshold_admittance_zero (c:ℝ) {b:ℝ} (b0:b≠0):
    extThresholdLong c b 0=0∧extThresholdHall c b 0= -(c:ℂ)/(b:ℂ)∧extThresholdInv c b 0=0:=by
  have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  unfold extThresholdLong extThresholdHall extThresholdInv
  rw [ext_threshold_den_zero,threshold_green_zero]
  refine ⟨by simp,?_,by simp⟩
  field_simp [B]
  ring

theorem actual_extremal_homogeneous_Hall_DC {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0):
    Tendsto (extThresholdLong c b) (𝓝[closedRight] 0) (𝓝 0)∧
    Tendsto (extThresholdHall c b) (𝓝[closedRight] 0) (𝓝 (-(c:ℂ)/(b:ℂ)))∧
    Tendsto (extThresholdInv c b) (𝓝[closedRight] 0) (𝓝 0):=by
  obtain ⟨L,H,I⟩:=ext_threshold_admittance_regular angle b0
  obtain ⟨l,h,i⟩:=ext_threshold_admittance_zero c b0
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  have P: Tendsto (extThresholdLong c b) (𝓝[closedRight] 0) (𝓝 (extThresholdLong c b 0)):=(L.closed 0 S).tendsto
  have Q: Tendsto (extThresholdHall c b) (𝓝[closedRight] 0) (𝓝 (extThresholdHall c b 0)):=(H.closed 0 S).tendsto
  have R: Tendsto (extThresholdInv c b) (𝓝[closedRight] 0) (𝓝 (extThresholdInv c b 0)):=(I.closed 0 S).tendsto
  rw [l] at P;rw [h] at Q;rw [i] at R
  exact ⟨P,Q,R⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
