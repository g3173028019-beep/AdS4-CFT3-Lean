import AdS4CFT3.DiskBlackBraneShotUV
import AdS4CFT3.DiskBlackBraneOrbit

/-!
# The physical mass stays finite at the UV end of every subhorizon shot

M(x)=k(x)/(1−x)³ obeys a scalar equation M'=M·rate. Integrating
factors and the uniform charge-tail bound give monotonicity, a cutoff-
independent growth bound, and a global Lipschitz constant for M on
the half-open ray, uniform for all q≤Q<1.
-/
noncomputable section
open Real Set Metric Filter
open scoped Topology NNReal
namespace AdS4CFT3.DiskThermal.BlackBrane

def rateCap (Q : ℝ) : ℝ := 3*(1+chargeCap Q)/(1-Q)
def massSlopeCap (Q : ℝ) : ℝ := exp (rateCap Q)*rateCap Q

theorem rateCap_pos {Q : ℝ} (h : Q<1) : 0<rateCap Q := div_pos (mul_pos (by norm_num)
  (by linarith [chargeCap_pos h])) (sub_pos.mpr h)

theorem SlabShot.mass_derivative {a q : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a q A) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1-a)) : HasDerivAt (runningMass A)
      (runningMass A x*runningRate (1-x) (A x).1 (shotTilt A x)) x := by
  let t := 1-x
  let k := (A x).1
  let j := shotTilt A x
  have ht : t∈Ioc (0:ℝ) 1 := ⟨by unfold t; linarith [S.floorPositive,hx.2],by unfold t; linarith [hx.1]⟩
  have G := S.square x (Ioo_subset_Icc_self hx)
  have h := square_gap_bounds (Ioc_subset_Icc_self ht) ⟨G.1,G.2.1.trans S.tipLoad.2⟩ G.2.2
  have τ := (sq_pos_of_pos ht.1).trans_le (h.1.trans h.2.1)
  apply ((S.load_derivative hx).fun_div (((hasDerivAt_id' x).const_sub 1).fun_pow 3) (pow_ne_zero _ ht.1.ne')).congr_deriv
  change (inwardLoad t k j*t^3-k*(3*t^2*(-1)))/(t^3)^2=k/t^3*runningRate t k j
  change 0<taper t k at τ
  unfold inwardLoad runningRate squareDrive
  field_simp [ht.1.ne',τ.ne']
  unfold taper ang
  ring

theorem SlabShot.rate_bounds {a q Q : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a q A) (hq : q≤Q) (hQ : Q<1)
    {x : ℝ} (hx : x∈Icc (0:ℝ) (1-a)) :
    0≤runningRate (1-x) (A x).1 (shotTilt A x) ∧ runningRate (1-x) (A x).1 (shotTilt A x)≤rateCap Q := by
  let t := 1-x; let k := (A x).1; let j := shotTilt A x
  have ht : t∈Ioc (0:ℝ) 1 := ⟨by unfold t; linarith [S.floorPositive,hx.2],by unfold t; linarith [hx.1]⟩
  have G := S.square x hx
  have hk : k∈Icc (0:ℝ) 1 := ⟨G.1,G.2.1.trans S.tipLoad.2⟩
  have N := square_norm_bounds ht hk G.2.2
  have nc : 0≤squareNorm t k j := zero_le_one.trans N.1
  have τ := taper_subhorizon (Ioc_subset_Icc_self ht) hk.1 (G.2.1.trans hq)
  have τp := (sub_pos.mpr hQ).trans_le τ
  have cp := (chargeCap_pos hQ).le
  have jN : j*squareNorm t k j≤chargeCap Q := by
    have x1 := mul_le_mul_of_nonneg_right (S.charge_tail hq hQ hx) nc
    have x2 := mul_le_mul_of_nonneg_left N.2 cp
    change j*squareNorm t k j≤_ at x1
    calc _ ≤ (chargeCap Q*t)*squareNorm t k j := x1
         _ = chargeCap Q*(t*squareNorm t k j) := mul_assoc _ _ _
         _ ≤ _ := by simpa using x2
  have b := mul_le_mul (show 1-k≤1 by linarith [hk.1]) jN (mul_nonneg G.2.2.1 nc) zero_le_one
  have kt : k*t≤1 := by simpa using mul_le_mul hk.2 ht.2 ht.1.le zero_le_one
  change 0≤runningRate t k j ∧ runningRate t k j≤rateCap Q
  unfold runningRate rateCap
  have num : 3*(k*t+(1-k)*j*squareNorm t k j)≤3*(1+chargeCap Q) := by nlinarith [b]
  exact ⟨div_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hk.1 ht.1.le)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hk.2) G.2.2.1) nc))) τp.le,
    div_le_div₀ (by linarith : 0≤3*(1+chargeCap Q)) num (sub_pos.mpr hQ) τ⟩

theorem SlabShot.mass_cont {a q : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a q A) :
    ContinuousOn (runningMass A) (Icc 0 (1-a)) :=
  S.continuous.fst.continuousOn.div ((continuousOn_const.sub continuousOn_id).pow 3)
    (fun x h=>by change (1-x)^3≠0; exact pow_ne_zero 3 (by linarith [h.2,S.floorPositive]))

theorem SlabShot.mass_positive {a q : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a q A) {x : ℝ} (hx : x∈Icc (0:ℝ) (1-a)) :
    0≤runningMass A x := div_nonneg (S.square x hx).1 (pow_nonneg (by linarith [hx.2,S.floorPositive]) _)

theorem SlabShot.mass_control {a q Q : ℝ} {A : ℝ→ℝ×ℝ} (S : SlabShot a q A) (hq : q≤Q) (hQ : Q<1) :
    MonotoneOn (runningMass A) (Icc 0 (1-a)) ∧
    (∀ x∈Icc (0:ℝ) (1-a),runningMass A x≤q*exp (rateCap Q)) ∧
    ∀ x∈Icc (0:ℝ) (1-a), ∀ y∈Icc (0:ℝ) (1-a), x≤y →
      runningMass A y-runningMass A x≤massSlopeCap Q*(y-x) := by
  let H := rateCap Q
  have hp : 0<H := rateCap_pos hQ
  let M := runningMass A
  have C := S.mass_cont
  have D (x : ℝ) (hx : x∈interior (Icc (0:ℝ) (1-a))) := S.mass_derivative (show x∈Ioo (0:ℝ) (1-a) by rwa [interior_Icc] at hx)
  have I {x : ℝ} (hx : x∈interior (Icc (0:ℝ) (1-a))) : x∈Icc (0:ℝ) (1-a) := interior_subset hx
  have mono : MonotoneOn M (Icc 0 (1-a)) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) C
    (fun x h=>(D x h).differentiableAt.differentiableWithinAt)
    (fun x h=>by rw [(D x h).deriv]; exact mul_nonneg (S.mass_positive (I h)) (S.rate_bounds hq hQ (I h)).1)
  let W (x : ℝ) := M x*exp (-H*x)
  have cW : ContinuousOn W (Icc 0 (1-a)) := C.mul (by fun_prop)
  have dW (x : ℝ) (hx : x∈interior (Icc (0:ℝ) (1-a))) := (D x hx).fun_mul (((hasDerivAt_id' x).const_mul (-H)).exp)
  have am : AntitoneOn W (Icc 0 (1-a)) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) cW
    (fun x h=>(dW x h).differentiableAt.differentiableWithinAt) (by
      intro x h; change deriv (fun z=>M z*exp (-H*z)) x≤0; rw [(dW x h).deriv]
      have L := (S.rate_bounds hq hQ (I h)).2
      have A := mul_le_mul_of_nonneg_left L (S.mass_positive (I h))
      have e := mul_le_mul_of_nonneg_right A (exp_pos (-H*x)).le
      change _ ≤ M x*H*exp (-H*x) at e
      dsimp only [M,H] at *; linarith only [e])
  have B (x : ℝ) (hx : x∈Icc (0:ℝ) (1-a)) : M x≤q*exp H := by
    have Z := am (show (0:ℝ)∈Icc 0 (1-a) from ⟨le_rfl,sub_nonneg.mpr S.floorLeOne⟩) hx hx.1
    change M x*exp (-H*x)≤M 0*exp (-H*0) at Z
    rw [show M 0=q by simp [M,runningMass,S.tip],mul_zero,exp_zero,mul_one,neg_mul,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at Z
    have xx : x≤1 := by linarith [S.floorPositive,hx.2]
    have ee : H*x≤H := by simpa using mul_le_mul_of_nonneg_left xx hp.le
    exact Z.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ee) S.tipLoad.1)
  refine ⟨mono,B,?_⟩
  apply (convex_Icc (0:ℝ) (1-a)).image_sub_le_mul_sub_of_deriv_le C
    (fun x h=>(D x h).differentiableAt.differentiableWithinAt)
  intro x h; rw [(D x h).deriv]
  have E : M x≤exp H := (B x (I h)).trans (by simpa using mul_le_mul_of_nonneg_right S.tipLoad.2 (exp_pos H).le)
  exact mul_le_mul E (S.rate_bounds hq hQ (I h)).2 (S.rate_bounds hq hQ (I h)).1 (exp_pos H).le

#print axioms SlabShot.mass_control
end AdS4CFT3.DiskThermal.BlackBrane
