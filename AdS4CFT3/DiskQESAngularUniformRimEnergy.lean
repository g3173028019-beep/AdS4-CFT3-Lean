import AdS4CFT3.DiskQESAngularUniformRimCurrent
import AdS4CFT3.DiskQESAngularModeInteriorC2Estimate

/-!
# True uniform weighted rim energy, including actual radial gradients

The frequency-uniform cubic height estimate controls the
angular energy. The actual bounded radial current implies
quadratic radial slope, and therefore bounded radial energy
on the entire common physical rim strip, independently of
frequency. This is stronger than modewise finite energy.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT Renyi.Disk

def rimModeSlopeEnvelope (a b : ℝ) :=
  (radialWeight b*modeRadialConst b b ((b+1)/2) a+b^2/(a*(1-b^2)))/(1-b^2)

theorem rim_mode_slope_envelope_nonneg {a b : ℝ} (A : 0<a) (B : 0<b) (B1 : b<1):
    0≤rimModeSlopeEnvelope a b := by
  have D:b<(b+1)/2:=by linarith only [B1]
  have F:(b+1)/2<1:=by linarith only [B1]
  have R:=mode_radial_const_nonneg B le_rfl D F A
  have P:0≤radialWeight b:=(div_pos (ang_pos ⟨B,B1⟩) (sq_pos_of_pos B)).le
  have G:=Renyi.Disk.gap B.le B1
  unfold rimModeSlopeEnvelope;positivity

theorem actual_mode_rim_slope_uniform_bound {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {a b C : ℝ} (A : 0<a) (B : 0<b) (B1 : b<1) (BA : b<a) (C0 : 0≤C)
    (U : ∀t∈Icc (0:ℝ) 1,|j t|≤C) (Z : ∀t∈Ioo (0:ℝ) a,j t=0)
    {t : ℝ} (T : t∈Ioc (0:ℝ) b):
    |deriv (positiveLeadingResponse n j) t|≤C*rimModeSlopeEnvelope a b*t^2 := by
  let d:=(b+1)/2
  let u:=positiveLeadingResponse n j
  let D:=C*radialWeight b*modeRadialConst b b d a
  have BD:b<d:=by unfold d;linarith only [B1]
  have D1:d<1:=by unfold d;linarith only [B1]
  have N1:1≤(n:ℝ):=by exact_mod_cast N
  have P:0≤radialWeight b:=(div_pos (ang_pos ⟨B,B1⟩) (sq_pos_of_pos B)).le
  have R:=mode_radial_const_nonneg B le_rfl BD D1 A
  have D0:0≤D:=by unfold D;positivity
  have V:=actual_mode_radial_deriv_uniform_decay N J A C0 B le_rfl BD D1 U Z (show b∈Icc b b from ⟨le_rfl,le_rfl⟩)
  have V0:|deriv u b|≤C*modeRadialConst b b d a:=V.trans (div_le_self (mul_nonneg C0 R) N1)
  have E:|radialWeight b*deriv u b|≤D:=by
    rw [abs_mul,abs_of_nonneg P]
    exact (mul_le_mul_of_nonneg_left V0 P).trans_eq (by unfold D;ring)
  have W:=physical_rim_current_from_reference N (actual_positive_leading_mode N J).physical.equation A B B1 C0
    (actual_positive_mode_uniform_cubic_decay N J A C0 U Z) Z BA D0 E T
  have G:=Renyi.Disk.gap B.le B1
  have D2:0≤D+C*b^2/(a*(1-b^2)):=by positivity
  exact (physical_rim_slope_from_current B B1 D2 T W).trans_eq (by unfold D d rimModeSlopeEnvelope;ring)

theorem actual_mode_rim_uniform_energy {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {a b C : ℝ} (A : 0<a) (B : 0<b) (B1 : b<1) (BA : b<a) (C0 : 0≤C)
    (U : ∀t∈Icc (0:ℝ) 1,|j t|≤C) (Z : ∀t∈Ioo (0:ℝ) a,j t=0)
    {t : ℝ} (T : t∈Ioc (0:ℝ) b):
    modeWeakPair n (positiveLeadingResponse n j) (positiveLeadingResponse n j) t≤
      C^2*((rimModeSlopeEnvelope a b)^2+1/(a^2*(1-b^2))) := by
  let u:=positiveLeadingResponse n j
  let D:=rimModeSlopeEnvelope a b
  have D0:=rim_mode_slope_envelope_nonneg A B B1
  have X:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans_lt B1⟩
  have G:=Renyi.Disk.gap X.1.le X.2
  have Gb:=Renyi.Disk.gap B.le B1
  have N0:0<(n:ℝ):=by exact_mod_cast N
  have N1:1≤(n:ℝ):=by exact_mod_cast N
  have N2:1≤(n:ℝ)^2:=by nlinarith only [N1,sq_nonneg ((n:ℝ)-1)]
  have P:0≤radialWeight t:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  have V:=actual_mode_rim_slope_uniform_bound N J A B B1 BA C0 U Z T
  have V2:(deriv u t)^2≤(C*D*t^2)^2:=by
    have R:|deriv u t|^2≤(C*D*t^2)^2:=(sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr V
    simpa only [sq_abs] using R
  have R:radialWeight t*(deriv u t)^2≤C^2*D^2:=by
    apply (mul_le_mul_of_nonneg_left V2 P).trans
    have E:radialWeight t*(C*D*t^2)^2=C^2*D^2*((1-t^2)*t^2):=by
      unfold radialWeight ang;field_simp [T.1.ne'] <;> ring
    rw [E]
    have K:(1-t^2)*t^2≤1:=(mul_le_mul_of_nonneg_right (show 1-t^2≤1 by nlinarith only [sq_nonneg t]) (sq_nonneg t)).trans
      (by simpa only [one_mul] using (pow_le_one₀ X.1.le X.2.le : t^2≤1))
    exact (mul_le_mul_of_nonneg_left K (by positivity)).trans_eq (mul_one _)
  have E:=actual_positive_mode_uniform_cubic_decay N J A C0 U Z t (Ioo_subset_Icc_self X)
  have E2:(u t)^2≤(C/(a*(n:ℝ)^2)*t^3)^2:=by
    have F:|u t|^2≤(C/(a*(n:ℝ)^2)*t^3)^2:=(sq_le_sq₀ (abs_nonneg _) (mul_nonneg (div_nonneg C0 (mul_nonneg A.le (sq_nonneg (n:ℝ)))) (pow_nonneg T.1.le 3))).mpr E
    simpa only [sq_abs] using F
  have Q:(n:ℝ)^2*angularWeight t*(u t)^2≤C^2/(a^2*(1-b^2)):=by
    apply (mul_le_mul_of_nonneg_left E2 (mul_nonneg (sq_nonneg (n:ℝ)) W)).trans
    have F:(n:ℝ)^2*angularWeight t*(C/(a*(n:ℝ)^2)*t^3)^2=C^2*t^4/(a^2*(n:ℝ)^2*(1-t^2)):=by
      unfold angularWeight ang;field_simp [A.ne',N0.ne',T.1.ne',G.ne'] <;> ring
    rw [F]
    have T2:t^2≤b^2:=(sq_le_sq₀ T.1.le B.le).mpr T.2
    have D1:1-b^2≤(n:ℝ)^2*(1-t^2):=by
      have L:1-b^2≤1-t^2:=by linarith only [T2]
      exact L.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right N2 G.le)
    apply (div_le_div_iff₀ (mul_pos (mul_pos (sq_pos_of_pos A) (sq_pos_of_pos N0)) G) (mul_pos (sq_pos_of_pos A) Gb)).mpr
    have V3:t^4≤1:=pow_le_one₀ X.1.le X.2.le
    have D2:=mul_le_mul V3 D1 Gb.le (show 0≤(1:ℝ) from zero_le_one)
    convert mul_le_mul_of_nonneg_left (D2.trans_eq (one_mul _)) (mul_nonneg (sq_nonneg C) (sq_nonneg a)) using 1 <;>ring
  unfold modeWeakPair
  change radialWeight t*deriv u t*deriv u t+(n:ℝ)^2*angularWeight t*u t*u t≤_
  rw [show radialWeight t*deriv u t*deriv u t=radialWeight t*(deriv u t)^2 by ring,
      show (n:ℝ)^2*angularWeight t*u t*u t=(n:ℝ)^2*angularWeight t*(u t)^2 by ring]
  exact (add_le_add R Q).trans_eq (by unfold D;ring)

#print axioms actual_mode_rim_slope_uniform_bound
#print axioms actual_mode_rim_uniform_energy
end AdS4CFT3.DiskQES.Angular
