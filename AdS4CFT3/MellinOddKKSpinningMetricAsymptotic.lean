import AdS4CFT3.MellinOddKKSpinningFreeRational
import AdS4CFT3.MellinOddKKSpinningEinsteinCut
/-!
# Large-spin normalization of each physical odd generalized-free channel

At fixed odd twist 2m+3 and allowed internal charge 2b+3 the full
free squared OPE grows as J^(2b+2). Its coefficient depends on both
the twist and the charge. This is the actual norm appearing in the
ACR optical unmixing, rather than a power-counting estimate obtained
by treating the six Gamma factors separately. It gives the exact
inverse-metric hierarchy for a bounded Einstein vertex.
-/
namespace AdS4CFT3.MellinOddKKSpinningMetricAsymptotic
open Filter
open scoped Topology
open MellinOddKKFiniteTwistCutFrame (free)
open MellinOddKKSpinningFreeNorm (spin)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSpinningFreeRational (lower middle upper newFactor)
open MellinOddKKRegularChargeContinuation (rising_pos)

def compact (a:ℚ):ℕ→ℚ→ℚ
  | 0,_=>1
  | k+1,t=>compact a k t*(1+(a+k)*t)
theorem compact_zero (a:ℚ) (k:ℕ):compact a k 0=1:=by induction k with
  | zero=>rfl
  | succ k ih=>simp [compact,ih]
theorem compact_cont (a:ℚ) (k:ℕ):Continuous (compact a k):=by
  induction k with
  | zero=>exact continuous_const
  | succ k ih=>exact ih.mul (continuous_const.add (continuous_const.mul continuous_id))
theorem homogeneous (a j:ℚ) (nz:j≠0) (k:ℕ):poch (a+j) k=j^k*compact a k j⁻¹:=by
  induction k with
  | zero=>simp [poch,compact]
  | succ k ih=>
    rw [poch,compact,pow_succ,ih]
    field_simp [nz] <;> ring

def profile (m b:ℕ) (t:ℚ):ℚ:=free m b*(2+t)*compact (lower m b) b t/poch (lower m b) b*
  (compact (middle m) (m+1) t/poch (middle m) (m+1))*
  (poch (upper m b) (m-b)/compact (upper m b) (m-b) t)
def scale (m b:ℕ):ℚ:=2*free m b*poch (upper m b) (m-b)/(poch (lower m b) b*poch (middle m) (m+1))
theorem at_zero (m b:ℕ):profile m b 0=scale m b:=by
  simp only [profile,compact_zero,add_zero,div_one,scale,div_eq_mul_inv,_root_.mul_inv_rev];ring
theorem profile_cont (m b:ℕ):ContinuousAt (profile m b) 0:=by
  have A:=((compact_cont (lower m b) b).continuousAt (x:=0))
  have B:=((compact_cont (middle m) (m+1)).continuousAt (x:=0))
  have C:=((compact_cont (upper m b) (m-b)).continuousAt (x:=0))
  have E:compact (upper m b) (m-b) 0≠0:=by rw [compact_zero];norm_num
  unfold profile
  have L:ContinuousAt (fun t:ℚ=>free m b*(2+t)*compact (lower m b) b t/poch (lower m b) b) 0:=
    (((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul A).div_const _
  exact (L.mul (B.div_const _)).mul (continuousAt_const.div C E)

theorem powers {m b:ℕ} (hb:b≤m) {j:ℚ} (nz:j≠0):
    (j*j^b*j^(m+1))/(j^(m-b)*j^(2*b+2))=1:=by
  apply (div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ nz) (pow_ne_zero _ nz))).2
  rw [← pow_succ',←pow_add,←pow_add]
  congr 1;omega

theorem exact_value {m b J:ℕ} (hb:b≤m) (hj:0<J):
    spin m b J/(J:ℚ)^(2*b+2)=profile m b (J:ℚ)⁻¹:=by
  let j:ℚ:=J
  have n:j≠0:=by change (J:ℚ)≠0;exact_mod_cast hj.ne'
  have e:2*j+1=j*(2+j⁻¹):=by field_simp [n] <;> ring
  rw [MellinOddKKSpinningFreeRational.metric hb]
  change free m b*newFactor m b j/j^(2*b+2)=profile m b j⁻¹
  unfold newFactor
  rw [homogeneous _ j n,homogeneous _ j n,homogeneous _ j n,e]
  calc
    _=(j*j^b*j^(m+1)/(j^(m-b)*j^(2*b+2)))*profile m b j⁻¹:=by
      simp only [profile,div_eq_mul_inv,_root_.mul_inv_rev];ring
    _=_:=by rw [powers hb n,one_mul]
theorem normalized {m b:ℕ} (hb:b≤m):Tendsto (fun J:ℕ=>spin m b J/(J:ℚ)^(2*b+2)) atTop (𝓝 (scale m b)):=by
  have X:Tendsto (fun J:ℕ=>(J:ℚ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have S:=(profile_cont m b).tendsto.comp X
  rw [at_zero] at S
  apply S.congr';filter_upwards [eventually_ge_atTop (1:ℕ)] with J h using (exact_value hb h).symm
theorem positive {m b:ℕ} (hb:b≤m):0<scale m b:=by
  have lo:0<lower m b:=by
    unfold lower
    have R:(b:ℚ)≤m:=by exact_mod_cast hb
    linarith
  have md:0<middle m:=by unfold middle;positivity
  have hi:0<upper m b:=by unfold upper;positivity
  unfold scale;exact div_pos
    (mul_pos (mul_pos (by norm_num) (MellinOddKKSpinningEinsteinCut.free_positive _ _)) (rising_pos _ hi))
    (mul_pos (rising_pos _ lo) (rising_pos _ md))
/-- A vertex may have either orientation: only its square enters the
pure Einstein cut. The asserted vertex limit is an explicit input. -/
theorem channel {m b:ℕ} (hb:b≤m) (v:ℕ→ℚ) {vlim:ℚ} (hv:Tendsto v atTop (𝓝 vlim)):
    Tendsto (fun J:ℕ=>(J:ℚ)^(2*b+2)*(2*(v J)^2/spin m b J)) atTop (𝓝 (2*vlim^2/scale m b)):=by
  have Z:=((tendsto_const_nhds (x:=(2:ℚ))).mul (hv.pow 2)).div (normalized hb) (positive hb).ne'
  apply Z.congr';filter_upwards with J
  simp only [Pi.div_apply,Pi.mul_apply,div_eq_mul_inv,_root_.mul_inv_rev,inv_inv];ring
#print axioms normalized
#print axioms channel
end AdS4CFT3.MellinOddKKSpinningMetricAsymptotic
