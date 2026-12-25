import AdS4CFT3.TwoSourceDictionary
/-! # The rank-varying probability law at arbitrary real momentum mass
The coordinate sum has sign +Σx/2 with the imaginary mass iw in the
original oriented source convention. All tilts are actual determinants. -/
noncomputable section
namespace AdS4CFT3.MassGas.LDP
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def a (m:ℝ):=|(-π*m)/2|
def Z (k n:ℕ) (m w:ℝ):=Mixed.Z w (a m) k n
def raw (k n:ℕ) (m w:ℝ):=(n.factorial:ℝ)*Z k n m w
def obs {n:ℕ}(x:Vec n):=total x/2
def X {n:ℕ}(x:Vec n):=obs x/Tilt.size n
def law (k n:ℕ) (m w:ℝ):Measure (Vec n):=volume.withDensity
  (fun x=>ENNReal.ofReal (Mixed.mask w (a m) k x/raw k n m w))
def P (k n:ℕ) (m w:ℝ) (E:Set ℝ):=(law k n m w).real (X ⁻¹' E)
lemma ex_cont (n:ℕ):Continuous (@X n):= (total_cont.div_const 2).div_const _
lemma Z_pos {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) {w:ℝ} (hw:|w|<1):0<Z k n m w:=Mixed.Zpos hk hw _ _
lemma raw_pos {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) {w:ℝ} (hw:|w|<1):0<raw k n m w:=mul_pos (by positivity) (Z_pos hk n m hw)
lemma raw_eq (k n:ℕ) (m w:ℝ):raw k n m w=∫x:Vec n,Mixed.mask w (a m) k x:=by
  unfold raw Z Mixed.Z;field_simp
lemma prob_real {k n:ℕ} (hk:0<k) (m:ℝ) {w:ℝ} (hw:|w|<1) {E:Set ℝ} (hE:MeasurableSet E):
    P k n m w E=(∫x:Vec n in X ⁻¹' E,Mixed.mask w (a m) k x)/raw k n m w:=by
  have hp:=raw_pos hk n m hw
  have h:=((Mixed.mask_int hk hw (a m) n).div_const (raw k n m w)).integrableOn (s:=X ⁻¹' E)
  rw [P,Measure.real,law,withDensity_apply _ (hE.preimage (ex_cont n).measurable),
    ←ofReal_integral_eq_lintegral_ofReal h (.of_forall fun x=>div_nonneg (Mixed.nonneg hk _ _ _) hp.le),
    ENNReal.toReal_ofReal (integral_nonneg (fun x=>div_nonneg (Mixed.nonneg hk _ _ _) hp.le)),integral_div]
lemma probability {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) {w:ℝ} (hw:|w|<1):IsProbabilityMeasure (law k n m w) where
  measure_univ:=by
    have hp:=raw_pos hk n m hw
    rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ←ofReal_integral_eq_lintegral_ofReal ((Mixed.mask_int hk hw (a m) n).div_const _)
        (.of_forall fun x=>div_nonneg (Mixed.nonneg hk _ _ _) hp.le),integral_div,←raw_eq,div_self hp.ne',ENNReal.ofReal_one]
lemma size_pos {n:ℕ} (hn:0<n):0<Tilt.size n:=by unfold Tilt.size;positivity
lemma size_inf:Tendsto Tilt.size atTop atTop:=by
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn':(1:ℝ)≤n:=by exact_mod_cast hn
  have hroot:=sqrt_le_sqrt hn'
  rw [sqrt_one] at hroot;unfold Tilt.size;nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr hroot)]
lemma reweight {k n:ℕ} (m w v:ℝ) (x:Vec n):
    Mixed.mask w (a m) k x=exp (-(v-w)*obs x)*Mixed.mask v (a m) k x:=by
  unfold Mixed.mask Tilt.maskedMinor obs
  rw [←mul_assoc,←mul_assoc,←exp_add];congr 3;ring
theorem compare {k n:ℕ} (hk:0<k) (hn:0<n) (m c:ℝ) {w v:ℝ} (hw:|w|<1) (hv:|v|<1)
    {E:Set ℝ} (hE:MeasurableSet E) (h:∀x∈E,c≤(v-w)*x):
    P k n m w E≤exp (-c*Tilt.size n)*(Z k n m v/Z k n m w)*P k n m v E:=by
  have hs:=size_pos hn;have hwp:=Z_pos hk n m hw;have hvp:=Z_pos hk n m hv
  have he (x:Vec n) (hx:x∈X ⁻¹' E):Mixed.mask w (a m) k x≤exp (-c*Tilt.size n)*Mixed.mask v (a m) k x:=by
    rw [reweight m w v x];apply mul_le_mul_of_nonneg_right _ (Mixed.nonneg hk _ _ _)
    apply exp_le_exp.mpr;have H:=mul_le_mul_of_nonneg_right (h _ hx) hs.le
    simp only [X,div_eq_mul_inv] at H;field_simp [hs.ne'] at H
    linarith
  have hi:=(Mixed.mask_int hk hw (a m) n).integrableOn (s:=X ⁻¹' E)
  have hj:=(Mixed.mask_int hk hv (a m) n).integrableOn (s:=X ⁻¹' E)
  have H:=setIntegral_mono_on hi (hj.const_mul _) (hE.preimage (ex_cont n).measurable) he
  rw [integral_const_mul] at H
  rw [prob_real hk m hw hE,prob_real hk m hv hE]
  apply (div_le_div_of_nonneg_right H (raw_pos hk n m hw).le).trans_eq
  unfold raw;field_simp [hwp.ne',hvp.ne'] <;> ring
end AdS4CFT3.MassGas.LDP
