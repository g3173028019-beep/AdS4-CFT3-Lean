import AdS4CFT3.EdgeVirialGrand
/-! # A marked, source-sensitive fluctuation observable of the ABJM point process
For r>0, the probe t^N exp((1−r)Σ yᵢ) shifts the actual imaginary source
and the fugacity. This identity includes unbounded exponential tests. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Virial
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def probe(t r:ℝ):Grand.Test:=fun n y=>t^n*exp ((1-r)*total y)
def joint(k:ℕ)(m z t r T:ℝ):=Grand.expct k m z T (probe t r)
lemma positive_source {k:ℕ} (hk:0<k) (n:ℕ)(m:ℝ){T:ℝ}(hT:1≤T):
    (Mixed.sourceZ k n m (Complex.I*w T)).re=LDP.Z k n m (w T):=by
  rw [Mixed.source_eq hk n m (by simpa [Complex.mul_im] using admissible hT),Mixed.positive_fredholm hk];rfl
lemma tilted_mask {k n:ℕ}(m t:ℝ){T r:ℝ}(hT:0<T)(hr:0<r)(x:Vec n):
    probe t r n (rescale T x)*Mixed.mask (w T) (LDP.a m) k x=t^n*Mixed.mask (w (T/r)) (LDP.a m) k x:=by
  have ht:total (rescale T x)=(2*T)⁻¹*total x:=by simp only [rescale,total,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  have he:(1-r)*total (rescale T x)= -(w T-w (T/r))*LDP.obs x:=by rw [ht];unfold w LDP.obs;field_simp;ring
  rw [LDP.reweight m (w (T/r)) (w T) x]
  unfold probe;rw [he];ring
lemma marked_expect {k:ℕ} (hk:0<k) (n:ℕ)(m t:ℝ){T r:ℝ}(hT:1≤T)(hr:0<r):
    expect k n m T (probe t r n)=t^n*LDP.raw k n m (w (T/r))/LDP.raw k n m (w T):=by
  have hp:=LDP.raw_pos hk n m (admissible hT)
  have hc:Measurable (fun x:Vec n=>ENNReal.ofReal (Mixed.mask (w T) (LDP.a m) k x/LDP.raw k n m (w T))):=
    ENNReal.measurable_ofReal.comp ((Mixed.mask_cont hk _ _ n).div_const _).measurable
  unfold expect LDP.law
  rw [integral_withDensity_eq_integral_toReal_smul hc (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Mixed.nonneg hk _ _ _) hp.le),smul_eq_mul]
  have he(x:Vec n):Mixed.mask (w T) (LDP.a m) k x/LDP.raw k n m (w T)*probe t r n (rescale T x)=
      (t^n*Mixed.mask (w (T/r)) (LDP.a m) k x)/LDP.raw k n m (w T):=by rw [←tilted_mask m t (by linarith:0<T) hr];ring
  change (∫x:Vec n,(Mixed.mask (w T) (LDP.a m) k x/LDP.raw k n m (w T))*probe t r n (rescale T x))=_
  simp_rw [he];rw [integral_div,integral_const_mul,←LDP.raw_eq]
lemma shifted_term {k:ℕ} (hk:0<k) (n:ℕ) (m z t:ℝ) {T r:ℝ}(hr:0<r)(hT:1≤T)(hR:1≤T/r):
    Grand.term k n m z T (probe t r n)=((z*t/r)/(T/r))^n*(Mixed.sourceZ k n m (Complex.I*w (T/r))).re:=by
  have hp:=LDP.Z_pos hk n m (admissible hT)
  have ht:0<T:=by linarith
  unfold Grand.term
  rw [marked_expect hk n m t hT hr,positive_source hk n m hT,positive_source hk n m hR]
  have hh:((z*t/r)/(T/r))=z/T*t:=by field_simp
  rw [hh,mul_pow];unfold LDP.raw;field_simp [hp.ne'] <;> ring
theorem joint_shift {k:ℕ} (hk:0<k) (m z t:ℝ) {T r:ℝ}(hr:0<r)(hT:1≤T)(hR:1≤T/r):
    joint k m z t r T=Grand.Xi k m (z*t/r) (T/r)/Grand.Xi k m z T:=by
  unfold joint Grand.expct Grand.numerator Grand.Xi
  simp_rw [shifted_term hk _ m z t hr hT hR]
lemma joint_integrable {k:ℕ}(hk:0<k)(m:ℝ){z t r T:ℝ}(hz:0≤z)(ht:0≤t)(hr:0<r)(hT:1≤T)(hR:1≤T/r):
    Summable (fun n=>Grand.term k n m z T (probe t r n)):=by
  have hh:=Grand.sum_exists hk m (div_nonneg (mul_nonneg hz ht) hr.le) hR (fun _ _=>1) (C:=1) (by simp)
  exact hh.congr fun n=>by rw [Grand.one_term hk n m _ hR,shifted_term hk _ m z t hr hT hR]
end AdS4CFT3.MassGas.Edge.Virial
