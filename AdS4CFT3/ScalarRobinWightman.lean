import AdS4CFT3.ScalarRobinReflection
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Distribution.TemperedDistribution

/-! Positive-energy reconstruction in three Lorentzian boundary dimensions:
the actual continuum two-point density is bounded, tempered, carried by
the future cone, and produces the Euclidean correlator under the positive
energy Laplace transform. The energy measure used below is dE, not dE/(2π). -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real ComplexConjugate MeasureTheory Set Filter
open scoped Topology ENNReal SchwartzMap
noncomputable section

def peak (s f:ℝ):ℝ:=sin (π*s)/(2*π*f*(1+cos (π*s)))
private theorem angle_cos {s:ℝ}(hs:0<s)(ht:s<1):0<1+cos (π*s) := by
  have H:=cos_lt_cos_of_nonneg_of_le_pi (mul_pos pi_pos hs).le (le_refl π) (mul_lt_of_lt_one_right pi_pos ht)
  rw[cos_pi] at H;linarith
theorem peak_pos {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f):0<peak s f :=
  div_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs) (mul_lt_of_lt_one_right pi_pos ht)) (mul_pos (by positivity) (angle_cos hs ht))

/-- Sharp global bound of the positive spectral weight. Its peak occurs
where the deformation and the undeformed inverse response have equal size. -/
theorem density_le_peak {s f c t:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hT:0<t):
    density s f c t≤peak s f := by
  let a:=c*t^s;let S:=sin (π*s);let C:=cos (π*s)
  have ha:0<a:=mul_pos hc (rpow_pos_of_pos hT _)
  have hS:0<S:=sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs) (mul_lt_of_lt_one_right pi_pos ht)
  have hC:0<1+C:=angle_cos hs ht
  have hden:0<(f+a*C)^2+(a*S)^2:=add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos ha hS))
  have hfac:(f+a*C)^2+(a*S)^2=2*f*a*(1+C)+(f-a)^2:=by
    have trig:S^2+C^2=1:=sin_sq_add_cos_sq _;linear_combination a^2*trig
  change a*S/(π*((f+a*C)^2+(a*S)^2))≤S/(2*π*f*(1+C))
  apply (div_le_div_iff₀ (mul_pos pi_pos hden) (by positivity)).2
  rw[hfac];nlinarith [mul_nonneg (mul_pos pi_pos hS).le (sq_nonneg (f-a))]

theorem density_at_peak {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):
    density s f c ((f/c)^(1/s))=peak s f := by
  have hh:((f/c)^(1/s))^s=f/c:=by rw[←rpow_mul (div_pos hf hc).le,one_div_mul_cancel hs.ne',rpow_one]
  have hp:=angle_cos hs ht;have hS:=sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs) (mul_lt_of_lt_one_right pi_pos ht)
  unfold density cutImag cutReal peak;rw[hh,show c*(f/c)=f by field_simp]
  have hA:(f+f*cos (π*s))^2+(f*sin (π*s))^2=2*f^2*(1+cos (π*s)):=by linear_combination f^2*sin_sq_add_cos_sq (π*s)
  rw[hA];field_simp

/-- Squared-mass → positive-energy Jacobian; the equality and absolute
convergence both hold at every positive Euclidean time including q=0. -/
theorem positive_energy_Laplace {s f c q τ:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(hτ:0<τ):
    IntegrableOn (fun E=>density s f c (E^2-q)*exp (-E*τ)) (Ioi (√q)) ∧
    timeKernel s f c q τ=∫E in Ioi (√q),density s f c (E^2-q)*exp (-E*τ) := by
  let A:=Ioi (√q);let F:=fun E:ℝ=>E^2-q;let H:=fun t=>timeIntegrand s f c q t τ
  have hd(E:ℝ)(_h:E∈A):HasDerivWithinAt F (2*E) A E:=by
    simpa only[F,Nat.cast_ofNat,Nat.reduceSub,pow_one] using ((hasDerivAt_pow 2 E).sub_const q).hasDerivWithinAt (s:=A)
  have hmon:MonotoneOn F A:=by intro x hx y hy hxy;exact sub_le_sub_right (pow_le_pow_left₀ ((sqrt_nonneg q).trans hx.le) hxy _) q
  have him:F '' A=Ioi (0:ℝ):=by
    ext t;constructor
    · rintro ⟨E,hE,rfl⟩;have h:(√q)^2<E^2:=sq_lt_sq' (by linarith[(sqrt_nonneg q),(show √q<E from hE)]) hE
      simpa only[F,mem_Ioi,sq_sqrt hq,sub_pos] using h
    · intro hT;have hQ:0≤q+t:=(add_pos_of_nonneg_of_pos hq hT).le
      exact ⟨√(q+t),sqrt_lt_sqrt hq (lt_add_of_pos_right q hT),by unfold F;rw[sq_sqrt hQ];ring⟩
  have hgi:IntegrableOn H (F '' A):=him ▸ timeIntegrand_slice hs ht hf hc hq hτ
  have hA(E:ℝ)(hE:E∈A):(2*E) • H (F E)=density s f c (E^2-q)*exp (-E*τ) := by
    have he:0<E:=(sqrt_nonneg q).trans_lt hE
    have Hm:massEnergy q (F E)=E:=by unfold massEnergy F;rw[show q+(E^2-q)=E^2 by ring,Real.sqrt_sq he.le]
    unfold H timeIntegrand massiveTime;rw[Hm,abs_of_pos hτ];unfold F;rw[smul_eq_mul];field_simp
  have hh:=integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hmon H
  rw[him] at hh
  exact ⟨((integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi hd hmon H).1 hgi).congr_fun hA measurableSet_Ioi,
    hh.trans (setIntegral_congr_fun measurableSet_Ioi hA)⟩

abbrev Momentum := ℝ × EuclideanSpace ℝ (Fin 2)
local instance momHaar : (volume (α:=Momentum)).IsAddHaarMeasure := by
  change ((volume (α:=ℝ)).prod (volume (α:=EuclideanSpace ℝ (Fin 2)))).IsAddHaarMeasure
  infer_instance

def futureCone :Set Momentum:={k|‖k.2‖<k.1}
def massSquared (k:Momentum):ℝ:=k.1^2-‖k.2‖^2
def wightmanDensity (s f c:ℝ)(k:Momentum):ℝ:= by
  classical
  exact if k∈futureCone then density s f c (massSquared k) else 0
theorem future_open:IsOpen futureCone:=isOpen_lt (continuous_norm.comp continuous_snd) continuous_fst
theorem positive_mass {k:Momentum}(hk:k∈futureCone):0<massSquared k:=
  sub_pos.mpr (sq_lt_sq' (by linarith[(norm_nonneg k.2),(show ‖k.2‖<k.1 from hk)]) hk)

theorem wightman_positive_iff {s c:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(f:ℝ)(k:Momentum):
    0<wightmanDensity s f c k ↔ k∈futureCone:=by
  by_cases h:k∈futureCone
  · simp [wightmanDensity,h,density_pos hs ht hc (positive_mass h) f]
  · simp [wightmanDensity,h]

theorem wightman_meas (s f c:ℝ):Measurable (wightmanDensity s f c):=by
  unfold wightmanDensity;apply Measurable.ite future_open.measurableSet
  · exact (density_measurable s f c).comp (by unfold massSquared;fun_prop)
  · exact measurable_const
theorem wightman_memLp {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):
    MemLp (fun k:Momentum=>(wightmanDensity s f c k:ℂ)) ⊤ volume := by
  apply memLp_top_of_bound (Complex.measurable_ofReal.comp (wightman_meas s f c)).aestronglyMeasurable (peak s f)
  apply Eventually.of_forall;intro k;change ‖(wightmanDensity s f c k:ℂ)‖≤peak s f;by_cases h:k∈futureCone
  · rw[Complex.norm_real,wightmanDensity,if_pos h,Real.norm_of_nonneg (density_pos hs ht hc (positive_mass h) f).le]
    exact density_le_peak hs ht hf hc (positive_mass h)
  · rw[wightmanDensity,if_neg h,Complex.ofReal_zero,norm_zero];exact (peak_pos hs ht hf).le

/-- The positive-energy Lorentzian two-point spectrum as an actual
continuous complex-linear functional on Schwartz test functions. -/
def wightman {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):𝓢'(Momentum,ℂ):=
  Lp.toTemperedDistribution ((wightman_memLp hs ht hf hc).toLp (fun k:Momentum=>(wightmanDensity s f c k:ℂ)))

theorem wightman_apply {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(φ:𝓢(Momentum,ℂ)):
    wightman hs ht hf hc φ=∫k:Momentum,φ k*(wightmanDensity s f c k:ℂ) := by
  unfold wightman;rw[Lp.toTemperedDistribution_apply]
  apply integral_congr_ae;filter_upwards [(wightman_memLp hs ht hf hc).coeFn_toLp] with k hk
  rw[hk];rfl

theorem spectral_support {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(φ:𝓢(Momentum,ℂ))(hφ:∀k∈futureCone,φ k=0):
    wightman hs ht hf hc φ=0 := by
  rw[wightman_apply];apply integral_eq_zero_of_ae
  apply Eventually.of_forall;intro k;change φ k*(wightmanDensity s f c k:ℂ)=0;by_cases h:k∈futureCone
  · rw[hφ k h,zero_mul]
  · simp [wightmanDensity,h]

theorem positive_spectrum {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(φ:𝓢(Momentum,ℂ))(hφ:∀k,0≤(φ k).re):
    0≤(wightman hs ht hf hc φ).re := by
  rw[wightman_apply]
  have hI:Integrable (fun k:Momentum=>φ k*(wightmanDensity s f c k:ℂ)) := by
    apply (φ.integrable.norm.mul_const (peak s f)).mono' (φ.continuous.measurable.mul (Complex.measurable_ofReal.comp (wightman_meas _ _ _))).aestronglyMeasurable
    apply Eventually.of_forall;intro k;change ‖φ k*(wightmanDensity s f c k:ℂ)‖≤_;rw[norm_mul,Complex.norm_real]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases h:k∈futureCone
    · rw[wightmanDensity,if_pos h,Real.norm_of_nonneg (density_pos hs ht hc (positive_mass h) f).le];exact density_le_peak hs ht hf hc (positive_mass h)
    · rw[wightmanDensity,if_neg h,norm_zero];exact (peak_pos hs ht hf).le
  have H:(∫k:Momentum,(φ k*(wightmanDensity s f c k:ℂ)).re)=(∫k:Momentum,φ k*(wightmanDensity s f c k:ℂ)).re:=integral_re hI
  rw[←H];apply integral_nonneg;intro k
  change 0≤(φ k*(wightmanDensity s f c k:ℂ)).re
  rw[Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply mul_nonneg (hφ k);by_cases h:k∈futureCone
  · exact ((wightman_positive_iff hs ht hc f k).2 h).le
  · simp[wightmanDensity,h]

#print axioms positive_energy_Laplace
#print axioms positive_spectrum
#print axioms spectral_support
end
end AdS4CFT3.Scalar.RobinSpectral
