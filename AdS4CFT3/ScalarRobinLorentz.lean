import AdS4CFT3.ScalarRobinCut

/-! Lorentzian continuation of the finite-coupling two-point response.
Upper frequency half-plane analyticity for stable coupling, the open
timelike/spacelike boundary limits, and an actual tachyonic simple pole
for negative coupling (not the point-value of Lean's totalized inverse). -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real Set Filter
open scoped Topology
noncomputable section

def invariant (q:ℝ)(ω:ℂ):ℂ:=(q:ℂ)-ω^2
def lorentzResponse (s f c q:ℝ)(ω:ℂ):ℂ:=response s f c (invariant q ω)
def lorentzDenom (s f c q:ℝ)(ω:ℂ):ℂ:=(f:ℂ)+(c:ℂ)*(invariant q ω)^(s:ℂ)

theorem invariant_re (q:ℝ)(ω:ℂ):(invariant q ω).re=q-ω.re^2+ω.im^2 := by simp only[invariant,pow_two,Complex.sub_re,Complex.ofReal_re,Complex.mul_re];ring
theorem invariant_im (q:ℝ)(ω:ℂ):(invariant q ω).im= -2*ω.re*ω.im := by simp only[invariant,pow_two,Complex.sub_im,Complex.ofReal_im,Complex.mul_im];ring

theorem upper_slit {q:ℝ}(hq:0≤q){ω:ℂ}(hw:0<ω.im):invariant q ω∈Complex.slitPlane := by
  rw[Complex.mem_slitPlane_iff,invariant_re,invariant_im]
  by_cases hr:ω.re=0
  · left;rw[hr];nlinarith[sq_pos_of_pos hw]
  · right;exact mul_ne_zero (mul_ne_zero (by norm_num) hr) hw.ne'

theorem retarded_analytic {s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q){ω:ℂ}(hw:0<ω.im):
    AnalyticAt ℂ (lorentzResponse s f c q) ω := by
  apply DifferentiableOn.analyticAt (s:={z:ℂ|0<z.im}) _ ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw)
  intro z hz
  have hI:DifferentiableAt ℂ (invariant q) z:=by unfold invariant;fun_prop
  exact ((analytic_response hs ht hf hc (upper_slit hq hz)).comp z hI).differentiableWithinAt

theorem Wick_axis (s f c q η:ℝ)(h:0≤q+η^2):
    lorentzResponse s f c q ((η:ℂ)*Complex.I)=(1/(f+c*(q+η^2)^s):ℝ) := by
  have hi:invariant q ((η:ℂ)*Complex.I)=((q+η^2:ℝ):ℂ):=by unfold invariant;rw[mul_pow,Complex.I_sq];push_cast;ring
  unfold lorentzResponse response;rw[hi,←Complex.ofReal_cpow h];push_cast;rw[one_div]

/-- Spacelike real response. At timelike positive (negative) frequency the
upper frequency half plane approaches the lower (upper) squared-momentum cut. -/
theorem spacelike_limit {s f c q E:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hsp:E^2<q):
    Tendsto (lorentzResponse s f c q) (𝓝[{z:ℂ|0<z.im}] (E:ℂ)) (𝓝 ((1/(f+c*(q-E^2)^s):ℝ):ℂ)) := by
  have hsL:invariant q (E:ℂ)∈Complex.slitPlane:=Or.inl (by rw[invariant_re];simp;linarith)
  have hI:ContinuousAt (invariant q) (E:ℂ):=by unfold invariant;fun_prop
  have H:=((analytic_response hs ht hf hc hsL).continuousAt.comp hI).continuousWithinAt (s:={z:ℂ|0<z.im})
  have he:response s f c (invariant q (E:ℂ))=((1/(f+c*(q-E^2)^s):ℝ):ℂ):=by
    unfold response invariant;rw[show (q:ℂ)-(E:ℂ)^2=((q-E^2:ℝ):ℂ) by push_cast;rfl,←Complex.ofReal_cpow (sub_pos.mpr hsp).le];push_cast;rw[one_div]
  exact he ▸ H.tendsto

private theorem cut_germ {q E:ℝ}(hn:E≠0):
    Tendsto (invariant q) (𝓝[{z:ℂ|0<z.im}] (E:ℂ))
      (𝓝[{z:ℂ|if 0<E then z.im<0 else 0<z.im}] ((-(E^2-q):ℝ):ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  have hbase:ContinuousAt (invariant q) (E:ℂ):=by unfold invariant;fun_prop
  constructor
  · have he:invariant q (E:ℂ)=((-(E^2-q):ℝ):ℂ):=by unfold invariant;push_cast;ring
    exact he ▸ hbase.continuousWithinAt.tendsto
  · have hU:∀ᶠ z:ℂ in 𝓝[{z:ℂ|0<z.im}] (E:ℂ),0<z.im:=self_mem_nhdsWithin
    by_cases hE:0<E
    · have hr:∀ᶠ z:ℂ in 𝓝 (E:ℂ),0<z.re:=Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hE)
      filter_upwards [hr.filter_mono nhdsWithin_le_nhds,hU] with z hz hzi
      simp only[Set.mem_setOf_eq,if_pos hE,invariant_im];nlinarith[mul_pos hz hzi]
    · have hneg:E<0:=lt_of_le_of_ne (le_of_not_gt hE) hn
      have hr:∀ᶠ z:ℂ in 𝓝 (E:ℂ),z.re<0:=Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hneg)
      filter_upwards [hr.filter_mono nhdsWithin_le_nhds,hU] with z hz hzi
      simp only[Set.mem_setOf_eq,if_neg hE,invariant_im];nlinarith[mul_neg_of_neg_of_pos hz hzi]

theorem timelike_limit {s c q E:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(hq:0≤q)(hT:q<E^2)(f:ℝ):
    Tendsto (lorentzResponse s f c q) (𝓝[{z:ℂ|0<z.im}] (E:ℂ))
      (𝓝 (cutValue s f c (E^2-q) (if 0<E then -1 else 1))) := by
  have hE:E≠0:=by intro h;rw[h] at hT;nlinarith
  have H:=cut_boundary_limits hs ht hc (sub_pos.mpr hT) f
  have G:=cut_germ (q:=q) hE
  split_ifs with he
  · simp only[if_pos he] at G;exact H.2.comp G
  · simp only[if_neg he] at G;exact H.1.comp G

def unstableScale (s f c:ℝ):ℝ:=((-f)/c)^(1/s)
def unstableFrequency (s f c q:ℝ):ℂ:=(√(unstableScale s f c-q):ℝ)*Complex.I
def poleSlope (s f c q:ℝ):ℂ:=(c:ℂ)*((s:ℂ)*(unstableScale s f c:ℂ)^((s:ℂ)-1)*(-2*unstableFrequency s f c q))

/-- A negative mixed coupling gives a true simple pole of the continuation
at i√(u−q), u=(−f/c)^(1/s), for each q<u. Its punctured residue is nonzero. -/
theorem unstable_simple_pole {s f c q:ℝ}(hs:0<s)(hf:f<0)(hc:0<c)(hq:q<unstableScale s f c):
    0<(unstableFrequency s f c q).im ∧ lorentzDenom s f c q (unstableFrequency s f c q)=0 ∧
    poleSlope s f c q≠0 ∧ Tendsto (fun ω:ℂ=>(ω-unstableFrequency s f c q)*lorentzResponse s f c q ω)
      (𝓝[≠] (unstableFrequency s f c q)) (𝓝 (poleSlope s f c q)⁻¹) := by
  let u:=unstableScale s f c;let w:=unstableFrequency s f c q
  have hu:0<u:=rpow_pos_of_pos (div_pos (neg_pos.mpr hf) hc) _
  have hus:u^s=(-f)/c:=by unfold u unstableScale;rw[←Real.rpow_mul (div_pos (neg_pos.mpr hf) hc).le,one_div_mul_cancel hs.ne',Real.rpow_one]
  have him:0<w.im:=by simp only[w,unstableFrequency,Complex.mul_I_im,Complex.ofReal_re];exact sqrt_pos.mpr (sub_pos.mpr hq)
  have hw:w≠0:=by intro h;rw[h,Complex.zero_im] at him;exact lt_irrefl _ him
  have hi:invariant q w=(u:ℂ):=by
    unfold invariant w unstableFrequency;rw[mul_pow,Complex.I_sq,←Complex.ofReal_pow,Real.sq_sqrt (sub_pos.mpr hq).le];unfold u;push_cast;ring
  have hD:lorentzDenom s f c q w=0:=by unfold lorentzDenom;rw[hi,←Complex.ofReal_cpow hu.le,hus];push_cast;field_simp;ring
  have huC:(u:ℂ)≠0:=by exact_mod_cast hu.ne'
  have hsC:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  have hcC:(c:ℂ)≠0:=by exact_mod_cast hc.ne'
  have hsl:poleSlope s f c q≠0:=mul_ne_zero hcC (mul_ne_zero (mul_ne_zero hsC (Complex.cpow_ne_zero_iff.mpr (Or.inl huC))) (mul_ne_zero (by norm_num) hw))
  have hid:HasDerivAt (invariant q) (-2*w) w:=by
    convert (hasDerivAt_pow 2 w).const_sub (q:ℂ) using 1 <;> first | rfl | ring | (simp;ring)
  have hd:HasDerivAt (lorentzDenom s f c q) (poleSlope s f c q) w:=by
    have hiS:invariant q w∈Complex.slitPlane:=by rw[hi];exact Or.inl hu
    have hd' := (((hid.cpow_const (c:=(s:ℂ)) hiS).const_mul (c:ℂ)).const_add (f:ℂ))
    rw[hi] at hd';exact hd'
  refine ⟨him,hD,hsl,?_⟩
  have H:=hd.tendsto_slope.inv₀ hsl
  exact H.congr (fun z=>by rw[slope_def_field,hD,sub_zero,inv_div];unfold lorentzResponse response lorentzDenom;ring)

#print axioms retarded_analytic
#print axioms timelike_limit
#print axioms unstable_simple_pole
end
end AdS4CFT3.Scalar.RobinSpectral
