import AdS4CFT3.TwistedForceLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
/-! # Uniform control of the spiral principal logarithm
The microscopic moving phase and exponential ordinate form one complex
ray with exponent −D+iw. For a limiting phase not on the cut and w→0,
every point on the half-line stays a controlled distance from the pole.
The second derivative has a uniform exponentially decaying majorant. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Filter Set MeasureTheory
open scoped Topology
def slope (D w:ℝ):ℂ:= -(D:ℂ)+(w:ℂ)*I
def wave (θ D w x:ℝ):ℂ:=phase θ*Complex.exp (slope D w*(x:ℂ))
def spiral (θ D w x:ℝ):ℂ:= -Complex.log (1-wave θ D w x)
def spD (θ D w x:ℝ):ℂ:=slope D w*wave θ D w x/(1-wave θ D w x)
def spDD (θ D w x:ℝ):ℂ:=(slope D w)^2*wave θ D w x/(1-wave θ D w x)^2
theorem unit_cis (θ:ℝ):phase θ=Complex.exp ((θ:ℂ)*I):=by unfold phase;rw [Complex.ofReal_cos,Complex.ofReal_sin,Complex.exp_mul_I]
theorem norm_wave (θ D w x:ℝ):‖wave θ D w x‖=Real.exp (-D*x):=by
  unfold wave slope;rw [norm_mul,norm_phase,one_mul,Complex.norm_exp];simp
theorem wave_node (θ D w x:ℝ):1-wave θ D w x=node (θ+w*x) (-D*x):=by
  unfold wave node slope;rw [Complex.ofReal_exp,unit_cis,unit_cis,←Complex.exp_add,←Complex.exp_add];congr 2;push_cast;ring
theorem gap_point {θ ψ D w x:ℝ}(hD:0<D)(hx:0≤x):
    min 1 (1-Real.cos θ)-(|ψ-θ|+|w|/D)≤(1-wave ψ D w x).re:=by
  let r:=Real.exp (-D*x)
  have hp:0≤r:=(Real.exp_pos _).le
  have hr:r≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) hx)
  have hx':r*x≤1/D:=by
    have h:=Real.add_one_le_exp (D*x)
    unfold r;rw [neg_mul,Real.exp_neg,le_div_iff₀ hD,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)];nlinarith
  have core:min 1 (1-Real.cos θ)≤1-r*Real.cos θ:=by
    by_cases h:0≤Real.cos θ
    · exact (min_le_right ..).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) h])
    · exact (min_le_left ..).trans (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hp (le_of_not_ge h)])
  have e:Real.cos (ψ+w*x)-Real.cos θ≤|ψ-θ|+|w| *x:=by
    calc
      _≤|Real.cos (ψ+w*x)-Real.cos θ|:=le_abs_self _
      _≤|ψ+w*x-θ|:=Real.abs_cos_sub_cos_le _ _
      _=|(ψ-θ)+w*x|:=by congr 1;ring
      _≤|ψ-θ|+|w*x|:=abs_add_le _ _
      _=_:=by rw [abs_mul,abs_of_nonneg hx]
  have wbound:r*(Real.cos (ψ+w*x)-Real.cos θ)≤|ψ-θ|+|w|/D:=by
    calc
      _≤r*(|ψ-θ|+|w| *x):=mul_le_mul_of_nonneg_left e hp
      _=r*|ψ-θ|+|w| *(r*x):=by ring
      _≤1*|ψ-θ|+|w| *(1/D):=add_le_add (mul_le_mul_of_nonneg_right hr (abs_nonneg _)) (mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
      _=_:=by ring
  rw [wave_node,node_re];change _≤1-r*Real.cos (ψ+w*x);nlinarith
theorem spiral_gap {θ D:ℝ}(hD:0<D)(hc:Real.cos θ<1){ψ w:ℕ→ℝ}
    (hp:Tendsto ψ atTop (𝓝 θ))(hw:Tendsto w atTop (𝓝 0)):
    ∃c>0,∀ᶠ N in atTop,∀x,0≤x→c≤(1-wave (ψ N) D (w N) x).re:=by
  let g:=min 1 (1-Real.cos θ)
  have hg:0<g:=lt_min (by norm_num) (sub_pos.mpr hc)
  have hlim:Tendsto (fun N=>|ψ N-θ|+|w N|/D) atTop (𝓝 0):=by
    simpa using (hp.sub_const θ).abs.add (hw.abs.div_const D)
  refine ⟨g/2,by positivity,?_⟩
  filter_upwards [hlim.eventually (Iio_mem_nhds (show 0<g/2 by positivity))] with N H
  intro x hx;have e:=gap_point (ψ:=ψ N) (θ:=θ) (w:=w N) hD hx
  change g-(|ψ N-θ|+|w N|/D)≤_ at e
  change |ψ N-θ|+|w N|/D<g/2 at H;linarith
theorem deriv_wave (θ D w x:ℝ):HasDerivAt (wave θ D w) (slope D w*wave θ D w x) x:=by
  have e:HasDerivAt (fun s:ℝ=>(slope D w)*(s:ℂ)) (slope D w) x:=by
    simpa using ((hasDerivAt_id (x:ℂ)).const_mul (slope D w)).comp_ofReal
  convert e.cexp.const_mul (phase θ) using 1 <;> first | rfl | (unfold wave;ring)
theorem deriv_spiral {θ D w x:ℝ}(hx:0<(1-wave θ D w x).re):
    HasDerivAt (spiral θ D w) (spD θ D w x) x:=by
  have hs:1-wave θ D w x∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl hx)
  have e:=(((deriv_wave θ D w x).const_sub 1).clog_real hs).neg
  convert e using 1 <;> first | rfl | (unfold spD;ring)
theorem deriv_spD {θ D w x:ℝ}(hx:0<(1-wave θ D w x).re):
    HasDerivAt (spD θ D w) (spDD θ D w x) x:=by
  have hn:1-wave θ D w x≠0:=fun h=>by rw [h] at hx;exact (lt_irrefl (0:ℝ)) hx
  have e:=deriv_wave θ D w x
  convert (e.const_mul (slope D w)).div (e.const_sub 1) hn using 1 <;> first | rfl | (unfold spDD;ring)
theorem curvature_bound {θ D w x c:ℝ}(hD:0<D)(hc:0<c)(hw:|w|≤1)(hh:c≤(1-wave θ D w x).re):
    ‖spDD θ D w x‖≤((D+1)^2/c^2)*Real.exp (-D*x):=by
  have hnorm:‖slope D w‖≤D+1:=by
    unfold slope;apply (norm_add_le _ _).trans
    rw [norm_neg,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hD,Complex.norm_I,mul_one];linarith
  have hdist:=hh.trans (Complex.re_le_norm _)
  unfold spDD;rw [norm_div,norm_mul,norm_pow,norm_pow,norm_wave]
  calc
    _≤((D+1)^2*Real.exp (-D*x))/c^2:=by gcongr
    _=_:=by ring
#print axioms spiral_gap
#print axioms curvature_bound
end AdS4CFT3.Twisted.RadialBethe
