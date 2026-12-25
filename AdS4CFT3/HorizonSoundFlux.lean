import AdS4CFT3.HorizonSoundFixed
import AdS4CFT3.HorizonSoundMaster
/-! # Actual radial derivatives of the ingoing fixed point, including its UV flux -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.SoundK
lemma f_eq(u:ℝ):f 0 u=Master.ff u:=by simp [f,Master.ff]
lemma fpos{u:ℝ}(h:u∈Ico (0:ℝ) 1):0<Master.ff u:=f_eq u ▸ positive (by norm_num) h.1 h.2
lemma depD{u:ℝ}(h:u∈Ico (0:ℝ) 1):HasDerivAt (DC.depth 0) (1/Master.ff u) u:=by rw [←f_eq];exact DC.depthD (by norm_num) h.1 h.2
lemma depC{u:ℝ}(h:u∈Ico (0:ℝ) 1):ContinuousAt dep u:=by
  rcases h.1.eq_or_lt with e|p
  · subst u
    have d: Tendsto (DC.depth 0) (𝓝 (0:ℝ)) (𝓝 0):=by simpa [DC.depth] using (depD h).continuousAt.tendsto
    change Tendsto (fun u:ℝ=>if u∈Ico 0 1 then DC.depth 0 u else 0) _ _
    have z:dep 0=0:=by rw [depE h];simp [DC.depth]
    rw [z]
    exact d.mono_left inf_le_left |>.if (tendsto_const_nhds.mono_left inf_le_left)
  · apply (depD h).continuousAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (show u∈Ioo (0:ℝ) 1 from ⟨p,h.2⟩)] with v hv using depE ⟨hv.1.le,hv.2⟩
def plus(s u:ℝ):=Real.exp (2*s*DC.depth 0 u)
def flux(s:ℝ)(Y:X)(u:ℝ):=plus s u*tail s Y u
def slopeY(s u:ℝ):=flux s (mode s) u/Master.ff u
lemma plusD(s:ℝ){u:ℝ}(h:u∈Ico (0:ℝ) 1):HasDerivAt (plus s) ((2*s/Master.ff u)*plus s u) u:=by
  apply (((depD h).const_mul (2*s)).exp).congr_deriv;unfold plus;ring
lemma exp_cancel(s:ℝ){u:ℝ}(h:u∈Ico (0:ℝ) 1):plus s u*decay s (dep u)=1:=by
  unfold plus decay;rw [depE h,←Real.exp_add];convert Real.exp_zero using 2;ring
lemma baseD(Y:X)(u:ℝ):HasDerivAt (base Y) (-raw Y u) u:=
  intervalIntegral.integral_hasDerivAt_left ((rawC Y).intervalIntegrable ..)
    (rawC Y).stronglyMeasurable.stronglyMeasurableAtFilter (rawC Y).continuousAt
lemma tailD{s u:ℝ}(hs:0≤s)(Y:X)(hu:u∈Ico (0:ℝ) 1):
    HasDerivAt (tail s Y) (- (decay s (dep u)*raw Y u)) u:=by
  apply intervalIntegral.integral_hasDerivAt_left (tailInt hs Y u 1)
  · have m:Measurable (fun v=>decay s (dep v)*raw Y v):=(Real.continuous_exp.measurable.comp (measurable_const.mul depM)).mul (rawC Y).measurable
    exact m.stronglyMeasurable.stronglyMeasurableAtFilter
  · have d:=depC hu;have c:=rawC Y;unfold decay;fun_prop
lemma fluxD{s u:ℝ}(hs:0≤s)(Y:X)(h:u∈Ico (0:ℝ) 1):
    HasDerivAt (flux s Y) (2*s/Master.ff u*flux s Y u-raw Y u) u:=by
  apply ((plusD s h).fun_mul (tailD hs Y h)).congr_deriv
  unfold flux;linear_combination (norm:=ring) -(raw Y u)*(exp_cancel s h)
lemma yD{s u:ℝ}(hs:1≤s)(h:u∈Ico (0:ℝ) 1):HasDerivAt (y s) (slopeY s u) u:=by
  have n:s≠0:=by linarith
  apply ((hasDerivAt_const u (1:ℝ)).fun_sub (((baseD (mode s) u).fun_sub
    (fluxD (show 0≤s by linarith) (mode s) h)).div_const (2*s))).congr_deriv
  unfold slopeY;field_simp [n,(fpos h).ne'] <;> ring
lemma raw_mode{s u:ℝ}(hs:1≤s)(h:u∈Icc (0:ℝ) 1):raw (mode s) u=(1-u)*y s u:=by
  unfold raw;rw [radial hs,DC.clip_val h]
lemma ffD(u:ℝ):HasDerivAt Master.ff (-3*u^2) u:=by
  apply ((hasDerivAt_const u (1:ℝ)).fun_sub ((hasDerivAt_id' u).fun_pow 3)).congr_deriv;ring
lemma slopeD{s u:ℝ}(hs:1≤s)(h:u∈Ico (0:ℝ) 1):HasDerivAt (slopeY s)
    (((2*s+3*u^2)*slopeY s u-(1-u)*y s u)/Master.ff u) u:=by
  apply ((fluxD (show 0≤s by linarith) (mode s) h).fun_div (ffD u) (fpos h).ne').congr_deriv
  rw [raw_mode hs ⟨h.1,h.2.le⟩];unfold slopeY;field_simp [(fpos h).ne'] <;> ring
def psi(s u:ℝ):=(1-u)*y s u
def dpsi(s u:ℝ):=(1-u)*slopeY s u-y s u
def d2psi(s u:ℝ):=(1-u)*(((2*s+3*u^2)*slopeY s u-(1-u)*y s u)/Master.ff u)-2*slopeY s u
theorem physical{s u:ℝ}(hs:1≤s)(h:u∈Ico (0:ℝ) 1):
    HasDerivAt (psi s) (dpsi s u) u ∧ HasDerivAt (dpsi s) (d2psi s u) u ∧
    Master.reduced (-3) s u (psi s u) (dpsi s u) (d2psi s u)=0:=by
  have a:=((hasDerivAt_id' u).const_sub 1).fun_mul (yD hs h)
  have b:=(((hasDerivAt_id' u).const_sub 1).fun_mul (slopeD hs h)).fun_sub (yD hs h)
  refine ⟨a.congr_deriv (by unfold dpsi;ring),b.congr_deriv (by unfold d2psi;ring),?_⟩
  unfold psi dpsi d2psi;rw [Master.along_vertical];unfold Master.shifted
  field_simp [(fpos h).ne'] <;> ring
lemma at0(s:ℝ):dpsi s 0=tail s (mode s) 0-y s 0:=by simp[dpsi,slopeY,flux,plus,DC.depth,Master.ff]
end AdS4CFT3.Planar.Hor.SoundK
