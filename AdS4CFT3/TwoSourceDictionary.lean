import AdS4CFT3.TwoSourceCauchy
import AdS4CFT3.MixedDictionary
/-! # From the ordinary localized ABJM Vandermonde to the regulated gravitational action
The coordinate mass t multiplies −πt in our oriented second hyperbolic
kernel. Flipping that orientation is a flavor sign convention. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mixed
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Filter Set Real
open scoped Topology
def sourceZ (k n:ℕ) (m:ℝ) (t:ℂ):ℂ:=
  limUnder (𝓝[>] (0:ℝ)) (microscopic k n ((-π*m:ℝ):ℂ) (-(π:ℂ)*t))
def sourceF (k n:ℕ) (m w:ℝ):= -log (sourceZ k n m (Complex.I*w)).re
theorem strip_origin {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) {t:ℂ} (ht:|t.im|<1):
    Tendsto (microscopic k n ((-π*m:ℝ):ℂ) (-(π:ℂ)*t)) (𝓝[>] 0) (𝓝 (fredholm k n (-π*m) t)):=by
  have he:|(-(π:ℂ)*t).im|<π:=by simp [Complex.mul_im,abs_mul,abs_of_pos pi_pos];nlinarith [mul_lt_mul_of_pos_left ht pi_pos]
  rw [microscopic_eq (by simpa using pi_pos) he]
  have hπ:(π:ℂ)≠0:=by exact_mod_cast pi_pos.ne'
  have h:=original_fredholm hk n (-π*m) he
  rwa [show -(-(π:ℂ)*t)/(π:ℂ)=t by field_simp] at h
theorem source_eq {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) {t:ℂ} (ht:|t.im|<1):
    sourceZ k n m t=fredholm k n (-π*m) t:=(strip_origin hk n m ht).limUnder_eq
lemma sourceF_eq {k:ℕ} (hk:0<k) (n:ℕ) (m w:ℝ) (hw:|w|<1):sourceF k n m w=F k n m w:=by
  unfold sourceF F;rw [source_eq hk n m (t:=Complex.I*w) (by simpa [Complex.mul_im] using hw)]
theorem original_mixed_dictionary {k:ℕ} (hk:0<k) (m:ℝ) {w:ℝ} (hw:|w|<1)
    {R:ℕ→ℝ} {ell:ℝ} (he:0<ell) (hR:∀n,0<n→0<R n)
    (hf:∀n,0<n→(6/R n)*(R n^7*Gravity.unitLensVolume k)=(2*π*ell)^6*n) :
    Tendsto (fun x:ℕ×ℝ=>(sourceF k x.1 m w-STU.Two.regulatedI (R x.1/2) (Gravity.reducedNewton ell (R x.1) k) m w x.2)/Tilt.size x.1)
      ((atTop:Filter ℕ)×ˢ(𝓝[>] (0:ℝ))) (𝓝 0):=by
  simp_rw [fun n=>sourceF_eq hk n m w hw];exact STU.Two.mixed_dictionary hk m hw he hR hf
end AdS4CFT3.MassGas.Mixed
