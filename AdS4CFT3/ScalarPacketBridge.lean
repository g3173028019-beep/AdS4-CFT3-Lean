import AdS4CFT3.ScalarFiniteMode
import AdS4CFT3.ScalarPacket

/-! Actual finite-depth diagonalization of the position-space source convolution
for any integrable spectral amplitude, at arbitrary x, phase and Δ>3/2. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
noncomputable section

theorem phasedCos_bound (θ : E3→ℝ) (x ξ : E3) : |phasedCos θ x ξ|≤1 :=
  abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩

private theorem kernel_shift {z : ℝ} (hz : 0<z) (d : ℝ) (x v:E3) :
    boundaryPeak d z x (x+v) = boundaryPeak d z 0 v := by
  simp [boundaryPeak_dilation d hz]

private theorem peak_even {z : ℝ} (hz : 0<z) (d : ℝ) (v:E3) :
    boundaryPeak d z 0 (-v)=boundaryPeak d z 0 v := by
  simp [boundaryPeak_dilation d hz,unitShape,kernelShape]

private theorem scaled_source_integral {d z:ℝ} (hz:0<z) (x:E3) (f:E3→ℝ) :
    z^(d-3)*sourcedField d f x z=∫v:E3,boundaryPeak d z 0 v*f (x+v) := by
  calc
    _ = ∫ y : E3, boundaryPeak d z x y*f y := by
      unfold sourcedField boundaryPeak
      simp_rw [show ∀y:E3,z^(d-3)*scalarBulkKernel d z x y/kernelMass d*f y=
        (z^(d-3)/kernelMass d)*(scalarBulkKernel d z x y*f y) from fun y=>by ring]
      rw [integral_const_mul];ring
    _ = ∫ v:E3,boundaryPeak d z x (x+v)*f (x+v) :=
      (integral_add_left_eq_self (fun y =>boundaryPeak d z x y*f y) x).symm
    _ = _ := by simp_rw [kernel_shift hz]

private theorem phased_mode {s z:ℝ} (hs:0<s) (hz:0<z) (θ:E3→ℝ) (x ξ:E3) :
    (∫ v:E3,boundaryPeak (3/2+s) z 0 v*phasedCos θ (x+v) ξ)=
    phasedCos θ x ξ*modeProfile s (physicalFrequencySq ξ*z^2) := by
  let d:=3/2+s;let K:=boundaryPeak d z 0
  have hK : Integrable K := Integrable.of_integral_ne_zero ((boundaryPeak_integral (show 3/2<d by dsimp[d];linarith) hz 0) ▸ one_ne_zero)
  have ha : Integrable (fun v:E3=>K v*phasedCos θ (x+v) ξ) := hK.mul_bdd
    (show Continuous (fun v:E3=>phasedCos θ (x+v) ξ) by unfold phasedCos;fun_prop).aestronglyMeasurable
    (Eventually.of_forall (fun v=>phasedCos_bound _ _ _))
  have hb : Integrable (fun v:E3=>K v*phasedCos θ (x-v) ξ) := hK.mul_bdd
    (show Continuous (fun v:E3=>phasedCos θ (x-v) ξ) by unfold phasedCos;fun_prop).aestronglyMeasurable
    (Eventually.of_forall (fun v=>phasedCos_bound _ _ _))
  have he : (∫v:E3,K v*phasedCos θ (x-v) ξ)=∫v:E3,K v*phasedCos θ (x+v) ξ := by
    simpa only [K,sub_eq_add_neg,peak_even hz d] using integral_neg_eq_self (fun v:E3=>K v*phasedCos θ (x+v) ξ) volume
  have hpos (v:E3) : phasedCos θ (x+v) ξ+phasedCos θ (x-v) ξ=2*phasedCos θ x ξ*cosineSource ξ v := by
    unfold phasedCos cosineSource;rw [inner_add_left,inner_sub_left,mul_add,mul_sub,
      show 2*π*⟪x,ξ⟫+2*π*⟪v,ξ⟫+θ ξ=(2*π*⟪x,ξ⟫+θ ξ)+2*π*⟪v,ξ⟫ by ring,
      show 2*π*⟪x,ξ⟫-2*π*⟪v,ξ⟫+θ ξ=(2*π*⟪x,ξ⟫+θ ξ)-2*π*⟪v,ξ⟫ by ring,cos_add,cos_sub];ring
  have hv : (∫v:E3, K v*cosineSource ξ v)=modeProfile s (physicalFrequencySq ξ*z^2) := by
    have H := scaled_source_integral (d:=d) hz 0 (cosineSource ξ)
    simpa only [zero_add] using H.symm.trans (finite_mode_profile hs hz ξ)
  have H : (∫v:E3, K v*phasedCos θ (x+v) ξ)+(∫v:E3, K v*phasedCos θ (x-v) ξ)=
      (2*phasedCos θ x ξ)*(∫v:E3,K v*cosineSource ξ v) := by
    rw [←integral_add ha hb,←integral_const_mul]
    apply integral_congr_ae;refine Eventually.of_forall (fun v=>?_);linear_combination (K v)*hpos v
  rw [he,hv] at H;change (∫v:E3,K v*phasedCos θ (x+v) ξ)=_;linarith

/-- Direct Fubini identity for the *actual* finite-depth convolution. There
is no UV regularity or frequency-moment assumption in this theorem. -/
theorem finite_packet_profile {s z:ℝ} (hs:0<s) (hz:0<z) (x:E3) {g θ:E3→ℝ}
    (hg:Integrable g) (hθ:Measurable θ) :
    z^(3/2+s-3)*sourcedField (3/2+s) (fourierPacket g θ) x z =
    ∫ξ:E3,(g ξ*phasedCos θ x ξ)*modeProfile s (physicalFrequencySq ξ*z^2) := by
  let d:=3/2+s;let K:=boundaryPeak d z 0
  have hK : Integrable K := Integrable.of_integral_ne_zero ((boundaryPeak_integral (show 3/2<d by dsimp[d];linarith) hz 0) ▸ one_ne_zero)
  have hphase : Measurable (fun p:E3×E3=>phasedCos θ (x+p.1) p.2) := by unfold phasedCos;fun_prop
  have hj := (hK.mul_prod hg).mul_bdd hphase.aestronglyMeasurable (Eventually.of_forall (fun p=>phasedCos_bound _ _ _))
  rw [scaled_source_integral hz]
  calc
    _ = ∫ v:E3, ∫ ξ:E3, (K v*g ξ)*phasedCos θ (x+v) ξ := by
      apply integral_congr_ae;refine Eventually.of_forall (fun v=>?_);unfold fourierPacket;dsimp only
      rw [←integral_const_mul];apply integral_congr_ae;exact Eventually.of_forall (fun ξ=>by dsimp[K,d];ring)
    _ = ∫ ξ:E3, ∫ v:E3, (K v*g ξ)*phasedCos θ (x+v) ξ := integral_integral_swap hj
    _ = _ := by
      apply integral_congr_ae;refine Eventually.of_forall (fun ξ=>?_)
      calc
        _ = g ξ*(∫v:E3,K v*phasedCos θ (x+v) ξ) := by
          rw [←integral_const_mul];apply integral_congr_ae;exact Eventually.of_forall (fun _=>by ring)
        _ = _ := by rw [show (∫v:E3,K v*phasedCos θ (x+v) ξ)=_ from phased_mode hs hz θ x ξ];ring

#print axioms finite_packet_profile
end
end AdS4CFT3.Scalar
