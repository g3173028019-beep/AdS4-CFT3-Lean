import AdS4CFT3.HydroSpectralGlobalRNPassivity
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Reality of the global retarded response and two-sided detailed balance

The reality relation is derived from uniqueness of differential ingoing
waves, not imposed as a symmetry of a candidate boundary density. In
particular the KMS partner constructed from the optical matrix is the
same density at opposite real frequency; no second independent
function of frequency is necessary for real probes.
-/
noncomputable section
set_option maxHeartbeats 550000
open Real Complex Set Filter
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN
open Mixed

def reflectX (F : X) : X := ⟨fun u=>conj (F u),Complex.continuous_conj.comp F.continuous⟩

theorem reflect_half {s : ℂ} (hs : 0≤s.re) : 0≤(conj s).re := hs

theorem reflects_wave {a k m : ℝ} {s : ℂ} {F : X} {Y J : ℝ → ℂ}
    (I : Ingoing a s (potential a k m) F Y J) :
    Ingoing a (conj s) (potential a k m) (reflectX F)
      (fun u=>conj (Y u)) (fun u=>conj (J u)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u h; exact congrArg (starRingEnd ℂ) (I.trace u h)
  · rw [I.horizon,map_one]
  · simpa only [map_zero,Function.comp_def] using
      (Complex.continuous_conj.tendsto (0:ℂ)).comp I.Jtip
  · intro u h
    have D : HasDerivAt (fun v=>conj (Y v)) (conj (J u/(Planar.f a u:ℂ))) u := (I.dy u h).star
    simpa only [map_div₀,Complex.conj_ofReal] using D
  · intro u h
    have D : HasDerivAt (fun v=>conj (J v)) (conj (2*s/(Planar.f a u:ℂ)*J u+
        DC.lift (potential a k m) u*Y u)) u := (I.dj u h).star
    rw [potential_real a k m ⟨h.1,h.2.le⟩] at D ⊢
    simpa only [map_add,map_mul,map_div₀,map_ofNat,Complex.conj_ofReal] using D

theorem reflect_radial {a sR : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (k : ℝ) :
    reflectX (radial ha hs (potential a k sR))=
      radial ha (reflect_half hs) (potential a k sR) :=
  unique_wave ha (reflect_half hs) (reflects_wave (actual_wave ha hs (potential a k sR)))

theorem reflect_traces {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (k m : ℝ) :
    source ha k m (reflect_half hs)=conj (source ha k m hs) ∧
    normal ha k m (reflect_half hs)=conj (normal ha k m hs) := by
  let W:=potential a k m
  have I := reflects_wave (actual_wave ha hs W)
  have e := reflect_radial (sR:=m) ha hs k
  have h0 : (0:ℝ)∈Ico 0 1 := by norm_num
  have S : source ha k m (reflect_half hs)=conj (source ha k m hs) := by
    unfold source; rw [←radial_field ha (reflect_half hs) _ (u:=0) (by norm_num),←e]
    exact I.trace 0 (by norm_num)
  have J := interior_flux ha (reflect_half hs) I h0
  rw [e] at J
  refine ⟨S,?_⟩
  unfold normal
  rw [map_sub,map_mul,S,show current ha (reflect_half hs) W 0=conj (current ha hs W 0) from J.symm]

theorem reflect_master {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (k m : ℝ) :
    robin ha k m (reflect_half hs)=conj (robin ha k m hs) ∧
    numerator ha k m (reflect_half hs)=conj (numerator ha k m hs) ∧
    master ha k m (reflect_half hs)=conj (master ha k m hs) := by
  obtain ⟨S,J⟩:=reflect_traces ha hs k m
  have E : robin ha k m (reflect_half hs)=conj (robin ha k m hs) := by
    simp only [robin,S,J,map_sub,map_add,map_mul,map_pow,map_div₀,map_ofNat,Complex.conj_ofReal]
  have W : numerator ha k m (reflect_half hs)=conj (numerator ha k m hs) := by
    simp only [numerator,S,J,map_sub,map_mul,Complex.conj_ofReal]
  exact ⟨E,W,by rw [master,master,E,W,map_div₀]⟩

theorem reflect_row {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (k m n ν : ℝ) (u v : Source) :
    row ha k m n ν (reflect_half hs) u v=conj (row ha k m n ν hs u v) := by
  unfold row
  rw [(reflect_master ha hs k m).2.2,(reflect_master ha hs k n).2.2]
  simp only [map_sub,map_mul,Complex.conj_ofReal]

theorem conjugate_lap (ω : ℝ) : conj (lap ω)=lap (-ω) := by
  simp [lap]

theorem boundary_reality {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q ω : ℝ) :
    boundary ha ν u v q (-ω)=conj (boundary ha ν u v q ω) := by
  have R:=reflect_row ha (realAxis ω) (q^2) (rightRoot a (q^2)) (leftRoot a (q^2)) ν u v
  unfold boundary
  convert R using 1
  congr 1
  exact (conjugate_lap ω).symm

theorem real_even_imag_odd {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q ω : ℝ) :
    (boundary ha ν u v q (-ω)).re=(boundary ha ν u v q ω).re ∧
    (boundary ha ν u v q (-ω)).im= -(boundary ha ν u v q ω).im := by
  rw [boundary_reality]; exact ⟨Complex.conj_re _,Complex.conj_im _⟩

/-- The positive/negative spectra are genuinely reflected copies of
one ordinary Wightman density, including the chosen point value at zero. -/
theorem time_detailed_balance {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0)
    (hb : 0<β) (qn : q≠0) (u v : Source) (ω : ℝ) :
    noise ha ν β u v q (-ω)=reverseNoise ha ν β u v q ω := by
  by_cases z : ω=0
  · simp only [z,reverseNoise,neg_zero,mul_zero,Real.exp_zero,one_mul]
  have T:=(full_frequency_pair ap ha vn hb qn u v (-ω)).unsymmetrized hb.ne' (neg_ne_zero.mpr z)
  have P:=(full_frequency_pair ap ha vn hb qn u v ω).unsymmetrized hb.ne' z
  rw [T,reverseNoise,P,(real_even_imag_odd ha ν u v q ω).2]
  let t:=Real.exp (-β*ω)
  have e : Real.exp (-β* -ω)=t⁻¹ := by rw [show -β* -ω= -(-β*ω) by ring,Real.exp_neg]
  have ne : t≠0 := (Real.exp_pos _).ne'
  have d : 1-t≠0 := Gibbs.thermal_ne hb.ne' z
  have dd : 1-t⁻¹≠0 := by rw [←e]; exact Gibbs.thermal_ne hb.ne' (neg_ne_zero.mpr z)
  rw [e]; change 2*(-(boundary ha ν u v q ω).im)/(1-t⁻¹)=t*(2*(boundary ha ν u v q ω).im/(1-t))
  have d' : t-1≠0 := sub_ne_zero.mpr ((sub_ne_zero.mp d).symm)
  have r : 1-t⁻¹=(t-1)/t := by field_simp
  rw [r,div_div_eq_mul_div,show 1-t= -(t-1) by ring]
  field_simp [d']

theorem actual_boundary_KMS {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0)
    (hb : 0<β) (qn : q≠0) (u v : Source) (ω : ℝ) :
    Gibbs.PairAt β ω (noise ha ν β u v q ω) (noise ha ν β u v q (-ω))
      (boundary ha ν u v q ω).im := by
  rw [time_detailed_balance ap ha vn hb qn]; exact full_frequency_pair ap ha vn hb qn u v ω

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
