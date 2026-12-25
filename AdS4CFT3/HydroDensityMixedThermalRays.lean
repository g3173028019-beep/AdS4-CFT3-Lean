import AdS4CFT3.HydroDensityMixedResonance
import AdS4CFT3.HydroDensityActualThermal

/-!
# Energy/charge susceptibility probes on the real frequency axis

For a source v=(metric,electric), the dissipative charge-diffusion
vertex is v₂. The acoustic vertex is v₂−3(1+a)v₁/(8ν). The complete
absorption matrix factorizes separately on the central and acoustic
windows; in particular thermal positivity of any real diagonal source
comes from actual squared couplings rather than assuming positive
semidefiniteness of a guessed matrix.
-/
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.Mixed
open Sound Charge Variation Density

abbrev Source := ℝ × ℝ
def embed (v : Source) : E := ((v.1:ℂ),(v.2:ℂ))
def acousticCharge (a ν : ℝ) (v : Source) : ℝ := v.2-3*(1+a)*v.1/(8*ν)
def measuredResponse {a : ℝ} (ap : 0<a) (hot : a<3) (ν : ℝ) (u v : Source)
    (q ω : ℝ) : ℂ :=
  response hot (ν:ℂ) (Charge.Iso.pp ap hot ((q:ℂ)^2,lap ω)) (embed u) (embed v)

theorem real_vertex (a : ℝ) {ν : ℝ} (nn : ν≠0) (u v : Source) :
    acousticVertex (ν:ℂ) (c0 a) (embed u) (embed v) =
      ((acousticCharge a ν u*acousticCharge a ν v:ℝ):ℂ) := by
  unfold acousticVertex lin c0 embed acousticCharge
  dsimp only
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr nn]; ring

/-- Separately visible regular and diffusive contributions, with the
known local contact already removed in response. -/
theorem heat_row {a : ℝ} (ap : 0<a) {ν : ℂ} (nn : ν≠0) (u v : E) (D V : ℂ) :
    calibration a ν*u.1*(shape a ν v D V).1 -
      u.2*((shape a ν v D V).2+(a:ℂ)*v.1/(2*ν)) =
    (DC.b a:ℂ)*acousticVertex ν (c0 a) u v*D-u.2*v.2*V := by
  have b : (DC.b a:ℂ)=4*(a:ℂ)/c0 a := by unfold DC.b c0; push_cast; rfl
  unfold Density.shape calibration acousticVertex
  dsimp only
  unfold lin
  rw [b]; field_simp [nn,cn ap]; ring

theorem real_heat_complex {a : ℝ} (ap : 0<a) (hot : a<3) {ν : ℝ} (nn : ν≠0)
    (u v : Source) (ξ : ℝ) :
    Tendsto (fun q => measuredResponse ap hot ν u v q (heatFreq ξ q)) realPunct
      (𝓝 ((((2*DC.b a*acousticCharge a ν u*acousticCharge a ν v):ℝ):ℂ) +
        ((u.2*v.2:ℝ):ℂ)*(DC.h a:ℂ)^2 / ((dc a:ℂ)-I*(ξ:ℂ)))) := by
  have nc := Complex.ofReal_ne_zero.mpr nn
  have D := (all_diffusive_frequencies ap hot (positive_damping_off_axis (dcp ap) ξ) nc (embed v)).1
  let readout := fun y : E => calibration a (ν:ℂ)*(embed u).1*y.1 -
    (embed u).2*(y.2+(a:ℂ)*(embed v).1/(2*(ν:ℂ)))
  have cont : Continuous readout := by unfold readout; fun_prop
  have L := (cont.tendsto _).comp (D.comp real_qsq)
  change Tendsto _ _ (𝓝 (calibration a (ν:ℂ)*(embed u).1*(shape a (ν:ℂ) (embed v) 2 _).1 -
    (embed u).2*((shape a (ν:ℂ) (embed v) 2 _).2+(a:ℂ)*(embed v).1/(2*(ν:ℂ))))) at L
  rw [heat_row ap nc,real_vertex a nn] at L
  have tgt : (DC.b a:ℂ)*((acousticCharge a ν u*acousticCharge a ν v:ℝ):ℂ)*2 -
      (embed u).2*(embed v).2*(-(DC.h a:ℂ)^2/(lap ξ+(dc a:ℂ))) =
      (((2*DC.b a*acousticCharge a ν u*acousticCharge a ν v):ℝ):ℂ) +
        ((u.2*v.2:ℝ):ℂ)*(DC.h a:ℂ)^2/((dc a:ℂ)-I*(ξ:ℂ)) := by
    unfold lap embed; dsimp only; push_cast; ring
  rw [tgt] at L
  apply L.congr
  intro q
  have path : dif (lap ξ) ((q:ℂ)^2) = ((q:ℂ)^2,lap (heatFreq ξ q)) := by
    apply Prod.ext
    · rfl
    · change (q:ℂ)^2*lap ξ=lap (heatFreq ξ q)
      unfold lap heatFreq; push_cast; ring
  change readout (drive hot (ν:ℂ) (Charge.Iso.pp ap hot (dif (lap ξ) ((q:ℂ)^2))) (embed v))=_
  rw [path]; rfl

theorem real_sound_complex {a : ℝ} (ap : 0<a) (hot : a<3) {ν c : ℝ}
    (nn : ν≠0) (cs : c^2=1/2) (u v : Source) (ξ : ℝ) :
    Tendsto (fun q : ℝ => (q:ℂ)*measuredResponse ap hot ν u v q (soundFreq c ξ q)) realPunct
      (𝓝 (((acousticCharge a ν u*acousticCharge a ν v:ℝ):ℂ)*
        (I*(DC.b a:ℂ)*(c:ℂ)/((gam a:ℂ)-I*(ξ:ℂ))))) := by
  have nc := Complex.ofReal_ne_zero.mpr nn
  have T := (matrix_resonance ap hot nc (acoustic_characteristic cs)
    (positive_damping_off_axis (damping ap) ξ) (embed u) (embed v)).comp (real_pair ξ)
  rw [real_vertex a nn] at T
  have tgt : -(DC.b a:ℂ)*lap c/(lap ξ+(gam a:ℂ)) =
      I*(DC.b a:ℂ)*(c:ℂ)/((gam a:ℂ)-I*(ξ:ℂ)) := by unfold lap; ring
  rw [tgt] at T
  apply T.congr
  intro q
  have path : inner (lap c) ((q:ℂ),lap ξ) = ((q:ℂ)^2,lap (soundFreq c ξ q)) := by
    apply Prod.ext
    · rfl
    · change (q:ℂ)*(lap c+(q:ℂ)*lap ξ)=lap (soundFreq c ξ q)
      unfold lap soundFreq; push_cast; ring
  change (q:ℂ)*response hot (ν:ℂ) (Charge.Iso.pp ap hot (inner (lap c) ((q:ℂ),lap ξ)))
    (embed u) (embed v)=_
  rw [path]; rfl

/-- The mixed absorptive part on the two distinct scaling charts. A
cross term may have either sign; diagonal values are nonnegative
after dividing by the corresponding signed frequency. -/
theorem mixed_absorption {a : ℝ} (ap : 0<a) (hot : a<3) {ν : ℝ} (nn : ν≠0)
    (u v : Source) :
    (∀ ξ : ℝ, Tendsto (fun q => (measuredResponse ap hot ν u v q (heatFreq ξ q)).im)
      realPunct (𝓝 (u.2*v.2*((DC.h a)^2*ξ/((dc a)^2+ξ^2))))) ∧
    (∀ {c : ℝ}, c^2=1/2 → ∀ ξ : ℝ,
      Tendsto (fun q => q*(measuredResponse ap hot ν u v q (soundFreq c ξ q)).im)
        realPunct (𝓝 (acousticCharge a ν u*acousticCharge a ν v*
          (DC.b a*c*gam a/((gam a)^2+ξ^2))))) := by
  constructor
  · intro ξ
    have L := Complex.continuous_im.continuousAt.tendsto.comp (real_heat_complex ap hot nn u v ξ)
    rw [show ((u.2*v.2:ℝ):ℂ)*(DC.h a:ℂ)^2/((dc a:ℂ)-I*(ξ:ℂ))=
      ((u.2*v.2:ℝ):ℂ)*((DC.h a:ℂ)^2/((dc a:ℂ)-I*(ξ:ℂ))) by ring] at L
    simpa only [Function.comp_def,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.ofReal_re,zero_mul,zero_add,add_zero,im_heat_kernel] using L
  · intro c cs ξ
    have L := Complex.continuous_im.continuousAt.tendsto.comp (real_sound_complex ap hot nn cs u v ξ)
    simpa only [Function.comp_def,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,im_sound_kernel] using L

/-- Every Hermitian real diagonal probe now feeds the thermal and
integrated detector machinery, with vertices determined by the two
actual bulk fields. A pure metric source has no diffusive peak. -/
theorem diagonal_rays {a : ℝ} (ap : 0<a) (hot : a<3) {ν : ℝ} (nn : ν≠0) (v : Source) :
    AbsorptiveRays (measuredResponse ap hot ν v v)
      (v.2*RN.horizonOverlap a) (RN.soundWeight a*(acousticCharge a ν v)^2)
      (RN.diffWidth a) (RN.soundWidth a) := by
  have D : dc a=RN.diffWidth a := dc_formula ap
  have G : gam a=RN.soundWidth a := by unfold gam RN.soundWidth diff; field_simp [show 1+a≠0 by positivity]; ring
  obtain ⟨heat,side⟩ := mixed_absorption ap hot nn v v
  constructor
  · intro ξ
    rw [←D]
    convert heat ξ using 2; unfold RN.horizonOverlap DC.h; ring
  · intro c cs ξ
    rw [←G]
    convert side cs ξ using 2; unfold RN.soundWeight DC.b; ring

end AdS4CFT3.Planar.Hydro.Spectral.Mixed
