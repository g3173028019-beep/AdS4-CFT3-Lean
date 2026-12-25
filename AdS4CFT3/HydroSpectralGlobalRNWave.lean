import AdS4CFT3.HydroSpectralGlobalRNResolvent
import AdS4CFT3.HydroDensityRNHorizonCurrent

/-!
# Global normalized ingoing RN wave and identification with the local field

This is a solution on the full radial interval for every Re s≥0.
The uniqueness criterion is an actual pair of radial differential
equations, a continuous compact-interval field and a terminal horizon
flux. It is not necessary to suppose the putative competitor already
solves the integral equation. In particular the result glues to the
project's local analytic ingoing chart.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN

def radial {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (W : X) :=
  inverse ha hs 1 W 1

def field {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (W : X) (u : ℝ) :=
  1+Kernel.V a s 1 (W*radial ha hs W) u

def current {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (W : X) (u : ℝ) :=
  -Kernel.flux a s (W*radial ha hs W) u

theorem radial_field {a u : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (W : X)
    (hu : u∈Icc (0:ℝ) 1) : DC.lift (radial ha hs W) u=field ha hs W u := by
  have e := initial_inverse ha hs (1:X) W 1
  change radial ha hs W-green ha hs 1 W (radial ha hs W)=1 at e
  have j := congrArg (fun x:X => x (DC.clip u)) (sub_eq_iff_eq_add.mp e)
  change DC.lift (radial ha hs W) u = 1+Kernel.V a s 1 (W*radial ha hs W) (DC.clip u:ℝ) at j
  rw [DC.clip_val hu] at j; exact j

theorem field_continuous {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (W : X) :
    Continuous (field ha hs W) := continuous_const.add (Kernel.VC ha hs _ _)

theorem terminal_flux {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (Z : X) :
    Tendsto (Kernel.flux a s Z) (𝓝[<](1:ℝ)) (𝓝 0) := by
  have C : Continuous (fun u:ℝ=>‖Z‖*(1-u)) := by fun_prop
  have t := (C.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simp only [sub_self,mul_zero] at t
  apply tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _=>norm_nonneg _) _ t)
  filter_upwards [Hor.SoundK.left_dom] with u hu
  exact Kernel.fluxB ha hs Z ⟨hu.1.le,hu.2⟩

theorem unit_at_horizon {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (W : X) :
    field ha hs W 1=1 ∧ current ha hs W 1=0 := by
  simp [field,current,Kernel.V,Kernel.flux,Kernel.tail]

/-- Regular EF equations including the undivided source, together with
the terminal normalization that selects the ingoing boundary condition. -/
structure Ingoing (a : ℝ) (s : ℂ) (W F : X) (Y J : ℝ → ℂ) : Prop where
  trace : ∀ u∈Icc (0:ℝ) 1, DC.lift F u=Y u
  horizon : Y 1=1
  Jtip : Tendsto J (𝓝[<](1:ℝ)) (𝓝 0)
  dy : ∀ u∈Ico (0:ℝ) 1, HasDerivAt Y (J u/(Planar.f a u:ℂ)) u
  dj : ∀ u∈Ico (0:ℝ) 1, HasDerivAt J
    (2*s/(Planar.f a u:ℂ)*J u+DC.lift W u*Y u) u

theorem actual_wave {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (W : X) :
    Ingoing a s W (radial ha hs W) (field ha hs W) (current ha hs W) := by
  refine ⟨fun _ hu=>radial_field ha hs W hu,(unit_at_horizon ha hs W).1,?_,?_,?_⟩
  · change Tendsto (fun u=> -Kernel.flux a s (W*radial ha hs W) u) _ _
    simpa only [neg_zero] using (terminal_flux ha hs (W*radial ha hs W)).neg
  · intro u hu
    apply ((Kernel.VD ha hs (1:X) (W*radial ha hs W) hu).const_add 1).congr_deriv
    rw [Kernel.q_eq _ _ _ ⟨hu.1,hu.2.le⟩]
    change -(1*Kernel.flux a s (W*radial ha hs W) u/(Planar.f a u:ℂ))=_
    unfold current; ring
  · intro u hu
    apply (Kernel.fluxD ha hs (W*radial ha hs W) hu).neg.congr_deriv
    change -(2*s/(Planar.f a u:ℂ)*Kernel.flux a s (W*radial ha hs W) u-
      DC.lift W u*DC.lift (radial ha hs W) u)=_
    rw [radial_field ha hs W ⟨hu.1,hu.2.le⟩]; unfold current; ring

/-- The local radial inverse automatically meets this global ingoing
criterion on a regular chart. -/
theorem local_wave {a : ℝ} (ha : a<3) {p : E} (U : IsUnit (S ha p)) :
    Ingoing a p.2 (V a p) (Hydro.Y ha p) (fld ha p) (flux ha p) := by
  refine ⟨fun _ hu=>fld_eq ha p hu,(horizon_regular ha p).1,?_,?_,?_⟩
  · have t := (fluxD ha p 1).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    rwa [(horizon_regular ha p).2.1] at t
  · intro u hu
    obtain ⟨d,j,_⟩ := charged_shear_equation ha U ⟨hu.1,hu.2.le⟩
    apply d.congr_deriv
    rw [←j]; field_simp [Axial.fn ha hu]
  · intro u hu
    obtain ⟨_,j,d⟩ := charged_shear_equation ha U ⟨hu.1,hu.2.le⟩
    apply d.congr_deriv
    rw [←j,vE p ⟨hu.1,hu.2.le⟩]; field_simp [Axial.fn ha hu]

theorem constant_zero {F : ℝ → ℂ} (D : ∀ u∈Ico (0:ℝ) 1, HasDerivAt F 0 u)
    (H : Tendsto F (𝓝[<](1:ℝ)) (𝓝 0)) {u : ℝ} (hu : u∈Ico (0:ℝ) 1) : F u=0 := by
  have t : ∀ᶠ v : ℝ in 𝓝[<]1, F v=F u :=
    Hor.SoundK.left_dom.mono fun v h => Radial.constant (convex_Ico 0 1) D ⟨h.1.le,h.2⟩ hu
  exact tendsto_nhds_unique tendsto_const_nhds (H.congr' t)

theorem interior_flux {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) {W F : X}
    {Y J : ℝ → ℂ} (I : Ingoing a s W F Y J) {u : ℝ} (hu : u∈Ico (0:ℝ) 1) :
    J u= -Kernel.flux a s (W*F) u := by
  let d := fun v => J v+Kernel.flux a s (W*F) v
  let e := fun v => Kernel.up a (-s) v
  have D (v : ℝ) (hv : v∈Ico (0:ℝ) 1) :
      HasDerivAt (fun t=> e t*d t) 0 v := by
    apply ((Kernel.upD ha (-s) hv).fun_mul ((I.dj v hv).fun_add (Kernel.fluxD ha hs (W*F) hv))).congr_deriv
    change 2*(-s)/(Planar.f a v:ℂ)*e v*(J v+Kernel.flux a s (W*F) v)+
      e v*((2*s/(Planar.f a v:ℂ)*J v+DC.lift W v*Y v)+
        (2*s/(Planar.f a v:ℂ)*Kernel.flux a s (W*F) v-DC.lift W v*DC.lift F v))=0
    rw [I.trace v ⟨hv.1,hv.2.le⟩]; ring
  have dd : Tendsto d (𝓝[<](1:ℝ)) (𝓝 0) := by
    simpa only [d,add_zero] using I.Jtip.add (terminal_flux ha hs (W*F))
  have lim : Tendsto (fun v=>e v*d v) (𝓝[<](1:ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp dd)
    filter_upwards [Hor.SoundK.left_dom] with v hv
    have hv' : v∈Ico (0:ℝ) 1 := ⟨hv.1.le,hv.2⟩
    have h := Kernel.ext_non a v ha
    rw [ComplexMode.ext,ite_eq_left hv'] at h
    have eq : e v=Kernel.ex s (DC.depth a v) := by unfold e Kernel.up Kernel.ex; congr 1; ring
    rw [norm_mul,eq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Kernel.ex_le hs h) (norm_nonneg (d v))
  have z := constant_zero D lim hu
  have ne : e u≠0 := Complex.exp_ne_zero _
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp z).resolve_left ne)

/-- Every normalized differential solution satisfies the same proper
integral equation. The oscillating factor at an imaginary frequency
doesn't itself converge at the horizon; only its product with the
vanishing flux is sent to zero. -/
theorem unique_wave {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) {W F : X}
    {Y J : ℝ → ℂ} (I : Ingoing a s W F Y J) : F=radial ha hs W := by
  let H := fun u => Y u - (1+Kernel.V a s 1 (W*F) u)
  have D (u : ℝ) (hu : u∈Ico (0:ℝ) 1) : HasDerivAt H 0 u := by
    apply ((I.dy u hu).fun_sub ((Kernel.VD ha hs (1:X) (W*F) hu).const_add 1)).congr_deriv
    rw [interior_flux ha hs I hu,Kernel.q_eq _ _ _ ⟨hu.1,hu.2.le⟩]
    change -Kernel.flux a s (W*F) u/(Planar.f a u:ℂ)- -(1*Kernel.flux a s (W*F) u/(Planar.f a u:ℂ))=0
    ring
  have f1 : DC.lift F 1=1 := (I.trace 1 (by norm_num)).trans I.horizon
  have t := ((DC.liftC F).tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  rw [f1] at t
  have yt : Tendsto Y (𝓝[<](1:ℝ)) (𝓝 1) := t.congr'
    (Hor.SoundK.left_dom.mono fun v h => I.trace v ⟨h.1.le,h.2.le⟩)
  have vt := ((Kernel.VC ha hs (1:X) (W*F)).tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  rw [show Kernel.V a s 1 (W*F) 1=0 by simp [Kernel.V] ] at vt
  have z : Tendsto H (𝓝[<](1:ℝ)) (𝓝 0) := by
    simpa only [H,add_zero,sub_self] using yt.sub (vt.const_add 1)
  have eqn : (1-green ha hs 1 W) F=1 := by
    ext u
    change F u-Kernel.V a s 1 (W*F) u=1
    have tr := I.trace (u:ℝ) u.property
    have id : DC.lift F (u:ℝ)=F u := by unfold DC.lift; congr; exact Subtype.ext (DC.clip_val u.property)
    rw [id] at tr
    rcases u.property.2.eq_or_lt with h|h
    · rw [tr,h,I.horizon]; simp [Kernel.V]
    · have j := constant_zero D z ⟨u.property.1,h⟩
      unfold H at j; rw [tr]; linear_combination j
  exact (reverse_inverse ha hs (1:X) W F).symm.trans (congrArg (inverse ha hs (1:X) W) eqn)

theorem agrees_with_local {a : ℝ} (ha : a<3) {p : E} (hs : 0≤p.2.re) (U : IsUnit (S ha p)) :
    radial ha hs (V a p)=Hydro.Y ha p :=
  (unique_wave ha hs (local_wave ha U)).symm

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
