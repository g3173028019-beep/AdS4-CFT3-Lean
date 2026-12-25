import AdS4CFT3.HydroSpectralGlobalRNAsymptotic

/-!
# Uniform high-frequency cancellation in the transverse radial current

An integration by parts in the ingoing phase gives a full extra inverse
frequency for the flux with a smooth boundary force. This remains true
on the imaginary axis: no artificial exponential damping argument is
used there. The actual radial force has one additional displacement term
controlled by the preceding Volterra estimate. Together these estimates
determine the first subleading polar response, including off-diagonal
metric/electric channels invisible in the leading ultraviolet matrix.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN

theorem no_terminal_homogeneous {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re)
    {R : ℝ → ℂ} (tip : Tendsto R (𝓝[<](1:ℝ)) (𝓝 0))
    (d : ∀x∈Ico (0:ℝ) 1,HasDerivAt R (2*s/(Planar.f a x:ℂ)*R x) x)
    {u : ℝ} (hu : u∈Ico (0:ℝ) 1) : R u=0 := by
  let e:=Kernel.up a (-s)
  have D (x:ℝ) (h:x∈Ico (0:ℝ) 1) : HasDerivAt (fun v=>e v*R v) 0 x := by
    apply ((Kernel.upD ha (-s) h).fun_mul (d x h)).congr_deriv
    change 2*(-s)/(Planar.f a x:ℂ)*e x*R x+e x*(2*s/(Planar.f a x:ℂ)*R x)=0
    ring
  have lim : Tendsto (fun v=>e v*R v) (𝓝[<](1:ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp tip)
    filter_upwards [Hor.SoundK.left_dom] with v hv
    have hp : 0≤DC.depth a v := by
      simpa [ComplexMode.ext,show v∈Ico (0:ℝ) 1 from ⟨hv.1.le,hv.2⟩] using Kernel.ext_non a v ha
    have eq : e v=Kernel.ex s (DC.depth a v) := by unfold e Kernel.up Kernel.ex; congr 1; ring
    rw [norm_mul,eq]; exact mul_le_of_le_one_left (norm_nonneg _) (Kernel.ex_le hs hp)
  exact (mul_eq_zero.mp (constant_zero D lim hu)).resolve_left (Complex.exp_ne_zero _)

/-- F is the bulk expression fW, D its radial derivative on [0,1).
It suffices that F tends to zero at the horizon, even though the ingoing
factor there can oscillate indefinitely. -/
theorem flux_by_parts {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re)
    (W D : X) (F : ℝ → ℂ) (tip : Tendsto F (𝓝[<](1:ℝ)) (𝓝 0))
    (wd : ∀x∈Ico (0:ℝ) 1,HasDerivAt F (DC.lift D x) x)
    (id : ∀x∈Ico (0:ℝ) 1,F x=(Planar.f a x:ℂ)*DC.lift W x)
    {u : ℝ} (hu : u∈Ico (0:ℝ) 1) :
    2*s*Kernel.flux a s W u=F u+Kernel.flux a s D u := by
  let R:=fun v:ℝ=>2*s*Kernel.flux a s W v-F v-Kernel.flux a s D v
  have L : Tendsto R (𝓝[<](1:ℝ)) (𝓝 0) := by
    simpa only [R,mul_zero,sub_zero] using
      (((terminal_flux ha hs W).const_mul (2*s)).sub tip).sub (terminal_flux ha hs D)
  have H (x:ℝ) (h:x∈Ico (0:ℝ) 1) : HasDerivAt R (2*s/(Planar.f a x:ℂ)*R x) x := by
    apply ((((Kernel.fluxD ha hs W h).const_mul (2*s)).fun_sub (wd x h)).fun_sub
      (Kernel.fluxD ha hs D h)).congr_deriv
    unfold R; rw [id x h]; field_simp [Axial.fn ha h]; ring
  have Z:=no_terminal_homogeneous ha hs L H hu
  unfold R at Z; linear_combination Z

def drive (a k m x : ℝ) := k-m*x+4*a*x^2

def driveD (a k m x : ℝ) := Planar.fp a x*drive a k m x+Planar.f a x*(-m+8*a*x)

def weightedDriveD (a k m : ℝ) : X :=
  ⟨fun u=>((driveD a k m u:ℝ):ℂ),by unfold driveD drive Planar.fp Planar.f; fun_prop⟩

theorem drive_derivative (a k m x : ℝ) :
    HasDerivAt (fun z:ℝ=>Planar.f a z*drive a k m z) (driveD a k m x) x := by
  have d:HasDerivAt (drive a k m) (-m+8*a*x) x := by
    apply ((((hasDerivAt_id' x).const_mul m).const_sub k).fun_add (((hasDerivAt_id' x).pow 2).const_mul (4*a))).congr_deriv
    ring
  exact (Planar.fD a x).fun_mul d

theorem drive_boundary {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (k m : ℝ) :
    2*s*Kernel.flux a s (potential a k m) 0=(k:ℂ)+Kernel.flux a s (weightedDriveD a k m) 0 := by
  let F:=fun x:ℝ=>((Planar.f a x*drive a k m x:ℝ):ℂ)
  have h : Tendsto F (𝓝[<](1:ℝ)) (𝓝 0) := by
    have C : Continuous F := by unfold F drive Planar.f; fun_prop
    have T:=(C.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    simpa only [F,Planar.f1,zero_mul,Complex.ofReal_zero] using T
  have E:=flux_by_parts ha hs (potential a k m) (weightedDriveD a k m) F h (by
    intro x hx
    have t:= (drive_derivative a k m x).ofReal_comp
    convert t using 1
    change ((driveD a k m (DC.clip x):ℝ):ℂ)=_
    rw [DC.clip_val ⟨hx.1,hx.2.le⟩]) (by
    intro x hx; rw [potential_real a k m ⟨hx.1,hx.2.le⟩]; exact Complex.ofReal_mul ..) (u:=0) (by norm_num)
  simpa [F,drive,Planar.f] using E

theorem drive_bound {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (sn : s≠0) (k m : ℝ) :
    ‖Kernel.flux a s (potential a k m) 0‖≤(‖(k:ℂ)‖+‖weightedDriveD a k m‖)/(2*‖s‖) := by
  apply (le_div_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr sn))).mpr
  have E:=congrArg norm (drive_boundary ha hs k m)
  rw [norm_mul,norm_mul,Complex.norm_ofNat] at E
  have b:=Kernel.fluxB ha hs (weightedDriveD a k m) (u:=0) (by norm_num)
  rw [sub_zero,mul_one] at b
  rw [mul_comm,E]; exact (norm_add_le ..).trans (add_le_add le_rfl b)

theorem resolving_current {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re) (k m : ℝ)
    (large : 2*‖potential a k m‖<‖s‖) :
    ‖current ha hs (potential a k m) 0‖≤
      ((‖(k:ℂ)‖+‖weightedDriveD a k m‖)/2+2*‖potential a k m‖^2)/‖s‖ := by
  let W:=potential a k m
  let Y:=radial ha hs W
  let J:=Kernel.J ha hs
  have sn:0<‖s‖ := lt_of_le_of_lt (by positivity) large
  have b (Z:X) : ‖J Z‖≤‖Z‖ := by simpa [J,Kernel.J,Kernel.uvLin] using Kernel.fluxB ha hs Z (u:=0) (by norm_num)
  have E: J (W*Y)=J W+J (W*(Y-1)) := by rw [←map_add,mul_sub,mul_one,add_sub_cancel]
  change ‖-(J (W*Y))‖≤_
  rw [norm_neg,E,add_div]
  apply (norm_add_le ..).trans (add_le_add _ _)
  · exact (drive_bound ha hs (norm_pos_iff.mp sn) k m).trans_eq (by ring)
  · apply (b _).trans ((norm_mul_le ..).trans _)
    exact (mul_le_mul_of_nonneg_left (high_frequency_field ha hs W large).2 (norm_nonneg _)).trans_eq (by ring)

theorem current_vanishes {ι : Type*} {l : Filter ι} {a : ℝ} (ha : a<3)
    {s : ι → ℂ} (hs : ∀i,0≤(s i).re) (large : Tendsto (fun i=>‖s i‖) l atTop) (k m : ℝ) :
    Tendsto (fun i=>current ha (hs i) (potential a k m) 0) l (𝓝 0) := by
  let C:=(‖(k:ℂ)‖+‖weightedDriveD a k m‖)/2+2*‖potential a k m‖^2
  have t:Tendsto (fun i=>C/‖s i‖) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using (tendsto_inv_atTop_zero.comp large).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ t
  filter_upwards [large.eventually_gt_atTop (2*‖potential a k m‖)] with i h
  exact resolving_current ha (hs i) k m h

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
