import AdS4CFT3.HydroSpectralGlobalRNBoundary

/-!
# Cancellation of the algebraically special RN polar factor

The polar numerator and source each contain the factor s+k²/(2m)
on *both* sheets. On the complementary physical sheet its zero is in
the positive real Laplace half-plane, so the unreduced Robin source
cannot be used to prove stability by pretending it has no zeros.
The formula below is exact throughout the closed half-plane.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 590000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN

def Sheet (a k m : ℝ) : Prop := m^2=traceRoot a*m+4*a*k

theorem physical_sheets {a k : ℝ} (ap : 0<a) (kp : 0≤k) :
    Sheet a k (rightRoot a k) ∧ Sheet a k (leftRoot a k) := by
  obtain ⟨x,y,_⟩:=root_pair ap kp
  constructor <;> unfold Sheet
  · linear_combination (norm:=ring) rightRoot a k*x-y
  · linear_combination (norm:=ring) leftRoot a k*x-y

def affine (k m u : ℝ) := k+m*u

theorem affine_identity {a k m : ℝ} (sh : Sheet a k m) (u : ℝ) :
    affine k m u*(k-m*u+4*a*u^2)-m*Planar.fp a u=k^2 := by
  unfold affine Planar.fp; unfold Sheet traceRoot at sh
  linear_combination (norm:=ring) -(u^2)*sh

theorem affineD (k m u : ℝ) : HasDerivAt (affine k m) m u := by
  unfold affine
  apply ((hasDerivAt_const u k).fun_add ((hasDerivAt_id' u).const_mul m)).congr_deriv
  ring

def ingoingTail {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) (u : ℝ) :=
  Kernel.flux a s (radial ha hs (potential a k m)) u

/-- dJ−mfY, the exact radial multiplier of the charged wave, has no
homogeneous incoming remainder. -/
theorem radial_wronskian {a k m : ℝ} (ha : a<3) (sh : Sheet a k m)
    {s : ℂ} (hs : 0≤s.re) {u : ℝ} (hu : u∈Ico (0:ℝ) 1) :
    (affine k m u:ℂ)*current ha hs (potential a k m) u-
        (m:ℂ)*(Planar.f a u:ℂ)*field ha hs (potential a k m) u=
      -((k:ℂ)^2+2*s*(m:ℂ))*ingoingTail ha k m hs u := by
  let W:=potential a k m
  let F:=radial ha hs W
  let Y:=field ha hs W
  let J:=current ha hs W
  let T:=Kernel.flux a s F
  let A:ℂ:=(k:ℂ)^2+2*s*(m:ℂ)
  let R:=fun x:ℝ=>(affine k m x:ℂ)*J x-(m:ℂ)*(Planar.f a x:ℂ)*Y x+A*T x
  let e:=Kernel.up a (-s)
  have I:=actual_wave ha hs W
  have D (x:ℝ) (h:x∈Ico (0:ℝ) 1) : HasDerivAt (fun v=>e v*R v) 0 x := by
    have A1 := (affineD k m x).ofReal_comp.fun_mul (I.dj x h)
    have A2 := (((Planar.fD a x).ofReal_comp).const_mul (m:ℂ)).fun_mul (I.dy x h)
    have A3 := (Kernel.fluxD ha hs F h).const_mul A
    apply ((Kernel.upD ha (-s) h).fun_mul ((A1.fun_sub A2).fun_add A3)).congr_deriv
    rw [←I.trace x ⟨h.1,h.2.le⟩,potential_real a k m ⟨h.1,h.2.le⟩]
    have E : (affine k m x:ℂ)*((k-m*x+4*a*x^2:ℝ):ℂ)-(m:ℂ)*(Planar.fp a x:ℂ)=(k:ℂ)^2 := by
      exact_mod_cast affine_identity sh x
    change 2*(-s)/(Planar.f a x:ℂ)*e x*((affine k m x:ℂ)*J x-(m:ℂ)*(Planar.f a x:ℂ)*DC.lift F x+A*T x)+e x*
      ((m:ℂ)*J x+(affine k m x:ℂ)*(2*s/(Planar.f a x:ℂ)*J x+
      ((k-m*x+4*a*x^2:ℝ):ℂ)*DC.lift F x)-((m:ℂ)*(Planar.fp a x:ℂ)*DC.lift F x+
      (m:ℂ)*(Planar.f a x:ℂ)*(J x/(Planar.f a x:ℂ)))+
      A*(2*s/(Planar.f a x:ℂ)*T x-DC.lift F x))=0
    field_simp [Axial.fn ha h]
    unfold A
    linear_combination (norm:=ring) e x*(Planar.f a x:ℂ)*DC.lift F x*E
  have yy : Tendsto Y (𝓝[<](1:ℝ)) (𝓝 1) := by
    have h:=((field_continuous ha hs W).tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    rwa [I.horizon] at h
  have ff : Continuous (fun x:ℝ=>(Planar.f a x:ℂ)) := by unfold Planar.f; fun_prop
  have ad : Continuous (fun x:ℝ=>(affine k m x:ℂ)) := by unfold affine; fun_prop
  have p:=((ad.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).mul I.Jtip
  have q:=((((ff.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).const_mul (m:ℂ)).mul yy)
  have L : Tendsto R (𝓝[<](1:ℝ)) (𝓝 0) := by
    simpa only [R,Planar.f1,Complex.ofReal_zero,mul_zero,zero_mul,sub_zero,add_zero] using
      (p.sub q).add ((terminal_flux ha hs F).const_mul A)
  have lim : Tendsto (fun v=>e v*R v) (𝓝[<](1:ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp L)
    filter_upwards [Hor.SoundK.left_dom] with v hv
    have hp : 0≤DC.depth a v := by simpa [ComplexMode.ext,show v∈Ico (0:ℝ) 1 from ⟨hv.1.le,hv.2⟩] using Kernel.ext_non a v ha
    have eq : e v=Kernel.ex s (DC.depth a v) := by unfold e Kernel.up Kernel.ex; congr 1; ring
    rw [norm_mul,eq]; exact mul_le_of_le_one_left (norm_nonneg _) (Kernel.ex_le hs hp)
  have z:=constant_zero D lim hu
  have z' : R u=0 := (mul_eq_zero.mp z).resolve_left (Complex.exp_ne_zero _)
  change (affine k m u:ℂ)*J u-(m:ℂ)*(Planar.f a u:ℂ)*Y u= -A*T u
  unfold R at z'; linear_combination z'

def reducedSource {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) :=
  s*source ha k m hs+(k:ℂ)*ingoingTail ha k m hs 0

def reducedNumerator {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) :=
  -((k:ℂ)*source ha k m hs+2*(m:ℂ)*ingoingTail ha k m hs 0)

def reducedMaster {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) :=
  reducedNumerator ha k m hs/reducedSource ha k m hs

theorem cancel_special {a k m : ℝ} (ha : a<3) (sh : Sheet a k m) (kn : k≠0)
    (mn : m≠0) {s : ℂ} (hs : 0≤s.re) :
    robin ha k m hs=(s+(Optical.B k m:ℂ))*reducedSource ha k m hs ∧
    numerator ha k m hs=(s+(Optical.B k m:ℂ))*reducedNumerator ha k m hs := by
  have W:=radial_wronskian ha sh hs (u:=0) (by norm_num)
  simp only [affine,mul_zero,add_zero,Planar.f0,Complex.ofReal_one,mul_one] at W
  have B : 2*(m:ℂ)*(Optical.B k m:ℂ)=(k:ℂ)^2 := by exact_mod_cast Optical.beta_identity (k:=k) mn
  change (k:ℂ)*current ha hs (potential a k m) 0-(m:ℂ)*source ha k m hs=
    -((k:ℂ)^2+2*s*(m:ℂ))*ingoingTail ha k m hs 0 at W
  constructor
  · unfold robin normal reducedSource
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr kn)
    linear_combination (norm:=ring) -(Optical.B k m:ℂ)*W+
      (s*ingoingTail ha k m hs 0-(source ha k m hs)/2)*B
  · unfold numerator normal reducedNumerator
    push_cast
    linear_combination (norm:=ring) W+(ingoingTail ha k m hs 0)*B

theorem reduced_agreement {a k m : ℝ} (ha : a<3) (sh : Sheet a k m) (kn : k≠0)
    (mn : m≠0) {s : ℂ} (hs : 0≤s.re) (nonexceptional : s+(Optical.B k m:ℂ)≠0) :
    master ha k m hs=reducedMaster ha k m hs := by
  obtain ⟨r,n⟩:=cancel_special ha sh kn mn hs
  rw [master,r,n,mul_div_mul_left _ _ nonexceptional]; rfl

theorem raw_special_zero {a k m : ℝ} (ha : a<3) (sh : Sheet a k m) (kp : 0<k)
    (mn : m<0) : ∃ s:ℝ, 0<s ∧ ∃ hs : 0≤(s:ℂ).re,
      robin ha k m hs=0 ∧ numerator ha k m hs=0 := by
  have neg : Optical.B k m<0 := div_neg_of_pos_of_neg (sq_pos_of_pos kp) (by linarith)
  refine ⟨-Optical.B k m,neg_pos.mpr neg,le_of_lt (neg_pos.mpr neg),?_⟩
  obtain ⟨E,W⟩:=cancel_special ha sh kp.ne' mn.ne (s:=((-Optical.B k m:ℝ):ℂ)) (neg_pos.mpr neg).le
  simpa only [Complex.ofReal_neg,neg_add_cancel,zero_mul] using And.intro E W

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
