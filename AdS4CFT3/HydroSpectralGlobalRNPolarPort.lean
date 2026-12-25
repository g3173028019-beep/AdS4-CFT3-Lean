import AdS4CFT3.HydroSpectralGlobalRNReduction

/-!
# Positive radial port of the regularized charged polar wave

No division by the Darboux factor or either frequency is needed. The
corresponding static differential operator is a Sturm–Liouville operator
with positive kinetic weight 1/d² and positive potential k²f/d³ on
either physical sheet. Its boundary port is exactly the pole condition
of the reduced source.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 590000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN

theorem physical_weights {a k : ℝ} (ap : 0<a) (ha : a<3) (kp : 0<k) :
    (∀ u∈Icc (0:ℝ) 1, 0<affine k (rightRoot a k) u) ∧
    (∀ u∈Icc (0:ℝ) 1, 0<affine k (leftRoot a k) u) := by
  let m:=rightRoot a k; let n:=leftRoot a k
  have t : 0<traceRoot a := by unfold traceRoot; positivity
  have mm : 0<m := by unfold m rightRoot rootGap; linarith only [t,Real.sqrt_nonneg ((traceRoot a)^2+16*a*k)]
  obtain ⟨sum,prod,_⟩:=root_pair ap kp.le
  have nneg : n<0 := neg_of_mul_neg_right (show m*n<0 by rw [prod]; exact neg_lt_zero.mpr (by positivity)) mm.le
  have up : 4*a<m := by change m+n=traceRoot a at sum; unfold traceRoot at sum; linarith
  have kn : 0<k+n := by
    apply (mul_pos_iff_of_pos_left mm).mp
    calc 0 < (m-4*a)*k := mul_pos (sub_pos.mpr up) kp
         _ = m*(k+n) := by linear_combination (norm:=ring) -prod
  constructor
  · intro u h; exact add_pos_of_pos_of_nonneg kp (mul_nonneg mm.le h.1)
  · intro u h; exact kn.trans_le (add_le_add (le_refl k) (by simpa using mul_le_mul_of_nonpos_left h.2 nneg.le))

def amplitude {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) (u : ℝ) :=
  (affine k m u:ℂ)*field ha hs (potential a k m) u+2*(m:ℂ)*ingoingTail ha k m hs u

def port {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) (u : ℝ) :=
  -s*(affine k m u:ℂ)*field ha hs (potential a k m) u-(k:ℂ)^2*ingoingTail ha k m hs u

theorem port_source {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) :
    port ha k m hs 0= -(k:ℂ)*reducedSource ha k m hs ∧
    amplitude ha k m hs 0= -reducedNumerator ha k m hs := by
  unfold port amplitude reducedSource reducedNumerator source
  rw [affine,mul_zero,add_zero]; constructor <;> ring

theorem port_limit {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re) :
    Tendsto (amplitude ha k m hs) (𝓝[<](1:ℝ)) (𝓝 (affine k m 1:ℂ)) ∧
    Tendsto (port ha k m hs) (𝓝[<](1:ℝ)) (𝓝 (-s*(affine k m 1:ℂ))) := by
  let W:=potential a k m
  have Y:=((field_continuous ha hs W).tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  rw [(unit_at_horizon ha hs W).1] at Y
  have F:=terminal_flux ha hs (radial ha hs W)
  have cd : Continuous (fun u:ℝ=>(affine k m u:ℂ)) := by unfold affine; fun_prop
  have d:=(cd.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  unfold amplitude port ingoingTail
  exact ⟨by simpa only [W,mul_one,mul_zero,add_zero] using
              (d.mul Y).add (F.const_mul (2*(m:ℂ))),
         by simpa only [W,mul_one,mul_zero,sub_zero] using
              ((d.const_mul (-s)).mul Y).sub (F.const_mul ((k:ℂ)^2))⟩

def fluxCoeff (a u : ℝ) := (Planar.f a u)⁻¹
def driftCoeff (k m u : ℝ) := 2*m/(affine k m u)
def massCoeff (k m u : ℝ) := k^2/(affine k m u)

theorem port_dynamics {a k m : ℝ} (ha : a<3) (sh : Sheet a k m)
    {s : ℂ} (hs : 0≤s.re) {u : ℝ} (h : u∈Ico (0:ℝ) 1) (dp : affine k m u≠0) :
    HasDerivAt (amplitude ha k m hs)
      ((fluxCoeff a u:ℂ)*(port ha k m hs u+s*amplitude ha k m hs u)) u ∧
    HasDerivAt (port ha k m hs)
      (((fluxCoeff a u:ℂ)*s+(driftCoeff k m u:ℂ))*port ha k m hs u+
       ((fluxCoeff a u:ℂ)*s^2+(massCoeff k m u:ℂ))*amplitude ha k m hs u) u := by
  let W:=potential a k m
  let Y:=field ha hs W
  let J:=current ha hs W
  let F:=ingoingTail ha k m hs
  let d:ℂ:=affine k m u; let f:ℂ:=Planar.f a u
  have D:=actual_wave ha hs W
  have T:=Kernel.fluxD ha hs (radial ha hs W) h
  have y:=D.dy u h
  rw [D.trace u ⟨h.1,h.2.le⟩] at T
  have w:=radial_wronskian ha sh hs h
  change d*J u-(m:ℂ)*f*Y u= -((k:ℂ)^2+2*s*(m:ℂ))*F u at w
  have dN : d≠0 := Complex.ofReal_ne_zero.mpr dp
  have fN : f≠0 := Axial.fn ha h
  constructor
  · apply ((((affineD k m u).ofReal_comp).fun_mul y).fun_add (T.const_mul (2*(m:ℂ)))).congr_deriv
    change (m:ℂ)*Y u+d*(J u/f)+2*(m:ℂ)*(2*s/f*F u-Y u)=
      (((Planar.f a u)⁻¹:ℝ):ℂ)*(-s*d*Y u-(k:ℂ)^2*F u+s*(d*Y u+2*(m:ℂ)*F u))
    rw [Complex.ofReal_inv]; change _=f⁻¹*_
    field_simp [fN]; linear_combination (norm:=ring) w
  · apply (((((affineD k m u).ofReal_comp).const_mul (-s)).fun_mul y).fun_sub (T.const_mul ((k:ℂ)^2))).congr_deriv
    unfold fluxCoeff driftCoeff massCoeff
    push_cast
    change -s*(m:ℂ)*Y u+ -s*d*(J u/f)-(k:ℂ)^2*(2*s/f*F u-Y u)=
      (f⁻¹*s+2*(m:ℂ)/d)*(-s*d*Y u-(k:ℂ)^2*F u)+(f⁻¹*s^2+(k:ℂ)^2/d)*(d*Y u+2*(m:ℂ)*F u)
    field_simp [fN,dN]
    linear_combination (norm:=ring) -s*d*w

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
