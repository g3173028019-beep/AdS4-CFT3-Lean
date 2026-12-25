import AdS4CFT3.HydroElectricRNFiniteKHotAxialMixedC2
/-!
# True nonextremal EF shear identity on the actual physical jet

The axial canonical photon A has common covariant scaled
one-form n A/4, with n²=4a for arbitrary positive charge.
The regular null-coordinate shear C=h_vy'−s h_uy equals
−k uY+n u²A exactly at every radial point, and its derivative
is the same true second EF metric jet selected at the horizon.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar Polar.ComponentCompat ExtremalAxial DyonicBulk

def hotAxialSlope (a k n:ℝ) (s Y DY A Z DA:ℂ) (u:ℝ):AxialEFComponents:=
  ⟨(((fp a u:ℂ)+s)*Y+(s-(fp a u:ℂ))*(u:ℂ)*DY-(u:ℂ)*(f a u:ℂ)*Z)/(k:ℂ),
    -(u:ℂ)*Z/(k:ℂ),(n:ℂ)/4*DA⟩
lemma hot_axial_Vy_slope {a k:ℝ} {s:ℂ} {Y DY:ℝ→ℂ} {u:ℝ} {Z:ℂ}
    (YD:HasDerivAt Y (DY u) u) (D:HasDerivAt DY Z u):
    HasDerivAt (hotAxialVy a k s Y DY) (hotAxialSlope a k 0 s (Y u) (DY u) 0 Z 0 u).vy u:=by
  have U:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
  have F:HasDerivAt (fun v:ℝ=>(f a v:ℂ)) (fp a u:ℂ) u:=(fp_is_deriv a u).ofReal_comp
  apply ((((F.fun_add (U.const_mul s)).fun_mul YD).fun_sub ((U.fun_mul F).fun_mul D)).div_const _).congr_deriv
  unfold hotAxialSlope
  ring
lemma hot_axial_shear_identity {a k n:ℝ} {s Y D Z A:ℂ} {u:ℝ}
    (hk:k≠0) (E:(f a u:ℂ)*Z+((fp a u:ℂ)-2*s)*D-(mixY a (k^2) u:ℂ)*Y+((k*n)*u:ℝ)*A=0):
    let e:=hotAxialPhysicalEF a k n s (fun _=>Y) (fun _=>D) (fun _=>A) u
    let d:=hotAxialSlope a k n s Y D A Z 0 u
    d.vy-s*e.uy= -(k:ℂ)*(u:ℂ)*Y+(n:ℂ)*(u:ℂ)^2*A:=by
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  dsimp [hotAxialPhysicalEF,hotAxialSlope,axialEFUy]
  unfold mixY V c0 fp f at E
  unfold fp f
  push_cast at E ⊢
  field_simp [k0]
  linear_combination (norm:=ring) -(u:ℂ)*E

lemma hot_actual_axial_slope {a k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ} {u:ℝ} (U:u∈Ioo 0 1)
    {Z:ℂ} (YD:HasDerivAt Y (DY u) u) (ZD:HasDerivAt DY Z u) (AD:HasDerivAt A (DA u) u)
    {D DD:ℝ→AxialEFComponents} (J:ClosedAxialJets (hotAxialPhysicalEF a k n s Y DY A) D DD):
    D u=hotAxialSlope a k n s (Y u) (DY u) (A u) Z (DA u) u:=by
  have v:HasDerivAt (hotAxialVy a k s Y DY) ((D u).vy) u:=(J.all 0).slope u U
  have w:HasDerivAt (axialEFUy k Y DY) ((D u).uy) u:=(J.all 1).slope u U
  have b:HasDerivAt (fun x=>(n:ℂ)/4*A x) ((D u).gaugeY) u:=(J.all 2).slope u U
  have h1:=v.unique (hot_axial_Vy_slope (a:=a) (k:=k) (s:=s) YD ZD)
  have h2:=w.unique (axial_ef_Uy_slope (k:=k) YD ZD)
  have h3:=b.unique (AD.const_mul ((n:ℂ)/4))
  cases e:D u
  simp only [e,AxialEFComponents.mk.injEq,hotAxialSlope] at h1 h2 h3 ⊢
  exact ⟨h1,h2,h3⟩
lemma hot_actual_shear_identity {a k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ} (hk:k≠0)
    (B:MixedEF a (k^2) (k*n) s Y DY A DA) {D DD:ℝ→AxialEFComponents}
    (J:ClosedAxialJets (hotAxialPhysicalEF a k n s Y DY A) D DD) {u:ℝ} (U:u∈Ioo 0 1):
    (D u).vy-s*axialEFUy k Y DY u= -(k:ℂ)*(u:ℂ)*Y u+(n:ℂ)*(u:ℂ)^2*A u:=by
  obtain ⟨Z,R,YD,AD,ZD,RD,E,F⟩:=B.equation u U
  rw [hot_actual_axial_slope U YD ZD AD J]
  exact hot_axial_shear_identity hk E

theorem hot_actual_shear_derivative {a k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ} (hk:k≠0)
    (B:MixedEF a (k^2) (k*n) s Y DY A DA) {D DD:ℝ→AxialEFComponents}
    (J:ClosedAxialJets (hotAxialPhysicalEF a k n s Y DY A) D DD) {u:ℝ} (U:u∈Ioo 0 1):
    (DD u).vy-s*(D u).uy= -(k:ℂ)*(Y u+(u:ℂ)*DY u)+(n:ℂ)*(2*(u:ℂ)*A u+(u:ℂ)^2*DA u):=by
  obtain ⟨Z,R,YD,AD,ZD,RD,E,F⟩:=B.equation u U
  have V:HasDerivAt (fun v=>(D v).vy) ((DD u).vy) u:=(J.all 0).second u U
  have L:HasDerivAt (axialEFUy k Y DY) ((D u).uy) u:=(J.all 1).slope u U
  have W:=V.fun_sub (L.const_mul s)
  have clock:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
  have C:HasDerivAt (fun v:ℝ=> -(k:ℂ)*(v:ℂ)*Y v+(n:ℂ)*(v:ℂ)^2*A v)
      (-(k:ℂ)*(Y u+(u:ℂ)*DY u)+(n:ℂ)*(2*(u:ℂ)*A u+(u:ℂ)^2*DA u)) u:=by
    have C0:=(((clock.fun_mul YD).const_mul (-(k:ℂ))).fun_add
      (((clock.fun_pow 2).fun_mul AD).const_mul (n:ℂ)))
    apply (C0.congr_of_eventuallyEq ?_).congr_deriv
    · norm_num <;>ring
    · filter_upwards [] with v
      ring
  have E0:(fun v=>(D v).vy-s*axialEFUy k Y DY v)=ᶠ[𝓝 u]
      (fun v=> -(k:ℂ)*(v:ℂ)*Y v+(n:ℂ)*(v:ℂ)^2*A v):=by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact hot_actual_shear_identity hk B J X
  exact (W.congr_of_eventuallyEq E0.symm).unique C

lemma hot_actual_photon_jets {a k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ} (B:MixedEF a (k^2) (k*n) s Y DY A DA)
    {D DD:ℝ→AxialEFComponents} (J:ClosedAxialJets (hotAxialPhysicalEF a k n s Y DY A) D DD)
    {u:ℝ} (U:u∈Ioo 0 1) {R:ℂ} (RD:HasDerivAt DA R u):
    (D u).gaugeY=(n:ℂ)/4*DA u∧(DD u).gaugeY=(n:ℂ)/4*R:=by
  have E:∀x∈Ioo (0:ℝ) 1,(D x).gaugeY=(n:ℂ)/4*DA x:=by
    intro x X
    obtain ⟨_,_,_,AD,_,_,_,_⟩:=B.equation x X
    exact ((J.all 2).slope x X).unique (AD.const_mul ((n:ℂ)/4))
  have P:HasDerivAt (fun v=>(D v).gaugeY) ((DD u).gaugeY) u:=(J.all 2).second u U
  have Q:HasDerivAt (fun v=>(D v).gaugeY) ((n:ℂ)/4*R) u:=by
    apply (RD.const_mul ((n:ℂ)/4)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact E x X
  exact ⟨E u U,P.unique Q⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
