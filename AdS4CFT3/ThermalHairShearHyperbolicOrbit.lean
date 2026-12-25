import AdS4CFT3.ThermalHairShearFourierDual

/-!
# Axial orbit-space equations for a nonexceptional vector harmonic

Unlike the planar translation-current check, the angular field is now
a divergence-free vector harmonic, not a Fourier exponential. In tensor
gauge the gauge-invariant orbit one-form B multiplies r²V_i in h_ai.
In the Kodama–Ishibashi vector projection the angular force is minus the
divergence of twice the angular strain. If that force is m V, the orbit
equations are ∂_a(D r⁴ (dB)^{ab}) = m D r² Bᵇ (real scalar has no
independent axial source). Here those equations are reduced and inverted
with the true orbit metric diag(−DS,D/S). No planar spatial component A_x
or radial-gauge primitive is used in the reconstruction below.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter
open scoped Topology

/-- Oriented, densitized two-form and the components of the orbit current. -/
def orbitalCurl (D : ℝ→ℝ) (z : ℂ) (Bt Br : ℝ→ℂ) (r : ℝ) :=
  (r:ℂ)^4/(D r:ℂ)*(deriv Bt r-z*Br r)
def densityTime (S : ℝ→ℝ) (Bt : ℝ→ℂ) (r : ℝ) :=
  ((r:ℂ)^2/(S r:ℂ))*Bt r
def densityRadial (S : ℝ→ℝ) (Br : ℝ→ℂ) (r : ℝ) :=
  (S r:ℂ)*(r:ℂ)^2*Br r

/-- The two projected mixed equations plus the orbit definition of W.
The ij strain constraint is separately recovered by divergence. -/
structure AxialOrbit (R m : ℝ) (z : ℂ) (D S : ℝ→ℝ) (Bt Br W : ℝ→ℂ) : Prop where
  timeReg : ∀ r,R<r → DifferentiableAt ℝ Bt r
  curl : ∀ r,R<r → orbitalCurl D z Bt Br r=W r
  tLaw : ∀ r,R<r → HasDerivAt W ((m:ℂ)*densityTime S Bt r) r
  rLaw : ∀ r,R<r → z*W r=(m:ℂ)*densityRadial S Br r

variable {R m q : ℝ} {z : ℂ} {D S : ℝ→ℝ} {Bt Br W ψ : ℝ→ℂ}

def invariantRadial (z : ℂ) (S : ℝ→ℝ) (ψ : ℝ→ℂ) (r : ℝ) :=
  z*(timeWeight S r:ℂ)*ψ r

lemma densityTime_flux {r : ℝ} (hr : r≠0) (hs : S r≠0) :
    densityTime S (flux S ψ) r=deriv ψ r := by
  unfold densityTime flux Jost.momentum shearP; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr,Complex.ofReal_ne_zero.mpr hs]

lemma densityRadial_invariant {r : ℝ} (hr : r≠0) (hs : S r≠0) :
    densityRadial S (invariantRadial z S ψ) r=z*ψ r := by
  unfold densityRadial invariantRadial timeWeight; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr,Complex.ofReal_ne_zero.mpr hs] <;> ring

/-- Every normalized radial master reconstructs a bona fide orbit Proca
one-form. Unlike the planar pair, it is gauge invariant and contains no
angular Fourier derivative. -/
theorem Master.axial_orbit (H : Master R q z D S ψ) (hq : q^2=m)
    (p : 0<R) (d : ∀ r,R<r → D r≠0) (s : ∀ r,R<r → S r≠0) :
    AxialOrbit R m z D S (flux S ψ) (invariantRadial z S ψ) (fun r=>(m:ℂ)*ψ r) := by
  have cm:(q:ℂ)^2=(m:ℂ):=by exact_mod_cast hq
  refine ⟨fun r e=>(H.wave r e).differentiableAt,?_,?_,?_⟩
  · intro r e
    unfold orbitalCurl
    rw [(H.wave r e).deriv]
    unfold waveLoad invariantRadial
    rw [cm]
    field_simp [Complex.ofReal_ne_zero.mpr (p.trans e).ne', Complex.ofReal_ne_zero.mpr (d r e)]
    ring
  · intro r e
    rw [densityTime_flux (p.trans e).ne' (s r e)]
    exact (H.field r e).hasDerivAt.const_mul _
  · intro r e
    rw [densityRadial_invariant (p.trans e).ne' (s r e)]
    ring

/-- The orbit divergence constraint (angular tensor equation) follows
for nonexceptional m. It is not an extra boundary condition. -/
theorem AxialOrbit.constraint (H : AxialOrbit R m z D S Bt Br W) (hm : m≠0)
    {r : ℝ} (e : R<r) :
    HasDerivAt (densityRadial S Br) (z*densityTime S Bt r) r := by
  have M:(m:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hm
  have D:=((H.tLaw r e).const_mul z).div_const (m:ℂ)
  have eq : ∀ᶠ t in 𝓝 r,densityRadial S Br t=z*W t/(m:ℂ) := by
    filter_upwards [Ioi_mem_nhds e] with t tR
    rw [H.rLaw t tR]; field_simp
  apply (D.congr_of_eventuallyEq eq).congr_deriv
  field_simp <;> ring

/-- Converse: divide the physical orbital curl by m, and recover the
separated master, its radial metric component and its true boundary drive. -/
theorem AxialOrbit.dual_master (H : AxialOrbit R m z D S Bt Br W) (hm : m≠0)
    (hq : q^2=m) (p : 0<R) (s : ∀ r,R<r → S r≠0) (d : ∀ r,R<r → D r≠0) :
    let ψ:=fun r=>W r/(m:ℂ)
    Master R q z D S ψ ∧ ∀ r,R<r → Bt r=flux S ψ r ∧ Br r=invariantRadial z S ψ r := by
  let ψ:=fun r=>W r/(m:ℂ)
  have M:(m:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hm
  have cm:(q:ℂ)^2=(m:ℂ):=by exact_mod_cast hq
  have ψd (r : ℝ) (e : R<r) : HasDerivAt ψ (densityTime S Bt r) r:=by
    apply ((H.tLaw r e).div_const (m:ℂ)).congr_deriv
    field_simp
  have t (r : ℝ) (e : R<r) : Bt r=flux S ψ r:=by
    unfold flux Jost.momentum
    rw [(ψd r e).deriv]
    unfold densityTime shearP; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (p.trans e).ne', Complex.ofReal_ne_zero.mpr (s r e)]
  have u (r : ℝ) (e : R<r) : Br r=invariantRadial z S ψ r:=by
    have j:=H.rLaw r e
    unfold invariantRadial timeWeight ψ
    unfold densityRadial at j
    push_cast
    field_simp [M,Complex.ofReal_ne_zero.mpr (p.trans e).ne', Complex.ofReal_ne_zero.mpr (s r e)]
    linear_combination -j
  refine ⟨⟨fun r e=>(ψd r e).differentiableAt,?_⟩,fun r e=>⟨t r e,u r e⟩⟩
  intro r e
  have eq:∀ᶠ v in 𝓝 r,flux S ψ v=Bt v:=by
    filter_upwards [Ioi_mem_nhds e] with v h using (t v h).symm
  apply ((H.timeReg r e).hasDerivAt.congr_of_eventuallyEq eq).congr_deriv
  have w:=H.curl r e
  unfold orbitalCurl at w
  rw [u r e] at w
  unfold waveLoad invariantRadial ψ at *
  rw [cm]
  field_simp [M,Complex.ofReal_ne_zero.mpr (p.trans e).ne', Complex.ofReal_ne_zero.mpr (d r e)] at w ⊢
  linear_combination w

/-- The two signs in the densitized equations come from raising the
Lorentzian time index; the area-coordinate determinant is D². -/
theorem orbit_weights {d s r : ℝ} (hd : d≠0) (hs : s≠0) :
    d*r^4*(s/d)*(-(d*s)⁻¹)= -(r^4/d) ∧
    d*r^2*(-(d*s)⁻¹)= -(r^2/s) ∧ d*r^2*(s/d)=s*r^2 := by
  constructor
  · field_simp <;> ring
  constructor <;> field_simp <;> ring

#print axioms Master.axial_orbit
#print axioms AxialOrbit.dual_master
end AdS4CFT3.Scalar.Thermal.Shear
