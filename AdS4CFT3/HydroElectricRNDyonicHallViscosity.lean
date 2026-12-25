import AdS4CFT3.HydroElectricRNDyonicShearIsospectral
/-!
# The two viscosity Kubo channels of the dyonic Einstein–Maxwell brane

At zero spatial momentum the traceless plus and cross strains are two
independent Fourier sources, each with a complex amplitude. The measured
linearized Ricci tensor and the Maxwell stress calculation give the same
scalar EF equation for either polarization. We Fourier-complexify the
two *real* metric components individually; a complex Fourier amplitude
is not identified with the spatial spin-two encoding of the Ricci calculation.

For the regular unit-strain frequency variation, the parity-even canonical
stress gives η=h², η_H=0, in the action normalization used here. The result
is at any hot dyonic charge. The exact identity for the regulated momentum
of the first-order field is stronger than simply evaluating at the horizon,
but that field is not claimed to solve the nonlinear-in-frequency equation.
-/
noncomputable section
open Set Filter Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open CompactDC CompactDC.SpinTwo MagneticShear

namespace TensorKubo
abbrev Sources:=ℂ × ℂ

def strain (h n b:ℝ) (a z:ℂ) (r:ℝ):ℂ:=a*ansatz h n b z r

theorem regulated (h n b:ℝ) (hp:0<h) (hot:0<temperature h n b)
    (a z:ℂ) {r:ℝ} (ex:h<r):
    flux h n b z (strain h n b a z) r=a*momentum h n b z r:=by
  have H: DifferentiableAt ℝ (ansatz h n b z) r:=
    (((physical_flux hp hot ex).1.hasDerivAt.const_mul z).const_add 1).differentiableAt
  have D:=H.hasDerivAt.const_mul a
  unfold strain flux momentum
  rw [D.deriv]
  ring

def read (h n b r:ℝ) (a:Sources) (z:ℂ):Sources:=
  (flux h n b z (strain h n b a.1 z) r,flux h n b z (strain h n b a.2 z) r)

theorem radial_readout {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (ex:h<r)
    (a:Sources) (z:ℂ):
    read h n b r a z=
      (a.1*(-(h:ℂ)^2*z-(r:ℂ)^2*z^2*radial h n b r),
       a.2*(-(h:ℂ)^2*z-(r:ℂ)^2*z^2*radial h n b r)):=by
  simp only [read,regulated h n b hp hot _ _ ex,exact_jet_flux hp hot ex]

theorem kubo_pair {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (ex:h<r)
    (a:Sources):
    HasDerivAt (fun z:ℂ=>(read h n b r a z).1) (-(h:ℂ)^2*a.1) 0 ∧
    HasDerivAt (fun z:ℂ=>(read h n b r a z).2) (-(h:ℂ)^2*a.2) 0:=by
  have D:=(viscosity_readout hp hot ex).1
  constructor
  · have E:(fun z:ℂ=>(read h n b r a z).1)=fun z=>a.1*momentum h n b z r:=by
      funext z;exact regulated h n b hp hot a.1 z ex
    rw [E];exact (D.const_mul a.1).congr_deriv (by ring)
  · have E:(fun z:ℂ=>(read h n b r a z).2)=fun z=>a.2*momentum h n b z r:=by
      funext z;exact regulated h n b hp hot a.2 z ex
    rw [E];exact (D.const_mul a.2).congr_deriv (by ring)

/-- The antisymmetric term is the conventional Hall viscosity in the ordered
basis (plus,cross); changing the orientation reverses its sign and leaves
the following vanishing unchanged. -/
def law (eta hall:ℂ) (a:Sources):Sources:=
  (-eta*a.1+hall*a.2,-eta*a.2-hall*a.1)

def measured (h n b r:ℝ) (a:Sources):Sources:=
  (deriv (fun z:ℂ=>(read h n b r a z).1) 0,deriv (fun z:ℂ=>(read h n b r a z).2) 0)

theorem stress_response {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (ex:h<r)
    (a:Sources):measured h n b r a=law ((h:ℂ)^2) 0 a:=by
  obtain ⟨P,C⟩:=kubo_pair hp hot ex a
  simp only [measured,P.deriv,C.deriv,law,zero_mul,add_zero,sub_zero]

/-- Both viscosities are identified by genuinely independent complex boundary
sources. This result does not import the parity of a charged magnetic state. -/
theorem viscosity_tensor {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (ex:h<r)
    (eta hall:ℂ):
    (∀a:Sources,measured h n b r a=law eta hall a) ↔ eta=(h:ℂ)^2 ∧ hall=0:=by
  constructor
  · intro L
    have E:law ((h:ℂ)^2) 0 ((1,0):Sources)=law eta hall ((1,0):Sources):=
      (stress_response hp hot ex _).symm.trans (L _)
    have P:=congrArg Prod.fst E;have C:=congrArg Prod.snd E
    simp [law] at P C
    exact ⟨P.symm,C⟩
  · rintro ⟨rfl,rfl⟩;exact stress_response hp hot ex

theorem normalized {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) (ex:h<r) (eta hall:ℂ)
    (K:∀a:Sources,measured h n b r a=law eta hall a):
    eta/(entropy h:ℂ)=(1/(4*Real.pi):ℝ) ∧ hall=0:=by
  obtain ⟨rfl,H⟩:=(viscosity_tensor hp hot ex eta hall).mp K
  refine ⟨?_,H⟩
  exact_mod_cast (viscosity_readout hp hot ex).2

end TensorKubo
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
