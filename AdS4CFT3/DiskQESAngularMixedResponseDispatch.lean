import AdS4CFT3.DiskQESAngularActualMixedEndpointDispatch
import AdS4CFT3.DiskQESDipoleWeightedRimEnergy
import AdS4CFT3.DiskQESAngularWeightedSourceConvolution
import AdS4CFT3.DiskQESNonradialPhysicalHarmonicCorrection

/-!
# Actual mixed output mode Green inversion, including zero and dipole

A nonnegative integer output mode of the mixed cubic forcing uses
its proper physical kernel. Ordinary q≥2 uses the normalized
±q Green basis; q=1 uses the exceptional reduction-of-order
dipole kernel; q=0 uses the actual radial displacement inverse
for a continuous extension agreeing in the physical interior.
Each output yields a genuine C² radial response satisfying the
actual sourced Jacobi equation, rather than dividing by a
degenerate Wronskian or imposing a spurious axis Dirichlet
condition in the zero channel.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT Renyi.Disk

structure MixedModeResponse (q : ℕ) (f u : ℝ→ℝ) : Prop where
  jets : radialC2 u
  equation : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv u x)
    ((q:ℝ)^2*angularWeight t*u t+f t) t

theorem radial_displacement_C2 {g : ℝ→ℝ} (G : Continuous g):
    radialC2 (displacement g) := by
  intro t T
  refine ⟨(displacement_d G t).differentiableAt,?_⟩
  have P : 0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have D:=((sourced_equation G T.1).differentiableAt.div (jacobi_radial_weight_d T).differentiableAt P.ne')
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  have Q:radialWeight x≠0:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).ne'
  change deriv (displacement g) x=radialWeight x*deriv (displacement g) x/radialWeight x
  field_simp [Q]

theorem mixed_mode_response_exists {q : ℕ} {f : ℝ→ℝ} (S : MixedOutputEndpoint (q:ℝ) f):
    ∃u:ℝ→ℝ,MixedModeResponse q f u := by
  by_cases Z:q=0
  · subst q
    obtain ⟨g,G,H⟩:=S.radial (by norm_num)
    refine ⟨displacement g,⟨radial_displacement_C2 G,?_⟩⟩
    intro t T
    norm_num
    rw [←H t T]
    exact sourced_equation G T.1
  by_cases E:q=1
  · subst q
    have W:=Dipole.endpoint_dipole_split (S.dipole (by norm_num))
    refine ⟨Dipole.response f,⟨Dipole.dipole_radial_C2 W,?_⟩⟩
    intro t T;norm_num
    exact Dipole.actual_weighted_dipole_equation W T
  have Q:1<q:=by omega
  have R:1<(q:ℝ):=by exact_mod_cast Q
  have W:=endpoint_source_is_split (S.ordinary R)
  refine ⟨response q f,⟨weighted_response_radial_C2 R W,?_⟩⟩
  intro t T
  have H:=actual_weighted_response_equation R W T
  change HasDerivAt (fun x=>p x*deriv (response q f) x) ((q:ℝ)^2*w t*response q f t+f t) t
  exact H

theorem mixed_response_mode_PDE {q : ℕ} {f u : ℝ→ℝ} (S : MixedModeResponse q f u)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    jacobiPDE (pureMode q u) t φ=f t*cos ((q:ℝ)*φ) := by
  have H:=((S.equation t T).mul_const (cos ((q:ℝ)*φ)))
  have D:HasDerivAt (fun x=>radialWeight x*deriv (fun y=>pureMode q u y φ) x)
      (((q:ℝ)^2*angularWeight t*u t+f t)*cos ((q:ℝ)*φ)) t:=by
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    change radialWeight x*graphRadial (pureMode q u) x φ=(radialWeight x*deriv u x)*cos ((q:ℝ)*φ)
    rw [pure_mode_radial S.jets X φ];ring
  have E:(fun x=>deriv (pureMode q u t) x)=fun x=> -(q:ℝ)*u t*sin ((q:ℝ)*x):=by
    funext x;exact pure_mode_angular q u t x
  unfold jacobiPDE
  rw [D.deriv,E,(((hasDerivAt_id' φ).const_mul (q:ℝ)).sin.const_mul (-(q:ℝ)*u t)).deriv]
  ring

#print axioms mixed_mode_response_exists
#print axioms mixed_response_mode_PDE
end AdS4CFT3.DiskQES.Angular
