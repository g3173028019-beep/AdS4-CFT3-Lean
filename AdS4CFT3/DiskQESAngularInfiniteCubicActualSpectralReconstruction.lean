import AdS4CFT3.DiskQESAngularActualPhasePairMeasuredEnergy
import AdS4CFT3.DiskQESAngularActualFinitePhaseReconstruction
import AdS4CFT3.DiskQESAngularSpectralProjectionClosure

/-!
# Complete actual cubic QES gradient reconstructed by physical Fourier graphs
The finite truncations of the true measured cosine/sine
classical inhomogeneous modes and the exact regular mean
converge in the actual physical Jacobi norm to the unique
completed full-circle weak solution. Each finite graph
is a real physical, periodic graph satisfying its genuine
UV/axis physical graph contract. Parseval saturates the
squared norm and each finite truncation is the exact
orthogonal projection onto these measured response
components. This does not claim simultaneous pointwise
or uniform C² convergence of the full infinite sum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_infinite_cubic_spectral_reconstruction {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    let h:=infiniteClosedGraph n α j
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
    let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
    ∃(cs sn:ℕ+→ℝ→ℝ)
      (R:∀s:Finset ℕ+,PhysicalFiniteGraph (actualFinitePhaseReconstruction (actualCubicMeanGraph h) s
        (fun q=>q.val) cs sn)),
      (∀q:ℕ+,PhysicalMeasuredClosedMode q.val (infiniteCubicModeSource n α j q.val 0) z u 0 (cs q)) ∧
      (∀q:ℕ+,PhysicalMeasuredClosedMode q.val (infiniteCubicModeSource n α j q.val (0-π/2)) z u (0-π/2) (sn q)) ∧
      (∀s,CirclePeriodicGraph (actualFinitePhaseReconstruction (actualCubicMeanGraph h) s (fun q=>q.val) cs sn)) ∧
      Tendsto (fun s=>diskEnergyVector (R s)) atTop (𝓝 u) := by
  classical
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H0:=infinite_closed_graph_physical H.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
  have U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
  let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
  have F:∀β:ℝ,∀q:ℕ+,∃v:ℝ→ℝ,PhysicalMeasuredClosedMode q.val
      (infiniteCubicModeSource n α j q.val β) z u β v:=by
    intro β q
    obtain ⟨v,V,_⟩:=actual_infinite_cubic_closed_measured_mode H α O q.val q.pos β
    exact ⟨v,V⟩
  choose cs HC using F 0
  choose sn HS using F (0-π/2)
  let m:=diskEnergyVector (actual_cubic_mean_graph_physical H α)
  let v:=fun q:ℕ+=>physicalPhasePairVector (HC q).physical (HS q).physical
  have M0:inner ℝ m u=‖m‖^2:=by
    rw [←real_inner_self_eq_norm_sq,real_inner_comm u m]
    exact periodic_cubic_zero_mode_pairing H α O (actual_cubic_mean_graph_physical H α)
  have P0:∀q,inner ℝ (v q) u=‖v q‖^2:=fun q=>
    actual_measured_phase_pair_projection H0 P U q.pos (HC q) (HS q)
  have Z:∀q,inner ℝ m (v q)=0:=by
    intro q
    rw [real_inner_comm (v q) m]
    change inner ℝ (normalizedPhysicalPhaseVector (HC q).physical 0+
      normalizedPhysicalPhaseVector (HS q).physical (0-π/2)) m=0
    have A:inner ℝ (normalizedPhysicalPhaseVector (HC q).physical 0) m=0:=
      normalized_phase_radial_orthogonal q.pos (HC q).physical 0 (actual_cubic_mean_graph_physical H α)
    have B0:inner ℝ (normalizedPhysicalPhaseVector (HS q).physical (0-π/2)) m=0:=
      normalized_phase_radial_orthogonal q.pos (HS q).physical (0-π/2) (actual_cubic_mean_graph_physical H α)
    rw [inner_add_left,A,B0,add_zero]
  have O0:∀i k,i≠k→inner ℝ (v i) (v k)=0:=by
    intro i k N
    exact actual_phase_pair_distinct_orthogonal i.pos (fun E=>N (Subtype.ext E))
      (HC i).physical (HS i).physical (HC k).physical (HS k).physical
  have E:∀q:ℕ+,‖v q‖^2=4*physicalSignedWeakModeEnergy u (q.val:ℤ):=
    fun q=>actual_measured_phase_pair_norm H0 P U q.pos (HC q) (HS q)
  have SI:Summable (fun q:ℕ+=>physicalSignedWeakModeEnergy u (q.val:ℤ)):=
    (actual_complete_weak_gradient_parseval u).summable.comp_injective
      (fun i k E=>Subtype.ext (Int.ofNat.inj E))
  have S0:HasSum (fun q:ℕ+=>‖v q‖^2) (4*(∑'q:ℕ+,physicalSignedWeakModeEnergy u (q.val:ℤ))):=
    by
      have A: (fun q:ℕ+=>‖v q‖^2)=(fun q:ℕ+=>4*physicalSignedWeakModeEnergy u (q.val:ℤ)):=funext E
      rw [A]
      exact SI.hasSum.mul_left 4
  have T:=actual_complete_gradient_unsigned_energy u
  rw [actual_weak_jacobi_density_norm,
    actual_infinite_cubic_zero_mode_parseval_energy H α O] at T
  have MM:‖m‖^2=2*graphQuadValue (actualCubicMeanGraph h):=disk_energy_norm_exact _
  have TS:4*(∑'q:ℕ+,physicalSignedWeakModeEnergy u (q.val:ℤ))=‖u‖^2-‖m‖^2:=by
    rw [MM]
    linarith only [T]
  rw [TS] at S0
  have L:=spectral_finite_projection_energy_converges u m v M0 P0 Z O0 S0
  have A:∀s:Finset ℕ+,∃R:PhysicalFiniteGraph (actualFinitePhaseReconstruction (actualCubicMeanGraph h) s
      (fun q=>q.val) cs sn),
      CirclePeriodicGraph (actualFinitePhaseReconstruction (actualCubicMeanGraph h) s (fun q=>q.val) cs sn) ∧
      diskEnergyVector R=m+∑q∈s,v q:=fun s=>actual_finite_phase_reconstruction (actual_cubic_mean_graph_physical H α)
        (fun _ _=>rfl) s (fun q=>q.val) (fun q=>infiniteCubicModeSource n α j q.val 0)
        (fun q=>infiniteCubicModeSource n α j q.val (0-π/2)) cs sn
        (fun q=>(HC q).physical) (fun q=>(HS q).physical)
  choose R RP RV using A
  exact ⟨cs,sn,R,HC,HS,RP,L.congr (fun s=>(RV s).symm)⟩

#print axioms actual_infinite_cubic_spectral_reconstruction
end AdS4CFT3.DiskQES.Angular
