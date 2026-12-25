import AdS4CFT3.HydroElectricRNDyonicTensorGlobalInfall
import AdS4CFT3.HydroElectricRNDyonicTensorDirichletDictionary
import AdS4CFT3.HydroElectricRNDyonicTensorIntrinsicStress
/-!
# Unconditional retarded stress tensor of the homogeneous dyonic brane

For every hot equilibrium, including purely electric, purely magnetic and
neutral ones, and at every finite closed causal frequency z=iω, the actual
infalling Einstein tensor equation has exactly one retarded Dirichlet
stress for each strain and hence defines a scalar linear response.
Neither a unique-solvability premise, a finite boundary-momentum premise,
nor a spectral/polarization postulate is used. In the physical intrinsic
subtraction the unit-strain spectral weight equals the squared horizon
amplitude times h² on both real-frequency rays and is strictly positive.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open UV Polarizations

def response (h n b:ℝ) (z s T:ℂ):Prop:=
  ∃H:ℝ→ℂ,ingoing h H ∧shell h n b z H ∧Tendsto H atTop (𝓝 s) ∧
    Tendsto (intrinsic h n b z H) atTop (𝓝 T)

theorem equivalent_readout {h n b:ℝ} {z s T:ℂ} (hp:0<h):
    response h n b z s T ↔ trace h n b z s (fun r:ℝ=>z^2*s*r) (T-z^3*s):=by
  constructor
  · rintro ⟨H,I,S,L,J⟩
    obtain ⟨A,P,_,R⟩:=renormalized_stress hp S L
    have v:=tendsto_nhds_unique J (measured_conversion P R)
    refine ⟨H,I,S,L,?_⟩
    rw [v,add_sub_cancel_right];exact P
  · rintro ⟨H,I,S,L,P⟩
    obtain ⟨A,K,_,R⟩:=renormalized_stress hp S L
    have v:=tendsto_nhds_unique K P
    have J:=measured_conversion K R
    rw [v,sub_add_cancel] at J;exact ⟨H,I,S,L,J⟩

theorem causal_solution {h n b:ℝ} {z:ℂ} (hp:0<h) (hot:0<temperature h n b) (causal:z.re≤0):
    ∃G:ℂ,∀s T:ℂ,response h n b z s T ↔T=s*G:=by
  obtain ⟨H,_,I,S,nz⟩:=global_ingoing_wave hp hot causal
  obtain ⟨A,row,_⟩:=source_normalized hp hot causal S I nz
  have reg:=no_closed_mode hp hot causal
  refine ⟨A+z^3,?_⟩;intro s T
  have single:trace h n b z s (fun r:ℝ=>z^2*s*r) (s*A):=by
    have R:=scaled s row
    have eq:(fun r:ℝ=>s*(z^2*r))=(fun r:ℝ=>z^2*s*r):=by funext r;ring
    rw [mul_one,eq] at R;exact R
  rw [equivalent_readout hp];constructor
  · intro Q;have eq:=unique_trace reg Q single;linear_combination (norm:=ring) eq
  · intro eq;rw [eq,show s*(A+z^3)-z^3*s=s*A by ring];exact single

theorem unique_unit_stress {h n b:ℝ} {z:ℂ} (hp:0<h) (hot:0<temperature h n b) (causal:z.re≤0):
    ∃!G:ℂ,response h n b z 1 G:=by
  obtain ⟨G,g⟩:=causal_solution hp hot causal
  refine ⟨G,(g 1 G).mpr (one_mul G).symm,?_⟩
  intro T R;simpa only [one_mul] using (g 1 T).mp R

theorem physical_spectral_weight {h n b ω:ℝ} (hp:0<h) (hot:0<temperature h n b) (non:ω≠0):
    ∃G:ℂ,(∀s T:ℂ,response h n b (axis ω) s T↔T=s*G) ∧0< -G.im/ω ∧
      ∃H:ℝ→ℂ,ingoing h H ∧shell h n b (axis ω) H ∧Tendsto H atTop (𝓝 1) ∧
        Tendsto (intrinsic h n b (axis ω) H) atTop (𝓝 G) ∧ -G.im/ω=h^2*Complex.normSq (H h):=by
  obtain ⟨G,g⟩:=causal_solution (z:=axis ω) hp hot (by simp [axis,Complex.mul_re])
  obtain ⟨H,I,S,L,J⟩:=(g 1 G).mpr (one_mul _).symm
  have c:Tendsto (cut h n b ω (fun r:ℝ=> -ω^2*r) H) atTop (𝓝 G):=by rw [intrinsic_real];exact J
  have p:=strict_absorption hp hot non S I _ G 1 L c one_ne_zero
  have e:=spectral_identity hp non S I _ 1 G L c
  have w:wedge 1 G=G.im:=by simp [wedge]
  rw [w] at p e;exact ⟨G,g,p,H,I,S,L,J,e⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
