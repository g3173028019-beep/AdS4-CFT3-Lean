import AdS4CFT3.TwistedFlavorRadialLaw
import AdS4CFT3.TwistedFlavorPhysicalLimit
/-! # Simultaneous law for the original four labeled chemical potentials -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate Baryonic Physical RadialBethe
open scoped Topology
theorem full_simplex_radial_law (k:ℕ)(hk:0<k)(F:Fin 4→ℝ)(pos:∀i,0<F i)(total:∑i,F i=2*Real.pi):
    let p:=physicalRegion F pos total;let η:=physicalMean F
    ∃z:∀N,Point N,(∀N,fullActive k p η (z N) ∧ ∀u,fourRows k 1 (physicalY F) (hol (z N)) u=1) ∧
      ∀(f:ℝ→ℝ),Continuous f→(∃B:ℝ,∀t,|f t|≤B)→
        Tendsto (fun N=>(∑i,f ((gaugeU (z N) (low i)).im/Real.sqrt N))/(N:ℝ)) atTop
          (𝓝 (∫t:ℝ,f t*rhoLevel (sortedD p η) k t)):=by
  intro p η;obtain ⟨h,pe⟩:=physical_relabel F pos total
  have h':Independent.allowed p η:=h
  obtain ⟨z,A,_⟩:=on_physical_chamber hk p h';refine ⟨z,?_,?_⟩
  · intro N;refine ⟨A N,?_⟩;rw [←permRows pe];exact (A N).2.2.1
  · let w:=fun N=>chosen N hk p η
    have S(N:ℕ):Baryonic.State p (levelTime k hk) η (w N):=chosen_state N hk h'
    have eq(N:ℕ):z N=physicalPoint k η (w N):=fullInj p (by exact_mod_cast hk.ne':(k:ℝ)≠0) η (A N).1 (physical_window k (S N)) (funext fun i=>((A N).2.1 i).trans (logPhysical hk (S N) i).symm)
    intro f hf ⟨B,b⟩;simp_rw [eq];exact physical_radial_law hk h' w S hf b
#print axioms full_simplex_radial_law
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
