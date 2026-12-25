import AdS4CFT3.TwistedFlavorAngularDensity
import AdS4CFT3.TwistedFlavorJointLaw
/-! # Atomic and continuous parts of the actual relative holonomy
The density is independent of k; both endpoint atoms disappear for four
identical flavors. This is weak convergence, not an assertion that a
finite root coincides with a chiral pole. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Finset Filter Chamber Chamber.Homotopy Independent FlavorCertificate Baryonic RadialBethe Physical
open scoped Topology
theorem wall_atoms {D:Charges}(H:D.positive)(ho:D.ordered):
    (0<leftAtom D ↔ D.c<D.d) ∧ (0<rightAtom D ↔ D.a<D.b):=by
  obtain ⟨a,b,c,d⟩:=H
  have L:0<D.d*(D.a+D.c)*(D.b+D.c):=by positivity
  have R:0<D.b*(D.a+D.c)*(D.a+D.d):=by positivity
  simp only [leftAtom,rightAtom,lt_div_iff₀ L,lt_div_iff₀ R,zero_mul,mul_pos_iff_of_pos_left (mul_pos a b),mul_pos_iff_of_pos_left (mul_pos c d),sub_pos,iff_self,and_self]
theorem full_simplex_angular_law (k:ℕ)(hk:0<k)(F:Fin 4→ℝ)(pos:∀i,0<F i)(total:∑i,F i=2*Real.pi):
    let p:=physicalRegion F pos total;let η:=physicalMean F;let D:=sortedD p η
    ∃z:∀N,Point N,(∀N,fullActive k p η (z N) ∧ ∀u,fourRows k 1 (physicalY F) (hol (z N)) u=1) ∧
      ∀(f:ℝ→ℝ),Continuous f→(∃B:ℝ,∀x,|f x|≤B)→
        Tendsto (fun N=>(∑i,f ((gaugeU (z N) (high i)).re-(gaugeU (z N) (low i)).re))/(N:ℝ)) atTop
          (𝓝 (leftAtom D*f (-D.c)+rightAtom D*f D.a+(∫v in (-D.c)..D.a,f v*middleDensity D v))):=by
  intro p η D;obtain ⟨z,A,Q⟩:=full_simplex_joint_law k hk F pos total
  have h:Independent.allowed p η:=(physical_relabel F pos total).1
  refine ⟨z,A,?_⟩;intro f hf ⟨B,b⟩
  have q:=Q (fun x=>f x.2) (hf.comp continuous_snd) ⟨B,fun x=>b x.2⟩
  change Tendsto _ atTop (𝓝 (∫t:ℝ,f (phaseLevel D k t)*rhoLevel D k t)) at q
  rwa [voltage_distribution (sorted_pos h) (sorted_order p η) (by exact_mod_cast hk) hf] at q
#print axioms full_simplex_angular_law
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
