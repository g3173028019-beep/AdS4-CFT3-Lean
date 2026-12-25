import AdS4CFT3.HydroElectricRNDyonicPolarEnergyGraph
/-!
# What part of an energy pole-skipping ambiguity survives electromagnetic rotation?

A difference between complete source/current/stress graphs cannot
disappear under an invertible bulk duality, even at a singular Dirichlet
projection. A difference in the compulsory *zero-EM-source energy
entry* can disappear. The two statements are proved separately, with
an explicit witness for the former and an algebraic counterexample to
the unjustified version of the latter. These are boundary conversion
criteria to apply to actual ingoing limits, not evidence that a
particular finite-B gravity ambiguity cancels.
-/
noncomputable section
set_option maxHeartbeats 310000
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality
namespace EnergyGraph

def inverseField (c s:ℂ) (y j:V) (i:Fin 2):ℂ:=c*y i+s*j i
def inverseCurrent (c s:ℂ) (y j:V) (i:Fin 2):ℂ:=c*j i-s*y i

theorem inverse_constraints (a:Block) (c s:ℂ) (unit:c^2+s^2=1) (y:V) (h:ℂ) (j:V) (e:ℂ):
    graph a c s y h j e ↔ inverseCurrent c s y j=J a (inverseField c s y j) h ∧
      e=T a (inverseField c s y j) h:=by
  constructor
  · rintro ⟨x,Y,J',T'⟩
    have X:inverseField c s y j=x:=by
      funext i;rw [Y,J'];unfold inverseField;dsimp only
      linear_combination (norm:=ring) x i*unit
    rw [X];refine ⟨?_,T'⟩
    funext i;rw [Y,J'];unfold inverseCurrent;dsimp only
    linear_combination (norm:=ring) J a x h i*unit
  · rintro ⟨C,E⟩
    refine ⟨inverseField c s y j,?_,?_,E⟩
    · funext i;rw [←C];unfold inverseField inverseCurrent
      linear_combination (norm:=ring) -(y i)*unit
    · funext i;rw [←C];unfold inverseField inverseCurrent
      linear_combination (norm:=ring) -(j i)*unit

/-- Rotated data for a unit metric drive and zero EM source in the
*original* ensemble. The rotated ensemble generally has nonzero y. -/
def witnessY (a:Block) (s:ℂ) (i:Fin 2):ℂ:= -s*a.mix i
def witnessJ (a:Block) (c:ℂ) (i:Fin 2):ℂ:=c*a.mix i

theorem metric_probe (a:Block) (c s:ℂ):
    graph a c s (witnessY a s) 1 (witnessJ a c) a.energyH:=by
  refine ⟨0,?_,?_,?_⟩
  · funext i;fin_cases i <;>simp [witnessY,J,act]
  · funext i;fin_cases i <;>simp [witnessJ,J,act]
  · simp [T]

theorem full_graph_keeps_difference (a b:Block) (c s:ℂ) (unit:c^2+s^2=1)
    (different:a.energyH≠b.energyH):
    graph a c s (witnessY a s) 1 (witnessJ a c) a.energyH ∧
    ¬graph b c s (witnessY a s) 1 (witnessJ a c) a.energyH:=by
  refine ⟨metric_probe a c s,?_⟩
  intro other
  have E:=((inverse_constraints b c s unit ..).mp other).2
  have zero:inverseField c s (witnessY a s) (witnessJ a c)=0:=by
    funext i;unfold inverseField witnessY witnessJ;change _=0;ring
  rw [zero] at E;exact different (by simpa [T] using E)

/-- At zero rotated EM source the full energy difference is exactly its
unrotated difference plus a generally nonidentical mixed-block correction. -/
theorem energy_split (a b:Block) (c s:ℂ) (da:det (P a c s)≠0) (db:det (P b c s)≠0)
    {ja jb:V} {ea eb:ℂ} (ha:graph a c s 0 1 ja ea) (hb:graph b c s 0 1 jb eb):
    ea-eb=(a.energyH-b.energyH)+(energyCorrection a c s-energyCorrection b c s) ∧
    (ea=eb ↔ a.energyH-b.energyH=energyCorrection b c s-energyCorrection a c s):=by
  rw [energy_schur a c s da 1 ja ea ha,energy_schur b c s db 1 jb eb hb]
  constructor
  · ring
  · constructor <;>intro e <;>linear_combination (norm:=ring) e

/-- Purely algebraic illustration: two finite response matrices with
different original energy entries can have equal energy readouts at
zero rotated EM source. No such cancellation is posited for RN. -/
def cancellationModel (z:ℂ):Block:=⟨⟨0,-1,1,0⟩,![1,0],0,-z,z⟩
theorem hidden_entry (z:ℂ):
    let a:=cancellationModel z
    det (P a 0 1)=1 ∧ a.energyH=z ∧ a.energyH+energyCorrection a 0 1=0:=by
  dsimp only;norm_num [cancellationModel,det,P,energyCorrection,solve]

end EnergyGraph
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality
