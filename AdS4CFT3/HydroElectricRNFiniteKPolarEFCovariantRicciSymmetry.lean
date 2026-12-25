import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantJet
import Mathlib.Tactic.LinearCombination
/-!
# Symmetry reduction for the fully contracted Ricci variation

The antisymmetric part of the Ricci variation depends only
on the derivative of the traced connection. The quadratic
connection contractions cancel by swapping their summed
indices, without expanding individual tensor entries. This
identity is valid for arbitrary (not necessarily diagonal)
metrics and their variations.
-/
noncomputable section
open BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant

def LowerSym (D:D1):Prop:=∀a i j,D a i j=D a j i
def LowerDSym (D:D2):Prop:=∀a b i j,D a b i j=D a b j i

lemma lower_sym {D:D1} (P:LowerSym D) (i j k:I):
    lower D i j k=lower D i k j:=by
  unfold lower
  rw [P i j k]
  ring

lemma lowerD_sym {D:D2} (P:LowerDSym D) (a i j k:I):
    lowerD D a i j k=lowerD D a i k j:=by
  unfold lowerD
  rw [P a i j k]
  ring

lemma gamma_sym {g:MetricJet} (G:LowerSym g.d) (i j k:I):
    gamma g i j k=gamma g i k j:=by
  unfold gamma
  apply Finset.sum_congr rfl
  intro l _
  rw [lower_sym G l j k]

lemma gammaVar_sym {g:MetricJet} {h:VariationJet} (G:LowerSym g.d) (H:LowerSym h.d) (i j k:I):
    gammaVar g h i j k=gammaVar g h i k j:=by
  unfold gammaVar
  apply Finset.sum_congr rfl
  intro l _
  rw [lower_sym G l j k,lower_sym H l j k]

lemma gammaVarD_sym {g:MetricJet} {h:VariationJet}
    (G:LowerSym g.d) (G2:LowerDSym g.dd) (H:LowerSym h.d) (H2:LowerDSym h.dd)
    (a i j k:I):
    gammaVarD g h a i j k=gammaVarD g h a i k j:=by
  unfold gammaVarD
  apply Finset.sum_congr rfl
  intro l _
  rw [lower_sym G l j k,lower_sym H l j k,lowerD_sym G2 a l j k,lowerD_sym H2 a l j k]

/-- The product of two finite matrices has symmetric traced
contraction in the trace pairing. This is the sole cancellation
needed for the quadratic connection terms. -/
lemma quadratic_cross_sym (g:MetricJet) (h:VariationJet) (i j:I):
    (∑l:I,∑m:I,(gammaVar g h l j m*gamma g m i l+gamma g l j m*gammaVar g h m i l))=
      ∑l:I,∑m:I,(gammaVar g h l i m*gamma g m j l+gamma g l i m*gammaVar g h m j l):=by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem RicVar_antisymmetric_trace {g:MetricJet} {h:VariationJet}
    (G:LowerSym g.d) (G2:LowerDSym g.dd) (H:LowerSym h.d) (H2:LowerDSym h.dd)
    (i j:I):
    RicVar g h i j-RicVar g h j i=
      ∑l:I,(gammaVarD g h i l j l-gammaVarD g h j l i l):=by
  unfold RicVar
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have A:(∑l:I,gammaVarD g h l l i j)=∑l:I,gammaVarD g h l l j i:=by
    apply Finset.sum_congr rfl
    intro l _
    exact gammaVarD_sym G G2 H H2 l l i j
  have B:(∑l:I,∑m:I,gammaVar g h l l m*gamma g m i j)=
      ∑l:I,∑m:I,gammaVar g h l l m*gamma g m j i:=by
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    rw [gamma_sym G m i j]
  have C:(∑l:I,∑m:I,gamma g l l m*gammaVar g h m i j)=
      ∑l:I,∑m:I,gamma g l l m*gammaVar g h m j i:=by
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro m _
    rw [gammaVar_sym G H m i j]
  have D:=quadratic_cross_sym g h i j
  simp only [Finset.sum_add_distrib] at D
  linear_combination (norm:=ring) A+B+C-D

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.EFCovariant
