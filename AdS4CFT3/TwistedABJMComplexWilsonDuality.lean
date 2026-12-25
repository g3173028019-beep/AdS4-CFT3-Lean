import AdS4CFT3.TwistedABJMPairedWilsonTraceAlgebra
/-! # True dual winding-Wilson probes away from the compact real form
The occupation pairing remains nondegenerate even at nonunitary complex
holonomies. No positivity is used: the four chiral factors and the two
Vandermondes cannot vanish on a regular orbit. In particular this is
a statement about the entire operator-valued pairing, not by itself a
nonvanishing claim for the partition function with identity insertion. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {N k:ℕ}{a b τ:ℂ}

theorem physical_occupation_ne_zero_on_complex_chart (hk:0<k)(na:a≠0)(nb:b≠0)
    (P:PairedStates N k τ a b):labelledOccupation P≠0:=by
  let x:=sortedSpectrum P.val.val.1 P.property.1
  let y:=sortedSpectrum P.val.val.2 P.property.2
  have nx(i):x i≠0:=P.val.property.1.1 _ (sorted_in _ _ i)
  have ny(j):y j≠0:=P.val.property.1.2 _ (sorted_in _ _ j)
  have Q:relativeQuartetProduct (reciprocalFlavor a b) x y≠0:=
    prod_ne_zero_iff.mpr (fun i _=>prod_ne_zero_iff.mpr (fun j _=>
      quartet_nonzero_off_poles _ (div_ne_zero (ny j) (nx i))
        (P.val.property.2.2 _ (sorted_in _ _ i) _ (sorted_in _ _ j))))
  rw [listed_weight_without_Bethe_jacobian na nb P]
  change (-1:ℂ)^(N^2)*(k:ℂ)^(4*N)*relativeQuartetProduct (reciprocalFlavor a b) x y/
    (vectorWeyl x*vectorWeyl y)^2≠0
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (by exact_mod_cast hk.ne'))) Q)
    (pow_ne_zero _ (mul_ne_zero (sorted_vector_ne_zero x nx (sorted_simple _ _))
      (sorted_vector_ne_zero y ny (sorted_simple _ _))))

def dualPhysicalOccupation (P:PairedStates N k τ a b):PairedStates N k τ a b→ℂ:=
  (labelledOccupation P)⁻¹ • primitiveOccupation P

theorem dualWilson_belongs_to_generated_algebra (P:PairedStates N k τ a b):
    dualPhysicalOccupation P∈physicalWilsonAlgebra N k τ a b:=
  (physicalWilsonAlgebra N k τ a b).toSubmodule.smul_mem _ (all_primitive_Wilson_occupations_belong P)

theorem exact_dual_Wilson_readout [Fintype (PairedStates N k τ a b)]
    (hk:0<k)(na:a≠0)(nb:b≠0)(nt:τ≠0)(P:PairedStates N k τ a b)(f:PairedStates N k τ a b→ℂ):
    occupationTrace (dualPhysicalOccupation P*f)=f P:=by
  have eq:occupationTrace (dualPhysicalOccupation P*f)=
      (labelledOccupation P)⁻¹*occupationTrace (primitiveOccupation P*f):=by
    simp only [occupationTrace,dualPhysicalOccupation,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply sum_congr rfl;intro q _;ring
  rw [eq,complete_trace_reads_one_orbit hk na nb nt,←mul_assoc,
    inv_mul_cancel₀ (physical_occupation_ne_zero_on_complex_chart hk na nb P),one_mul]

theorem complex_physical_correlators_separate [Fintype (PairedStates N k τ a b)]
    (hk:0<k)(na:a≠0)(nb:b≠0)(nt:τ≠0)(f g:PairedStates N k τ a b→ℂ):
    (∀W∈physicalWilsonAlgebra N k τ a b,occupationTrace (W*f)=occupationTrace (W*g))↔f=g:=by
  constructor
  · intro h;funext P
    simpa only [exact_dual_Wilson_readout hk na nb nt] using
      h (dualPhysicalOccupation P) (dualWilson_belongs_to_generated_algebra P)
  · rintro rfl W _;rfl

#print axioms complex_physical_correlators_separate
end AdS4CFT3.Twisted.CyclicSector

