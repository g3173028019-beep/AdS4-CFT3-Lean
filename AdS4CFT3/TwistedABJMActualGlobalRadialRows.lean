import AdS4CFT3.TwistedABJMActualGlobalRadialEdgeWork
/-! The exact real parts of every original regular two-node Bethe row,
using the genuine all-phase normalized matter logarithm. This identity
has no natural-arc, equal-density, phase label, or saddle restriction. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}{z:CoeffPoint N}

def actualGlobalLowerLogRadius(z:CoeffPoint N)(i:Fin N):ℝ:=Real.log ‖lowerTuple z i‖
def actualGlobalUpperLogRadius(z:CoeffPoint N)(j:Fin N):ℝ:=Real.log ‖upperTuple z j‖
def actualGlobalMatterForce(Y:Flavors)(z:CoeffPoint N)(i j:Fin N):ℝ:=
    (actualAllPhaseLogEdges Y z i j).re

theorem actual_global_real_rows (T:‖τ‖=1)(U:∀a,‖Y a‖=1)(V:OriginalRegularVacuum k τ Y z):
    (∀i:Fin N,(k:ℝ)*actualGlobalLowerLogRadius z i+∑j:Fin N,actualGlobalMatterForce Y z i j=0)∧
    (∀j:Fin N,(k:ℝ)*actualGlobalUpperLogRadius z j+∑i:Fin N,actualGlobalMatterForce Y z i j=0):=by
  have nt:τ≠0:=norm_ne_zero_iff.mp (by rw [T];norm_num)
  have ny:∀a,Y a≠0:=fun a=>norm_ne_zero_iff.mp (by rw [U a];norm_num)
  obtain ⟨n,L,H⟩:=actual_all_phase_canonical_label_exists nt ny V
  constructor
  · intro i
    have E:=congrArg Complex.re (L i)
    simpa [actualLowerUnwrappedBetheRow,actualAllPhaseCanonicalLog,lowerTuple,
      actualGlobalLowerLogRadius,actualGlobalMatterForce,Complex.add_re,Complex.mul_re,Complex.re_sum,Complex.log_re] using E
  · intro j
    have E:=congrArg Complex.re (H j)
    simpa [actualUpperUnwrappedBetheRow,actualAllPhaseCanonicalLog,upperTuple,
      actualGlobalUpperLogRadius,actualGlobalMatterForce,Complex.add_re,Complex.mul_re,Complex.re_sum,Complex.log_re,T] using E

theorem actual_global_radial_gap (V:OriginalRegularVacuum k τ Y z)(i j:Fin N):
    Real.log ‖upperTuple z j/lowerTuple z i‖=actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i:=by
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (V.2.2.1.2.1 j)) (norm_ne_zero_iff.mpr (V.2.2.1.1 i))]
  rfl

theorem actual_global_radial_pair_work (U:∀a,‖Y a‖=1)(V:OriginalRegularVacuum k τ Y z)(i j:Fin N):
    |(actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i)*actualGlobalMatterForce Y z i j|≤
      4*actualGlobalRadialWorkKernel |actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i|:=by
  have E:=actual_global_radial_edge_work Y (upperTuple z j/lowerTuple z i) U
    (div_ne_zero (V.2.2.1.2.1 j) (V.2.2.1.1 i)) (V.2.2.1.2.2 i j)
  rw [actual_global_radial_gap V i j] at E
  exact E

#print axioms actual_global_real_rows
#print axioms actual_global_radial_pair_work
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
