import AdS4CFT3.DiskQESAngularPhaseFiniteGraph

/-!
# Sourced Jacobi equation of the actual finite arbitrary-phase graph

The Green response still inverts each integer magnitude.
Independent incoming phases remain exactly in the physical
sourced Jacobi equation: the radial n² potential cancels
the literal second angular derivative at that phase.
A negative signed output frequency is represented with its
absolute magnitude and the simultaneous opposite phase,
using the evenness of cosine, including zero frequency.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

theorem phase_finite_response_jacobi (s : Finset ι) (q : ι→ℕ) (α : ι→ℝ) (f u : ι→ℝ→ℝ)
    (S : ∀i∈s,MixedModeResponse (q i) (f i) (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    jacobiPDE (phaseFiniteGraph s q α u) t φ=∑i∈s,f i t*cos ((q i:ℝ)*φ+α i) := by
  let n:=fun i=>(q i:ℝ)
  have U:∀i∈s,radialC2 (u i):=fun i I=>(S i I).jets
  have D (i:ι) (I:i∈s):HasDerivAt (fun x=>radialWeight x*deriv (u i) x*cos (n i*φ+α i))
      ((n i^2*angularWeight t*u i t+f i t)*cos (n i*φ+α i)) t:=
    ((S i I).equation t T).mul_const _
  have A:=HasDerivAt.fun_sum D
  have R:HasDerivAt (fun x=>radialWeight x*deriv (fun y=>phaseFiniteGraph s q α u y φ) x)
      (∑i∈s,(n i^2*angularWeight t*u i t+f i t)*cos (n i*φ+α i)) t:=by
    apply A.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    change radialWeight x*graphRadial (phaseFiniteGraph s q α u) x φ=_
    rw [phase_finite_graph_radial s q α u U X φ]
    unfold phaseModeR;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i I;ring
  have E:(fun x=>deriv (phaseFiniteGraph s q α u t) x)=
      fun x=> -(∑i∈s,n i*u i t*sin (n i*x+α i)):=by
    funext x
    change graphAngular (phaseFiniteGraph s q α u) t x=_
    rw [phase_finite_graph_angular,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro i I;unfold phaseModeA n;ring
  have H (i:ι) (I:i∈s):HasDerivAt (fun φ=>n i*u i t*sin (n i*φ+α i))
      ((n i)^2*u i t*cos (n i*φ+α i)) φ:=by
    apply ((((hasDerivAt_id' φ).const_mul (n i)).add_const (α i)).sin.const_mul (n i*u i t)).congr_deriv;ring
  unfold jacobiPDE
  have L:deriv (fun x=> -(∑i∈s,n i*u i t*sin (n i*x+α i))) φ= -(∑i∈s,(n i)^2*u i t*cos (n i*φ+α i)):=by
    exact ((HasDerivAt.fun_sum H).neg).deriv
  rw [R.deriv,E,L,mul_neg,Finset.mul_sum,←sub_eq_add_neg,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro i I;unfold n;ring

def physicalBandPhase (k : ℤ) (α : ℝ) := if 0≤k then α else -α

theorem signed_phased_cosine (k : ℤ) (α φ : ℝ):
    cos ((k.natAbs:ℝ)*φ+physicalBandPhase k α)=cos ((k:ℝ)*φ+α) := by
  unfold physicalBandPhase;rw [Nat.cast_natAbs,Int.cast_abs]
  by_cases E:0≤k
  · rw [if_pos E,abs_of_nonneg (by exact_mod_cast E)]
  · have F:(k:ℝ)≤0:=by exact_mod_cast (le_of_lt (lt_of_not_ge E))
    rw [if_neg E,abs_of_nonpos F]
    rw [show -(k:ℝ)*φ+-α= -((k:ℝ)*φ+α) by ring,cos_neg]

#print axioms phase_finite_response_jacobi
#print axioms signed_phased_cosine
end AdS4CFT3.DiskQES.Angular
