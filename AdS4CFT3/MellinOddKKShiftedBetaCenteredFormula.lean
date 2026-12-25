import AdS4CFT3.MellinOddKKWeightedCenteredDifference
/-!
# Exact near-edge shifted beta moment from symmetric centered factors

The original second beta tilt expands the polynomial y^t
around 1/2. The sum involves t+1 centered difference moments,
whose individual centered factors and parity support are
now established at arbitrary degree. This is an exact
closed finite form for the actual physical angular source,
not a fit to any finite-spin descendant table.
-/
namespace AdS4CFT3.MellinOddKKShiftedBetaCenteredFormula
open Finset
open MellinOddKKDirichletNodeFunctional (node B)
open MellinOddKKCenteredBetaPair (pair linear finite_sum)
open MellinOddKKWeightedCenteredDifference (centeredWeighted)
open MellinOddKKBetaShiftedDifference (shifted)
noncomputable section

theorem measure {u v:ℚ} (hu:0<u) (hv:0<v) (n t:ℕ):
    pair (n+t) u v (fun i j=>(node j-node i)^n*node j^t)=
      (1/2:ℚ)^t*∑b∈range (t+1),(-1:ℚ)^b*(t.choose b:ℚ)*
        centeredWeighted u v n b:=by
  have F:(fun i j=>(node j-node i)^n*node j^t)=
      fun i j=>(1/2:ℚ)^t*∑b∈range (t+1),
        ((-1:ℚ)^b*(t.choose b:ℚ))*((node j-node i)^n*(1-2*node j)^b):=by
    funext i j
    rw [show node j=(1/2:ℚ)*((-1:ℚ)*(1-2*node j)+1) by ring,mul_pow,add_pow]
    rw [mul_left_comm,mul_sum]
    congr 1
    apply sum_congr rfl;intro b hb
    rw [mul_pow,one_pow];ring
  rw [F,linear,finite_sum]
  congr 1
  apply sum_congr rfl
  intro b hb
  have B:b≤t:=by have:=mem_range.mp hb;omega
  rw [linear,MellinOddKKWeightedCenteredDifference.exact hu hv (n+t) n b (by omega)]

def reduced (u v:ℚ) (n t:ℕ):ℚ:=
  ((1/2:ℚ)^t*∑b∈range (t+1),(-1:ℚ)^b*(t.choose b:ℚ)*
    centeredWeighted u v n b)/B v v t 0

theorem actual {u v:ℚ} (hu:0<u) (hv:0<v) (n t:ℕ):
    shifted u (v+t) v n=reduced u v n t:=by
  rw [MellinOddKKShiftedBetaMeasuredTilt.exact hv u n t,measure hu hv];rfl

#print axioms actual
end
end AdS4CFT3.MellinOddKKShiftedBetaCenteredFormula
