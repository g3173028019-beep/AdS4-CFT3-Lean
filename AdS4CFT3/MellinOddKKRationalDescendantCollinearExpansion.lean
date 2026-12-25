import AdS4CFT3.MellinOddKKCompleteDescendantCollinearExpansion
import AdS4CFT3.MellinOddKKRegularDescendantBand
/-!
# All regular rational charges: genuine descendant collinear decomposition

The integer proof was already applied to the actual physical KK
spectrum. Here no substitution by a lattice charge is made:
the CP51 rational marked-wave identity supplies the continuous
source. Its polynomial and finite collinear basis therefore give
exact equality at every p>1 and every radial depth/spin/Taylor
column. This is an analytic charge extension, not an assertion
that the physical ABJM operator spectrum has continuous KK labels.
-/
namespace AdS4CFT3.MellinOddKKRationalDescendantCollinearExpansion
open Finset Polynomial
open MellinOddKKChargeReadout (a₀ head₀ mag₀ block₀)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKContinuousDescendantAngular (radialWeight)
open MellinOddKKDescendantTaylorPolynomial (marked polynomial degree eval_fin)
open MellinOddKKMarkedCollinearPolynomial (envelope)
open MellinOddKKCollinearRationalBasis (coefficient wave spans)
open MellinOddKKCollinearBasisEnvelope (physical_basis)
open MellinOddKKPhysicalCollinearKernel (kernel)
noncomputable section

def base (p:ℚ) (i d:ℕ):ℚ:=a₀ p+i+d
def low (J d:ℕ):ℕ:=J-2*d

def profile (p:ℚ) (i J d:ℕ):ℚ[X]:=
  let A:=a₀ p+i;let u:=A-1/2
  C (head₀ p i J*mag₀ A J d)*
    ∑r∈range (min d (J/2)+1),C (radialWeight A J d r)*
      marked (A+d) (u+r) (A+r) (low J d) J (J-2*r) (d-r)

theorem cap (p:ℚ) (i J d:ℕ):(profile p i J d).natDegree≤J-low J d:=by
  unfold profile;dsimp only
  apply (natDegree_C_mul_le ..).trans
  apply natDegree_sum_le_of_forall_le;intro r hr
  apply (natDegree_C_mul_le ..).trans
  have R:=mem_range.mp hr
  exact degree _ _ _ _ J (J-2*r) (d-r) (by unfold low;omega) (by omega)

theorem poly {p:ℚ} (hp:1<p) (i J d n:ℕ) (H:low J d≤n):
    block₀ p i J d n=envelope (base p i d) (low J d) J n*
      (profile p i J d).eval ((n-low J d:ℕ):ℚ):=by
  let A:=a₀ p+i;let u:=A-1/2;let s:=low J d
  have HA:0<A+d:=by unfold A a₀;positivity [show 0<p by linarith]
  rw [MellinOddKKRegularDescendantBand.actual hp]
  unfold MellinOddKKRegularDescendantBand.column profile
  simp only [eval_mul,eval_C,eval_fin]
  let C₀:=head₀ p i J*mag₀ A J d
  let f:=fun r=>radialWeight A J d r*MellinOddKKPhysicalWardSpinBand.projected (J-2*r) (d-r) n (A+r) (u+r) (A+d)
  let g:=fun r=>radialWeight A J d r*(marked (A+d) (u+r) (A+r) s J (J-2*r) (d-r)).eval ((n-s:ℕ):ℚ)
  change C₀*(∑r∈range (min d (J/2)+1),f r)=
    envelope (A+d) s J n*(C₀*(∑r∈range (min d (J/2)+1),g r))
  rw [mul_left_comm (envelope (A+d) s J n) C₀]
  congr 1;rw [mul_sum];apply sum_congr rfl;intro r hr
  have R:=mem_range.mp hr
  dsimp only [f,g]
  rw [polynomial HA (u+r) (A+r) s J (J-2*r) (d-r) n (by unfold s low;omega) (by omega) H]
  ring

def weight (p:ℚ) (i J d k:ℕ):ℚ:=
  let A:=base p i d;let s:=low J d;let D:=J-s
  coefficient (2*(A+s)) D (profile p i J d) k*
    (poch A (s+k)^2/poch (2*A) (2*(s+k)))

theorem physical {p:ℚ} (hp:1<p) (i J d n:ℕ):
    block₀ p i J d n=∑k∈range (J-low J d+1),
      weight p i J d k*kernel (base p i d) (low J d+k) n:=by
  let A:=base p i d;let s:=low J d;let D:=J-s
  have HA:0<A:=by unfold A base a₀;positivity [show 0<p by linarith]
  have SJ:s≤J:=by unfold s low;omega
  by_cases H:s≤n
  · unfold weight;dsimp only
    have P:=spans (B:=2*(A+s)) (by positivity) D (profile p i J d) (cap p i J d)
    rw [poly hp i J d n H]
    change envelope A s J n*(profile p i J d).eval ((n-s:ℕ):ℚ)=_
    conv_lhs=>rw [P]
    simp only [eval_fin,eval_mul,eval_C,mul_sum]
    apply sum_congr rfl;intro k hk
    have K:=mem_range.mp hk
    rw [mul_left_comm (envelope A s J n),
      physical_basis HA (s:=s) (J:=J) (k:=k) (n:=n) (by unfold D at K;omega) SJ H]
    change coefficient (2*(A+s)) D (profile p i J d) k*_=_;ring
  · rw [MellinOddKKRegularDescendantBand.absent hp i J d n (by unfold s low at H;omega)]
    symm;apply sum_eq_zero;intro k hk
    unfold kernel
    rw [ite_eq_right (show ¬ low J d+k≤n by unfold s at H;omega),mul_zero]

#print axioms physical
end
end AdS4CFT3.MellinOddKKRationalDescendantCollinearExpansion
