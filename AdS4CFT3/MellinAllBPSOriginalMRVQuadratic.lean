import AdS4CFT3.MellinBPSFlatChargeVertexLevels
import AdS4CFT3.MellinAllChargeMRVQuadratic
/-!
# Actual finite-energy half-BPS pole numerator in the MRV polarization

For arbitrary physical external charges and every allowed KK pole
(including a radial pole that happens to have zero residue), the
i=0, τ=1 angular sum has the universal two threshold zeros.
The normalization uses the original Alday–Zhou cubic endpoint
factors; the original unsorted crossed channels use their correct
channel degree. This is not merely the universal flat Ward limit.
-/
namespace AdS4CFT3.MellinAllBPSOriginalMRVQuadratic
open Finset
open MellinAllBPSExchangeSupport (Weights low transmits)
open MellinAllBPSExchangeResidue (kt ku total K tm tp um up scale ends radial)
open MellinAllBPSChannelKinematics (degree color crossedCoefficient)
open MellinBPSAllColorFactorials (level angularFactor polar strict_cutoff arithmetic)
open MellinOddKKCompositionQuadrature (poch prune)
open MellinAllChargeMRVQuadratic (raw rad measured functional read)
open MellinAllChargeMRVSignedMoments (D)
noncomputable section

theorem factorial (n d:ℕ):poch ((n:ℚ)+1) d=((n+d).factorial:ℚ)/n.factorial:=by
  induction d with
  | zero=>simp [poch,show (n.factorial:ℚ)≠0 by positivity]
  | succ d ih=>
    rw [poch,ih,show n+(d+1)=n+d+1 by omega,Nat.factorial_succ]
    push_cast;ring

theorem kinetic {k:Weights} {p:ℕ} (ok:transmits k p) (ev:(total k)%2=0) (j:ℕ) (t u:ℝ):
    K k p 0 j t u=raw (level k p) (ku k/2) (kt k/2) (tm k t) (um k u) j:=by
  obtain ⟨L,_,U,T⟩:=MellinBPSFlatChargeVertexLevels.polar_rank ev
  have A:(p:ℝ)=low k+2*level k p:=by exact_mod_cast (arithmetic ok ev).2.2.2.2.2.1
  have B:(low k:ℝ)=((ku k/2:ℕ):ℝ)+((kt k/2:ℕ):ℝ):=by exact_mod_cast L
  have C:(ku k:ℝ)=2*((ku k/2:ℕ):ℝ):=by exact_mod_cast U
  have E:(kt k:ℝ)=2*((kt k/2:ℕ):ℝ):=by exact_mod_cast T
  have Tm:tp k t=tm k t+(kt k:ℝ)/2:=by unfold tp tm;ring
  have Um:up k u=um k u+(ku k:ℝ)/2:=by unfold up um;ring
  unfold K MellinAllBPSExchangeResidue.quadratic raw MellinAllChargeMRVQuadratic.P
  rw [Tm,Um,A,B,C,E];ring

/-- The original gamma angular weight is converted exactly to the
r-th Newton kernel for the rising polynomial of radial charge. -/
theorem harmonic {k:Weights} {p j:ℕ} (ok:transmits k p) (ev:(total k)%2=0)
    (J:j≤level k p):
    color k (degree k) p 0 j*((-1:ℝ)^(j+level k p)/(j.factorial:ℝ))=
      ((1+(p:ℝ))*(-1:ℝ)^(level k p)/((ku k/2).factorial:ℝ))*
      ((-1:ℝ)^j*((level k p).choose j:ℝ)*
        (poch (((kt k/2:ℕ):ℚ)+1+j) (level k p+ku k/2):ℝ))/((level k p).factorial:ℝ):=by
  let r:=level k p;let g:=ku k/2;let h:=kt k/2
  obtain ⟨L,_,_,_⟩:=MellinBPSFlatChargeVertexLevels.polar_rank ev
  have X:low k+r+j=(h+j)+(r+g):=by unfold h g;omega
  have Q:((r.choose j:ℕ):ℝ)*(j.factorial:ℝ)*((r-j).factorial:ℝ)=r.factorial:=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial J
  rw [polar ok ev];unfold angularFactor;dsimp only;rw [ite_eq_left (show 0+j≤level k p by omega)]
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero]
  push_cast
  rw [show ((h:ℚ)+1+j)=((h+j:ℕ):ℚ)+1 by push_cast;ring,factorial,X,pow_add]
  push_cast
  have C:(r.choose j:ℝ)=(r.factorial:ℝ)/((j.factorial:ℝ)*(r-j).factorial):=
    (eq_div_iff (by positivity)).mpr (by linear_combination Q)
  rw [C];field_simp (disch:=positivity) <;> ring

def strength (N:ℝ) (k:Weights) (p m:ℕ):ℝ:=
  scale N k*radial k p m/ends k p*
    ((1+(p:ℝ))*(-1:ℝ)^(level k p)/((ku k/2).factorial:ℝ))

theorem term {k:Weights} {p j:ℕ} (ok:transmits k p) (ev:(total k)%2=0)
    (J:j≤level k p) (N:ℝ) (m:ℕ) (t u:ℝ):
    crossedCoefficient N k p m 0 j t u=
      strength N k p m*((-1:ℝ)^j*((level k p).choose j:ℝ)*
        (raw (level k p) (ku k/2) (kt k/2) (tm k t) (um k u) j*
          (poch (((kt k/2:ℕ):ℚ)+1+j) (level k p+ku k/2):ℝ)))/((level k p).factorial:ℝ):=by
  unfold crossedCoefficient strength
  rw [show (p-low k)/2=level k p from rfl]
  simp only [Nat.zero_add,Nat.factorial_zero,Nat.cast_one,one_mul]
  rw [kinetic ok ev]
  have H:=harmonic ok ev J
  simp only [div_eq_mul_inv,mul_inv_rev] at H ⊢
  linear_combination (norm:=ring)
    (raw (level k p) (ku k/2) (kt k/2) (tm k t) (um k u) j*
      scale N k*radial k p m*(ends k p)⁻¹)*H

theorem all_poles {k:Weights} {p:ℕ} (ok:transmits k p) (ev:(total k)%2=0)
    (N:ℝ) (m:ℕ) (t u:ℝ):
    (∑j∈range (degree k+1),crossedCoefficient N k p m 0 j t u)=
      strength N k p m*(4*rad (level k p) (ku k/2) (kt k/2)*(um k u)*(um k u-2)*
        (D (((kt k/2:ℕ):ℚ)+1) (level k p+ku k/2) (level k p):ℝ)):=by
  let r:=level k p;let g:=ku k/2;let h:=kt k/2
  have R:r<degree k:=(arithmetic ok ev).2.2.2.2.2.2.2
  rw [prune _ (show r≤degree k by omega)]
  · rw [←measured r g h (tm k t) (um k u)]
    change _=strength N k p m*MellinAllChargeMRVQuadratic.read r _
    unfold MellinAllChargeMRVQuadratic.read;rw [←mul_div_assoc,mul_sum,Finset.sum_div]
    apply sum_congr rfl;intro j hj
    exact term ok ev (by have:=mem_range.mp hj;omega) N m t u
  · intro j hj _
    unfold crossedCoefficient
    rw [(strict_cutoff ok ev).mpr (show level k p<0+j by omega)]
    ring

theorem two_zeros {k:Weights} {p:ℕ} (ok:transmits k p) (ev:(total k)%2=0)
    (N:ℝ) (m:ℕ) (t u:ℝ) (H:um k u=0 ∨ um k u=2):
    (∑j∈range (degree k+1),crossedCoefficient N k p m 0 j t u)=0:=by
  rw [all_poles ok ev]
  rcases H with H|H <;> rw [H] <;> ring

#print axioms all_poles
#print axioms two_zeros
end
end AdS4CFT3.MellinAllBPSOriginalMRVQuadratic
