import AdS4CFT3.MellinBPSFlatMeasuredMasses
import AdS4CFT3.MellinAllBPSFirstMixedAmplitudes
/-!
# Both physical oscillator strengths in the integrated 3333 residues

Stress exchange and the massive supermultiplet are normalized by
their AdS pole heads before summing the poles. The result is not
obtained by imposing a flat-space zero. Every SO(8) polarization
component, including the forbidden cubic monomials, is covered.
-/
namespace AdS4CFT3.MellinBPS3333IntegratedCouplings
open Real
open MellinAllBPSExchangeSupport (low)
open MellinAllBPSExchangeResidue (scale angular radial ends)
open MellinAllBPSPairedResidue (paired common multiplier indices reducedA angular_zero)
open MellinAllBPSHighEnergyRay (mass)
noncomputable section

def coupling (N:ℝ) (a b h i j:ℕ):ℝ:=
  scale N (paired a b)*angular (paired a b) (2*h) i j*
    ((-1:ℝ)^(i+j+(2*h-low (paired a b))/2)/
      ((i.factorial:ℝ)*j.factorial*ends (paired a b) (2*h)))

theorem tower (N:ℝ) {a b:ℕ} (ab:a≤b) (h i j m:ℕ):
    coupling N a b h i j*radial (paired a b) (2*h) m=common N a b h m*multiplier h i j:=by
  unfold coupling
  by_cases H:i+j≤h
  · have L:low (paired a b)=0:=(indices a b ab).2.1
    rw [reducedA ab,L,show (2*h-0)/2=h by omega]
    rw [show (h:ℝ)+i+j+1=((h+i+j:ℕ):ℝ)+1 by push_cast;rfl,
      show (h:ℝ)-i-j+1=((h-i-j:ℕ):ℝ)+1 by
        rw [Nat.cast_sub (by omega:j≤h-i),Nat.cast_sub (by omega:i≤h)],
      Gamma_nat_eq_factorial,Gamma_nat_eq_factorial]
    unfold common multiplier
    rw [if_pos H,pow_add]
    simp only [div_eq_mul_inv,mul_inv_rev,pow_two];ring
  · rw [angular_zero ab (by omega)];simp [multiplier,H]

def unit (N:ℝ):ℝ:=1/(sqrt 2*π*N^(3/2:ℝ))
def scale₁:ℝ:=-9/8
def scale₂:ℝ:=3/40

theorem both {N:ℝ} (hN:0<N) (i j:ℕ):
    coupling N 3 3 1 i j*mass (paired 3 3) 2=scale₁*unit N*multiplier 1 i j ∧
    coupling N 3 3 2 i j*mass (paired 3 3) 4=scale₂*unit N*multiplier 2 i j:=by
  have C:=MellinAllBPSFirstMixedAmplitudes.relative_constants hN
  obtain ⟨h₁,h₂,_⟩:=C
  have A:=MellinBPSFlatMeasuredMasses.true_three_stress
  have B:=MellinBPSFlatMeasuredMasses.true_three_massive
  change mass (paired 3 3) 2=radial (paired 3 3) 2 0 at A
  change mass (paired 3 3) 4=radial (paired 3 3) 4 0*(45*π/128) at B
  have H:=tower N (a:=3) (b:=3) (by decide) 1 i j 0
  have K:=tower N (a:=3) (b:=3) (by decide) 2 i j 0
  rw [h₁] at H;rw [h₂] at K
  norm_num only [Nat.reduceMul] at H K
  rw [A,B,←mul_assoc, H, K]
  unfold scale₁ scale₂ unit
  constructor
  · ring
  · have P:π≠0:=pi_pos.ne'
    field_simp [P] <;> ring

#print axioms both
end
end AdS4CFT3.MellinBPS3333IntegratedCouplings
