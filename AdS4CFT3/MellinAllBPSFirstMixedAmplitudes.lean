import AdS4CFT3.MellinAllBPSPairedResidue
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
/-!
# Beyond 22pp: full polarized s-channel of the 3344 four-point function

All monomials of the actual AZ residue have been summed. Both
s-channel KK multiplets truncate after their first pole, unlike
the crossed channels. We keep the two finite polynomial tensors
distinct and retain their relative normalization at large M2 charge.
For 3333 exactly the same kinematic tensors enter a different,
partly infinite radial spectrum.
-/
namespace AdS4CFT3.MellinAllBPSFirstMixedAmplitudes
open Real Finset
open MellinAllBPSExchangeSupport (mixed34)
open MellinAllBPSExchangeResidue (residue)
open MellinAllBPSPairedResidue (paired boson shifted common multiplier)
noncomputable section

def tensor (N:ℝ) (a b h m:ℕ) (t u σ τ:ℝ):ℝ:=
  ∑i∈range (a+1),∑j∈range (a+1-i),σ^i*τ^j*residue N (paired a b) (2*h) m i j t u

def first (T U σ τ:ℝ):ℝ:=
  boson 1 0 0 T U-2*σ*boson 1 1 0 T U-2*τ*boson 1 0 1 T U

def second (T U σ τ:ℝ):ℝ:=
  boson 2 0 0 T U-6*σ*boson 2 1 0 T U-6*τ*boson 2 0 1 T U+
    6*σ^2*boson 2 2 0 T U+24*σ*τ*boson 2 1 1 T U+6*τ^2*boson 2 0 2 T U

theorem first_source {b:ℕ} (hb:3≤b) (N t u σ τ:ℝ) (m:ℕ):
    tensor N 3 b 1 m t u σ τ=common N 3 b 1 m*first (shifted 3 b t) (shifted 3 b u) σ τ:=by
  unfold tensor
  simp_rw [MellinAllBPSPairedResidue.factor N hb]
  norm_num [first,Finset.sum_range_succ,multiplier];ring

theorem second_source {b:ℕ} (hb:3≤b) (N t u σ τ:ℝ) (m:ℕ):
    tensor N 3 b 2 m t u σ τ=common N 3 b 2 m*second (shifted 3 b t) (shifted 3 b u) σ τ:=by
  unfold tensor
  simp_rw [MellinAllBPSPairedResidue.factor N hb]
  norm_num [second,Finset.sum_range_succ,multiplier];ring

theorem crossing (T U σ τ:ℝ):
    first T U σ τ=first U T τ σ ∧ second T U σ τ=second U T τ σ:=by
  unfold first second boson;push_cast;constructor <;> ring

theorem mrv (T U:ℝ):first T U 0 1= -8*U*(U-2) ∧ second T U 0 1=72*U*(U-2):=by
  unfold first second boson;push_cast;constructor <;> ring

/-- Gamma half-factorial convention fixed before comparing the two
vertices. We do not set the 3344 residues by a unit-head convention. -/
theorem discrete (z:ℝ) (h:z=sqrt π):
    Gamma (1/2)=z ∧ Gamma (3/2)=(1/2)*z ∧ Gamma (5/2)=(3/4)*z ∧
      Gamma (7/2)=(15/8)*z ∧ Gamma 1=1 ∧ Gamma 2=1 ∧ Gamma 3=2 ∧ Gamma 4=6:=by
  have A:Gamma (1/2)=z:=by rw [h,Gamma_one_half_eq]
  have B:Gamma (3/2)=(1/2)*z:=by rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),A]
  have C:Gamma (5/2)=(3/4)*z:=by rw [show (5/2:ℝ)=3/2+1 by norm_num,Gamma_add_one (by norm_num),B];ring
  have D:Gamma (7/2)=(15/8)*z:=by rw [show (7/2:ℝ)=5/2+1 by norm_num,Gamma_add_one (by norm_num),C];ring
  refine ⟨A,B,C,D,Gamma_one,?_,?_,?_⟩
  · simpa using Gamma_nat_eq_factorial 1
  · convert Gamma_nat_eq_factorial 2 using 1 <;> norm_num
  · convert Gamma_nat_eq_factorial 3 using 1 <;> norm_num

theorem paired_scale (N:ℝ) (a b:ℕ):MellinAllBPSExchangeResidue.scale N (paired a b)=
    sqrt π*(a+1).factorial*(b+1).factorial/(2^(5+a+b)*sqrt 2*N^(3/2:ℝ)):=by
  unfold MellinAllBPSExchangeResidue.scale MellinAllBPSExchangeResidue.total paired
  push_cast
  rw [show (11+((a:ℝ)+a+b+b))/2=((5+a+b:ℕ):ℝ)+1/2 by push_cast;ring,
    rpow_neg (by norm_num),rpow_add (by norm_num:0<(2:ℝ)),rpow_natCast,←sqrt_eq_rpow]
  have A:=sq_sqrt (show 0≤((a+1).factorial:ℝ) by positivity)
  have B:=sq_sqrt (show 0≤((b+1).factorial:ℝ) by positivity)
  simp only [div_eq_mul_inv,mul_inv_rev];linear_combination
    ((sqrt π)*sqrt ((b+1).factorial)^2*(sqrt 2)⁻¹*((2:ℝ)^(5+a+b))⁻¹*(N^(3/2:ℝ))⁻¹)*A+
    (sqrt π*((a+1).factorial:ℝ)*(sqrt 2)⁻¹*((2:ℝ)^(5+a+b))⁻¹*(N^(3/2:ℝ))⁻¹)*B

theorem relative_constants {N:ℝ} (hN:0<N):
    common N 3 3 1 0= -9/(8*sqrt 2*π*N^(3/2:ℝ)) ∧
    common N 3 3 2 0=16/(75*sqrt 2*π^2*N^(3/2:ℝ)) ∧
    common N 3 4 1 0= -3/(sqrt 2*π*sqrt π*N^(3/2:ℝ)) ∧
    common N 3 4 2 0=1/(3*sqrt 2*π*sqrt π*N^(3/2:ℝ)):=by
  obtain ⟨A,B,C,D,E,F,G,H⟩:=discrete (sqrt π) rfl
  unfold common
  simp_rw [paired_scale]
  norm_num [MellinAllBPSExchangeResidue.ends,MellinAllBPSExchangeResidue.radial,
    MellinAllBPSExchangeSupport.gate,MellinAllBPSExchangeSupport.gap,paired,A,B,C,D,E,F,G,H]
  set x:=sqrt π
  have hx:x≠0:=(sqrt_pos.mpr pi_pos).ne'
  have hw:x^2=π:=sq_sqrt pi_pos.le
  have y:sqrt (2:ℝ)≠0:=(sqrt_pos.mpr (by norm_num)).ne'
  have M:N^(3/2:ℝ)≠0:=(rpow_pos_of_pos hN _).ne'
  rw [←hw]
  repeat' constructor
  all_goals field_simp [hx,y,M] <;> ring

/-- All higher m terms, not only the next one, vanish in this s-channel. -/
theorem finite_tower {h m:ℕ} (hk:h=1 ∨ h=2) (hm:0<m) (N t u σ τ:ℝ):
    tensor N 3 4 h m t u σ τ=0:=by
  unfold tensor
  apply Finset.sum_eq_zero;intro i hi
  apply Finset.sum_eq_zero;intro j hj
  have Z:residue N (paired 3 4) (2*h) m i j t u=0:=by
    rcases hk with rfl|rfl
    · apply MellinAllBPSExchangeResidue.early_zero _ (by decide)
      left;norm_num [MellinAllBPSExchangeSupport.dead,paired];omega
    · apply MellinAllBPSExchangeResidue.early_zero _ (by decide)
      right;norm_num [MellinAllBPSExchangeSupport.dead,paired];omega
  rw [Z,mul_zero]

def tower (N s t u σ τ:ℝ) (h:ℕ):ℝ:=
  ∑'m:ℕ,tensor N 3 4 h m t u σ τ/(s-h-2*m)

/-- Exact original s-channel, except at its poles when interpreted
as a meromorphic function. Real scalar field inverses are totalized. -/
theorem full_3344 {N:ℝ} (hN:0<N) (s t u σ τ:ℝ):
    tower N s t u σ τ 1+tower N s t u σ τ 2=
      (-3/(sqrt 2*π*sqrt π*N^(3/2:ℝ)))*first (shifted 3 4 t) (shifted 3 4 u) σ τ/(s-1)+
      (1/(3*sqrt 2*π*sqrt π*N^(3/2:ℝ)))*second (shifted 3 4 t) (shifted 3 4 u) σ τ/(s-2):=by
  have S (h:ℕ) (k:h=1 ∨ h=2):tower N s t u σ τ h=tensor N 3 4 h 0 t u σ τ/(s-h):=by
    unfold tower
    rw [tsum_eq_single 0 (fun m hm=>by rw [finite_tower k (Nat.pos_of_ne_zero hm)];simp)]
    norm_num
  rw [S 1 (by simp),S 2 (by simp),first_source (by decide),second_source (by decide),
    (relative_constants hN).2.2.1,(relative_constants hN).2.2.2]
  norm_num

#print axioms relative_constants
#print axioms full_3344
end
end AdS4CFT3.MellinAllBPSFirstMixedAmplitudes
