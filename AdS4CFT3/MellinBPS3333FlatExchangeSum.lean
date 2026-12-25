import AdS4CFT3.MellinBPS3333FlatFactorization
import AdS4CFT3.MellinAllBPSPhysicalFlatPlane
/-!
# Exact leading-energy symbol of both original 3333 exchange layers

The charge-p label enumeration includes *all* twenty terms (two
distinct multiplets times the ten physical SO(8) monomials); zeros
follow from the corresponding cubic vertex. The symbolic tensor
is identified from the source, not by sampling polarizations.
-/
namespace AdS4CFT3.MellinBPS3333FlatExchangeSum
open Finset
open MellinAllBPSExchangeSupport (triple)
open MellinAllBPSExchangeResidue (angular)
open MellinAllBPSComplexShell (Label labels)
open MellinAllBPSChannelKinematics (color degree)
open MellinAllBPSFlatNumerator (homogeneous K₂)
open MellinAllBPSPhysicalFlatPlane (pref direct)
open MellinAllBPSHighEnergyRay (mass)
open MellinAllBPSPairedResidue (paired multiplier)
open MellinBPS3333IntegratedCouplings (unit scale₁ scale₂ coupling)
open MellinBPS3333FlatFactorization (top layer)
noncomputable section

def shellRows (f:Label→ℂ):ℂ:=
  ∑i∈range 4,∑j∈range (4-i),(f (i,j,2)+f (i,j,4))

theorem exhaust (f:Label→ℂ):∑z∈labels triple,f z=shellRows f:=by
  have L:labels triple={(0,0,2),(0,0,4),(0,1,2),(0,1,4),(0,2,2),(0,2,4),(0,3,2),(0,3,4),
      (1,0,2),(1,0,4),(1,1,2),(1,1,4),(1,2,2),(1,2,4),(2,0,2),(2,0,4),(2,1,2),(2,1,4),
      (3,0,2),(3,0,4)}:=by decide +kernel
  rw [L]
  norm_num [shellRows,Finset.sum_range_succ] <;> abel

theorem bosonic (h i j:ℕ) (t u:ℂ):homogeneous triple (2*h) i j t u=top h i j t u:=by
  norm_num [homogeneous,K₂,top,triple,MellinAllBPSExchangeResidue.kt,MellinAllBPSExchangeResidue.ku,
    Nat.dist];ring

theorem fixed (N:ℝ) (h i j:ℕ) (X Y Z:ℂ):
    pref N triple (i,j,2*h) X Y Z=
      X^(3-i-j)*Y^i*Z^j*(coupling N 3 3 h i j:ℂ):=by
  have D:degree triple=3:=by decide
  have A:color triple (degree triple) (2*h) i j=angular triple (2*h) i j:=by rw [D];rfl
  unfold pref;rw [A,D];rfl

theorem summand {N:ℝ} (hN:0<N) (h i j:ℕ) (c:ℝ) (H:coupling N 3 3 h i j*mass triple (2*h)=
    c*unit N*multiplier h i j) (s t u X Y Z:ℂ):
    pref N triple (i,j,2*h) X Y Z*homogeneous triple (2*h) i j t u*(mass triple (2*h):ℂ)/s=
    (unit N:ℂ)/s*((c:ℂ)*(X^(3-i-j)*Y^i*Z^j*(multiplier h i j:ℂ)*top h i j t u)):=by
  rw [fixed,bosonic]
  have E:((coupling N 3 3 h i j:ℂ)*(mass triple (2*h):ℂ))=
      (c:ℂ)*(unit N:ℂ)*(multiplier h i j:ℂ):=by exact_mod_cast H
  linear_combination (norm:=ring) X^(3-i-j)*Y^i*Z^j*top h i j t u/s*E

theorem channel {N:ℝ} (hN:0<N) (s t u X Y Z:ℂ):
    direct N triple s t u X Y Z=
      (unit N:ℂ)/s*MellinBPS3333FlatFactorization.direct t u X Y Z:=by
  unfold direct;rw [exhaust];unfold shellRows MellinBPS3333FlatFactorization.direct layer
  simp only [mul_add,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
  obtain ⟨A,B⟩:=MellinBPS3333IntegratedCouplings.both hN i j
  have I:=summand hN 1 i j scale₁ A s t u X Y Z
  have J:=summand hN 2 i j scale₂ B s t u X Y Z
  exact congrArg₂ (·+·) I J

#print axioms channel
end
end AdS4CFT3.MellinBPS3333FlatExchangeSum
