import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! # Exact multiplicative independence of three rational unit phases

Choose Gaussian numerator/denominator pairs (2±i),(3±2i),
(4±i). Their unit rational ratios have disjoint residue
obstructions at the primes 5,13,17: choosing the residue
of i to annihilate one numerator leaves all other
numerators and every denominator nonzero. Clearing any
integer-power relation into Gaussian integers and applying
the corresponding finite residue map forces the selected
exponent to vanish. This supplies a concrete exact
multiplicatively independent unit-chemical sample,
without approximate angle independence or numerical
integer-relation searches. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {A:Type*}[CommRing A]

def signedPowerNumerator(a b:A):ℤ→A
  | .ofNat n=>a^n
  | .negSucc n=>b^(n+1)
def signedPowerDenominator(a b:A):ℤ→A
  | .ofNat n=>b^n
  | .negSucc n=>a^(n+1)

theorem mapped_signed_power_ratio {F:Type*}[Field F](f:A→+*F)
    {a b:A}(e:ℤ):
    f (signedPowerNumerator a b e)/f (signedPowerDenominator a b e)=(f a/f b)^e:=by
  cases e with
  | ofNat n=>simp [signedPowerNumerator,signedPowerDenominator,div_pow]
  | negSucc n=>simp [signedPowerNumerator,signedPowerDenominator,zpow_negSucc,div_pow,inv_div]

theorem mapped_signed_den_nonzero {F:Type*}[Field F](f:A→+*F)
    {a b:A}(na:f a≠0)(nb:f b≠0)(e:ℤ):
    f (signedPowerDenominator a b e)≠0:=by
  cases e with
  | ofNat n=>simp [signedPowerDenominator,map_pow,nb]
  | negSucc n=>simp [signedPowerDenominator,map_pow,na]

theorem signed_product_relation_to_ring
    {J:Type*}[Fintype J]{F:Type*}[Field F](f:A→+*F)(inj:Function.Injective f)
    (a b:J→A)(na:∀i,f (a i)≠0)(nb:∀i,f (b i)≠0)
    (e:J→ℤ)(H:(∏i:J,(f (a i)/f (b i))^(e i))=1):
    (∏i:J,signedPowerNumerator (a i) (b i) (e i))=
      ∏i:J,signedPowerDenominator (a i) (b i) (e i):=by
  apply inj
  simp only [map_prod]
  have N:(∏i:J,f (signedPowerDenominator (a i) (b i) (e i)))≠0:=
    prod_ne_zero_iff.mpr (fun i _=>mapped_signed_den_nonzero f (na i) (nb i) (e i))
  have D:(∏i:J,f (signedPowerNumerator (a i) (b i) (e i)))/(∏i:J,f (signedPowerDenominator (a i) (b i) (e i)))=1:=by
    rw [←prod_div_distrib]
    simp_rw [mapped_signed_power_ratio]
    exact H
  simpa only [one_mul] using (div_eq_iff N).mp D

theorem distinguished_residue_obstruction
    {J:Type*}[Fintype J][DecidableEq J]{F:Type*}[Field F](f:A→+*F)
    (a b:J→A)(e:J→ℤ)(i:J)
    (Z:f (a i)=0)(B:∀j,f (b j)≠0)(G:∀j,j≠i→f (a j)≠0)
    (H:(∏j:J,signedPowerNumerator (a j) (b j) (e j))=
      ∏j:J,signedPowerDenominator (a j) (b j) (e j)):
    e i=0:=by
  have HH:=congrArg f H
  simp only [map_prod] at HH
  cases E:e i with
  | ofNat n=>
    by_cases hn:n=0
    · simp [hn]
    · have Zi:f (signedPowerNumerator (a i) (b i) (e i))=0:=by
        rw [E,signedPowerNumerator,map_pow,Z,zero_pow hn]
      have zn:(∏j:J,f (signedPowerNumerator (a j) (b j) (e j)))=0:=prod_eq_zero (mem_univ i) Zi
      have nd:(∏j:J,f (signedPowerDenominator (a j) (b j) (e j)))≠0:=by
        apply prod_ne_zero_iff.mpr
        intro j _
        by_cases T:j=i
        · subst j;rw [E,signedPowerDenominator,map_pow]
          exact pow_ne_zero _ (B i)
        · exact mapped_signed_den_nonzero f (G j T) (B j) (e j)
      exact False.elim (nd (HH.symm.trans zn))
  | negSucc n=>
    have Zi:f (signedPowerDenominator (a i) (b i) (e i))=0:=by
      rw [E,signedPowerDenominator,map_pow,Z,zero_pow (Nat.succ_ne_zero n)]
    have zd:(∏j:J,f (signedPowerDenominator (a j) (b j) (e j)))=0:=prod_eq_zero (mem_univ i) Zi
    have nn:(∏j:J,f (signedPowerNumerator (a j) (b j) (e j)))≠0:=by
      apply prod_ne_zero_iff.mpr
      intro j _
      by_cases T:j=i
      · subst j;rw [E,signedPowerNumerator,map_pow]
        exact pow_ne_zero _ (B i)
      · cases e j with
        | ofNat m=>simpa [signedPowerNumerator,map_pow] using pow_ne_zero m (G j T)
        | negSucc m=>simpa [signedPowerNumerator,map_pow] using pow_ne_zero (m+1) (B j)
    exact False.elim (nn (HH.trans zd))

def sampleGaussianNumerator:Fin 3→GaussianInt:=![⟨2,1⟩,⟨3,2⟩,⟨4,1⟩]
def sampleGaussianDenominator:Fin 3→GaussianInt:=![⟨2,-1⟩,⟨3,-2⟩,⟨4,-1⟩]
def sampleGaussianPhase(i:Fin 3):ℂ:=
  GaussianInt.toComplex (sampleGaussianNumerator i)/GaussianInt.toComplex (sampleGaussianDenominator i)

def gaussianResidue5:GaussianInt→+*ZMod 5:=Zsqrtd.lift ⟨3,by decide⟩
def gaussianResidue13:GaussianInt→+*ZMod 13:=Zsqrtd.lift ⟨5,by decide⟩
def gaussianResidue17:GaussianInt→+*ZMod 17:=Zsqrtd.lift ⟨13,by decide⟩

theorem gaussian_sample_num_nonzero(i:Fin 3):
    GaussianInt.toComplex (sampleGaussianNumerator i)≠0:=by
  intro H
  have E:sampleGaussianNumerator i=0:=GaussianInt.toComplex_injective (by rw [map_zero];exact H)
  have N:sampleGaussianNumerator i≠0:=by fin_cases i <;>decide
  exact N E

theorem gaussian_sample_den_nonzero(i:Fin 3):
    GaussianInt.toComplex (sampleGaussianDenominator i)≠0:=by
  intro H
  have E:sampleGaussianDenominator i=0:=GaussianInt.toComplex_injective (by rw [map_zero];exact H)
  have N:sampleGaussianDenominator i≠0:=by fin_cases i <;>decide
  exact N E

set_option maxHeartbeats 800000 in
theorem gaussian_sample_multiplicative_independent
    (e:Fin 3→ℤ)(H:(∏i:Fin 3,sampleGaussianPhase i^(e i))=1):
    ∀i,e i=0:=by
  have T:=signed_product_relation_to_ring GaussianInt.toComplex GaussianInt.toComplex_injective
    sampleGaussianNumerator sampleGaussianDenominator gaussian_sample_num_nonzero gaussian_sample_den_nonzero e H
  letI:Fact (Nat.Prime 5):=⟨by decide⟩
  letI:Fact (Nat.Prime 13):=⟨by decide⟩
  letI:Fact (Nat.Prime 17):=⟨by decide⟩
  have A5:gaussianResidue5 (sampleGaussianNumerator 0)=0:=by decide
  have B5:∀j:Fin 3,gaussianResidue5 (sampleGaussianDenominator j)≠0:=by intro j;fin_cases j<;>decide
  have G5:∀j:Fin 3,j≠0→gaussianResidue5 (sampleGaussianNumerator j)≠0:=by
    intro j ne;fin_cases j<;>first|contradiction|decide
  have A13:gaussianResidue13 (sampleGaussianNumerator 1)=0:=by decide
  have B13:∀j:Fin 3,gaussianResidue13 (sampleGaussianDenominator j)≠0:=by intro j;fin_cases j<;>decide
  have G13:∀j:Fin 3,j≠1→gaussianResidue13 (sampleGaussianNumerator j)≠0:=by
    intro j ne;fin_cases j<;>first|contradiction|decide
  have A17:gaussianResidue17 (sampleGaussianNumerator 2)=0:=by decide
  have B17:∀j:Fin 3,gaussianResidue17 (sampleGaussianDenominator j)≠0:=by intro j;fin_cases j<;>decide
  have G17:∀j:Fin 3,j≠2→gaussianResidue17 (sampleGaussianNumerator j)≠0:=by
    intro j ne;fin_cases j<;>first|contradiction|decide
  intro i
  fin_cases i
  · exact distinguished_residue_obstruction (A:=GaussianInt) (J:=Fin 3) (F:=ZMod 5) gaussianResidue5 sampleGaussianNumerator sampleGaussianDenominator e 0 A5 B5 G5 T
  · exact distinguished_residue_obstruction (A:=GaussianInt) (J:=Fin 3) (F:=ZMod 13) gaussianResidue13 sampleGaussianNumerator sampleGaussianDenominator e 1 A13 B13 G13 T
  · exact distinguished_residue_obstruction (A:=GaussianInt) (J:=Fin 3) (F:=ZMod 17) gaussianResidue17 sampleGaussianNumerator sampleGaussianDenominator e 2 A17 B17 G17 T

#print axioms gaussian_sample_multiplicative_independent
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
