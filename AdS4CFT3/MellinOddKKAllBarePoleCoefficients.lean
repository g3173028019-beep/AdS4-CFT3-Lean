import AdS4CFT3.MellinOddKKSpinFactoredSource
import AdS4CFT3.MellinOddKKRelativeWeightShiftProducts
/-!
# Closed original bare-pole coefficients at every inward depth

The literal charge readout recurrence has a closed triangular
solution, not just the first seven independently expanded rows.
The polynomial coefficient c₀(p,q,k) is the ordinary binomial
coefficient times two short rising ladders. Outside the triangular
support the original recurrence is zero. This replaces any need
to regenerate previous bare-pole tables at greater radial depth.
The resulting actual physical source is normalized directly
against the original collinear weight; it is not yet a primary
until the physical lower genuinely spinning descendants are removed.
-/
namespace AdS4CFT3.MellinOddKKAllBarePoleCoefficients
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKChargeReadout (c₀ a₀ B₀ residue₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRelativeWeightShiftProducts (radialProduct)
open MellinOddKKSpinFactoredSource (ratio)
noncomputable section

def coeff (p:ℚ) (q k:ℕ):ℚ:=
  (q.choose k:ℚ)*poch (1/2) (q-k)^2*poch (B₀ p+(q-k:ℕ)) k

theorem outside (p:ℚ) (q k:ℕ) (H:q<k):c₀ p q k=0:=by
  induction q generalizing k with
  | zero=>simp [c₀,show k≠0 by omega]
  | succ q IH=>
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
    rw [c₀,IH (j+1) (by omega),IH j (by omega)]
    ring

theorem poch_first (x:ℚ) (n:ℕ):poch x (n+1)=x*poch (x+1) n:=by
  rw [show n+1=1+n by omega,append];norm_num [poch]

theorem exact_coeff (p:ℚ) (q k:ℕ):c₀ p q k=coeff p q k:=by
  induction q generalizing k with
  | zero=>
    cases k with
    | zero=>norm_num [c₀,coeff,poch]
    | succ k=>simp [c₀,coeff,Nat.choose_eq_zero_of_lt (by omega:0<k+1)]
  | succ n IH=>
    cases k with
    | zero=>
      rw [c₀,IH]
      simp only [coeff,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,poch,mul_one]
      change ((n:ℚ)+1/2)^2*poch (1/2) n^2=(((1/2:ℚ)+n)*poch (1/2) n)^2
      ring
    | succ k=>
      by_cases H:k+1≤n
      · have K:k≤n:=by omega
        have E:n-(k+1)+1=n-k:=by omega
        have C:(n.choose (k+1):ℚ)*((k+1:ℕ):ℚ)=
            (n.choose k:ℚ)*((n-k:ℕ):ℚ):=by
          exact_mod_cast Nat.choose_succ_right_eq n k
        rw [c₀,IH (k+1),IH k]
        unfold coeff
        rw [Nat.choose_succ_succ,Nat.succ_sub_succ]
        have F:poch (1/2) (n-k)=
            (1/2+((n-(k+1):ℕ):ℚ))*poch (1/2) (n-(k+1)):=by
          rw [←E];rfl
        have S:B₀ p+((n-(k+1):ℕ):ℚ)+1=B₀ p+((n-k:ℕ):ℚ):=by
          rw [←E];push_cast;ring
        have L:poch (B₀ p+(n-(k+1):ℕ)) (k+1)=
            (B₀ p+(n-(k+1):ℕ))*poch (B₀ p+(n-k:ℕ)) k:=by
          rw [poch_first,S]
        have R:poch (B₀ p+(n-k:ℕ)) (k+1)=
            (B₀ p+(n-k:ℕ)+k)*poch (B₀ p+(n-k:ℕ)) k:=rfl
        rw [F,L,R]
        rw [Nat.cast_sub K] at C
        rw [Nat.cast_sub H,Nat.cast_sub K]
        push_cast at C ⊢
        linear_combination (norm:=ring)
          -((1/2+((n:ℚ)-(k+1)))^2*poch (1/2) (n-(k+1))^2*
            poch (B₀ p+((n:ℚ)-k)) k)*C
      · by_cases L:k≤n
        · have Z:k=n:=by omega
          subst k
          rw [c₀,outside p n (n+1) (by omega),IH n]
          simp only [zero_mul,zero_add,coeff,Nat.choose_self,Nat.cast_one,one_mul,
            Nat.sub_self,poch,pow_zero,one_pow]
          ring
        · rw [outside p (n+1) (k+1) (by omega)]
          simp [coeff,Nat.choose_eq_zero_of_lt (by omega:n+1<k+1)]

def bare (p:ℚ) (q k:ℕ):ℚ:=
    B₀ p*poch (a₀ p) q*coeff p q k*poch (B₀ p) k/
      (q.factorial*poch (2*B₀ p) (2*q))

theorem exact_bare (p:ℚ) (q k:ℕ):residue₀ p q k=bare p q k:=by
  unfold residue₀ bare
  rw [exact_coeff]

def normalized (p:ℚ) (q l:ℕ):ℚ:=
  radialProduct (a₀ p) (2*l:ℕ) q*
    ∑k∈range (q+1),bare p q k*ratio (B₀ p+q) (q-k) (2*l)

theorem actual {p:ℚ} (hp:1<p) (q l:ℕ):
    exactSource p q l=weight (a₀ p) (2*l)*normalized p q l:=by
  have A:0<a₀ p:=by unfold a₀;linarith
  rw [MellinOddKKSpinFactoredSource.physical hp,
    MellinOddKKRelativeWeightShiftProducts.radial A]
  unfold normalized MellinOddKKSpinFactoredSource.reduced
  simp only [exact_bare]
  ring

#print axioms exact_coeff
#print axioms actual
end
end AdS4CFT3.MellinOddKKAllBarePoleCoefficients
