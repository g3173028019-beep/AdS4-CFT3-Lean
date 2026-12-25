import AdS4CFT3.TwistedABJMAllCyclicSheets
import AdS4CFT3.TwistedABJMPhysicalClusterBalance
/-! # Multiplicity-aware cyclic determinant charge, even at Weyl degeneracy

For a genuine indexed d-sheet spread of two equal-size Cartan
lists, the relative determinant product is the quotient product
of powered Cartan values, regardless of coincident base values.
Common sheet phase products cancel exactly. If the original
rows still hold on the spread (no assertion about a vanished
chiral denominator), the genuine lower-level quotient equations
imply the normalized original charge lies in μ_κ, κ=k/d.
Unlike the simple unordered-spectrum theorem, this counts
multiplicity on both nodes and so applies to regular-row
Weyl-collision configurations and their regular finite limits
provided that cyclic multiplicity structure is actually given.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Complex Finset
variable {d κ:ℕ}{ω a τ:ℂ}{Y:Flavors}{J:Type*}[Fintype J]

def indexedRelativeDeterminant (x y:J→ℂ):ℂ:=(∏j:J,y j)/(∏i:J,x i)

theorem indexed_spread_product(ω:ℂ)(x:J→ℂ):
    (∏p:J×Fin d,spread ω x p)=(∏s:Fin d,ω^s.val)^(Fintype.card J)*(∏i:J,x i^d):=by
  rw [Fintype.prod_prod_type]
  unfold spread sheet
  simp_rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem indexed_spread_det_equals_quotient (h:IsPrimitiveRoot ω d)(hd:0<d)(x y:J→ℂ):
    indexedRelativeDeterminant (spread ω x:J×Fin d→ℂ) (spread ω y)=
      indexedRelativeDeterminant (quotientPoint d x) (quotientPoint d y):=by
  unfold indexedRelativeDeterminant
  rw [indexed_spread_product,indexed_spread_product]
  have Q:(∏s:Fin d,ω^s.val)≠0:=prod_ne_zero_iff.mpr fun s _=>pow_ne_zero _ (h.ne_zero hd.ne')
  exact mul_div_mul_left _ _ (pow_ne_zero _ Q)

theorem indexed_actual_determinant_row_constraint {k:ℕ}{x y:J→ℂ}
    (S:solutions k τ Y x y)(nx:∀i,x i≠0):
    τ^(Fintype.card J)*indexedRelativeDeterminant x y^k=1:=by
  have C:=physical_cluster_det_conservation S univ univ
  have E:(∏i:J,x i)^k=τ^(Fintype.card J)*(∏j:J,y j)^k:=by
    simpa [outsideLower,outsideUpper,prod_pow] using C
  have X:(∏i:J,x i)≠0:=prod_ne_zero_iff.mpr fun i _=>nx i
  unfold indexedRelativeDeterminant
  rw [div_pow,←mul_div_assoc,←E,div_self (pow_ne_zero _ X)]

theorem indexed_cyclic_actual_charge_lower_order(h:IsPrimitiveRoot ω d)(hd:0<d)
    (A:a^(d*κ)=τ)(x y:J→ℂ)(nx:∀i,x i≠0)
    (S:solutions (d*κ) τ Y (spread ω x:J×Fin d→ℂ) (spread ω y)):
    (a^(Fintype.card (J×Fin d))*indexedRelativeDeterminant
      (spread ω x:J×Fin d→ℂ) (spread ω y))^κ=1:=by
  have Q:solutions κ τ (powered d Y) (quotientPoint d x) (quotientPoint d y):=(quotient_bethe_iff h hd κ τ Y x y).mp S
  have E:=indexed_actual_determinant_row_constraint Q (fun i=>pow_ne_zero d (nx i))
  rw [indexed_spread_det_equals_quotient h hd,mul_pow,←pow_mul,Fintype.card_prod,Fintype.card_fin,
    Nat.mul_assoc,Nat.mul_comm (Fintype.card J) (d*κ),pow_mul,A,E]

#print axioms indexed_spread_det_equals_quotient
#print axioms indexed_cyclic_actual_charge_lower_order
end AdS4CFT3.Twisted.CyclicSector
