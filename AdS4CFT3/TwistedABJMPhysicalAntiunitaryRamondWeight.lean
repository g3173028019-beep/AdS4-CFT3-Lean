import AdS4CFT3.TwistedABJMPhysicalAntiunitaryGaugeJacobian
import AdS4CFT3.TwistedABJMFullAllGenusQuotientSum
/-! # Conjugation of the genuine integer-flux all-genus Ramond term

Choose the antiunitary Cartan square roots by node
exchange and conjugation, scaled by a square root μ
of the compensating amplitude ell. The actual half-ratio
for every flavor is sent to its reciprocal conjugate.
Its Ramond letter changes to minus its conjugate. Thus
each full flavor matter product contributes the same
factor (-1)^(N²). The exponent total is exactly
2(1−g) for every balanced integral twist. This sign
therefore cancels across the whole physical term,
including negative powers and all genera.

The resulting complete orbital weight is conjugate
without any extra chemical, topological, or genus
phase. Arbitrary chosen Cartan lifts are restored
using the already verified gauge-lift independence. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

theorem physical_half_lift_unit {Y H:Flavors}(L:PhysicalHalfLift Y H)(U:∀a,‖Y a‖=1):
    ∀a,‖H a‖=1:=by
  intro a
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide: (2:ℕ)≠0)).mp
  rw [←norm_pow,L.1,U]

theorem compensated_half_ratio_reflection {H:Flavors}(U:∀a,‖H a‖=1)
    {μ p q:ℂ}(nm:μ≠0)(np:p≠0)(nq:q≠0)(a:Fin 4):
    physicalHalfRatio H (μ*conj q) (μ*conj p) a=radialReflect (physicalHalfRatio H p q a):=by
  have E:conj (H a)=(H a)⁻¹:=(Complex.inv_eq_conj (U a)).symm
  unfold physicalHalfRatio radialReflect
  split_ifs <;>rw [mul_div_mul_left _ _ nm,map_mul,map_div₀,E,mul_inv_rev,inv_inv,inv_div] <;>ring

theorem reciprocal_ramond_letter {s:ℂ}(ns:s≠0):
    s⁻¹/(1-(s⁻¹)^2)= -(s/(1-s^2)):=by
  have E:1-(s⁻¹)^2=-(1-s^2)/s^2:=by field_simp [ns] <;>ring
  have F:s⁻¹*s^2=s:=by rw [pow_two,←mul_assoc,inv_mul_cancel₀ ns,one_mul]
  rw [E,div_div_eq_mul_div,div_neg,F]

theorem compensated_ramond_pair_reflection {H:Flavors}(U:∀a,‖H a‖=1)
    {μ p q:ℂ}(nm:μ≠0)(np:p≠0)(nq:q≠0)(a:Fin 4):
    liftedRamond H (μ*conj q) (μ*conj p) a= -conj (liftedRamond H p q a):=by
  unfold liftedRamond
  rw [compensated_half_ratio_reflection U nm np nq,radialReflect,reciprocal_ramond_letter]
  · simp only [map_div₀,map_sub,map_one,map_pow]
  · apply (map_ne_zero _).mpr
    have h:H a≠0:=by intro E;have Z:=U a;rw [E,norm_zero] at Z;exact zero_ne_one Z
    unfold physicalHalfRatio
    split_ifs <;>exact mul_ne_zero h (div_ne_zero (by assumption) (by assumption))

theorem compensated_ramond_products_reflection {H:Flavors}(U:∀a,‖H a‖=1)
    {μ:ℂ}(nm:μ≠0)(p q:Fin N→ℂ)(np:∀i,p i≠0)(nq:∀j,q j≠0)(a:Fin 4):
    liftedMatterProducts H (fun i=>μ*conj (q i)) (fun j=>μ*conj (p j)) a=
      (-1:ℂ)^(N*N)*conj (liftedMatterProducts H p q a):=by
  unfold liftedMatterProducts
  have E(i j:Fin N):liftedRamond H (μ*conj (q i)) (μ*conj (p j)) a=
      (-1:ℂ)*conj (liftedRamond H (p j) (q i) a):=by
    rw [compensated_ramond_pair_reflection U nm (np j) (nq i),neg_one_mul]
  simp_rw [E]
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul,map_prod]
  rw [Finset.prod_comm (f:=fun i j=>conj (liftedRamond H (p j) (q i) a))]

theorem compensated_anti_actual_lifted_weight {k:ℕ}{τ ell μ:ℂ}(T:‖τ‖=1)(nell:ell≠0)
    (L:ell^k=conj τ)(m2:μ^2=ell)
    {Y H:Flavors}(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z))
    (p q:Fin N→ℂ)(P:∀i,p i^2=lowerTuple z i)(Q:∀j,q j^2=upperTuple z j):
    actualAllGenusLiftedTerm g n k τ Y H (compensatedAntiPoint ell z) (fun i=>μ*conj (q i)) (fun j=>μ*conj (p j))=
      conj (actualAllGenusLiftedTerm g n k τ Y H z p q):=by
  have np:∀i,p i≠0:=fun i E=>R.1 i (by rw [←P i,E,zero_pow (by decide)])
  have nq:∀j,q j≠0:=fun j E=>R.2.1 j (by rw [←Q j,E,zero_pow (by decide)])
  have nm:μ≠0:=fun E=>nell (by rw [←m2,E,zero_pow (by decide)])
  let e:ℂ:=(-1:ℂ)^(N*N)
  have e2:e^2=1:=by unfold e;rw [←pow_mul,Nat.mul_comm,pow_mul];simp
  have ne:e≠0:=pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  unfold actualAllGenusLiftedTerm
  rw [compensated_anti_physical_gauge_factor T nell L U B z R S]
  simp_rw [compensated_ramond_products_reflection (physical_half_lift_unit HL U) nm p q np nq,mul_zpow]
  change (conj (physicalGaugeFactor k τ Y z))^((g:ℤ)-1)*
      (∏a:Fin 4,e^(1-(g:ℤ)-n a)*(conj (liftedMatterProducts H p q a))^(1-(g:ℤ)-n a))=_
  simp only [map_mul,map_prod,map_zpow₀,prod_mul_distrib]
  have F(s:Finset (Fin 4)):(∏a∈s,e^(1-(g:ℤ)-n a))=e^(∑a∈s,(1-(g:ℤ)-n a)):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert a s h ih=>rw [prod_insert h,ih,sum_insert h,zpow_add₀ ne]
  rw [F univ,balanced_magnetic_total_exponent g n Bn,square_one_even_integer_power e2,one_mul]

theorem compensated_anti_rootRepresentativeWeight {k:ℕ}{τ ell:ℂ}(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    {Y H:Flavors}(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    rootRepresentativeWeight g n k τ Y H (compensatedAntiPoint ell z)=conj (rootRepresentativeWeight g n k τ Y H z):=by
  obtain ⟨μ,M⟩:=exists_complex_square_root ell
  let p:=chosenLowerGaugeLift z
  let q:=chosenUpperGaugeLift z
  let p':Fin N→ℂ:=fun i=>μ*conj (q i)
  let q':Fin N→ℂ:=fun j=>μ*conj (p j)
  let w:=compensatedAntiPoint ell z
  have P:∀i,p' i^2=lowerTuple w i:=by
    intro i
    change (μ*conj (q i))^2=ell*conj (upperTuple z i)
    rw [mul_pow,M,←map_pow,chosenUpperGaugeLift_square]
  have Q:∀j,q' j^2=upperTuple w j:=by
    intro j
    change (μ*conj (p j))^2=ell*conj (lowerTuple z j)
    rw [mul_pow,M,←map_pow,chosenLowerGaugeLift_square]
  have R':=compensated_anti_regular nell U z R
  have np':∀i,p' i≠0:=fun i E=>R'.1 i (by rw [←P i,E,zero_pow (by decide)])
  have nq':∀j,q' j≠0:=fun j E=>R'.2.1 j (by rw [←Q j,E,zero_pow (by decide)])
  have E:=actual_all_genus_independent_gauge_lifts g n Bn k τ Y H w p' (chosenLowerGaugeLift w) q'
    (chosenUpperGaugeLift w) (fun i=>(chosenLowerGaugeLift_square w i).trans (P i).symm)
    (fun j=>(chosenUpperGaugeLift_square w j).trans (Q j).symm) np' nq'
  unfold rootRepresentativeWeight
  change actualAllGenusLiftedTerm g n k τ Y H w (chosenLowerGaugeLift w) (chosenUpperGaugeLift w)=_
  rw [E]
  exact compensated_anti_actual_lifted_weight T nell L M U B HL g n Bn z R S p q
    (chosenLowerGaugeLift_square z) (chosenUpperGaugeLift_square z)

#print axioms compensated_anti_actual_lifted_weight
#print axioms compensated_anti_rootRepresentativeWeight
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape

