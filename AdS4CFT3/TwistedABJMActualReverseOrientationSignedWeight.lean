import AdS4CFT3.TwistedABJMActualReverseOrientationGauge
import AdS4CFT3.TwistedABJMPhysicalAntiunitaryRamondWeight

/-! # Full genuine Ramond phase under reverse orientation

With physical half-lifts H'_a=i conj H_a, square-root
holonomies transform by p'=conj p and q'=i conj q.
Lower Ramond factors conjugate, upper factors become
minus their conjugates. Across the actual N² pairs,
balanced integral magnetic flux produces the exact
sign (-1)^(N²(n₀+n₁)). Thus the original unsquared
gauge times all Ramond factors, including negative
integer powers, has an exact signed covariance. This
applies to every active root, irrespective of angle
sector or radial separation.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def reverseCoherentHalfLift(H:Flavors):Flavors:=fun a=>I*conj (H a)
def reverseCoherentFluxSign(N:ℕ)(n:Fin 4→ℤ):ℂ:=((-1:ℂ)^(N*N))^(n 0+n 1)

theorem reverse_coherent_half_lift (L:PhysicalHalfLift Y H):
    PhysicalHalfLift (reverseCoherentFlavor Y) (reverseCoherentHalfLift H):=by
  constructor
  · intro a
    simp only [reverseCoherentHalfLift,reverseCoherentFlavor,mul_pow,←map_pow,L.1,Complex.I_sq,neg_one_mul]
  · unfold reverseCoherentHalfLift
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←map_prod,L.2,map_neg,map_one]
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]
    norm_num

theorem reverse_coherent_half_ratio {p q:ℂ}(np:p≠0)(nq:q≠0)(a:Fin 4):
    physicalHalfRatio (reverseCoherentHalfLift H) (conj p) (I*conj q) a=
      (if a.val<2 then conj (physicalHalfRatio H p q a) else -conj (physicalHalfRatio H p q a)):=by
  have P:conj p≠0:=(map_ne_zero _).mpr np
  have Q:conj q≠0:=(map_ne_zero _).mpr nq
  unfold physicalHalfRatio reverseCoherentHalfLift
  split_ifs with A
  · simp only [map_mul,map_div₀]
    field_simp [P,Q,Complex.I_ne_zero]
  · simp only [map_mul,map_div₀]
    field_simp [P,Q]
    ring_nf
    rw [Complex.I_sq]
    ring

theorem reverse_coherent_ramond_pair {p q:ℂ}(np:p≠0)(nq:q≠0)(a:Fin 4):
    liftedRamond (reverseCoherentHalfLift H) (conj p) (I*conj q) a=
      (if a.val<2 then conj (liftedRamond H p q a) else -conj (liftedRamond H p q a)):=by
  unfold liftedRamond
  rw [reverse_coherent_half_ratio np nq]
  split_ifs <;>simp [map_div₀,map_sub,map_one,map_pow,neg_div]

theorem reverse_coherent_ramond_products (p q:Fin N→ℂ)(np:∀i,p i≠0)(nq:∀j,q j≠0)(a:Fin 4):
    liftedMatterProducts (reverseCoherentHalfLift H) (fun i=>conj (p i)) (fun j=>I*conj (q j)) a=
      if a.val<2 then conj (liftedMatterProducts H p q a)
        else (-1:ℂ)^(N*N)*conj (liftedMatterProducts H p q a):=by
  unfold liftedMatterProducts
  simp_rw [reverse_coherent_ramond_pair (np _) (nq _)]
  split_ifs
  · simp only [map_prod]
  · simp only [prod_neg,card_univ,Fintype.card_fin,map_prod,←pow_mul,prod_mul_distrib,prod_const]

theorem reverse_coherent_actual_lifted_weight(ny:∀a,Y a≠0)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (z:CoeffPoint N)(V:OriginalRegularVacuum k τ Y z)
    (p q:Fin N→ℂ)(np:∀i,p i≠0)(nq:∀j,q j≠0):
    actualAllGenusLiftedTerm g n k (reverseCoherentTau k τ) (reverseCoherentFlavor Y)
      (reverseCoherentHalfLift H) (reverseCoherentPoint z) (fun i=>conj (p i)) (fun j=>I*conj (q j))=
      reverseCoherentFluxSign N n*conj (actualAllGenusLiftedTerm g n k τ Y H z p q):=by
  let e:ℂ:=(-1:ℂ)^(N*N)
  let m(a:Fin 4):ℤ:=1-(g:ℤ)-n a
  let W(a:Fin 4):ℂ:=conj (liftedMatterProducts H p q a)
  let G:ℂ:=(conj (physicalGaugeFactor k τ Y z))^((g:ℤ)-1)
  have en:e≠0:=pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  unfold actualAllGenusLiftedTerm
  rw [reverse_coherent_physical_gauge_factor ny V]
  simp_rw [reverse_coherent_ramond_products p q np nq]
  simp only [Fin.prod_univ_four,map_mul,map_zpow₀]
  change G*(W 0^m 0*W 1^m 1*(e*W 2)^m 2*(e*W 3)^m 3)=
    e^(n 0+n 1)*(G*(W 0^m 0*W 1^m 1*W 2^m 2*W 3^m 3))
  have M:m 2+m 3=n 0+n 1:=by
    unfold m
    rw [Fin.sum_univ_four] at Bn
    omega
  rw [mul_zpow,mul_zpow,←M,zpow_add₀ en]
  ring

theorem reverse_coherent_root_weight(ny:∀a,Y a≠0)(g:ℕ)(n:Fin 4→ℤ)
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(z:CoeffPoint N)
    (V:OriginalRegularVacuum k τ Y z):
    rootRepresentativeWeight g n k (reverseCoherentTau k τ) (reverseCoherentFlavor Y)
      (reverseCoherentHalfLift H) (reverseCoherentPoint z)=
      reverseCoherentFluxSign N n*conj (rootRepresentativeWeight g n k τ Y H z):=by
  let p:=chosenLowerGaugeLift z
  let q:=chosenUpperGaugeLift z
  let p':Fin N→ℂ:=fun i=>conj (p i)
  let q':Fin N→ℂ:=fun j=>I*conj (q j)
  let w:=reverseCoherentPoint z
  have P:∀i,p' i^2=lowerTuple w i:=by
    intro i
    change (conj (p i))^2=conj (lowerTuple z i)
    rw [←map_pow,chosenLowerGaugeLift_square]
  have Q:∀j,q' j^2=upperTuple w j:=by
    intro j
    change (I*conj (q j))^2= -conj (upperTuple z j)
    rw [mul_pow,Complex.I_sq,←map_pow,chosenUpperGaugeLift_square,neg_one_mul]
  have R:=V.2.2.1
  have np:∀i,p i≠0:=fun i E=>R.1 i (by rw [←chosenLowerGaugeLift_square z i,show chosenLowerGaugeLift z i=0 from E,zero_pow (by decide)])
  have nq:∀j,q j≠0:=fun j E=>R.2.1 j (by rw [←chosenUpperGaugeLift_square z j,show chosenUpperGaugeLift z j=0 from E,zero_pow (by decide)])
  have np':∀i,p' i≠0:=fun i=>(map_ne_zero _).mpr (np i)
  have nq':∀j,q' j≠0:=fun j=>mul_ne_zero Complex.I_ne_zero ((map_ne_zero _).mpr (nq j))
  have E:=actual_all_genus_independent_gauge_lifts g n Bn k
    (reverseCoherentTau k τ) (reverseCoherentFlavor Y) (reverseCoherentHalfLift H) w
    p' (chosenLowerGaugeLift w) q' (chosenUpperGaugeLift w)
    (fun i=>(chosenLowerGaugeLift_square w i).trans (P i).symm)
    (fun j=>(chosenUpperGaugeLift_square w j).trans (Q j).symm) np' nq'
  unfold rootRepresentativeWeight
  change actualAllGenusLiftedTerm g n k (reverseCoherentTau k τ) (reverseCoherentFlavor Y)
    (reverseCoherentHalfLift H) w (chosenLowerGaugeLift w) (chosenUpperGaugeLift w)=_
  rw [E]
  exact reverse_coherent_actual_lifted_weight ny g n Bn z V p q np nq

#print axioms reverse_coherent_root_weight
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
