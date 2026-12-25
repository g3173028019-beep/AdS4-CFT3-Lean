import AdS4CFT3.TwistedABJMHalfTurnPairedInversionRamondProducts
/-! # True all-genus paired-flavor active index parity at arbitrary rank

The inversion exchange preserves the actual unsquared gauge
factor, and the full N² matrix of Ramond pairs contributes
(-1)^(N²) for each lower-flavor matter product. For balanced
paired integral flux n₂=n₀,n₃=n₁ the other factors are exchanged
without loss. This gives exact physical orbital covariance

   W(T o)= [(-1)^(N²)]^(1−g) W(o).

The equality is independent of all choices of Cartan lifts
and compensation k-th root. Summing over the genuine finite
active Weyl spectrum, on which T is a permutation, yields
Z=[(-1)^(N²)]^(1−g) Z. In particular the complete signed
original active index vanishes identically at odd N, even
positive k and even g for these paired physical data, with
no assumptions on stabilizers or competing saddle dominance.
This is an exact infinite-rank-subsequence phase obstruction
on the restricted paired-flavor/paired-flux family. It does
not assert nonemptiness of the active support at every rank,
and does not concern generic unpaired chemical potentials. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ c p q:ℂ}

def halfTurnPairedParity(N g:ℕ):ℂ:=((-1:ℂ)^(N*N))^(1-(g:ℤ))

theorem half_turn_paired_inversion_lifted_term (np:p≠0)(nq:q≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    {μ:ℂ}(nm:μ≠0)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1)
    (z:CoeffPoint N)(R:configurationRegular (halfTurnFlavor (p^2) (q^2)) (lowerTuple z) (upperTuple z))
    (S:solutions k τ (halfTurnFlavor (p^2) (q^2)) (lowerTuple z) (upperTuple z))
    (x y:Fin N→ℂ)(nx:∀i,x i≠0)(ny:∀j,y j≠0):
    let Y:=halfTurnFlavor (p^2) (q^2)
    let H:=halfTurnPhysicalHalfLift p q
    actualAllGenusLiftedTerm g n k τ Y H (halfTurnPairedInversionPoint c z) (fun i=>μ/y i) (fun j=>I*μ/x j)=
      halfTurnPairedParity N g*actualAllGenusLiftedTerm g n k τ Y H z x y:=by
  dsimp only
  let Y:=halfTurnFlavor (p^2) (q^2)
  let H:=halfTurnPhysicalHalfLift p q
  obtain ⟨A0,A1,A2,A3⟩:=half_turn_paired_inversion_ramond_products np nq nm x y nx ny
  unfold actualAllGenusLiftedTerm
  rw [half_turn_paired_inversion_physicalGaugeFactor (pow_ne_zero 2 np) (pow_ne_zero 2 nq) nc nt C Ek z R S,
    Fin.prod_univ_four,Fin.prod_univ_four,A0,A1,A2,A3,E2,E3]
  rw [Fin.sum_univ_four,E2,E3] at Bn
  let e0:ℤ:=1-(g:ℤ)-n 0
  let e1:ℤ:=1-(g:ℤ)-n 1
  let f:ℂ:=(-1:ℂ)^(N*N)
  let w(i:Fin 4):ℂ:=liftedMatterProducts H x y i
  let G:ℂ:=(physicalGaugeFactor k τ Y z)^((g:ℤ)-1)
  change G*((f*w 2)^e0*(f*w 3)^e1*(w 0)^e0*(w 1)^e1)=
    f^(1-(g:ℤ))*(G*((w 0)^e0*(w 1)^e1*(w 2)^e0*(w 3)^e1))
  rw [mul_zpow,mul_zpow]
  have E:e0+e1=1-(g:ℤ):=by unfold e0 e1;omega
  have F:f^e0*f^e1=f^(1-(g:ℤ)):=by rw [←zpow_add₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),E]
  calc
    _=(f^e0*f^e1)*(G*((w 0)^e0*(w 1)^e1*(w 2)^e0*(w 3)^e1)):=by ring
    _=_:=by rw [F]

theorem half_turn_paired_inversion_root_weight (np:p≠0)(nq:q≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1)
    (z:CoeffPoint N)(R:configurationRegular (halfTurnFlavor (p^2) (q^2)) (lowerTuple z) (upperTuple z))
    (S:solutions k τ (halfTurnFlavor (p^2) (q^2)) (lowerTuple z) (upperTuple z)):
    let Y:=halfTurnFlavor (p^2) (q^2)
    let H:=halfTurnPhysicalHalfLift p q
    rootRepresentativeWeight g n k τ Y H (halfTurnPairedInversionPoint c z)=
      halfTurnPairedParity N g*rootRepresentativeWeight g n k τ Y H z:=by
  dsimp only
  obtain ⟨μ,M⟩:=exists_complex_square_root c
  have nm:μ≠0:=fun E=>nc (by rw [←M,E,zero_pow (by decide)])
  let x:=chosenLowerGaugeLift z
  let y:=chosenUpperGaugeLift z
  let x':Fin N→ℂ:=fun i=>μ/y i
  let y':Fin N→ℂ:=fun j=>I*μ/x j
  let w:=halfTurnPairedInversionPoint c z
  have nx:∀i,x i≠0:=fun i E=>R.1 i (by rw [←chosenLowerGaugeLift_square z i,show chosenLowerGaugeLift z i=0 from E,zero_pow (by decide)])
  have ny:∀j,y j≠0:=fun j E=>R.2.1 j (by rw [←chosenUpperGaugeLift_square z j,show chosenUpperGaugeLift z j=0 from E,zero_pow (by decide)])
  have P:∀i,x' i^2=lowerTuple w i:=by
    intro i
    change (μ/y i)^2=c/upperTuple z i
    rw [div_pow,M,chosenUpperGaugeLift_square]
  have Q:∀j,y' j^2=upperTuple w j:=by
    intro j
    change (I*μ/x j)^2= -c/lowerTuple z j
    rw [div_pow,mul_pow,Complex.I_sq,M,neg_one_mul,chosenLowerGaugeLift_square]
  have nx':∀i,x' i≠0:=fun i=>div_ne_zero nm (ny i)
  have ny':∀j,y' j≠0:=fun j=>div_ne_zero (mul_ne_zero Complex.I_ne_zero nm) (nx j)
  have E:=actual_all_genus_independent_gauge_lifts g n Bn k τ (halfTurnFlavor (p^2) (q^2))
    (halfTurnPhysicalHalfLift p q) w x' (chosenLowerGaugeLift w) y'
    (chosenUpperGaugeLift w) (fun i=>(chosenLowerGaugeLift_square w i).trans (P i).symm)
    (fun j=>(chosenUpperGaugeLift_square w j).trans (Q j).symm) nx' ny'
  unfold rootRepresentativeWeight
  change actualAllGenusLiftedTerm g n k τ _ _ w (chosenLowerGaugeLift w) (chosenUpperGaugeLift w)=_
  rw [E]
  exact half_turn_paired_inversion_lifted_term np nq nc nt C Ek nm g n Bn E2 E3 z R S x y nx ny

theorem half_turn_paired_inversion_orbital_weight (np:p≠0)(nq:q≠0)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)(Ek:Even k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1)
    (o:Quotient (activeWeylSetoid N k τ (halfTurnFlavor (p^2) (q^2)))):
    let Y:=halfTurnFlavor (p^2) (q^2)
    let H:=halfTurnPhysicalHalfLift p q
    let ny:=half_turn_flavor_nonzero (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    let B:=half_turn_flavor_balanced (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    physicalWeylOrbitalWeight g n Bn ny B H
      (halfTurnPairedInversionOrbit (pow_ne_zero 2 np) (pow_ne_zero 2 nq) nc nt C Ek o)=
        halfTurnPairedParity N g*physicalWeylOrbitalWeight g n Bn ny B H o:=by
  dsimp only
  refine Quotient.inductionOn o ?_
  intro z
  change rootRepresentativeWeight g n k τ _ _ (halfTurnPairedInversionPoint c z.val)=
    halfTurnPairedParity N g*rootRepresentativeWeight g n k τ _ _ z.val
  exact half_turn_paired_inversion_root_weight np nq nc nt C Ek g n Bn E2 E3 z.val z.property.1.2.2.1 z.property.1.2.2.2

theorem half_turn_paired_inversion_full_index_parity (np:p≠0)(nq:q≠0)(nt:τ≠0)(hk:0<k)(Ek:Even k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let Y:=halfTurnFlavor (p^2) (q^2)
    let H:=halfTurnPhysicalHalfLift p q
    let ny:=half_turn_flavor_nonzero (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    let B:=half_turn_flavor_balanced (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    originalActiveAllGenusIndex g n Bn N k τ ny B H=
      halfTurnPairedParity N g*originalActiveAllGenusIndex g n Bn N k τ ny B H:=by
  dsimp only
  obtain ⟨c,nc,C⟩:=half_turn_paired_compensation_exists hk nt
  let Y:=halfTurnFlavor (p^2) (q^2)
  let H:=halfTurnPhysicalHalfLift p q
  let ny:=half_turn_flavor_nonzero (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
  let B:=half_turn_flavor_balanced (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
  let X:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let e:Equiv.Perm X:=halfTurnPairedInversionOrbitPerm (pow_ne_zero 2 np) (pow_ne_zero 2 nq) nc nt C Ek
  unfold originalActiveAllGenusIndex
  change (∑o:X,w o)=halfTurnPairedParity N g*(∑o:X,w o)
  calc
    _=∑o:X,w (e o):=(Equiv.sum_comp e w).symm
    _=_:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro o _
      exact half_turn_paired_inversion_orbital_weight np nq nc nt C Ek g n Bn E2 E3 o

theorem half_turn_paired_parity_odd_rank_even_genus (ON:Odd N){g:ℕ}(Eg:Even g):halfTurnPairedParity N g= -1:=by
  unfold halfTurnPairedParity
  rw [(ON.mul ON).neg_one_pow]
  obtain ⟨m,M⟩:=Eg
  have D:1-(g:ℤ)=2*(-(m:ℤ))+1:=by omega
  rw [D,zpow_add₀ (neg_ne_zero.mpr one_ne_zero),zpow_mul]
  norm_num

theorem half_turn_odd_rank_even_level_even_genus_actual_index_zero (np:p≠0)(nq:q≠0)(nt:τ≠0)(hk:0<k)(Ek:Even k)(ON:Odd N)
    (g:ℕ)(Eg:Even g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(E2:n 2=n 0)(E3:n 3=n 1):
    let Y:=halfTurnFlavor (p^2) (q^2)
    let H:=halfTurnPhysicalHalfLift p q
    let ny:=half_turn_flavor_nonzero (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    let B:=half_turn_flavor_balanced (pow_ne_zero 2 np) (pow_ne_zero 2 nq)
    originalActiveAllGenusIndex g n Bn N k τ ny B H=0:=by
  dsimp only
  have E:=half_turn_paired_inversion_full_index_parity (N:=N) np nq nt hk Ek g n Bn E2 E3
  dsimp only at E
  rw [half_turn_paired_parity_odd_rank_even_genus ON Eg,neg_one_mul] at E
  linear_combination E/2

#print axioms half_turn_paired_inversion_orbital_weight
#print axioms half_turn_paired_inversion_full_index_parity
#print axioms half_turn_odd_rank_even_level_even_genus_actual_index_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
