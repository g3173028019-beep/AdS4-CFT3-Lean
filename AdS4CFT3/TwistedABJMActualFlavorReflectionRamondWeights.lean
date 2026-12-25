import AdS4CFT3.TwistedABJMActualFlavorHolonomyReflectionRows
import AdS4CFT3.TwistedABJMHalfTurnPairedInversionRamondProducts
/-! # Actual Ramond and integral flux transformations for general reflected Y

Reflection sends the lower two half letters to reciprocals
of the old paired upper letters and the upper two to the
negative reciprocals of the old paired lower letters.
Thus the Ramond factor changes sign only in the new lower
letters, with all N² factors retained. The reflected
magnetic twists n'=(n₂,n₃,n₀,n₁) preserve balance. The
global sign is [(-1)^(N²)]^(n₀+n₁): balancing the twists
eliminates 2(1−g)−n₂−n₃ exactly. Paired n recovers the
previous [(-1)^(N²)]^(1−g) specialization. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{Y H:Flavors}{τ c:ℂ}

theorem half_turn_ramond_literal_inverse {s:ℂ}(ns:s≠0):
    halfTurnRamondLetter s⁻¹= -halfTurnRamondLetter s:=by
  have E:=half_turn_ramond_upper_exchange ns
  rw [one_div] at E
  have F:halfTurnRamondLetter (-s⁻¹)= -halfTurnRamondLetter s⁻¹:=by
    simp [halfTurnRamondLetter,neg_div]
  rw [F] at E
  linear_combination -E

theorem joint_half_turn_ramond_pair {x y μ:ℂ}(L:PhysicalHalfLift Y H)(nx:x≠0)(ny:y≠0)(nm:μ≠0):
    let H':=halfTurnHalfLiftReflection H
    liftedRamond H' (μ/y) (I*μ/x) 0= -liftedRamond H x y 2∧
    liftedRamond H' (μ/y) (I*μ/x) 1= -liftedRamond H x y 3∧
    liftedRamond H' (μ/y) (I*μ/x) 2=liftedRamond H x y 0∧
    liftedRamond H' (μ/y) (I*μ/x) 3=liftedRamond H x y 1:=by
  dsimp only
  let H':=halfTurnHalfLiftReflection H
  have h(a:Fin 4):H a≠0:=half_lift_nonzero L a
  have A:physicalHalfRatio H' (μ/y) (I*μ/x) 0=(physicalHalfRatio H x y 2)⁻¹:=by
    change I/H 2*(μ/y/(I*μ/x))=(H 2*(y/x))⁻¹
    field_simp [h 2,nx,ny,nm,Complex.I_ne_zero] <;>rw [Complex.I_sq] <;>ring
  have B:physicalHalfRatio H' (μ/y) (I*μ/x) 1=(physicalHalfRatio H x y 3)⁻¹:=by
    change I/H 3*(μ/y/(I*μ/x))=(H 3*(y/x))⁻¹
    field_simp [h 3,nx,ny,nm,Complex.I_ne_zero] <;>rw [Complex.I_sq] <;>ring
  have C:physicalHalfRatio H' (μ/y) (I*μ/x) 2= -(physicalHalfRatio H x y 0)⁻¹:=by
    change I/H 0*(I*μ/x/(μ/y))= -(H 0*(x/y))⁻¹
    field_simp [h 0,nx,ny,nm,Complex.I_ne_zero] <;>ring_nf <;>rw [Complex.I_sq] <;>ring
  have D:physicalHalfRatio H' (μ/y) (I*μ/x) 3= -(physicalHalfRatio H x y 1)⁻¹:=by
    change I/H 1*(I*μ/x/(μ/y))= -(H 1*(x/y))⁻¹
    field_simp [h 1,nx,ny,nm,Complex.I_ne_zero] <;>ring_nf <;>rw [Complex.I_sq] <;>ring
  have nz(a:Fin 4):physicalHalfRatio H x y a≠0:=by
    unfold physicalHalfRatio
    split_ifs
    · exact mul_ne_zero (h a) (div_ne_zero nx ny)
    · exact mul_ne_zero (h a) (div_ne_zero ny nx)
  change halfTurnRamondLetter (physicalHalfRatio H' (μ/y) (I*μ/x) 0)= -halfTurnRamondLetter (physicalHalfRatio H x y 2)∧
    halfTurnRamondLetter (physicalHalfRatio H' (μ/y) (I*μ/x) 1)= -halfTurnRamondLetter (physicalHalfRatio H x y 3)∧
    halfTurnRamondLetter (physicalHalfRatio H' (μ/y) (I*μ/x) 2)=halfTurnRamondLetter (physicalHalfRatio H x y 0)∧
    halfTurnRamondLetter (physicalHalfRatio H' (μ/y) (I*μ/x) 3)=halfTurnRamondLetter (physicalHalfRatio H x y 1)
  rw [A,B,C,D]
  exact ⟨half_turn_ramond_literal_inverse (nz 2),half_turn_ramond_literal_inverse (nz 3),
    by simpa only [one_div] using half_turn_ramond_upper_exchange (nz 0),
    by simpa only [one_div] using half_turn_ramond_upper_exchange (nz 1)⟩

theorem joint_half_turn_ramond_products {μ:ℂ}(L:PhysicalHalfLift Y H)(nm:μ≠0)
    (x y:Fin N→ℂ)(nx:∀i,x i≠0)(ny:∀j,y j≠0):
    let H':=halfTurnHalfLiftReflection H
    let x':Fin N→ℂ:=fun i=>μ/y i
    let y':Fin N→ℂ:=fun j=>I*μ/x j
    liftedMatterProducts H' x' y' 0=(-1:ℂ)^(N*N)*liftedMatterProducts H x y 2∧
    liftedMatterProducts H' x' y' 1=(-1:ℂ)^(N*N)*liftedMatterProducts H x y 3∧
    liftedMatterProducts H' x' y' 2=liftedMatterProducts H x y 0∧
    liftedMatterProducts H' x' y' 3=liftedMatterProducts H x y 1:=by
  dsimp only
  let H':=halfTurnHalfLiftReflection H
  have A0(i j:Fin N):liftedRamond H' (μ/y i) (I*μ/x j) 0=(-1:ℂ)*liftedRamond H (x j) (y i) 2:=by
    rw [neg_one_mul]
    exact (joint_half_turn_ramond_pair L (nx j) (ny i) nm).1
  have A1(i j:Fin N):liftedRamond H' (μ/y i) (I*μ/x j) 1=(-1:ℂ)*liftedRamond H (x j) (y i) 3:=by
    rw [neg_one_mul]
    exact (joint_half_turn_ramond_pair L (nx j) (ny i) nm).2.1
  have A2(i j:Fin N):liftedRamond H' (μ/y i) (I*μ/x j) 2=liftedRamond H (x j) (y i) 0:=
    (joint_half_turn_ramond_pair L (nx j) (ny i) nm).2.2.1
  have A3(i j:Fin N):liftedRamond H' (μ/y i) (I*μ/x j) 3=liftedRamond H (x j) (y i) 1:=
    (joint_half_turn_ramond_pair L (nx j) (ny i) nm).2.2.2
  refine ⟨?_,?_,?_,?_⟩
  · change (∏i:Fin N,∏j:Fin N,liftedRamond H' (μ/y i) (I*μ/x j) 0)=
      (-1:ℂ)^(N*N)*(∏i:Fin N,∏j:Fin N,liftedRamond H (x i) (y j) 2)
    simp only [A0,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]
    rw [Finset.prod_comm (f:=fun i j=>liftedRamond H (x j) (y i) 2)]
  · change (∏i:Fin N,∏j:Fin N,liftedRamond H' (μ/y i) (I*μ/x j) 1)=
      (-1:ℂ)^(N*N)*(∏i:Fin N,∏j:Fin N,liftedRamond H (x i) (y j) 3)
    simp only [A1,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul]
    rw [Finset.prod_comm (f:=fun i j=>liftedRamond H (x j) (y i) 3)]
  · change (∏i:Fin N,∏j:Fin N,liftedRamond H' (μ/y i) (I*μ/x j) 2)=
      (∏i:Fin N,∏j:Fin N,liftedRamond H (x i) (y j) 0)
    simp only [A2];exact Finset.prod_comm
  · change (∏i:Fin N,∏j:Fin N,liftedRamond H' (μ/y i) (I*μ/x j) 3)=
      (∏i:Fin N,∏j:Fin N,liftedRamond H (x i) (y j) 1)
    simp only [A3];exact Finset.prod_comm

def halfTurnGeneralFluxPhase(N:ℕ)(n:Fin 4→ℤ):ℂ:=((-1:ℂ)^(N*N))^(n 0+n 1)

theorem joint_half_turn_lifted_weight (ny:∀a,Y a≠0)(L:PhysicalHalfLift Y H)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    {μ:ℂ}(nm:μ≠0)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z))
    (x y:Fin N→ℂ)(nx:∀i,x i≠0)(ny':∀j,y j≠0):
    actualAllGenusLiftedTerm g (halfTurnFluxReflection n) k (halfTurnHolonomy k τ)
      (halfTurnFlavorReflection Y) (halfTurnHalfLiftReflection H) (halfTurnPairedInversionPoint c z)
      (fun i=>μ/y i) (fun j=>I*μ/x j)=
      halfTurnGeneralFluxPhase N n*actualAllGenusLiftedTerm g n k τ Y H z x y:=by
  obtain ⟨A0,A1,A2,A3⟩:=joint_half_turn_ramond_products L nm x y nx ny'
  unfold actualAllGenusLiftedTerm
  rw [joint_half_turn_physicalGaugeFactor ny nc nt C z R S,Fin.prod_univ_four,Fin.prod_univ_four,A0,A1,A2,A3]
  rw [Fin.sum_univ_four] at Bn
  let e(a:Fin 4):ℤ:=1-(g:ℤ)-n a
  let f:ℂ:=(-1:ℂ)^(N*N)
  let w(i:Fin 4):ℂ:=liftedMatterProducts H x y i
  let G:ℂ:=(physicalGaugeFactor k τ Y z)^((g:ℤ)-1)
  change G*((f*w 2)^e 2*(f*w 3)^e 3*(w 0)^e 0*(w 1)^e 1)=
    f^(n 0+n 1)*(G*((w 0)^e 0*(w 1)^e 1*(w 2)^e 2*(w 3)^e 3))
  rw [mul_zpow,mul_zpow]
  have E:e 2+e 3=n 0+n 1:=by unfold e;omega
  have F:f^e 2*f^e 3=f^(n 0+n 1):=by rw [←zpow_add₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),E]
  calc
    _=(f^e 2*f^e 3)*(G*((w 0)^e 0*(w 1)^e 1*(w 2)^e 2*(w 3)^e 3)):=by ring
    _=_:=by rw [F]

#print axioms joint_half_turn_ramond_pair
#print axioms joint_half_turn_ramond_products
#print axioms joint_half_turn_lifted_weight
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
