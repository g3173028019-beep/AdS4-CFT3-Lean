import AdS4CFT3.TwistedFlavorDoubleCoverEdges
/-! # Complete chiral, Cartan and Weyl measure of the two-sheet ABJM sector
Opposite sheets of the *same* color are distinct. Each node supplies a
factor two for every ordered such pair. Removing those pairs as if they
were coincident eigenvalues gives an incorrect exponential prefactor. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Abelian Physical
def localMatter (Y:Four)(a b:ℂ):ℂ:=(b-Y 0*a)*(b-Y 1*a)*(a-Y 2*b)*(a-Y 3*b)
theorem opposite_chirals (Y:Four)(a b:ℂ):
    localMatter Y a b*localMatter Y a (-b)*
      (localMatter Y (-a) b*localMatter Y (-a) (-b))=(localMatter (squareY Y) (a^2) (b^2))^2:=by
  have f(c:ℂ):(b-c*a)*(-b-c*a)*(b-c*(-a))*(-b-c*(-a))=(b^2-c^2*a^2)^2:=by ring
  have g(c:ℂ):(a-c*b)*(a-c*(-b))*(-a-c*b)*(-a-c*(-b))=(a^2-c^2*b^2)^2:=by ring
  calc _=((b-Y 0*a)*(-b-Y 0*a)*(b-Y 0*(-a))*(-b-Y 0*(-a)))*
          ((b-Y 1*a)*(-b-Y 1*a)*(b-Y 1*(-a))*(-b-Y 1*(-a)))*
          ((a-Y 2*b)*(a-Y 2*(-b))*(-a-Y 2*b)*(-a-Y 2*(-b)))*
          ((a-Y 3*b)*(a-Y 3*(-b))*(-a-Y 3*b)*(-a-Y 3*(-b))):=by unfold localMatter;ac_rfl
       _=_:=by rw [f,f,g,g];unfold localMatter squareY;rw [mul_pow,mul_pow,mul_pow]

/-- Partition ordered color pairs simultaneously in both nodes, then
exchange products to place the four sheets of each reduced edge together. -/
theorem prod_four_blocks {m:ℕ}(F:Fin (m+m)→Fin (m+m)→ℂ):
    (∏i,∏j,F i j)=∏i:Fin m,∏j:Fin m,
      F (i.castAdd m) (j.castAdd m)*F (i.castAdd m) (j.natAdd m)*
        (F (i.natAdd m) (j.castAdd m)*F (i.natAdd m) (j.natAdd m)):=by
  rw [Fin.prod_univ_add,←prod_mul_distrib]
  apply prod_congr rfl;intro i _
  rw [Fin.prod_univ_add,Fin.prod_univ_add];simp only [prod_mul_distrib]

theorem actual_matter_measure {m:ℕ}(Y:Four)(z:Point m):
    (∏i,∏j,fourMatter Y (liftPoint z) i j)=(∏i,∏j,fourMatter (squareY Y) (squarePoint z) i j)^2:=by
  rw [prod_four_blocks,←prod_pow]
  apply prod_congr rfl;intro i _;rw [←prod_pow];apply prod_congr rfl;intro j _
  simpa only [localMatter,fourMatter,lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,squarePoint]
    using opposite_chirals Y (z (low i)) (z (high j))

theorem actual_cartan_measure {m:ℕ}(z:Point m):
    cartanAt (liftPoint z)=(cartanAt (squarePoint z))^2:=by
  unfold cartanAt;rw [Fin.prod_univ_add,←prod_mul_distrib,←prod_pow]
  apply prod_congr rfl;intro i _
  simp only [lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,neg_mul_neg,squarePoint]
  rw [show m+m=2*m by omega,pow_mul,mul_pow (z (low i)) (z (high i)) 2,pow_two (_^m)]

private theorem divided_pair (x y:ℂ):
    (1-y/x)*(1-(-y)/x)*((1-y/(-x))*(1-(-y)/(-x)))=(1-y^2/x^2)^2:=by
  simp only [neg_div_neg_eq,neg_div,div_neg,sub_neg_eq_add,←div_pow];ring

theorem actual_vector_measure {m:ℕ}(z:Point m)(nz:∀u,z u≠0):
    (∏i,∏j,vectorAt (liftPoint z) i j)=2^(4*m)*(∏i,∏j,vectorAt (squarePoint z) i j)^2:=by
  have d(i j:Fin m):
      vectorAt (liftPoint z) (i.castAdd m) (j.castAdd m)*vectorAt (liftPoint z) (i.castAdd m) (j.natAdd m)*
      (vectorAt (liftPoint z) (i.natAdd m) (j.castAdd m)*vectorAt (liftPoint z) (i.natAdd m) (j.natAdd m))=
      (if i=j then (16:ℂ) else 1)*(vectorAt (squarePoint z) i j)^2:=by
    have cross (i j:Fin m):i.castAdd m≠j.natAdd m:=by intro h;have e:=congrArg Fin.val h;simp at e;omega
    have cross' (i j:Fin m):i.natAdd m≠j.castAdd m:=Ne.symm (cross j i)
    by_cases eq:i=j
    · subst j;simp only [vectorAt,if_pos rfl,if_neg (cross i i),if_neg (cross' i i),lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,neg_div,div_neg,div_self (nz _),sub_neg_eq_add,one_pow,mul_one,one_mul];norm_num
    · have a:i.castAdd m≠j.castAdd m:=fun e=>eq (Fin.castAdd_inj.mp e)
      have b:i.natAdd m≠j.natAdd m:=by intro e;apply eq;apply Fin.ext;have E:=congrArg Fin.val e;simp at E;omega
      simp only [vectorAt,if_neg a,if_neg b,if_neg eq,if_neg (cross i j),if_neg (cross' i j),one_mul,
        lift_plus_low,lift_minus_low,lift_plus_high,lift_minus_high,squarePoint]
      rw [mul_pow,←divided_pair,←divided_pair];ac_rfl
  rw [prod_four_blocks];simp_rw [d,prod_mul_distrib,prod_pow]
  have fac:(∏i:Fin m,∏j:Fin m,if i=j then (16:ℂ) else 1)=16^m:=by simp
  rw [fac,show (16:ℂ)=2^4 by norm_num,←pow_mul]

theorem full_denominator {m:ℕ}(z:Point m)(nz:∀u,z u≠0):
    denominator (liftPoint z)=2^(4*m)*(denominator (squarePoint z))^2:=by
  unfold denominator;rw [actual_cartan_measure,actual_vector_measure z nz,mul_pow];ring

#print axioms actual_matter_measure
#print axioms full_denominator
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

