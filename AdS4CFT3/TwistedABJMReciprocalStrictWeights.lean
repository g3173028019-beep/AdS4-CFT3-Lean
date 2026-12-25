import AdS4CFT3.TwistedABJMReciprocalFullIndex
/-! # Coherent phase of every regular compact reciprocal-flavor vacuum
The scalar matter determinant divided by the genuine Cartan factors is
a product of two squared moduli at each pair of eigenvalues. The
remaining vector determinant is real by swapping the two indices and
is never zero on a Weyl orbit with distinct eigenvalues. This makes
all full genus-three weights strictly positive after removing their
common (−1)^(N²) phase, for each occupied finite set at both nodes. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {N k:ℕ}{ω:ℂ}
private theorem circle_not_zero {z:ℂ}(h:‖z‖=1):z≠0:=by intro e;rw [e,norm_zero] at h;exact zero_ne_one h

def pairedPositiveLink (a b r:ℂ):ℝ:=‖1-r/a‖^2*‖1-r/b‖^2

theorem physical_normalized_quartet (a b r:ℂ)(A:‖a‖=1)(B:‖b‖=1)(U:‖r‖=1):
    relativeMatter (reciprocalFlavor a b) r=(pairedPositiveLink a b r:ℂ):=by
  have na:=circle_not_zero A;have nb:=circle_not_zero B;have nr:=circle_not_zero U
  have ca:conj (r/a)=a/r:=by rw [←Complex.inv_eq_conj (by rw [norm_div,U,A,div_one]),inv_div]
  have cb:conj (r/b)=b/r:=by rw [←Complex.inv_eq_conj (by rw [norm_div,U,B,div_one]),inv_div]
  have sq(z:ℂ):((‖1-z‖^2:ℝ):ℂ)=(1-z)*(1-conj z):=by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sub,map_one]
  rw [pairedPositiveLink,Complex.ofReal_mul,sq,sq,ca,cb]
  simp [relativeMatter,reciprocalFlavor];field_simp [na,nb,nr] <;>ring

theorem positive_link_off_matter_poles (a b r:ℂ)(na:a≠0)(nb:b≠0)(R:regular (reciprocalFlavor a b) r):
    0<pairedPositiveLink a b r:=by
  obtain ⟨A,B⟩:=(reciprocal_regular_iff a b na nb r).mp R
  have p:1-r/a≠0:=sub_ne_zero.mpr (Ne.symm (fun v=>A ((div_eq_one_iff_eq na).mp v)))
  have q:1-r/b≠0:=sub_ne_zero.mpr (Ne.symm (fun v=>B ((div_eq_one_iff_eq nb).mp v)))
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr p)) (sq_pos_of_pos (norm_pos_iff.mpr q))

theorem conjugate_vector_entry (x:Fin N→ℂ)(U:∀i,‖x i‖=1)(i j:Fin N):
    conj (vectorEntry x i j)=vectorEntry x j i:=by
  by_cases e:j=i
  · subst j;simp [vectorEntry]
  · have n:‖x j/x i‖=1:=by rw [norm_div,U,U,div_one]
    simp only [vectorEntry,if_neg e,if_neg (Ne.symm e),map_sub,map_one,←Complex.inv_eq_conj n,inv_div]

theorem real_vector_measure (x:Fin N→ℂ)(U:∀i,‖x i‖=1):
    ((vectorWeyl x).re:ℂ)=vectorWeyl x:=by
  apply Complex.conj_eq_iff_re.mp
  simp only [vectorWeyl,map_prod,conjugate_vector_entry x U];exact Finset.prod_comm

theorem sorted_vector_ne_zero (x:Fin N→ℂ)(nx:∀i,x i≠0)(distinct:Function.Injective x):
    vectorWeyl x≠0:=by
  apply prod_ne_zero_iff.mpr;intro i _;apply prod_ne_zero_iff.mpr;intro j _
  by_cases e:j=i
  · simp [vectorEntry,e]
  · rw [vectorEntry,if_neg e]
    exact sub_ne_zero.mpr (Ne.symm (fun v=>e (distinct ((div_eq_one_iff_eq (nx i)).mp v))))

def positiveOccupation (k:ℕ)(a b:ℂ)(x y:Fin N→ℂ):ℝ:=
  (k:ℝ)^(4*N)*(∏i:Fin N,∏j:Fin N,pairedPositiveLink a b (y j/x i))/
    ((vectorWeyl x).re*(vectorWeyl y).re)^2

theorem original_weight_is_signed_positive (k:ℕ)(a b:ℂ)(x y:Fin N→ℂ)(A:‖a‖=1)(B:‖b‖=1)
    (X:∀i,‖x i‖=1)(Y:∀j,‖y j‖=1):
    occupationWeight k (reciprocalFlavor a b) x y=
      (-1:ℂ)^(N^2)*(positiveOccupation k a b x y:ℂ):=by
  have q(i j:Fin N):relativeMatter (reciprocalFlavor a b) (y j/x i)=(pairedPositiveLink a b (y j/x i):ℂ):=
    physical_normalized_quartet a b _ A B (by rw [norm_div,Y,X,div_one])
  simp only [occupationWeight,positiveOccupation,relativeQuartetProduct,q,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_prod,Complex.ofReal_mul,Complex.ofReal_natCast,real_vector_measure x X,real_vector_measure y Y]
  ring

theorem actual_strictly_positive_occupation {k:ℕ}(hk:0<k)(a b:ℂ)(x y:Fin N→ℂ)(A:‖a‖=1)(B:‖b‖=1)
    (X:∀i,‖x i‖=1)(Y:∀j,‖y j‖=1)(xi:Function.Injective x)(yi:Function.Injective y)
    (R:∀i j,regular (reciprocalFlavor a b) (y j/x i)):0<positiveOccupation k a b x y:=by
  have nx:((vectorWeyl x).re)≠0:=by
    intro v;have H:=real_vector_measure x X;rw [v,Complex.ofReal_zero] at H
    exact sorted_vector_ne_zero x (fun i=>circle_not_zero (X i)) xi H.symm
  have ny:((vectorWeyl y).re)≠0:=by
    intro v;have H:=real_vector_measure y Y;rw [v,Complex.ofReal_zero] at H
    exact sorted_vector_ne_zero y (fun j=>circle_not_zero (Y j)) yi H.symm
  have pos:0<(∏i:Fin N,∏j:Fin N,pairedPositiveLink a b (y j/x i)):=prod_pos (fun i _=>prod_pos
    (fun j _=>positive_link_off_matter_poles a b _ (circle_not_zero A) (circle_not_zero B) (R i j)))
  exact div_pos (mul_pos (pow_pos (by exact_mod_cast hk) _) pos) (sq_pos_of_ne_zero (mul_ne_zero nx ny))

theorem compact_original_roots {k:ℕ}(hk:0<k){c x:ℂ}(C:‖c‖=1)(E:x^k=c):‖x‖=1:=by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').mp
  rw [←norm_pow,E,C]

theorem genuine_occupation_has_one_phase {a b τ:ℂ}(hk:0<k)(A:‖a‖=1)(B:‖b‖=1)(T:‖τ‖=1)
    (P:EqualReduced N k τ (reciprocalFlavor a b)):
    ∃r:ℝ,0<r ∧ labelledOccupation P=(-1:ℂ)^(N^2)*(r:ℂ):=by
  let x:=sortedSpectrum P.val.val.1 P.property.1;let y:=sortedSpectrum P.val.val.2 P.property.2
  have H:=(paired_Bethe_no_cross_interaction a b (circle_not_zero A) (circle_not_zero B) τ
    (circle_not_zero T) _ _ P.val.property.2.2).mp P.val.property.2.1
  have X(i):‖x i‖=1:=compact_original_roots hk norm_one (H.1 _ (sorted_in _ _ i))
  have Y(j):‖y j‖=1:=compact_original_roots hk (by rw [norm_inv,T,inv_one]) (H.2 _ (sorted_in _ _ j))
  refine ⟨positiveOccupation k a b x y,actual_strictly_positive_occupation hk a b x y A B X Y
    (sorted_simple _ _) (sorted_simple _ _) (fun i j=>P.val.property.2.2 _ (sorted_in _ _ i) _ (sorted_in _ _ j)),?_⟩
  exact (listed_weight_without_Bethe_jacobian (circle_not_zero A) (circle_not_zero B) P).trans
    (original_weight_is_signed_positive k a b x y A B X Y)

#print axioms original_weight_is_signed_positive
#print axioms genuine_occupation_has_one_phase
end AdS4CFT3.Twisted.CyclicSector
