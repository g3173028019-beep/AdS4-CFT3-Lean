import AdS4CFT3.MellinOddKKPrimaryBarnesOrthogonality
/-!
# All regular rational charges: original primary angular mesh

No interpolation in charge is necessary. At arbitrary rational A>1/2
the literal factorial denominators of the four-leg angular entry
convert its composition sum to the same signed finite beta functional.
This extends the integer half-lattice normalization before the
independent Barnes integration is performed.
-/
namespace AdS4CFT3.MellinOddKKContinuousPrimaryAngular
open Finset
open MellinChargeGermCertificate (Entry)
open MellinOddKKChargeCircuit (angular angularSum radial node)
open MellinOddKKNodeKinematics (N_phys half_phys one_phys zero_phys ofNat_phys factorial_phys original eta tau abscissa mesh_node)
open MellinOddKKCompositionQuadrature (poch rising_phys poch_neg_nat prune)
open MellinOddKKPrimaryFourLegFactor (scalar dirichlet relative)
open MellinOddKKPrimaryColumnCollapse (choose4 single)
open MellinOddKKPrimaryAngularNormalization (reflected positive)
open MellinOddKKPrimaryBarnesOrthogonality (origin)
noncomputable section

def gram (A:ℚ) (J:ℕ):ℚ:=poch (2*A-1) J*poch A J^2/(J.factorial:ℚ)

theorem physical_term (A:ℚ) (J m a b c e:ℕ) (N:a+b+c+e=J):
    (angular (Entry.lit A) J 0 m 0 a b c e).phys 0=
      scalar (A-1/2) A J m a b c e/
        ((a.factorial:ℚ)*b.factorial*c.factorial*e.factorial):=by
  simp only [angular,Entry.div_val,Entry.mul_val,Entry.add_val,Entry.sub_val,Entry.lit_val,
    rising_phys,one_phys,N_phys,half_phys,factorial_phys,Nat.cast_zero,Nat.sub_zero,add_zero]
  unfold scalar
  rw [show J-a-b=c+e by omega,show J-c-e=a+b by omega,show J-a-c=b+e by omega,
    show J-b-e=a+c by omega]

theorem scaled {A:ℚ} (hA:1/2<A) (J m a b c e:ℕ) (N:a+b+c+e=J):
    (angular (Entry.lit A) J 0 m 0 a b c e).phys 0=gram A J*
      ((choose4 J a b c:ℚ)*dirichlet (A-1/2) A m a b c e):=by
  rw [physical_term _ _ _ _ _ _ _ N,relative (by linarith) (by linarith) _ _ _ _ _ _ N]
  have F:(choose4 J a b c:ℚ)*((a.factorial:ℚ)*b.factorial*c.factorial*e.factorial)=
      (J.factorial:ℚ):=by exact_mod_cast MellinOddKKIntegerAngular.multinomial_spec N
  unfold gram;rw [show (A-1/2)+(A-1/2)=2*A-1 by ring]
  field_simp (disch:=positivity)
  linear_combination -(poch (2*A-1) J*poch A J^2*dirichlet ((2*A-1)/2) A m a b c e)*F

theorem full {M m:ℕ} (f:ℕ→ℕ→ℕ→ℚ) (zero:∀a b c,m<b ∨ m<c→f a b c=0):
    ∑a∈range (M+1),∑b∈range (min m (M-a)+1),∑c∈range (min m (M-a-b)+1),f a b c=
    ∑a∈range (M+1),∑b∈range (M-a+1),∑c∈range (M-a-b+1),f a b c:=by
  apply sum_congr rfl;intro a ha
  have H (b:ℕ):∑c∈range (min m (M-a-b)+1),f a b c=∑c∈range (M-a-b+1),f a b c:=by
    apply (prune _ (Nat.min_le_right ..) ?_).symm
    intro c hc hM;exact zero a b c (Or.inr (by omega))
  simp_rw [H];apply (prune _ (Nat.min_le_right ..) ?_).symm
  intro b hb hM;apply sum_eq_zero;intro c hc;exact zero a b c (Or.inl (by omega))

theorem angular_integral {A:ℚ} (hA:1/2<A) (J m:ℕ):
    (angularSum (Entry.lit A) J 0 m 0).phys 0=gram A J*single J (A+m) (-(m:ℚ)):=by
  let f (a b c:ℕ):ℚ:=(angular (Entry.lit A) J 0 m 0 a b c (J-a-b-c)).phys 0
  have dead (a b c:ℕ) (h:m<b ∨ m<c):f a b c=0:=by
    unfold f angular
    simp only [Entry.div_val,Entry.mul_val,rising_phys,Entry.lit_val]
    rcases h with h|h <;> rw [poch_neg_nat h] <;> ring
  unfold angularSum;simp only [Nat.mul_zero,Nat.sub_zero,Entry.sum_val]
  change (∑a∈range (J+1),∑b∈range (min m (J-a)+1),∑c∈range (min m (J-a-b)+1),f a b c)=_
  rw [full f dead,←MellinOddKKPrimaryColumnCollapse.collapsed J (show 0<(A-1/2)+(A-1/2) by linarith)
    (show 0<A+m+ -(m:ℚ) by linarith)]
  unfold MellinOddKKPrimaryColumnCollapse.original
  simp only [mul_sum]
  apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb;apply sum_congr rfl;intro c hc
  simp only [mem_range] at ha hb hc
  unfold f
  rw [scaled hA J m a b c (J-a-b-c) (by omega)]
  unfold dirichlet;ring

theorem ground_radial (A:ℚ) (J:ℕ):(radial (Entry.lit A) J 0 0).phys 0=
    2^J*(J.factorial:ℚ)/(poch (2-2*A-J) J*poch (2*A+J-1) J):=by
  simp only [radial,Entry.div_val,Entry.mul_val,Entry.add_val,Entry.sub_val,Entry.lit_val,
    Entry.neg_val,rising_phys,ofNat_phys,one_phys,N_phys,half_phys,factorial_phys,Nat.cast_zero,Nat.sub_zero,
    Nat.mul_zero,Nat.zero_mul,Nat.add_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,
    mul_one,add_zero,sub_zero,poch]
  rw [div_self (show (J.factorial:ℚ)≠0 by positivity),one_mul];norm_num only [Nat.cast_ofNat]

theorem ground_product {A:ℚ} (hA:1/2<A) (J:ℕ):
    (radial (Entry.lit A) J 0 0).phys 0*gram A J=origin A J:=by
  have H:poch (2-2*A-J) J=(-1:ℚ)^J*poch (2*A-1) J:=by
    simpa only [show 1-(2*A-1)=2-2*A by ring] using reflected (2*A-1) J
  have D:poch (2*A-1) J≠0:=(positive (by linarith) _).ne'
  have T:poch (2*A+J-1) J≠0:=(positive (by linarith [Nat.cast_nonneg (α:=ℚ) J]) _).ne'
  have F:(J.factorial:ℚ)≠0:=by positivity
  rw [ground_radial,H];unfold gram origin
  rw [show (-2:ℚ)=(-1)*2 by norm_num,mul_pow]
  set s:ℚ:=(-1:ℚ)^J
  have E:s*s=1:=by unfold s;rw [←mul_pow];norm_num
  have z:s≠0:=by intro h;rw [h] at E;norm_num at E
  field_simp [D,T,F,z]
  linear_combination -poch A J^2*E

theorem original_node {A:ℚ} (hA:1/2<A) (J m:ℕ):
    original (3/2) (eta A J) (tau A 0) (abscissa A 0 m) J=origin A J*single J (A+m) (-(m:ℚ)):=by
  have H:=mesh_node (Entry.lit A) J 0 m 0
  simp only [Entry.lit_val] at H
  rw [←H];unfold node
  simp only [Nat.zero_min,Nat.zero_add,Entry.sum_val,Finset.range_one,sum_singleton,Entry.mul_val]
  rw [angular_integral hA,←mul_assoc,ground_product hA]
#print axioms original_node
end
end AdS4CFT3.MellinOddKKContinuousPrimaryAngular
