import AdS4CFT3.M2RankTwoCharacter
/-! # All-spin microscopic protected three-point comparison at N=2,k=1
Nested polynomial parameters retain the insertion order; each Taylor coefficient is
an actual invariant differential operator divided by its factorial. -/
namespace AdS4CFT3.M2RankTwoCharacterMatch
noncomputable section
open M2RankTwoCharacter M2RankTwoNonextremal M2RankTwoChannels MesonPolarization MesonExtremalOPE
open MesonShiftTrace.Letter
open scoped Polynomial BigOperators
abbrev pc {R:Type*} [Semiring R] := Polynomial.C (R:=R)
abbrev px {R:Type*} [Semiring R] : R[X] := Polynomial.X
def dir (p:Spinor) : DP := p.1^2 • dl e-(p.1*p.2) • dl h-p.2^2 • dl f
def vel (p:Spinor) (i:Fin 4) : P := dir p (z i)
section Jets
variable {R:Type*} [CommRing R] [Algebra ℝ R]
def step (g:P→ₐ[ℝ]R) (p:Spinor) : P→ₐ[ℝ]R[X] :=
  MvPolynomial.aeval (fun i=>pc (g (z i))+pc (g (vel p i))*px)
lemma step_z (g:P→ₐ[ℝ]R) (p:Spinor) (i:Fin 4) : step g p (z i)=pc (g (z i))+pc (g (vel p i))*px :=
  MvPolynomial.aeval_X _ _
lemma velocity (g:P→ₐ[ℝ]R) (p:Spinor) (i:Fin 4) : step g p (vel p i)=pc (g (vel p i)) := by
  fin_cases i <;>
    simp only [vel,dir,Derivation.smul_apply,Derivation.sub_apply,dlz,lvec,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons,map_sub,map_smul,map_neg,map_zero,zero_smul,smul_zero,step_z] <;>
    simp [step_z,vel,dir,lvec,Algebra.smul_def,pc,px,IsScalarTower.algebraMap_eq ℝ R R[X]] <;> ring
lemma coeff_zero (g:P→ₐ[ℝ]R) (p:Spinor) (a:P) : (step g p a).coeff 0=g a := by
  induction a using MvPolynomial.induction_on with
  | C x=>simp [step,IsScalarTower.algebraMap_eq ℝ R R[X],Polynomial.algebraMap_eq]
  | add x y hx hy=>simp [hx,hy]
  | mul_X x i hx=>rw [map_mul,Polynomial.mul_coeff_zero,hx,step_z,map_mul];simp [pc,px]
lemma transport (g:P→ₐ[ℝ]R) (p:Spinor) (a:P): (step g p a).derivative=step g p (dir p a) := by
  induction a using MvPolynomial.induction_on with
  | C x=>simp [step,IsScalarTower.algebraMap_eq ℝ R R[X],Polynomial.algebraMap_eq,MvPolynomial.derivation_C]
  | add x y hx hy=>simp [hx,hy]
  | mul_X x i hx=>
    have hz:(step g p (z i)).derivative=step g p (dir p (z i)) := by
      rw [←show vel p i=dir p (z i) from rfl,velocity,step_z]
      simp [pc,px]
    rw [map_mul,Polynomial.derivative_mul,hx,hz,Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul];ring
lemma coeff_jet (g:P→ₐ[ℝ]R) (p:Spinor) (n:ℕ) (a:P) :
    (n.factorial:R)*(step g p a).coeff n=g (((dir p).toLinearMap^n) a) := by
  induction n generalizing a with
  | zero=>simp [coeff_zero]
  | succ n ih=>
    have h:=ih (dir p a)
    rw [←transport,Polynomial.coeff_derivative] at h
    rw [Nat.factorial_succ,pow_succ,Module.End.mul_apply]
    push_cast at *;linear_combination h
end Jets

abbrev A1 := ℝ[X]
abbrev A2 := A1[X]
abbrev A3 := A2[X]
def scale (p:Spinor) : Spinor := (2*p.1,2*p.2)
def g1 (p:Spinor) : P→ₐ[ℝ]A1 := step evalI (scale p)
def g2 (p q:Spinor) : P→ₐ[ℝ]A2 := step (g1 p) (scale q)
def g3 (p q r:Spinor) : P→ₐ[ℝ]A3 := step (g2 p q) (scale r)
def bracketData (p q r:Spinor) : Data := ⟨0,0,0,skew p q,skew p r,skew q r⟩
def mon (a:ℝ) (j k l:ℕ) : A3 :=
  Polynomial.monomial l (Polynomial.monomial k (Polynomial.monomial j a))
lemma mon_mul (a b:ℝ) (j k l d e f:ℕ) :
    mon a j k l*mon b d e f=mon (a*b) (j+d) (k+e) (l+f) := by
  simp [mon,Polynomial.monomial_mul_monomial]
lemma mon_pow (a:ℝ) (j k l n:ℕ) : mon a j k l^n=mon (a^n) (j*n) (k*n) (l*n) := by
  induction n with
  | zero=>simp [mon,Polynomial.monomial_zero_left]
  | succ n ih=>rw [pow_succ,ih,mon_mul];simp [Nat.mul_succ,pow_succ]
def ed (d:Data) : Fin 4→A3 := ![mon (4*d.a^2) 1 1 0,mon (4*d.b^2) 1 0 1,
  mon (4*d.c^2) 0 1 1,mon (16*d.a*d.b*d.c) 1 1 1]
def core (d:Data) := ∑i,ed d i
def sl₁ (x:ℝ) : A1:=pc x
def sl₂ (x:ℝ) : A2:=pc (sl₁ x)
def sl₃ (x:ℝ) : A3:=pc (sl₂ x)
lemma c1 (x:ℝ):algebraMap ℝ A1 x=sl₁ x:=rfl
lemma c2 (x:ℝ):algebraMap ℝ A2 x=sl₂ x:=rfl
lemma c3 (x:ℝ):algebraMap ℝ A3 x=sl₃ x:=rfl
lemma mon_exp (a:ℝ) (j k l:ℕ):mon a j k l=sl₃ a*((pc (pc px):A3)^j)*((pc px:A3)^k)*(px:A3)^l:=by
  simp only [mon,←Polynomial.C_mul_X_pow_eq_monomial,sl₃,sl₂,sl₁,pc,px,map_mul,map_pow] <;> ring
set_option maxHeartbeats 1600000 in
theorem three_nested (p q r:Spinor) :
    g3 p q r pw=4*core (bracketData p q r) := by
  simp only [pw,map_sub,map_add,map_ofNat,g3,g2,g1,step_z]
  simp [step_z,vel,dir,lvec,g3,g2,g1,scale,Algebra.smul_def,c1,c2,c3,sl₁,sl₂,sl₃,
    evalI,z,core,ed,bracketData,mon_exp,skew,Fin.sum_univ_four,
    pc,px,map_ofNat] <;> ring
def rect (j k l:ℕ) : A3→+ℝ :=
  ((Polynomial.lcoeff ℝ j).toAddMonoidHom.comp (Polynomial.lcoeff A1 k).toAddMonoidHom).comp
    (Polynomial.lcoeff A2 l).toAddMonoidHom
lemma rect_mon (j k l d e f:ℕ) (a:ℝ) : rect j k l (mon a d e f)=
    if d=j ∧ e=k ∧ f=l then a else 0 := by
  change (((Polynomial.monomial f (Polynomial.monomial e (Polynomial.monomial d a)):A3).coeff l).coeff k).coeff j=_
  by_cases h1:d=j <;> by_cases h2:e=k <;> by_cases h3:f=l <;>
    simp_all [Polynomial.coeff_monomial,Finsupp.single_apply]
lemma cmul_rect (j k l:ℕ) (a:ℝ) (b:A3):rect j k l (sl₃ a*b)=a*rect j k l b := by
  change (((pc (pc (pc a))*b:A3).coeff l).coeff k).coeff j=_
  simp only [pc,Polynomial.coeff_C_mul];rfl
lemma mon_const (a:ℝ) : mon a 0 0 0=sl₃ a := by simp [mon,sl₃,sl₂,sl₁,pc,Polynomial.monomial_zero_left]
lemma counted (d:Data) (x:Counts) :
    ((Nat.multinomial Finset.univ x):A3)*∏i,ed d i^x i=
      mon (amp d x) (powers x 0) (powers x 1) (powers x 2) := by
  rw [show ((Nat.multinomial Finset.univ x):A3)=mon (Nat.multinomial Finset.univ x) 0 0 0 by
    rw [mon_const];simp [sl₃,sl₂,sl₁,pc]]
  simp [ed,amp,powers,Fin.prod_univ_four,mon_pow,mon_mul] <;> ring
lemma rectangle_power (d:Data) (j k l m:ℕ) :
    rect j k l (core d^m)=∑x∈Finset.piAntidiag (Finset.univ:Finset (Fin 4)) m,
      if Fits x j k l then amp d x else 0 := by
  rw [core,Finset.sum_pow_eq_sum_piAntidiag (Finset.univ:Finset (Fin 4)) (ed d) m,map_sum]
  exact Finset.sum_congr rfl fun x _=>by rw [counted,rect_mon];rfl
lemma cut_sum (n:ℕ) : cut n=∑m∈Finset.range (n+1),pc (beta m)*px^m := by
  induction n with
  | zero=>simp [cut,beta_zero,pc,px]
  | succ n ih=>rw [cut,ih,Finset.sum_range_succ (n:=n+1)]
lemma jet_core (p q r:Spinor) (n:ℕ) : g3 p q r (atW (cut n))=
    ∑m∈Finset.range (n+1),sl₃ (universal m)*core (bracketData p q r)^m := by
  rw [cut_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl;intro m _
  simp only [pc,px,atW,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
    AlgHom.commutes,three_nested,mul_pow,←mul_assoc]
  have eq: (algebraMap ℝ A3 (beta m))*(4:A3)^m=algebraMap ℝ A3 (universal m) := by
    rw [←map_ofNat (algebraMap ℝ A3) 4,←map_pow,←map_mul]
    congr 1;unfold beta;field_simp
  rw [mul_pow (4:A3) (core (bracketData p q r)) m,←mul_assoc,eq];rfl

lemma rect_jet (p q r:Spinor) (j k l:ℕ) (a:P) :
    ((j.factorial:ℝ)*k.factorial*l.factorial)*rect j k l (g3 p q r a)=
    evalI (((dir (scale p)).toLinearMap^j)
      (((dir (scale q)).toLinearMap^k) (((dir (scale r)).toLinearMap^l) a))) := by
  let b:=((dir (scale r)).toLinearMap^l) a
  let c:=((dir (scale q)).toLinearMap^k) b
  have H3:=congrArg (fun v:A2=>(v.coeff k).coeff j) (coeff_jet (g2 p q) (scale r) l a)
  change (((l.factorial:A2)*(g3 p q r a).coeff l).coeff k).coeff j=(((g2 p q b).coeff k).coeff j) at H3
  rw [show (l.factorial:A2)=pc (pc (l.factorial:ℝ)) by simp [pc],Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul] at H3
  have H2:=congrArg (fun v:A1=>v.coeff j) (coeff_jet (g1 p) (scale q) k b)
  change (((k.factorial:A1)*(g2 p q b).coeff k).coeff j)=(g1 p c).coeff j at H2
  rw [show (k.factorial:A1)=pc (k.factorial:ℝ) by simp [pc],Polynomial.coeff_C_mul] at H2
  have H1:=coeff_jet evalI (scale p) j c
  change (j.factorial:ℝ)*(g1 p c).coeff j=_ at H1
  change (j.factorial:ℝ)*k.factorial*l.factorial*(((g3 p q r a).coeff l).coeff k).coeff j=_
  rw [mul_assoc,mul_assoc,H3,H2,H1]
lemma scale_dir (p:Spinor) : (dir (scale p)).toLinearMap=(4:ℝ) • polarD p := by
  apply LinearMap.ext;intro a
  simp only [dir,scale,polarD,form,Derivation.smul_apply,Derivation.sub_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,smul_sub,smul_smul,Derivation.coeFn_coe]
  module
lemma polar_three (p q r:Spinor) (j k l:ℕ) :
    evalI ((polarD p^j) ((polarD q^k) ((polarD r^l) (atW (cut (j+k+l))))))=
    MesonThreePoint.three 0 j k l p q r := by
  let w:=List.replicate j p++List.replicate k q++List.replicate l r
  have hlen:w.length≤j+k+l:=by simp [w,Nat.add_assoc]
  have hh:=all_word_canonical w (j+k+l) hlen
  simpa [w,ordered,jetPolar,MesonThreePoint.three,top,mul_assoc,Module.End.mul_apply] using hh.symm
lemma canonical_rectangle (p q r:Spinor) (j k l:ℕ):
    ((j.factorial:ℝ)*k.factorial*l.factorial)*rect j k l (g3 p q r (atW (cut (j+k+l))))=
    4^(j+k+l)*MesonThreePoint.three 0 j k l p q r := by
  rw [rect_jet];simp only [scale_dir,smul_pow,LinearMap.smul_apply,map_smul,smul_eq_mul]
  rw [polar_three,pow_add,pow_add];ring
lemma microscopic_rectangle (p q r:Spinor) (j k l:ℕ) :
    observed (bracketData p q r) j k l =
    ((j.factorial:ℝ)*k.factorial*l.factorial)*rect j k l (g3 p q r (atW (cut (j+k+l)))) := by
  rw [channel_formula,jet_core,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro m _
  rw [cmul_rect,rectangle_power,mul_left_comm ((j.factorial:ℝ)*k.factorial*l.factorial) (universal m)]
  apply congrArg (fun z:ℝ=>universal m*z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro x hx
  split_ifs <;> ring
/-- Every ordered three-point channel, including degenerate polarizations, arbitrary
spins, and odd total spin, is the unique-Casimir-trace amplitude at finite rank.
Exactly one factor 4 is removed per elementary relative moment-map insertion. -/
theorem full_rank_two_match (p q r:Spinor) (j k l:ℕ) :
    observed (bracketData p q r) j k l / 4^(j+k+l)=MesonThreePoint.three 0 j k l p q r := by
  rw [microscopic_rectangle,canonical_rectangle];field_simp
theorem all_channels_standard (j k l:ℕ) :
    observed standard j k l/4^(j+k+l)=MesonThreePoint.coeff 0 j k l := by
  have h:=full_rank_two_match (1,0) (1,1) (0,1) j k l
  simpa [bracketData,standard,skew,MesonThreePoint.coeff] using h
#print axioms full_rank_two_match
#print axioms all_channels_standard
end
end AdS4CFT3.M2RankTwoCharacterMatch
