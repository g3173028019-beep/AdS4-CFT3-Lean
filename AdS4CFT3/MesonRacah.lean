import AdS4CFT3.MesonThreePoint
import AdS4CFT3.MesonGaussian
import AdS4CFT3.MesonProduct

/-! # Racah reduction of the protected coefficient and a round internal-harmonic comparison
The deformation parameter is a central character, not the M2-brane rank. In particular a
commutative round internal overlap is not by itself an ordered protected CFT correlator. -/
namespace AdS4CFT3.MesonRacah
noncomputable section
open MesonShiftTrace MesonTraceAlgebra MesonPBW MesonReduction MesonExtremalOPE MesonPolarization
open MesonThreePoint Letter Polynomial
open scoped BigOperators Polynomial

section Formal
variable {A : Type*} [Ring A] [Algebra ℝ A] {c : ℝ} (T : TraceData A c)

def adj (u : A) : Module.End ℝ A := LinearMap.mulLeft ℝ u-LinearMap.mulRight ℝ u
lemma adj_apply (u v : A) : adj u v=u*v-v*u := rfl

def orbitPoly : A[X] := C T.E - C T.H*X - C T.F*X^2

lemma intertwine_base : derivative (orbitPoly T)=C T.F*orbitPoly T-orbitPoly T*C T.F := by
  have hh : C (T.F*T.H-T.H*T.F)=C ((2:ℝ) • T.F) := congrArg C (fh_comm T)
  have he : C (T.E*T.F-T.F*T.E)=C T.H := congrArg C T.eF
  have hx : X*C T.F=C T.F*X := (commute_X _).eq
  have hx2 : X^2*C T.F=C T.F*X^2 := ((commute_X _).pow_left 2).eq
  have twoF : (2:ℝ) • T.F=T.F*2 := by rw [Algebra.smul_def,map_ofNat];noncomm_ring
  rw [twoF] at hh
  simp only [map_sub,map_mul,map_ofNat] at hh he
  simp only [orbitPoly,derivative_sub,derivative_C,derivative_C_mul_X,derivative_C_mul_X_sq,
    zero_sub,map_mul,map_ofNat,mul_sub,sub_mul,mul_assoc,hx,hx2]
  linear_combination (norm:=noncomm_ring) he + hh * X

lemma intertwine_power (b : ℕ) : derivative (orbitPoly T^b)=C T.F*orbitPoly T^b-orbitPoly T^b*C T.F := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,derivative_mul,ih,intertwine_base];noncomm_ring

lemma coeff_step (b n : ℕ) : (n+1) • (orbitPoly T^b).coeff (n+1)=adj T.F ((orbitPoly T^b).coeff n) := by
  have h:=congrArg (fun p : A[X]=>p.coeff n) (intertwine_power T b)
  simp only [coeff_derivative,coeff_sub,coeff_C_mul,coeff_mul_C] at h
  rw [nsmul_eq_mul,(Nat.cast_commute (n+1) _).eq,Nat.cast_succ];exact h

lemma constant_orbit (b : ℕ) : (orbitPoly T^b).coeff 0=T.E^b := by
  change constantCoeff (orbitPoly T^b)=_;rw [map_pow];congr 1
  change (orbitPoly T).coeff 0=_;simp [orbitPoly,coeff_C_mul,coeff_X_pow]

theorem coefficient_adjoint (b n : ℕ) :
    n.factorial • ((orbitPoly T)^b).coeff n=(adj T.F^n) (T.E^b) := by
  induction n with
  | zero => simp [constant_orbit]
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.mul_comm,mul_smul,coeff_step,←map_nsmul,ih,pow_succ',Module.End.mul_apply]
end Formal

section Coefficients
variable {A : Type*} [Ring A] [Algebra ℝ A]
def centralEval (s : ℝ) : A[X] →+* A :=
  eval₂RingHom' (RingHom.id _) (algebraMap ℝ A s) (fun a=>(Algebra.commutes s a).symm)

lemma central_monomial (s : ℝ) (n : ℕ) (a : A) : centralEval s (monomial n a)=s^n • a := by
  change eval₂ (RingHom.id A) (algebraMap ℝ A s) (monomial n a)=_
  rw [eval₂_monomial,RingHom.id_apply,←map_pow,Algebra.smul_def,Algebra.commutes]

def project (L : A→ₗ[ℝ] ℝ) (p : A[X]) : ℝ[X] :=
  ⟨(AddMonoidAlgebra.coeff p).mapRange L (map_zero L)⟩
lemma project_coeff (L : A→ₗ[ℝ] ℝ) (p : A[X]) (n : ℕ) : (project L p).coeff n=L (p.coeff n) := rfl
lemma project_add (L : A→ₗ[ℝ] ℝ) (p q : A[X]) : project L (p+q)=project L p+project L q := by
  ext n;simp [project_coeff]
lemma project_single (L : A→ₗ[ℝ] ℝ) (n : ℕ) (u : A) : project L (monomial n u)=monomial n (L u) := by
  ext i;simp only [project_coeff,coeff_monomial,Finsupp.single_apply];split_ifs <;> simp

lemma eval_project (L : A→ₗ[ℝ] ℝ) (p : A[X]) (s : ℝ) :
    (project L p).eval s=L (centralEval s p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [project_add,eval_add,map_add,map_add,hp,hq]
  | monomial n a => rw [project_single,eval_monomial,central_monomial,map_smul,smul_eq_mul,mul_comm]

def sandwich {c : ℝ} (T : TraceData A c) (u v : A) : A→ₗ[ℝ] ℝ :=
  T.tr.comp ((LinearMap.mulLeft ℝ u).comp (LinearMap.mulRight ℝ v))
lemma sandwich_apply {c : ℝ} (T : TraceData A c) (u v z : A) : sandwich T u v z=T.tr (u*(z*v)) := rfl

lemma eval_orbit {c : ℝ} (T : TraceData A c) (s : ℝ) :
    centralEval s (orbitPoly T) = T.E - s • T.H - s^2 • T.F := by
  have hC (a : A) : centralEval s (C a)=a := eval₂_C ..
  have hX : centralEval (A:=A) s X=algebraMap ℝ A s := eval₂_X ..
  rw [orbitPoly,map_sub,map_sub,map_mul,map_mul,map_pow,hC,hC,hC,hX,←map_pow,Algebra.smul_def,
    Algebra.smul_def,Algebra.commutes s T.H,Algebra.commutes (s^2) T.F]
end Coefficients


def middleFunctional (l : ℝ) (a c : ℕ) := sandwich (model l) (EO l^a) (FO l^c)

lemma orbit_trace_polynomial (l : ℝ) (a b c : ℕ) :
    project (middleFunctional l a c) ((orbitPoly (model l))^b)=
      monomial (a+b-c) (tr l (EO l^a*(top l b (1,1)*FO l^c))) := by
  apply Polynomial.funext;intro s
  rw [eval_project,map_pow,eval_orbit,eval_monomial]
  have h:=diagonal_block (e_grade l a) (f_grade l c) (1:ℝ) s b
  have hm : ((b:ℤ)- -(a:ℤ)-c).toNat=a+b-c := by omega
  rw [hm,one_pow,one_mul] at h
  have hw : (model l).E-s • (model l).H-s^2 • (model l).F=wave l (1,s) := by
    change physicalGen l e-s • physicalGen l .h-s^2 • physicalGen l f=form (physicalGen l) (1,s)
    simp only [form,one_pow,one_smul,one_mul]
  rw [hw,middleFunctional,sandwich_apply];simpa only [top,mul_comm (s^_)] using h

theorem racah_commutator (l : ℝ) (a b c : ℕ) :
    ((a+b-c).factorial:ℝ)*coeff l a b c=
      (-1:ℝ)^c*middleFunctional l a c ((adj (FO l)^(a+b-c)) (EO l^b)) := by
  let m:=a+b-c
  have h:=congrArg (fun p : ℝ[X]=>p.coeff m) (orbit_trace_polynomial l a b c)
  change (project (middleFunctional l a c) _).coeff m=(monomial m _).coeff m at h
  rw [project_coeff,coeff_monomial_same] at h
  have r:=congrArg (middleFunctional l a c) (coefficient_adjoint (model l) b m)
  change middleFunctional l a c (m.factorial • (orbitPoly (model l)^b).coeff m)=_ at r
  rw [map_nsmul,nsmul_eq_mul,h] at r
  rw [coeff,axis_raw];simp only [one_pow,one_mul];change
    (m.factorial:ℝ)*((-1:ℝ)^c*tr l (EO l^a*(top l b (1,1)*FO l^c)))=_
  rw [mul_left_comm,r]

section Binomial
variable {A : Type*} [Ring A] [Algebra ℝ A]
lemma left_power (u v : A) (n : ℕ) : (LinearMap.mulLeft ℝ u^n) v=u^n*v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Module.End.mul_apply,ih];change u*(u^n*v)=_;rw [pow_succ',mul_assoc]
lemma right_power (u v : A) (n : ℕ) : (LinearMap.mulRight ℝ u^n) v=v*u^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Module.End.mul_apply,ih];change v*u^n*u=_;rw [pow_succ,mul_assoc]

lemma adj_binomial (u v : A) (m : ℕ) :
    (adj u ^ m) v = ∑ i ∈ Finset.range (m+1),
      (m.choose i) • (u^i*(v*(-u)^(m-i))) := by
  let L:=LinearMap.mulLeft ℝ u;let R:=LinearMap.mulRight ℝ (-u)
  have he : adj u=L+R := by ext q;change u*q-q*u=u*q+q*(-u);noncomm_ring
  have h : Commute L R := by ext q;change u*(q*(-u))=(u*q)*(-u);exact (mul_assoc ..).symm
  rw [he,h.add_pow',Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>m.choose i • (L^i*R^j)),LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,Module.End.mul_apply,L,R,left_power,right_power]
lemma apply_binomial (M : A→ₗ[ℝ] ℝ) (u v : A) (m : ℕ) :
    M ((adj u^m) v)=∑ i ∈ Finset.range (m+1), (m.choose i:ℝ)*M (u^i*(v*(-u)^(m-i))) := by
  rw [adj_binomial,map_sum];apply Finset.sum_congr rfl;intro i hi
  rw [map_nsmul,nsmul_eq_mul]
end Binomial

theorem short_sum (l : ℝ) (a b c : ℕ) :
    ((a+b-c).factorial:ℝ)*coeff l a b c=
      (-1:ℝ)^c*∑ i ∈ Finset.range (a+b-c+1), ((a+b-c).choose i:ℝ)*
        middleFunctional l a c (FO l^i*(EO l^b*(-FO l)^(a+b-c-i))) := by
  rw [racah_commutator,apply_binomial (A:=physical l)]


section
variable {A : Type*} [Ring A] [Algebra ℝ A]
lemma signed_term (M : A→ₗ[ℝ] ℝ) (u v : A) (i j : ℕ) :
    M (u^i*(v*(-u)^j))=(-1:ℝ)^j*M (u^i*(v*u^j)) := by
  rw [show -u=(-1:ℝ) • u by simp,smul_pow,mul_smul_comm,mul_smul_comm,map_smul,smul_eq_mul]
end

def blockWord (a b c i j : ℕ) :=
  List.replicate a .e++(List.replicate i .f++(List.replicate b .e++List.replicate (j+c) (.f:Letter)))

lemma block_eval (l : ℝ) (a b c i j : ℕ) :
    middleFunctional l a c (FO l^i*(EO l^b*FO l^j))=evaluatedWord l (blockWord a b c i j) := by
  change tr l (physicalGen l .e^a*((physicalGen l .f^i*(physicalGen l .e^b*physicalGen l .f^j))*
    physicalGen l .f^c))=_
  have h:=mixed_word l (blockWord a b c i j)
  simpa only [blockWord,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
    evaluatedWord,MesonExtremalOPE.tr,pow_add,mul_assoc] using h

/-- The former branching word recursion reduces to just m+1 independent translated-polynomial
Cartan evaluations, m=a+b−c. All signs, binomial multiplicities and factorials are retained. -/
theorem short_cartan (l : ℝ) (a b c : ℕ) :
    ((a+b-c).factorial:ℝ)*coeff l a b c=
      (-1:ℝ)^c*∑ i ∈ Finset.range (a+b-c+1), ((a+b-c).choose i:ℝ)*
        ((-1:ℝ)^(a+b-c-i)*evaluatedWord l (blockWord a b c i (a+b-c-i))) := by
  rw [short_sum];simp_rw [signed_term (A:=physical l),block_eval]


section Round
open Gravity MeasureTheory HarmonicNorm MesonGaussian
open scoped ComplexConjugate
abbrev Flavor := Fin 4 → ℂ

def onLens {k : ℕ} [NeZero k] (A B : Flavor) (x : Lens k) :=
  ∑ i, ∑ j, (A i*conj (B j))*mixedMon (atom i) (atom j) (atom_allowed k i j) x

lemma onLens_mk {k : ℕ} [NeZero k] (A B : Flavor) (s : SevenSphere) :
    onLens A B (Quotient.mk'' s : Lens k)=field A (fun i=>s.val i)*conj (field B (fun i=>s.val i)) := by
  simp only [onLens,mixedMon_mk,overlap,mon_atom,field,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring

lemma onLens_measurable {k : ℕ} [NeZero k] (A B : Flavor) : Measurable (onLens (k:=k) A B) := by
  apply measurable_from_quotient.mpr
  change Measurable (fun s : SevenSphere=>onLens A B (Quotient.mk'' s : Lens k))
  simp_rw [onLens_mk]
  have hc (U : Flavor) : Continuous (fun s : SevenSphere=>field U (fun i=>s.val i)) :=
    continuous_finsetSum _ (fun i _=>continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal))
  exact ((hc A).mul (Complex.continuous_conj.comp (hc B))).measurable

lemma sphere_slot_eq {m : ℕ} (I J : Fin m→Fin 4) (s : SevenSphere) :
    slot I J (fun i=>s.val i)=overlap (occupation I) (occupation J) s := by
  simp only [slot,overlap,mon_occupation]

lemma sphere_slot_mean {m : ℕ} (I J : Fin m→Fin 4) :
    sphereMean (fun s:SevenSphere=>slot I J (fun i=>s.val i))=
    (6:ℂ)/(m+3).factorial*Fintype.card (Match I J) := by
  have e:=all_order_coordinate_pairing (k:=1) I J
  have hm : Measurable (fun x:Lens 1=>∏ r,mixedMon (atom (I r)) (atom (J r)) (atom_allowed 1 _ _) x) :=
    Finset.measurable_prod _ fun r _=>mixedMon_measurable _ _ _
  rw [probability_pullback 1 _ hm] at e
  simpa only [sphereMean,slot,mixedMon_mk,overlap,mon_atom,Finset.prod_mul_distrib,map_prod] using e

/-- Isotropic normalized angular moments of joint fields equal the genuine flat Gaussian
Wick moments times exactly 3!/(m+3)!; neither probability law is postulated. -/
theorem angular_gaussian {m : ℕ} (A B : Fin m→Flavor) :
    sphereMean (fun s:SevenSphere=>balance A B (fun i=>s.val i))=
    (6:ℂ)/(m+3).factorial * ∫ z,balance A B z ∂samples (Fin 4) := by
  classical
  let f (I J : Fin m→Fin 4) (s : SevenSphere) :=
    (coefficient A I*conj (coefficient B J))*slot I J (fun i=>s.val i)
  have hf (I J : Fin m→Fin 4) : Continuous (f I J) := by
    change Continuous (fun s : SevenSphere=>_ * slot I J (fun i=>s.val i))
    simp_rw [sphere_slot_eq];exact continuous_const.mul (overlap_continuous _ _)
  have hs (I : Fin m→Fin 4) : Integrable
      (fun z=> ∑ J : Fin m→Fin 4, (coefficient A I*conj (coefficient B J))*slot I J z) (samples (Fin 4)) :=
    integrable_finsetSum _ (fun J _=>(slot_integrable I J).const_mul _)
  simp_rw [balance_expand]
  rw [sphereMean_sum Finset.univ (fun I s=>∑ J,f I J s)
    (fun I _=>continuous_finsetSum _ (fun J _=>hf I J)),integral_finsetSum _ (fun I _=>hs I),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro I hi
  rw [sphereMean_sum Finset.univ (fun J=>f I J) (fun J _=>hf I J),
    integral_finsetSum _ (fun J _=>(slot_integrable I J).const_mul _),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro J hj
  unfold f;rw [sphereMean_smul,integral_const_mul,sphere_slot_mean,slot_moment];ring

theorem joint_lens_wick {k m : ℕ} [NeZero k] (A B : Fin m→Flavor) :
    (∫ x : Lens k, ∏ r, onLens (A r) (B r) x ∂lensProbability k)=
      (6:ℂ)/(m+3).factorial*∑ π : Equiv.Perm (Fin m),∏ r,covariance (A r) (B (π r)) := by
  rw [probability_pullback k _ (Finset.measurable_prod _ (fun r _=>onLens_measurable _ _))]
  simp only [onLens_mk,Finset.prod_mul_distrib,←map_prod]
  change sphereMean (fun s : SevenSphere=>balance A B (fun i=>s.val i))=_
  rw [angular_gaussian,gaussian_wick]

def hol (p : ℂ × ℂ) : Flavor := ![p.1,p.2,0,0]
def anti (p : ℂ × ℂ) : Flavor := ![-conj p.2,conj p.1,0,0]
def coherent (k : ℕ) [NeZero k] (p : ℂ × ℂ) : Lens k → ℂ := onLens (hol p) (anti p)

lemma spinor_edge (p q : ℂ × ℂ) : covariance (hol p) (anti q)= -detK ℂ p q := by
  simp [covariance,hol,anti,Fin.sum_univ_four,detK];ring

def edgeTerm {m : ℕ} (p : Fin m → ℂ × ℂ) (π : Equiv.Perm (Fin m)) :=
  ∏ r,-detK ℂ (p r) (p (π r))

theorem angular_permanent (k : ℕ) [NeZero k] {m : ℕ} (p : Fin m → ℂ × ℂ) :
    (∫ x : Lens k,∏ r,coherent k (p r) x ∂lensProbability k)=
      (6:ℂ)/(m+3).factorial*∑ π : Equiv.Perm (Fin m), edgeTerm p π := by
  rw [show (fun x : Lens k=>∏ r,coherent k (p r) x)=
      (fun x=>∏ r,onLens (hol (p r)) (anti (p r)) x) from rfl,joint_lens_wick]
  simp only [spinor_edge,edgeTerm]

lemma reverse_edge {m : ℕ} (p : Fin m→ℂ × ℂ) (π : Equiv.Perm (Fin m)) :
    edgeTerm p π.symm=(-1:ℂ)^m * edgeTerm p π := by
  have anti (a b : ℂ × ℂ) : -detK ℂ b a=(-1:ℂ)*(-detK ℂ a b) := by simp only [detK];ring
  unfold edgeTerm
  rw [←Equiv.prod_comp π (fun r=> -detK ℂ (p r) (p (π.symm r)))]
  simp only [Equiv.symm_apply_apply]
  calc _=∏ r,(-1:ℂ)*(-detK ℂ (p r) (p (π r))) :=
          Finset.prod_congr rfl (fun r _=>anti (p r) (p (π r)))
       _=_ := by rw [Finset.prod_mul_distrib];simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Inversion of the pairing permutation cancels every odd round internal moment, including
all commuting j,1,j cubic integrals. This does not imply vanishing of ordered CFT data. -/
theorem odd_angular (k : ℕ) [NeZero k] {m : ℕ} (hm : Odd m) (p : Fin m→ℂ × ℂ) :
    (∫ x : Lens k, ∏ r,coherent k (p r) x ∂lensProbability k)=0 := by
  let rev : Equiv.Perm (Equiv.Perm (Fin m)) := ⟨Equiv.symm,Equiv.symm,fun _=>rfl,fun _=>rfl⟩
  have h:=Equiv.sum_comp rev (edgeTerm p)
  change (∑ π:Equiv.Perm (Fin m),edgeTerm p π.symm)=∑ π,edgeTerm p π at h
  simp_rw [reverse_edge,hm.neg_one_pow] at h
  rw [←Finset.mul_sum] at h
  rw [angular_permanent];linear_combination -(6/(m+3).factorial:ℂ)/2 * h
end Round


section InternalModes
open Gravity MeasureTheory HarmonicNorm MesonGaussian ABJM
open scoped ComplexConjugate

def linZ (p : ℂ × ℂ) : MixedPolynomial := MvPolynomial.C p.1*MvPolynomial.X (.inl 0) +
  MvPolynomial.C p.2*MvPolynomial.X (.inl 1)
def linW (p : ℂ × ℂ) : MixedPolynomial := MvPolynomial.C (-p.2)*MvPolynomial.X (.inr 0) +
  MvPolynomial.C p.1*MvPolynomial.X (.inr 1)
def modePoly (p : ℂ × ℂ) (j : ℕ) := linZ p^j*linW p^j

lemma mode_bidegree (p : ℂ × ℂ) (j : ℕ) : modePoly p j ∈ biSpace j j := by
  have hz : (linZ p).IsWeightedHomogeneous biWeight (1,0) :=
    ((MvPolynomial.isWeightedHomogeneous_X ℂ biWeight (.inl 0)).C_mul p.1).add
      ((MvPolynomial.isWeightedHomogeneous_X ℂ biWeight (.inl 1)).C_mul p.2)
  have hw : (linW p).IsWeightedHomogeneous biWeight (0,1) :=
    ((MvPolynomial.isWeightedHomogeneous_X ℂ biWeight (.inr 0)).C_mul (-p.2)).add
      ((MvPolynomial.isWeightedHomogeneous_X ℂ biWeight (.inr 1)).C_mul p.1)
  change (linZ p^j*linW p^j).IsWeightedHomogeneous _ _
  simpa [Prod.smul_mk,nsmul_eq_mul] using (hz.pow j).mul (hw.pow j)

lemma linear_derivatives (p : ℂ × ℂ) (i : Fin 4) :
    MvPolynomial.pderiv (.inl i) (linZ p)=MvPolynomial.C (hol p i) ∧
    MvPolynomial.pderiv (.inr i) (linZ p)=0 ∧
    MvPolynomial.pderiv (.inr i) (linW p)=MvPolynomial.C (conj (anti p i)) ∧
    MvPolynomial.pderiv (.inl i) (linW p)=0 := by
  fin_cases i <;> simp [linZ,linW,hol,anti,MvPolynomial.pderiv_X,Pi.single_apply]

lemma mode_harmonic (p : ℂ × ℂ) (j : ℕ) : mixedTrace (modePoly p j)=0 := by
  have h (i : Fin 4) : MvPolynomial.pderiv (.inl i) (MvPolynomial.pderiv (.inr i) (modePoly p j)) =
    ((j:MixedPolynomial)^2*(linZ p)^(j-1)*(linW p)^(j-1))*
      (MvPolynomial.C (hol p i)*MvPolynomial.C (conj (anti p i))) := by
    obtain ⟨hz,hz',hw,hw'⟩:=linear_derivatives p i
    simp only [modePoly,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,hz,hz',hw,hw',
      mul_zero,zero_mul,zero_add,add_zero,map_add,MvPolynomial.pderiv_C,Derivation.map_natCast]
    ring
  rw [mixedTrace_apply];simp_rw [h];rw [←Finset.mul_sum]
  have z : (∑ i,MvPolynomial.C (hol p i)*MvPolynomial.C (conj (anti p i)):MixedPolynomial)=0 := by
    simp [Fin.sum_univ_four,hol,anti];ring
  rw [z,mul_zero]

def harmonicMode (k j : ℕ) (p : ℂ × ℂ) : invariantBiforms k j j :=
  MesonProduct.neutralMode k j (modePoly p j) (mode_bidegree p j) (mode_harmonic p j)

theorem geometric_function {k : ℕ} [NeZero k] (j : ℕ) (p : ℂ × ℂ) (x : Lens k) :
    mixedLensRestriction k j j (harmonicMode k j p) x = (coherent k p x)^j := by
  induction x using Quotient.inductionOn with | _ s =>
  change mixedEval (fun i : Fin 4=>s.val i) (modePoly p j)= (onLens _ _ (Quotient.mk'' s : Lens k))^j
  rw [onLens_mk,mul_pow]
  simp only [mixedEval,modePoly,map_mul,map_pow,linZ,linW,map_add,MvPolynomial.eval_C,MvPolynomial.eval_X,
    Sum.elim_inl,Sum.elim_inr,field,hol,anti,Fin.sum_univ_four]
  simp [map_add,map_mul] <;> ring

def triRows (a b c : ℕ) (p q t : ℂ × ℂ) : Fin (a+(b+c)) → ℂ × ℂ :=
  Fin.addCases (fun _:Fin a=>p) (Fin.addCases (fun _:Fin b=>q) (fun _:Fin c=>t))

theorem rows_product {M : Type*} [CommMonoid M] (a b c : ℕ) (p q t : ℂ × ℂ) (F : ℂ × ℂ→M) :
    (∏ i,F (triRows a b c p q t i)) = F p^a*(F q^b*F t^c) := by
  rw [Fin.prod_univ_add];simp only [triRows,Fin.addCases_left,Fin.addCases_right]
  rw [Fin.prod_univ_add];simp

theorem odd_harmonic_triple {k : ℕ} [NeZero k] (a b c : ℕ) (hn : Odd (a+(b+c))) (p q t : ℂ × ℂ) :
    (∫ x : Lens k,mixedLensRestriction k a a (harmonicMode k a p) x *
      (mixedLensRestriction k b b (harmonicMode k b q) x * mixedLensRestriction k c c (harmonicMode k c t) x)
      ∂lensProbability k)=0 := by
  simp only [geometric_function]
  have h:=odd_angular k hn (triRows a b c p q t)
  have he (x : Lens k) : (∏ r,coherent k (triRows a b c p q t r) x)=_ :=
    rows_product a b c p q t (fun u=>coherent k u x)
  simp_rw [he] at h;exact h
end InternalModes


section Radial
open Gravity MeasureTheory HarmonicNorm MesonGaussian
open scoped ComplexConjugate
def row (a b : ℕ) : Row := ![a,b,0,0]
def d0 (i : Fin 4) (s : SevenSphere) := (s.val i)*conj (s.val i)
def radialSum (k : ℕ) [NeZero k] (x : Lens k) :=
  mixedMon (atom 0) (atom 0) (atom_allowed k 0 0) x +
  mixedMon (atom 1) (atom 1) (atom_allowed k 1 1) x

lemma row_mon (a b : ℕ) (s : SevenSphere) :
    mon (row a b) s.val = (s.val 0)^a*(s.val 1)^b := by simp [mon,row,Fin.prod_univ_four]

lemma row_moment (a b : ℕ) :
    (moment (row a b):ℂ)=6*(a.factorial:ℂ)*(b.factorial:ℂ)/(a+b+3).factorial := by
  simp [moment,HarmonicNorm.weight,multiFact,row,Fin.sum_univ_four,Fin.prod_univ_four]
  ring

lemma diagonal_angular (a b : ℕ) :
    sphereMean (fun s : SevenSphere=>d0 0 s ^a*d0 1 s ^b)=
      6*(a.factorial:ℂ)*(b.factorial:ℂ)/(a+b+3).factorial := by
  have he (s : SevenSphere) : d0 0 s^a*d0 1 s^b=overlap (row a b) (row a b) s := by
    simp only [d0,overlap,row_mon,mul_pow,map_mul,map_pow];ring
  have hz (s : SevenSphere) : overlap 0 0 s=1 := by simp [overlap,mon]
  have h:=sphere_gram (row a b) (row a b) 0 0
  simp only [hz,map_one,mul_one,gramEntry,add_zero,ite_true] at h
  simp_rw [he];exact h.trans (row_moment a b)

lemma d0_cont (i : Fin 4) : Continuous (d0 i) :=
  ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal).mul
    (Complex.continuous_conj.comp ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal))

set_option backward.isDefEq.respectTransparency false in
theorem radial_beta (k : ℕ) [NeZero k] (n : ℕ) :
    (∫ x : Lens k,radialSum k x ^n ∂lensProbability k)=
      (6:ℂ)/((n+2:ℂ)*(n+3:ℂ)) := by
  have hm0 (i : Fin 4) := mixedMon_measurable (atom i) (atom i) (atom_allowed k i i)
  have hm : Measurable (radialSum k) := (hm0 0).add (hm0 1)
  rw [probability_pullback k (fun x=>radialSum k x^n) (hm.pow_const n)]
  change sphereMean (fun s : SevenSphere=>(radialSum k (Quotient.mk'' s))^n)=_
  simp only [radialSum,mixedMon_mk,overlap,mon_atom]
  change sphereMean (fun s : SevenSphere=>(d0 0 s+d0 1 s)^n)=_
  have he (s : SevenSphere) : (d0 0 s+d0 1 s)^n=
      ∑ i ∈ Finset.range (n+1),(n.choose i : ℂ)*(d0 0 s^i*d0 1 s^(n-i)) := by
    rw [add_pow];apply Finset.sum_congr rfl;intro i _;ring
  simp_rw [he];rw [sphereMean_sum (Finset.range (n+1))
    (fun i (s : SevenSphere)=>(n.choose i:ℂ)*(d0 0 s^i*d0 1 s^(n-i)))
    (fun i _=>continuous_const.mul (((d0_cont 0).pow _).mul ((d0_cont 1).pow _)))]
  have termEq (i : ℕ) (hi : i∈Finset.range (n+1)) :
      sphereMean (fun s=>(n.choose i : ℂ)*(d0 0 s^i*d0 1 s^(n-i)))=
      6*(n.factorial:ℂ)/(n+3).factorial := by
    have le : i≤n := by simpa using hi
    have fact : (n.choose i:ℂ)*(i.factorial:ℂ)*((n-i).factorial:ℂ)=n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
    rw [sphereMean_smul,diagonal_angular,show i+(n-i)=n by omega,←fact];ring
  rw [Finset.sum_congr rfl termEq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [Nat.factorial_succ (n+2),Nat.factorial_succ (n+1),Nat.factorial_succ n]
  push_cast
  have hz : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h1 : (n:ℂ)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have h2 : (n:ℂ)+2≠0 := by exact_mod_cast (show n+2≠0 by omega)
  have h3 : (n:ℂ)+3≠0 := by exact_mod_cast (show n+3≠0 by omega)
  have e1 : (n:ℂ)+1+1=(n:ℂ)+2 := by ring
  have e2 : (n:ℂ)+2+1=(n:ℂ)+3 := by ring
  simp only [e1,e2]
  field_simp [h1,h2,h3,hz] <;> ring

lemma axis_sphere (k : ℕ) [NeZero k] (s : SevenSphere) :
    coherent k (1,0) (Quotient.mk'' s)=s.val 0*conj (s.val 1) ∧
    coherent k (0,1) (Quotient.mk'' s)= -(s.val 1*conj (s.val 0)) := by
  simp [coherent,onLens_mk,field,hol,anti,Fin.sum_univ_four]

theorem round_pair (k : ℕ) [NeZero k] (j : ℕ) :
    (∫ x : Lens k,coherent k (1,0) x^j*coherent k (0,1) x^j ∂lensProbability k)=
      (-1:ℂ)^j * (6*(j.factorial:ℂ)^2/(2*j+3).factorial) := by
  have hm (p : ℂ × ℂ) : Measurable (coherent k p) := onLens_measurable (hol p) (anti p)
  rw [probability_pullback k (fun x=>coherent k (1,0) x^j*coherent k (0,1) x^j)
    (((hm (1,0)).pow_const j).mul ((hm (0,1)).pow_const j))]
  change sphereMean _=_
  have he (s : SevenSphere) : coherent k (1,0) (Quotient.mk'' s)^j*coherent k (0,1) (Quotient.mk'' s)^j=
      (-1:ℂ)^j*(d0 0 s^j*d0 1 s^j) := by
    obtain ⟨a,b⟩:=axis_sphere k s;rw [a,b,show -(s.val 1*conj (s.val 0))=(-1:ℂ)*(s.val 1*conj (s.val 0)) by ring]
    simp only [d0,mul_pow];ring
  simp_rw [he];rw [sphereMean_smul,diagonal_angular,show j+j=2*j by omega];ring
end Radial


section Endpoints
open Gravity MeasureTheory HarmonicNorm ABJM
theorem round_pair_radial (k : ℕ) [NeZero k] (j : ℕ) :
    (∫ x : Lens k,coherent k (1,0) x^j*coherent k (0,1) x^j ∂lensProbability k)=
    (∫ x : Lens k,radialSum k x^(2*j) ∂lensProbability k)*
      ((-1:ℂ)^j*(j.factorial:ℂ)^2/(2*j+1).factorial) := by
  rw [round_pair,radial_beta,Nat.factorial_succ (2*j+2),Nat.factorial_succ (2*j+1)]
  push_cast
  have e1 : (2:ℂ)*j+1+1=2*j+2 := by ring
  have e2 : (2:ℂ)*j+2+1=2*j+3 := by ring
  rw [e1,e2];simp only [div_eq_mul_inv,mul_inv_rev];ring

/-- A direct comparison at the same independent SU(2) spinors. An odd cubic of the actual
round-lens neutral harmonics vanishes; the interacting ordered one-dimensional protected
coefficient is nonzero. This is not a contradiction or a finite-rank supergravity claim:
internal multiplication is commutative and is not the topological operator product. -/
theorem angular_vs_ordered_current {k j : ℕ} [NeZero k] (hj : 0<j) :
    (∫ x : Lens k,mixedLensRestriction k j j (harmonicMode k j (1,0)) x *
      (mixedLensRestriction k 1 1 (harmonicMode k 1 (1,1)) x *
       mixedLensRestriction k j j (harmonicMode k j (0,1)) x) ∂lensProbability k)=0 ∧
    c3 0 j 1 j (1,0) (1,1) (0,1) =
      (j:ℂ)*(N 0 j:ℂ) ∧ c3 0 j 1 j (1,0) (1,1) (0,1)≠0 := by
  have ht : Tri j 1 j := by unfold Tri;omega
  have hc : c3 0 j 1 j (1,0) (1,1) (0,1)=(j:ℂ)*(N 0 j:ℂ) := by
    rw [complex_three 0 j 1 j ht,current_channel];simp [shape,detK]
  refine ⟨odd_harmonic_triple _ _ _ ⟨j,by omega⟩ _ _ _,hc,?_⟩
  rw [hc];exact mul_ne_zero (by exact_mod_cast hj.ne') (by exact_mod_cast (N_pos (l:=0) (by norm_num) j).ne')
end Endpoints

#print axioms short_cartan
#print axioms angular_permanent
#print axioms round_pair_radial
#print axioms angular_vs_ordered_current
end
end AdS4CFT3.MesonRacah

