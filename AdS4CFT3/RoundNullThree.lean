import AdS4CFT3.MesonRacah
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! # Exact round angular contractions for three complex null waves
The starting measure is the actual round seven-sphere. Its U(1) symmetry projects
unequal holomorphic/antiholomorphic degrees out, and the already checked Gaussian
pairings compute the balanced term. Polarizing this identity extracts all spins. -/
namespace AdS4CFT3.RoundNullThree
noncomputable section
open MeasureTheory Set Gravity HarmonicNorm MesonGaussian MesonRacah
open scoped BigOperators ComplexConjugate Topology
def holField (A : Flavor) (s : SevenSphere) := field A (fun i=>s.val i)
def mixedField (A B : Flavor) (s : SevenSphere) := holField A s+conj (holField B s)
lemma holContinuous (A : Flavor) : Continuous (holField A) := by
  unfold holField field;exact continuous_finsetSum _ (fun i _=>continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal))
lemma mixContinuous (A B : Flavor) : Continuous (mixedField A B) :=
  (holContinuous A).add (Complex.continuous_conj.comp (holContinuous B))

lemma scaled (g : Circle) (A : Flavor) (s : SevenSphere) :
    holField A (SphereInvariance.onSphere (torusRotation (fun _=>g)) s)=(g:ℂ)*holField A s := by
  change (∑ i,A i*((torusRotation (fun _=>g)) s.val) i)=(g:ℂ)*∑ i,A i*s.val i
  simp only [torusRotation,LinearIsometryEquiv.piLpCongrRight_apply,WithLp.ofLp_toLp,rotation_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring

theorem different_charge (A B : Flavor) (a b : ℕ) (hab : a≠b) :
    sphereMean (fun s=>holField A s^a*conj (holField B s)^b)=0 := by
  by_contra hm;apply hab;apply Int.ofNat_inj.mp
  have hz : (a:ℤ)-b=0 := (ABJM.Hilbert.circle_character_zero_iff _).mp (fun g=>by
    let W (s : SevenSphere) := holField A s^a*conj (holField B s)^b
    have h (s : SevenSphere) : W (SphereInvariance.onSphere (torusRotation (fun _=>g)) s)=
        (g:ℂ)^((a:ℤ)-b)*W s := by
      unfold W;rw [scaled,scaled,←phase_pair];simp only [map_mul,map_pow,mul_pow];ring
    have inv:=(SphereInvariance.angular_preserving (torusRotation (fun _=>g))).integral_comp
      (SphereInvariance.onSphere (torusRotation (fun _=>g))).measurableEmbedding W
    change (∫ s,W (SphereInvariance.onSphere (torusRotation (fun _=>g)) s) ∂sphereAngular)=
      ∫ s,W s ∂sphereAngular at inv
    simp_rw [h] at inv;rw [integral_const_mul] at inv
    have hW : (∫ s,W s ∂sphereAngular)≠0 := fun z=>hm (by unfold sphereMean;rw [show (∫ s,W s ∂sphereAngular)=_ from z,mul_zero])
    exact mul_right_cancel₀ hW (inv.trans (one_mul _).symm))
  omega

lemma balanced (A B : Flavor) (n : ℕ) : sphereMean (fun s=>holField A s^n*conj (holField B s)^n)=
    ((6:ℂ)/(n+3).factorial)*(n.factorial:ℂ)*covariance A B^n := by
  have h:=angular_gaussian (fun _:Fin n=>A) (fun _:Fin n=>B)
  rw [gaussian_wick] at h
  simp only [balance,Finset.prod_const,Finset.card_univ,Fintype.card_fin,map_pow,Finset.sum_const,
    Fintype.card_perm,nsmul_eq_mul] at h
  simpa [holField,mul_assoc] using h

def radialMultiplier (n : ℕ) : ℂ := ((2*n).choose n:ℂ)*(6/(n+3).factorial)*(n.factorial:ℂ)
theorem powerMean (A B : Flavor) (n : ℕ) :
    sphereMean (fun s=>mixedField A B s^(2*n))=radialMultiplier n*covariance A B^n := by
  let F (i : ℕ) (s : SevenSphere) := holField A s^i*conj (holField B s)^(2*n-i)
  let w (i : ℕ) : ℂ := (2*n).choose i
  have congrF (s : SevenSphere) : mixedField A B s^(2*n)=∑ i ∈ Finset.range (2*n+1),w i*F i s := by
    rw [mixedField,add_pow];apply Finset.sum_congr rfl;intro i _;unfold F w;ring
  have hF (i : ℕ) : Continuous (F i):=(holContinuous A |>.pow i).mul ((Complex.continuous_conj.comp (holContinuous B)).pow _)
  simp_rw [congrF];rw [sphereMean_sum _ (fun i s=>w i*F i s) (fun i _=>continuous_const.mul (hF i))]
  simp_rw [sphereMean_smul]
  rw [Finset.sum_eq_single n]
  · dsimp [F,w];rw [show 2*n-n=n by omega,balanced];unfold radialMultiplier;ring
  · intro i hi hne;rw [show sphereMean (F i)=0 from different_charge A B _ _ (by have :=Finset.mem_range.mp hi;omega),mul_zero]
  · intro hn;exact False.elim (hn (Finset.mem_range.mpr (by omega)))

abbrev CF := C(SevenSphere,ℂ)
abbrev Ex := Fin 3 →₀ ℕ
abbrev CP := MvPolynomial (Fin 3) ℂ
local instance : IsFiniteMeasure sphereAngular := inferInstanceAs (IsFiniteMeasure ((volume:Measure Transverse).toSphere))
def meanC : CF →ₗ[ℂ] ℂ where
  toFun x:=sphereMean x
  map_add' x y:=by
    unfold sphereMean;change (3/(Real.pi:ℂ)^4)*(∫ z,x z+y z ∂sphereAngular)=_
    rw [integral_add (x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))];ring
  map_smul' k x:=sphereMean_smul k x
def polyMean (P : MvPolynomial (Fin 3) CF) : CP := AddMonoidAlgebra.map meanC.toAddMonoidHom P
lemma polyMean_coeff (P : MvPolynomial (Fin 3) CF) (d : Ex) :
    (polyMean P).coeff d=meanC (P.coeff d) := rfl
lemma pm_monomial (d : Ex) (v : CF) :
    polyMean (MvPolynomial.monomial d v)=MvPolynomial.monomial d (meanC v) :=
  AddMonoidAlgebra.map_single _ _ _
lemma pm_add (x y : MvPolynomial (Fin 3) CF) :
    polyMean (x+y)=polyMean x+polyMean y := AddMonoidAlgebra.map_add _ _ _
def insert (t : Fin 3 → ℂ) (i : Fin 3) : CF := ContinuousMap.const _ (t i)

lemma mean_eval (t : Fin 3→ℂ) (P : MvPolynomial (Fin 3) CF) :
    MvPolynomial.eval t (polyMean P)=meanC (MvPolynomial.eval (insert t) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [pm_monomial,MvPolynomial.eval_monomial,MvPolynomial.eval_monomial]
    have he : c*d.prod (fun i k=>(insert t i)^k)=d.prod (fun i k=>t i^k) • c := by
      ext s;simp only [Finsupp.prod_fintype _ _ (fun _=>pow_zero _),ContinuousMap.mul_apply,
        ContinuousMap.prod_apply,ContinuousMap.pow_apply,ContinuousMap.smul_apply,insert,ContinuousMap.const_apply,smul_eq_mul]
      ring
    rw [he,meanC.map_smul];ring
  | add x y hx hy => rw [pm_add,map_add,map_add,meanC.map_add,hx,hy]

def shape {K : Type*} [CommSemiring K] (v : Fin 3→K) : MvPolynomial (Fin 3) K := ∑ i,v i • MvPolynomial.X i
lemma shape_coeff {K : Type*} [CommSemiring K] (v : Fin 3→K) (d : Ex) (j : ℕ) (hd : ∑ i,d i=j) :
    (shape v^j).coeff d=(d.multinomial:K)*∏ i,v i^d i := by
  rw [shape,MvPolynomial.coeff_linearCombination_X_pow_of_fintype,Finsupp.sum_fintype _ _ (fun _=>rfl),if_pos hd,
    Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
lemma shape_eval {K : Type*} [CommSemiring K] (v t : Fin 3→K) :
    MvPolynomial.eval t (shape v)=∑ i,v i*t i := by
  simp [shape,←MvPolynomial.C_mul']

def triple (a b c : ℕ) : Ex := Finsupp.equivFunOnFinite.symm ![a,b,c]
def edgeMap : Ex →+ Ex where
  toFun d:=triple (d 0+d 2) (d 0+d 1) (d 1+d 2)
  map_zero':=by ext i;fin_cases i <;> rfl
  map_add' a b:=by ext i;fin_cases i <;> simp [triple] <;> omega
lemma edgeInj : Function.Injective edgeMap := by
  intro p q he
  have h0:=DFunLike.congr_fun he 0;have h1:=DFunLike.congr_fun he 1;have h2:=DFunLike.congr_fun he 2
  change p 0+p 2=q 0+q 2 at h0;change p 0+p 1=q 0+q 1 at h1;change p 1+p 2=q 1+q 2 at h2
  have e0 : p 0=q 0:=by omega
  have e1 : p 1=q 1:=by omega
  have e2 : p 2=q 2:=by omega
  ext i;fin_cases i <;> first | exact e0 | exact e1 | exact e2

def edgeHom : CP →+* CP := AddMonoidAlgebra.mapDomainRingHom ℂ edgeMap
lemma edge_coeff (P : CP) (d : Ex) : (edgeHom P).coeff (edgeMap d)=P.coeff d :=
  Finsupp.mapDomain_apply_of_injective edgeInj _ _
lemma edge_monomial (d : Ex) (c : ℂ) :
    edgeHom (MvPolynomial.monomial d c)=MvPolynomial.monomial (edgeMap d) c :=
  AddMonoidAlgebra.mapDomain_single

lemma edge_eval (v t : Fin 3→ℂ) :
    MvPolynomial.eval t (edgeHom (shape v))=
      v 0*(t 0*t 1)+v 1*(t 1*t 2)+v 2*(t 0*t 2) := by
  have ev (i : Fin 3) : MvPolynomial.eval t (edgeHom (v i • MvPolynomial.X i))=
      v i*∏ j,t j^(edgeMap (Finsupp.single i 1) j) := by
    rw [←MvPolynomial.C_mul',MvPolynomial.C_mul_X_eq_monomial,edge_monomial,MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
  rw [shape,map_sum,map_sum];simp_rw [ev]
  simp [Fin.sum_univ_three,Fin.prod_univ_three,edgeMap,triple,Finsupp.single_apply] <;> ring

def joined (v : Fin 3→Flavor) (t : Fin 3→ℂ) : Flavor := fun i=>∑ j,t j*v j i
def conjugate (t : Fin 3→ℂ) (i : Fin 3) := conj (t i)
def tripleFields (A B : Fin 3→Flavor) (i : Fin 3) : CF := ⟨mixedField (A i) (B i),mixContinuous ..⟩
def covEdges (A B : Fin 3→Flavor) : Fin 3→ℂ :=
  ![covariance (A 0) (B 1)+covariance (A 1) (B 0),
    covariance (A 1) (B 2)+covariance (A 2) (B 1),
    covariance (A 0) (B 2)+covariance (A 2) (B 0)]

lemma field_form (A B : Fin 3→Flavor) (t : Fin 3→ℂ) (s : SevenSphere) :
    MvPolynomial.eval (insert t) (shape (tripleFields A B)) s=
      mixedField (joined A t) (joined B (conjugate t)) s := by
  rw [shape_eval,Fin.sum_univ_three]
  simp only [tripleFields,insert,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.const_apply,
    ContinuousMap.coe_mk,mixedField,holField,field,joined,conjugate,Fin.sum_univ_four,Fin.sum_univ_three,
    map_add,map_mul,RCLike.conj_conj];ring

lemma covariance_form (A B : Fin 3→Flavor) (t : Fin 3→ℂ)
    (h : ∀ i,covariance (A i) (B i)=0) :
    covariance (joined A t) (joined B (conjugate t))=
      covEdges A B 0*(t 0*t 1)+covEdges A B 1*(t 1*t 2)+covEdges A B 2*(t 0*t 2) := by
  have decomp : covariance (joined A t) (joined B (conjugate t))=
      (covEdges A B 0*(t 0*t 1)+covEdges A B 1*(t 1*t 2)+covEdges A B 2*(t 0*t 2))+
      (covariance (A 0) (B 0)*(t 0)^2+covariance (A 1) (B 1)*(t 1)^2+covariance (A 2) (B 2)*(t 2)^2) := by
    simp [covEdges,covariance,joined,conjugate,Fin.sum_univ_four,Fin.sum_univ_three];ring
  rw [decomp,h,h,h];ring

lemma moment_identity (A B : Fin 3→Flavor) (n : ℕ) (null : ∀ i,covariance (A i) (B i)=0) :
    polyMean (shape (tripleFields A B)^(2*n))=
    MvPolynomial.C (radialMultiplier n)*edgeHom (shape (covEdges A B)^n) := by
  apply MvPolynomial.funext;intro t
  rw [mean_eval,map_mul,MvPolynomial.eval_C,map_pow (MvPolynomial.eval (insert t)),map_pow edgeHom,map_pow (MvPolynomial.eval t),edge_eval]
  change sphereMean (fun s=>(MvPolynomial.eval (insert t) (shape (tripleFields A B)) s)^(2*n))=_
  simp_rw [field_form];rw [powerMean,covariance_form A B t null]

lemma spec (d : Ex) : (d.multinomial:ℂ)*∏ i,(d i).factorial=(∑ i,d i).factorial := by
  norm_cast
  rw [mul_comm,Finsupp.multinomial_eq_of_support_subset (s:=Finset.univ) (Finset.subset_univ _)]
  exact Nat.multinomial_spec _ _

lemma triple_sum (a b c : ℕ) : ∑ i,triple a b c i=a+b+c := by simp [triple,Fin.sum_univ_three]
lemma edge_triple (a b c : ℕ) : edgeMap (triple a b c)=triple (a+c) (a+b) (b+c) := rfl

theorem polar_identity (A B : Fin 3→Flavor) (a b c : ℕ) (null : ∀ i,covariance (A i) (B i)=0) :
    ((triple (a+c) (a+b) (b+c)).multinomial:ℂ)*
      sphereMean (fun s=>mixedField (A 0) (B 0) s^(a+c)*mixedField (A 1) (B 1) s^(a+b)*
        mixedField (A 2) (B 2) s^(b+c))=
      radialMultiplier (a+b+c)*(triple a b c).multinomial*
        (covEdges A B 0^a*covEdges A B 1^b*covEdges A B 2^c) := by
  let n:=a+b+c
  let d:=triple a b c
  let e:=edgeMap d
  have hd : (∑ i,d i)=n := triple_sum ..
  have he : (∑ i,e i)=2*n := by dsimp [e,d,n];rw [edge_triple,triple_sum];omega
  have H:=congrArg (fun P : CP=>P.coeff e) (moment_identity A B n null)
  rw [polyMean_coeff,MvPolynomial.coeff_C_mul,edge_coeff,shape_coeff _ _ _ he,shape_coeff _ _ _ hd] at H
  have evalF : meanC ((e.multinomial:CF)*∏ i,tripleFields A B i^e i)=
      (e.multinomial:ℂ)*sphereMean (fun s=>mixedField (A 0) (B 0) s^(a+c)*mixedField (A 1) (B 1) s^(a+b)*
        mixedField (A 2) (B 2) s^(b+c)) := by
    change sphereMean _=_
    have heq (s : SevenSphere) : ((e.multinomial:CF)*∏ i,tripleFields A B i^e i) s=
      (e.multinomial:ℂ)*(mixedField (A 0) (B 0) s^(a+c)*mixedField (A 1) (B 1) s^(a+b)*
        mixedField (A 2) (B 2) s^(b+c)) := by
      simp [ContinuousMap.mul_apply,tripleFields,e,d,edgeMap,triple,Fin.prod_univ_three] <;> ring
    exact (congrArg sphereMean (funext heq)).trans (sphereMean_smul _ _)
  rw [evalF] at H
  simpa [e,d,n,edge_triple,triple,Fin.prod_univ_three,mul_assoc] using H

def magnitude (a b c : ℕ) : ℝ :=
  6*((a+c).factorial:ℝ)*(a+b).factorial*(b+c).factorial/
    (((a+b+c+3).factorial:ℝ)*a.factorial*b.factorial*c.factorial)

lemma mult_spec (a b c : ℕ) :
    ((triple a b c).multinomial:ℂ)*(a.factorial:ℂ)*b.factorial*c.factorial=(a+b+c).factorial := by
  have he:=spec (triple a b c);rw [triple_sum] at he
  simpa [triple,Fin.prod_univ_three,mul_assoc] using he
lemma chooseFact (n : ℕ) : ((2*n).choose n:ℂ)*(n.factorial:ℂ)*n.factorial=(2*n).factorial := by
  have he:=Nat.choose_mul_factorial_mul_factorial (n:=2*n) (k:=n) (by omega)
  rw [show 2*n-n=n by omega] at he;exact_mod_cast he

/-- Genuine integral for the three null waves. a,b,c count the pairwise contractions
01,12,02 respectively. The test does not assume a standard polarization or reality. -/
theorem three_null (A B : Fin 3→Flavor) (a b c : ℕ) (null : ∀ i,covariance (A i) (B i)=0) :
    sphereMean (fun s=>mixedField (A 0) (B 0) s^(a+c)*mixedField (A 1) (B 1) s^(a+b)*
        mixedField (A 2) (B 2) s^(b+c))=
      (magnitude a b c:ℂ)*(covEdges A B 0^a*covEdges A B 1^b*covEdges A B 2^c) := by
  let n:=a+b+c
  let i:=a+c;let j:=a+b;let l:=b+c
  let D:=triple i j l;let d:=triple a b c
  let Y:=covEdges A B 0^a*covEdges A B 1^b*covEdges A B 2^c
  let X:=sphereMean (fun s=>mixedField (A 0) (B 0) s^i*mixedField (A 1) (B 1) s^j*mixedField (A 2) (B 2) s^l)
  have hi : i+j+l=2*n :=by dsimp [i,j,l,n];omega
  have G : (D.multinomial:ℂ)*X=radialMultiplier n*d.multinomial*Y := polar_identity A B a b c null
  have DN : (D.multinomial:ℂ)*(i.factorial:ℂ)*j.factorial*l.factorial=(2*n).factorial :=
    (mult_spec i j l).trans (congrArg (fun t:ℕ=>(t.factorial:ℂ)) hi)
  have dn : (d.multinomial:ℂ)*(a.factorial:ℂ)*b.factorial*c.factorial=n.factorial := mult_spec a b c
  have hF (k : ℕ) : (k.factorial:ℂ)≠0:=by exact_mod_cast (Nat.factorial_pos k).ne'
  have db : (D.multinomial:ℂ)≠0 := by intro z;rw [z] at DN;simp at DN;exact hF _ DN.symm
  apply mul_left_cancel₀ db;change (D.multinomial:ℂ)*X=_
  rw [G];push_cast [magnitude]
  change radialMultiplier n*(d.multinomial:ℂ)*Y=(D.multinomial:ℂ)*
    (6*(i.factorial:ℂ)*j.factorial*l.factorial/(((n+3).factorial:ℂ)*a.factorial*b.factorial*c.factorial)*Y)
  unfold radialMultiplier;field_simp [hF]
  linear_combination Y*(((2*n).choose n:ℂ)*n.factorial*dn+chooseFact n-DN)

#print axioms powerMean
#print axioms three_null
end
end AdS4CFT3.RoundNullThree

