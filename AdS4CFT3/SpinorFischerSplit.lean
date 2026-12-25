import AdS4CFT3.SevenSpinPolynomials
import AdS4CFT3.AngularCasimir
/-! The Euclidean Dirac square and Clifford-Euler identity give the
actual monogenic decomposition of each homogeneous scalar-harmonic
times spinor. This supplies the two S⁷ KK branches independently. -/
noncomputable section
namespace AdS4CFT3.SpinorFischerSplit
open MvPolynomial HopfClifford SphereSpinConnection RoundSevenDirac SevenSpinorLadder SevenSpinPolynomials
def lap (F:Field):Field:=∑ i:Axis,diff i (diff i F)
def scalarSpinor (p:P) (u:Spinor):Field:=fun s=>C (u s)*p
theorem value_add (n:Vec) (F G:Field):value n (F+G)=value n F+value n G:=by funext s;simp [value,scalar]
theorem value_sub (n:Vec) (F G:Field):value n (F-G)=value n F-value n G:=by funext s;simp [value,scalar]
theorem value_smul (n:Vec) (c:ℂ) (F:Field):value n (c • F)=c • value n F:=by funext s;simp [value,scalar,smul_eq_C_mul]
theorem value_zero (n:Vec):value n 0=0:=by funext s;change eval _ 0=0;rw [map_zero]

theorem diff_cliff (i j:Axis) (F:Field):diff i (cliff j F)=cliff j (diff i F):=by
  funext s;change pderiv i (C _ * _)=_;rw [pderiv_C_mul];rfl
theorem diff_sum {ι:Type*} (t:Finset ι) (F:ι→Field) (i:Axis):diff i (∑ j∈t,F j)=∑ j∈t,diff i (F j):=by
  funext s;simp [diff,Finset.sum_apply]
theorem cliff_sum {ι:Type*} (t:Finset ι) (F:ι→Field) (i:Axis):cliff i (∑ j∈t,F j)=∑ j∈t,cliff i (F j):=by
  funext s;simp [cliff,Finset.sum_apply,Finset.mul_sum]
theorem diff_comm (i j:Axis) (F:Field):diff i (diff j F)=diff j (diff i F):=by funext s;exact pderiv_comm i j _
theorem cliff_rel (i j:Axis) (F:Field):
    cliff i (cliff j F)+cliff j (cliff i F)=(if i=j then (2:ℂ) else 0) • F:=by
  apply SevenSpinPolynomials.ext;intro n;rw [value_add,value_smul];simp only [value_cliff]
  have e:=LinearMap.congr_fun (clifford_relations i j) (value n F)
  simpa only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,LinearMap.comp_apply,LinearMap.id_apply] using e

theorem square (F:Field):dirac (dirac F)=lap F:=by
  let K (i j:Axis):=cliff i (cliff j (diff i (diff j F)))
  have d:dirac (dirac F)=∑ i:Axis,∑ j:Axis,K i j:=by
    simp only [dirac,diff_sum,cliff_sum,diff_cliff,K]
  have flip:(∑ i:Axis,∑j:Axis,K i j)=(∑ i:Axis,∑j:Axis,cliff j (cliff i (diff i (diff j F)))):=by
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;simp only [K];rw [diff_comm j i]
  have add:dirac (dirac F)+dirac (dirac F)=(2:ℂ) • lap F:=by
    conv_lhs=>lhs;rw [d]
    conv_lhs=>rhs;rw [d,flip]
    simp only [←Finset.sum_add_distrib,K,cliff_rel];rw [lap,Finset.smul_sum]
    apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  rw [←two_smul ℂ] at add
  exact (smul_right_injective Field (by norm_num: (2:ℂ)≠0)) add

theorem anticomm {d:ℕ} {F:Field} (h:Hom d F):
    dirac (slashX F)=(8+2*(d:ℂ)) • F-slashX (dirac F):=by
  apply SevenSpinPolynomials.ext;intro n;rw [value_dirac,jet_X,ambient_cliff,value_sub,value_smul,value_X,value_dirac,euler_hom h]
  module

theorem dirac_sub (F G:Field):dirac (F-G)=dirac F-dirac G:=by
  funext s;simp [dirac,cliff,diff,Finset.sum_apply,mul_sub,Finset.sum_sub_distrib]
theorem dirac_smul (c:ℂ) (F:Field):dirac (c • F)=c • dirac F:=by
  funext s;simp [dirac,cliff,diff,Finset.sum_apply,smul_eq_C_mul,pderiv_C_mul,Finset.mul_sum,mul_left_comm]
theorem slash_zero:slashX 0=0:=by apply SevenSpinPolynomials.ext;intro n;rw [value_X,value_zero,map_zero]
theorem hom_sub {d:ℕ} {F G:Field} (h:Hom d F) (g:Hom d G):Hom d (F-G):=fun s=>(h s).sub (g s)
theorem hom_smul {d:ℕ} {F:Field} (h:Hom d F) (c:ℂ):Hom d (c • F):=fun s=>(homogeneousSubmodule _ _ _).smul_mem c (h s)
theorem scalar_hom {d:ℕ} {p:P} (h:p.IsHomogeneous d) (u:Spinor):Hom d (scalarSpinor p u):=fun s=>h.C_mul (u s)
theorem scalar_lap (p:P) (u:Spinor):lap (scalarSpinor p u)=scalarSpinor (AngularCasimir.flatLaplacian p) u:=by
  funext s;simp [lap,diff,scalarSpinor,AngularCasimir.flatLaplacian,Finset.sum_apply,pderiv_C_mul,Finset.mul_sum]

/-- Decompose degree-(d+1) input into a degree-(d+1) monogenic
spinor plus the Clifford-normal transform of a degree-d monogenic one. -/
theorem split (d:ℕ) (F:Field) (h:Hom (d+1) F) (hz:lap F=0):
    ∃A B:Field, Hom (d+1) A ∧ Hom d B ∧ dirac A=0 ∧ dirac B=0 ∧
      F=A+((8+2*(d:ℂ))⁻¹) • slashX B:=by
  let B:=dirac F
  have hb:Hom d B:=hom_dirac h
  have zb:dirac B=0:=(square F).trans hz
  let c:ℂ:=8+2*(d:ℂ)
  have hc:c≠0:=by dsimp [c];exact_mod_cast (by omega:8+2*d≠0)
  have coords:dirac (slashX B)=c • B:=by rw [anticomm hb,zb,slash_zero,sub_zero]
  refine ⟨F-c⁻¹ • slashX B,B,hom_sub h (hom_smul (hom_X hb) _),hb,?_,zb,?_⟩
  · rw [dirac_sub,dirac_smul,coords,smul_smul,inv_mul_cancel₀ hc,one_smul];exact sub_self _
  · dsimp [c];abel

/-- Spinor-KK ladder on an actual scalar-harmonic input of positive
degree. Both fields have certified curve derivatives and the relevant
geometric Dirac eigen-equations everywhere. A particular polarization
may have a zero projection in one of the two channels. -/
theorem scalar_branches (d:ℕ) (p:P) (h:p.IsHomogeneous (d+1)) (hp:AngularCasimir.flatLaplacian p=0) (u:Spinor):
    ∃A B:Field, scalarSpinor p u=A+((8+2*(d:ℂ))⁻¹) • slashX B ∧
      (∀n,Represents (fun x=>value x A) n (jet A n) ∧ Represents (fun x=>value x (slashX B)) n (jet (slashX B) n)) ∧
      ∀ R:ℝ,R≠0→∀ n:Vec,dot n n=1→
        angular R n (value n A) (jet A n)=(-(((d+1:ℕ):ℂ)+7/2)/R) • value n A ∧
        angular R n (value n (slashX B)) (jet (slashX B) n)=(((d:ℂ)+7/2)/R) • value n (slashX B):=by
  have z:lap (scalarSpinor p u)=0:=by rw [scalar_lap,hp];funext s;exact mul_zero _
  obtain ⟨A,B,ha,hb,za,zb,e⟩:=split d _ (scalar_hom h u) z
  exact ⟨A,B,e,fun n=>⟨represents A n,represents (slashX B) n⟩,fun R hr n hn=>⟨(ladder ha za R hr n hn).1,(ladder hb zb R hr n hn).2⟩⟩

end AdS4CFT3.SpinorFischerSplit
#print axioms AdS4CFT3.SpinorFischerSplit.scalar_branches

