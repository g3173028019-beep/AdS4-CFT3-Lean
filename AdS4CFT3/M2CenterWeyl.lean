import AdS4CFT3.M2FullTraces
/-! # The Weyl factor and its parity-twisted trace
The center-of-mass scalars have a noncommutative product even though their Weyl
symbols are ordinary polynomials. The sign acquired on taking one scalar around
the protected circle is part of the trace, not a positive tracial state. -/
namespace AdS4CFT3.M2CenterWeyl
noncomputable section
open MvPolynomial GaussianWickQuadratic
open MesonPolarization (Spinor skew)
open scoped BigOperators
abbrev Symb:=MvPolynomial (Fin 2) ℝ
abbrev Op:=Module.End ℝ Symb
def q (s:Spinor):Symb:=C s.1*X 0+C s.2*X 1
def diff (s:Spinor):Op:=s.1 • (pderiv 1).toLinearMap-s.2 • (pderiv 0).toLinearMap
def side (e:ℝ) (s:Spinor):Op:=LinearMap.mulLeft ℝ (q s)+e • diff s
lemma diff_apply (s:Spinor) (f:Symb):diff s f=C s.1*pderiv 1 f-C s.2*pderiv 0 f:=by
  simp [diff,Algebra.smul_def,algebraMap_eq]
lemma action (e:ℝ) (s:Spinor) (f:Symb):side e s f=q s*f+C e*diff s f:=by
  simp [side,Algebra.smul_def,algebraMap_eq]
lemma leib (s:Spinor) (f g:Symb):diff s (f*g)=diff s f*g+f*diff s g:=by
  simp only [diff_apply,Derivation.leibniz,smul_eq_mul];ring
lemma cross (a b:Spinor):diff a (q b)=C (skew a b):=by
  simp [diff_apply,q,skew,pderiv_C_mul,pderiv_X_of_ne] <;> ring
lemma mixed_partial (a b:Spinor) (f:Symb):diff a (diff b f)=diff b (diff a f):=by
  simp only [diff_apply,map_sub,pderiv_C_mul]
  rw [MvPolynomial.pderiv_comm (1:Fin 2) 0];ring
lemma dscale (s:Spinor) (r:ℝ) (f:Symb):diff s (C r*f)=C r*diff s f:=by
  simp only [diff_apply,pderiv_C_mul];ring
lemma diff_side (e:ℝ) (p s:Spinor) (f:Symb):
    diff p (side e s f)=C (skew p s)*f+side e s (diff p f):=by
  rw [action,map_add,leib,cross,dscale,mixed_partial p s,action];ring
lemma skew_flip (s t:Spinor):skew t s= -skew s t:=by unfold skew;ring
theorem comm (e d:ℝ) (p s:Spinor) :
    side e p*side d s-side d s*side e p=((e+d)*skew p s) • (1:Op):=by
  apply LinearMap.ext;intro f
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,
    action,diff_apply,map_add,pderiv_C_mul,Derivation.leibniz,smul_eq_mul]
  simp only [q,skew,map_add,map_mul,map_sub,pderiv_C_mul,pderiv_X,pderiv_C,Pi.single_apply]
  simp [Algebra.smul_def,algebraMap_eq,MvPolynomial.pderiv_comm (1:Fin 2) 0] <;> ring
theorem opposite (e:ℝ) (p s:Spinor):Commute (side e p) (side (-e) s):=by
  exact sub_eq_zero.mp (by simpa using comm e (-e) p s)
def algebra (e:ℝ):Subalgebra ℝ Op:=Algebra.adjoin ℝ (Set.range (side e))
lemma side_mem (e:ℝ) (p:Spinor):side e p∈algebra e:=Algebra.subset_adjoin (Set.mem_range_self _)
lemma opp_mem (e:ℝ) {A:Op} (hA:A∈algebra e) (p:Spinor):Commute A (side (-e) p):=by
  induction hA using Algebra.adjoin_induction with
  | mem x hx=>obtain ⟨s,rfl⟩:=hx;exact opposite e s p
  | algebraMap r=>exact Algebra.commutes _ _
  | add _ _ _ _ hx hy=>exact hx.add_left hy
  | mul _ _ _ _ hx hy=>exact hx.mul_left hy
lemma opp_all (e:ℝ) {A B:Op} (hA:A∈algebra e) (hB:B∈algebra (-e)):Commute A B:=by
  induction hB using Algebra.adjoin_induction with
  | mem x hx=>obtain ⟨s,rfl⟩:=hx;exact opp_mem e hA s
  | algebraMap r=>exact (Algebra.commutes _ _).symm
  | add _ _ _ _ hx hy=>exact hx.add_right hy
  | mul _ _ _ _ hx hy=>exact hx.mul_right hy
def basis (i:Fin 2):Spinor:=if i=0 then (1,0) else (0,1)
lemma q_basis (i:Fin 2):q (basis i)=X i:=by fin_cases i <;> norm_num [basis,q]
lemma side_one (e:ℝ) (p:Spinor):side e p 1=q p:=by simp [action,diff_apply]
lemma right_move (e:ℝ) {A:Op} (hA:A∈algebra e) (p:Spinor): A (q p)=side (-e) p (A 1):=by
  simpa only [Module.End.mul_apply,side_one] using congrArg (fun B:Op=>B 1) (opp_mem e hA p).eq
/-- Weyl symmetrization onto all ordinary polynomial symbols, with no PBW assumption. -/
theorem all_symbols (e:ℝ) (f:Symb):∃A:Op,A∈algebra e ∧ A 1=f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>
    refine ⟨algebraMap ℝ Op r,(algebra e).algebraMap_mem r,?_⟩
    change r • (1:Symb)=_;rw [Algebra.smul_def];simp [algebraMap_eq]
  | add f g ih jh=>
    obtain ⟨A,ha,rfl⟩:=ih;obtain ⟨B,hb,rfl⟩:=jh
    exact ⟨A+B,(algebra e).add_mem ha hb,rfl⟩
  | mul_X f i ih=>
    obtain ⟨A,ha,rfl⟩:=ih;let l:=side e (basis i)
    have hl:l∈algebra e:=side_mem _ _
    refine ⟨(1/2:ℝ) • (l*A+A*l),(algebra e).smul_mem ((algebra e).add_mem
      ((algebra e).mul_mem hl ha) ((algebra e).mul_mem ha hl)) _,?_⟩
    change (1/2:ℝ) • (side e (basis i) (A 1)+A (side e (basis i) 1))=_
    rw [side_one,right_move e ha,action,action,q_basis,map_neg]
    have hh (f g:Symb):X i*f+C e*g+(X i*f+-C e*g)=(2:ℝ) • (X i*f):=by simp [two_smul];ring
    rw [hh,smul_smul];norm_num [mul_comm]
theorem symbol_faithful (e:ℝ) {A:Op} (ha:A∈algebra e) (h:A 1=0):A=0:=by
  apply LinearMap.ext;intro f
  obtain ⟨B,hb,rfl⟩:=all_symbols (-e) f
  simpa only [LinearMap.zero_apply,Module.End.mul_apply,h,map_zero] using congrArg (fun K:Op=>K 1) (opp_all e ha hb).eq
/-- The twisted character is the constant Weyl symbol, normalized by tr 1=1. -/
def tr (A:Op):ℝ:=constantCoeff (A 1)
lemma tr_sub (A B:Op):tr (A-B)=tr A-tr B:=by simp [tr]
lemma tr_left (e:ℝ) (p:Spinor) (A:Op):tr (side e p*A)=e*constantCoeff (diff p (A 1)):=by
  simp [tr,Module.End.mul_apply,action,q]
theorem tr_twisted (e:ℝ) (p:Spinor) {A:Op} (ha:A∈algebra e):
    tr (A*side e p)= -tr (side e p*A):=by
  rw [tr_left,tr,Module.End.mul_apply,side_one,right_move e ha,action];simp [q]
lemma tr_one :tr (1:Op)=1:=by simp [tr]
lemma symbol_comm (p:Spinor) {A:Op} (ha:A∈algebra 1):
    (side 1 p*A-A*side 1 p) 1=(2:ℝ) • diff p (A 1):=by
  simp only [LinearMap.sub_apply,Module.End.mul_apply,side_one,right_move 1 ha]
  rw [action,action];simp [two_smul] <;> ring
def dual (i:Fin 2):Spinor:=if i=0 then (0,-1) else (1,0)
lemma dual_diff (i:Fin 2) (f:Symb):diff (dual i) f=pderiv i f:=by
  fin_cases i <;> norm_num [dual,diff_apply]
def Invisible (A:Op):Prop:=∀B:Op,B∈algebra 1→tr (B*A)=0
lemma invisible_comm {A:Op} (ha:A∈algebra 1) (hn:Invisible A) (p:Spinor):
    Invisible (side 1 p*A-A*side 1 p):=by
  intro B hb
  rw [mul_sub,tr_sub,←mul_assoc,hn _ ((algebra 1).mul_mem hb (side_mem _ _)),←mul_assoc,
    tr_twisted 1 p ((algebra 1).mul_mem hb ha),←mul_assoc,hn _ ((algebra 1).mul_mem (side_mem _ _) hb)]
  simp
lemma coeff_separated (m:Fin 2→₀ℕ) :
    ∀A:Op,A∈algebra 1→Invisible A→(A 1).coeff m=0:=by
  let Know (e:Fin 2→₀ℕ):Prop:=∀A:Op,A∈algebra 1→Invisible A→(A 1).coeff e=0
  have z:Know 0:=by intro A ha hn;simpa only [one_mul,tr,constantCoeff_eq] using hn 1 (algebra 1).one_mem
  have step (d:Fin 2→₀ℕ) (i:Fin 2) (hh:Know d):Know (d+Finsupp.single i 1):=by
    intro A ha hn;let p:=dual i;let S:=side 1 p
    have hs:S∈algebra 1:=side_mem 1 p
    have h:=hh (S*A-A*S) ((algebra 1).sub_mem ((algebra 1).mul_mem hs ha) ((algebra 1).mul_mem ha hs)) (invisible_comm ha hn p)
    change ((side 1 (dual i)*A-A*side 1 (dual i)) 1).coeff d=0 at h
    rw [symbol_comm _ ha,dual_diff,MvPolynomial.coeff_smul,coeff_pderiv,smul_eq_mul] at h
    have hpos:(0:ℝ)<(d i:ℝ)+1:=by positivity
    rcases mul_eq_zero.mp h with h|h
    · norm_num at h
    · exact (mul_eq_zero.mp h).resolve_right hpos.ne'
  have many (d:Fin 2→₀ℕ) (i:Fin 2) (a:ℕ) (hh:Know d):Know (Finsupp.single i a+d):=by
    induction a with
    | zero=>simpa using hh
    | succ a ih=>
      rw [Finsupp.single_add,add_right_comm];exact step _ i ih
  induction m using Finsupp.induction with
  | zero=>exact z
  | single_add i a d _ _ ih=>exact many d i a ih
/-- Testing against all other center operators is nondegenerate. No positivity
assumption on the fundamentally twisted functional is used. -/
theorem trace_faithful {A:Op} (ha:A∈algebra 1) (hn:Invisible A):A=0:=by
  apply symbol_faithful 1 ha
  ext m;simpa using coeff_separated m A ha hn
section Words
variable {I:Type*}
def wordOp (p:I→Spinor) (w:List I):Op:=(w.map (fun a=>side 1 (p a))).prod
def vac (p:I→Spinor) (w:List I):Symb:=wordOp p w 1
lemma vac_nil (p:I→Spinor):vac p []=1:=rfl
lemma vac_cons (p:I→Spinor) (a:I) (w:List I):vac p (a::w)=side 1 (p a) (vac p w):=by
  simp [vac,wordOp,Module.End.mul_apply]
lemma lin_c (A:Op) (c:ℝ) (f:Symb):A (C c*f)=C c*A f:=by
  rw [show C c*f=c • f by simp [Algebra.smul_def,algebraMap_eq],map_smul,Algebra.smul_def,algebraMap_eq]
lemma diff_word (s:Spinor) (p:I→Spinor) (w:List I):
    diff s (vac p w)=((removeOne w).map (fun r=>C (skew s (p r.1))*vac p r.2)).sum:=by
  induction w with
  | nil=>simp [removeOne,vac_nil,diff_apply]
  | cons a l ih=>
    rw [vac_cons,diff_side,ih,map_list_sum]
    simp only [removeOne,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,lin_c,vac_cons]
def value (p:I→Spinor) (w:List I):ℝ:=tr (wordOp p w)
lemma value_nil (p:I→Spinor):value p []=1:=tr_one
lemma value_cons (p:I→Spinor) (a:I) (w:List I):
    value p (a::w)=((removeOne w).map (fun r=>skew (p a) (p r.1)*value p r.2)).sum:=by
  change constantCoeff (vac p (a::w))=_
  rw [vac_cons,action,diff_word]
  simp [q,map_list_sum,List.map_map,Function.comp_def,value,tr,vac]
lemma remove_spec (w:List I) (r:I×List I) (hr:r∈removeOne w): r.1∈w ∧ r.2.Sublist w:=by
  induction w generalizing r with
  | nil=>simp [removeOne] at hr
  | cons a l ih=>
    simp only [removeOne,List.mem_cons,List.mem_map] at hr
    rcases hr with rfl|⟨s,hs,rfl⟩
    · exact ⟨List.mem_cons_self,List.Sublist.cons a (List.Sublist.refl _)⟩
    · obtain ⟨h₁,h₂⟩:=ih s hs
      exact ⟨List.mem_cons_of_mem _ h₁,h₂.cons_cons a⟩
end Words
variable {n m:ℕ}
open M2CenterFactor (centerMoment centerCov)
lemma forward (p:Fin n→Spinor) (a b:Fin n) (h:a≤b):centerCov p a b=skew (p a) (p b):=by
  rcases lt_or_eq_of_le h with h|rfl
  · simp [centerCov,M2OrderedTransfer.off,h]
  · simp [centerCov,M2OrderedTransfer.off,skew,mul_comm]
lemma center_rec (p:Fin n→Spinor) (a:Fin n) (w:List (Fin n)) (ha:∀b∈w,a≤b):
    centerMoment p (a::w)=((removeOne w).map (fun r=>skew (p a) (p r.1)*centerMoment p r.2)).sum:=by
  cases w with
  | nil=>simp [centerMoment,removeOne]
  | cons b l=>
    have len (r:Fin n×List (Fin n)) (hr:r∈removeOne (b::l)):r.2.length=l.length:=by
      have hh:=M2CenterFactor.removeLen _ hr;simp only [List.length_cons] at hh;omega
    simp only [centerMoment,List.length_cons]
    by_cases he:l.length%2=0
    · rw [if_pos (by omega),show (l.length+1+1)/2=l.length/2+1 by omega,labeledMoment]
      apply congrArg List.sum;apply List.map_congr_left;intro r hr
      rw [len r hr,if_pos he,forward _ _ _ (ha _ (remove_spec _ _ hr).1)]
    · rw [if_neg (by omega)]
      have eq:((removeOne (b::l)).map (fun r=>skew (p a) (p r.1)*(if r.2.length%2=0 then labeledMoment (centerCov p) (r.2.length/2) r.2 else 0))).sum=
          ((removeOne (b::l)).map (fun _=> (0:ℝ))).sum:=by
        apply congrArg List.sum;apply List.map_congr_left;intro r hr;simp [len r hr,he]
      rw [eq];simp
theorem ordered_center (p:Fin n→Spinor) (w:List (Fin n)) (hw:w.Pairwise (·≤·)):
    centerMoment p w=value p w:=by
  generalize hn:w.length=N
  induction N using Nat.strong_induction_on generalizing w with
  | ind N ih=>
    cases w with
    | nil=>simp [centerMoment,value_nil,labeledMoment]
    | cons a w=>
      have hp:=List.pairwise_cons.mp hw
      rw [center_rec _ _ _ hp.1,value_cons]
      apply congrArg List.sum;apply List.map_congr_left;intro r hr
      have len:=M2CenterFactor.removeLen _ hr
      rw [ih r.2.length (by simp only [List.length_cons] at hn;omega) r.2
        (hp.2.sublist (remove_spec _ _ hr).2) rfl]
lemma time_sorted (e:M2OrderedChannels.Exp n):(M2OrderedChannels.lab e).Pairwise (·≤·):=by
  induction n with
  | zero=>simp [M2OrderedChannels.lab]
  | succ m ih=>
    rw [M2OrderedChannels.lab,List.pairwise_append]
    refine ⟨List.pairwise_replicate_of_refl,?_,?_⟩
    · rw [List.pairwise_map];exact (ih _).imp (fun h=>Fin.succ_le_succ_iff.mpr h)
    · intro a ha b hb;have hh:=List.eq_of_mem_replicate ha;subst a;exact Fin.zero_le _
def times (w:List (Fin n)):=M2OrderedChannels.lab (M2CenterFactor.inventory w)
theorem center_weyl (p:Fin n→Spinor) (w:List (Fin n)):
    centerMoment p w=tr (wordOp p (times w)):=by
  rw [←show value p (times w)=tr (wordOp p (times w)) by rfl,←ordered_center p (times w) (time_sorted _)]
  unfold centerMoment times
  rw [M2OrderedChannels.lab_len,M2CenterFactor.deg_inventory]
  split_ifs
  · rw [←wick_is_pairings _ (M2CenterFactor.center_sym p),←wick_is_pairings _ (M2CenterFactor.center_sym p)]
    unfold word;rw [M2CenterFactor.inventory_prod]
  · rfl
/-- Weyl symbolization is a linear isomorphism; with the proved Bopp action
this specifies the complete polynomial Weyl algebra rather than just a
representation satisfying its commutator. -/
def symbol (e:ℝ):(algebra e)→ₗ[ℝ]Symb where
  toFun a:=(a:Op) 1
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def symbols (e:ℝ):(algebra e)≃ₗ[ℝ]Symb:=LinearEquiv.ofBijective (symbol e) ⟨by
  intro A B h
  apply Subtype.ext
  exact sub_eq_zero.mp (symbol_faithful e ((algebra e).sub_mem A.property B.property) (sub_eq_zero.mpr h)),by
  intro f;obtain ⟨A,ha,he⟩:=all_symbols e f;exact ⟨⟨A,ha⟩,he⟩⟩
def gen (p:Spinor):algebra 1:=⟨side 1 p,side_mem 1 p⟩
theorem symbol_generator (p:Spinor) (A:algebra 1):
    symbols 1 (gen p*A)=q p*symbols 1 A+diff p (symbols 1 A):=by
  change side 1 p ((A:Op) 1)=q p*((A:Op) 1)+diff p ((A:Op) 1)
  simp [action]
theorem full_weyl_casimir (p:Fin n→Spinor) (is:Fin m→Fin n) (k:Fin m→ℕ):
    M2FullTraces.fullCorrelator p is k=∑σ:M2FullTraces.Choices k,
      M2FullTraces.weight σ*tr (wordOp p (times (M2FullTraces.centers is σ)))*
      (4^(M2FullTraces.relatives is σ).length*MesonExtremalOPE.tr 0
        (MesonPolarization.ordered 0 ( (times (M2FullTraces.relatives is σ)).map p))):=by
  rw [M2FullTraces.full_ordered_algebra];simp_rw [center_weyl];rfl
#print axioms trace_faithful
#print axioms symbol_generator
#print axioms full_weyl_casimir
end
end AdS4CFT3.M2CenterWeyl
