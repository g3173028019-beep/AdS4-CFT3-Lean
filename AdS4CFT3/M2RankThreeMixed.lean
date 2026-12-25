import AdS4CFT3.M2QuinticFischer
import AdS4CFT3.M2QuinticTransform
import AdS4CFT3.M2GeneralStressFour
/-! # Interacting three-M2 mixed O₂×O₃ extremal protected OPE -/
namespace AdS4CFT3.M2RankThreeMixed
noncomputable section
open Real MeasureTheory M2MatrixWard M2CubicPrimitive M2FiniteCenter M2RankThreeCubic M2RankThreeMeasure
open M2RankThreeIntegral M2QuarticTransform M2QuinticTransform M2QuinticFischer M2FlavorRotation
open MvPolynomial Finset MesonPolarization
def radius (z:Config 3):ℝ:=pattern (sechG z 0 1) (sechG z 0 2) (sechG z 1 2)
def qnorm5 (u v:ℝ):ℝ:=pattern (M2RankThreeMeasure.S u) (M2RankThreeMeasure.S (u+v)) (M2RankThreeMeasure.S v)
lemma chart5 (u v s:ℝ):radius (coord (xyz u v s))=qnorm5 u v:=by
  have a(i j:Fin 3):arg (coord (xyz u v s)) i j=((xyz u v s) i-(xyz u v s) j)/2:=by
    unfold arg coord;field_simp [ne_of_gt Real.pi_pos] <;>ring
  simp only [radius,sechG,a]
  have e₁:(xyz u v s 0-xyz u v s 1)/2= -u:=by dsimp [xyz];ring
  have e₂:(xyz u v s 0-xyz u v s 2)/2= -(u+v):=by dsimp [xyz];ring
  have e₃:(xyz u v s 1-xyz u v s 2)/2= -v:=by dsimp [xyz];ring
  rw [e₁,e₂,e₃];simp only [Real.cosh_neg,qnorm5,M2RankThreeMeasure.S]

def leg (n:ℕ) (x:ℝ):ℝ:=g x*(M2RankThreeMeasure.S x)^n
@[fun_prop] lemma lcont (n:ℕ):Continuous (leg n):=cont_g.mul (cont_S.pow n)
lemma lbounds (n:ℕ) (x:ℝ):0≤leg n x ∧ leg n x≤g x:=
    ⟨mul_nonneg (gb x).1 (pow_nonneg (Sb _).1.le _),
      mul_le_of_le_one_right (gb x).1 (pow_le_one₀ (Sb x).1.le (Sb x).2)⟩
lemma lbound (n:ℕ) (x:ℝ):‖leg n x‖≤1:=by rw [Real.norm_of_nonneg (lbounds n x).1];exact (lbounds n x).2.trans (g_le x)
lemma lint (n:ℕ):Integrable (leg n):=g_int.mono' (lcont n).aestronglyMeasurable
    (.of_forall fun x=>by rw [Real.norm_of_nonneg (lbounds n x).1];exact (lbounds n x).2)
lemma leven (n:ℕ) (x:ℝ):leg n (-x)=leg n x:=by simp [leg,g_even,AS]
abbrev Term:=ℕ×ℕ×ℕ
def fn (a:Term) (p:ℝ×ℝ):ℝ:=leg a.1 p.1*leg a.2.1 p.2*leg a.2.2 (p.1+p.2)
def value (a:Term):ℝ:=Tri (leg a.1) (leg a.2.1) (leg a.2.2)
lemma swap (a b c:ℕ):value (a,b,c)=value (b,a,c):=by
  let F:=fn (b,a,c)
  have hp:MeasurePreserving (Prod.swap:ℝ×ℝ→ℝ×ℝ) ((volume:Measure ℝ).prod volume) ((volume:Measure ℝ).prod volume):=Measure.measurePreserving_swap
  have hc:Continuous F:=by unfold F fn;fun_prop (disch:=exact lcont _)
  have hh:=integral_map (μ:=(volume:Measure ℝ).prod volume) hp.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hp.map_eq] at hh
  calc _=∫p:ℝ×ℝ,F p.swap:=by unfold value Tri;apply integral_congr_ae;exact .of_forall fun p=>by dsimp [F,fn];rw [add_comm p.2];ring
       _=_:=hh.symm
lemma rotate (a b c:ℕ):value (b,c,a)=value (a,b,c):=by
  let F:=fn (a,b,c)
  have hp:=measurePreserving_add_prod_neg_right (volume:Measure ℝ) volume
  have hc:Continuous F:=by unfold F fn;fun_prop (disch:=exact lcont _)
  have hh:=integral_map (μ:=(volume:Measure ℝ).prod volume) hp.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hp.map_eq] at hh
  calc _=∫p:ℝ×ℝ,F (p.1+p.2,-p.1):=by unfold value Tri;apply integral_congr_ae;exact .of_forall fun p=>by dsimp [F,fn];rw [leven,show p.1+p.2+-p.1=p.2 by ring];ring
       _=_:=hh.symm

abbrev Weighted:=ℝ×Term
def fs:List Weighted→(ℝ×ℝ)→ℝ
| [],_=>0
| t::l,p=>t.1*fn t.2 p+fs l p
lemma fs_int (l:List Weighted):Integrable (fs l):=by
  induction l with
  | nil=>exact integrable_zero _ _ _
  | cons t l ih=>exact ((tri_int (lint t.2.1) (lint t.2.2.1) (lcont t.2.2.2) (lbound t.2.2.2)).const_mul t.1).add ih
def sums (l:List Weighted):ℝ:=(l.map (fun t=>t.1*value t.2)).sum
lemma program (l:List Weighted):(∫p:ℝ×ℝ,fs l p)=sums l:=by
  induction l with
  | nil=>simp [fs,sums]
  | cons t l ih=>
    change (∫p:ℝ×ℝ,t.1*fn t.2 p+fs l p)=t.1*value t.2+sums l
    have hi:Integrable (fn t.2):=tri_int (lint t.2.1) (lint t.2.2.1) (lcont t.2.2.2) (lbound t.2.2.2)
    rw [integral_add (hi.const_mul _) (fs_int _),integral_const_mul,ih];rfl
def census:List Weighted:=[(64,0,0,0),(64,2,0,0),(64,0,2,0),(64,0,0,2),(96,4,0,0),(96,0,4,0),(96,0,0,4),
    (24,2,2,0),(24,2,0,2),(24,0,2,2),(72,1,1,1),(144,3,1,1),(144,1,3,1),(144,1,1,3)]
lemma census_eval:sums census=64*Tri g g g+192*Tri j g g+288*Tri k4 g g+72*Tri j j g+
    72*Tri h h h+432*Tri l3 h h:=by
  have l0:leg 0=M2RankThreeMeasure.g:=by funext x;simp [leg]
  have l1:leg 1=h:=by funext x;simp [leg,h]
  have l2:leg 2=j:=rfl
  have l3':leg 3=l3:=rfl
  have l4:leg 4=k4:=rfl
  simp only [sums,census,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [swap 0 2 0,rotate 2 0 0,swap 0 4 0,rotate 4 0 0,rotate 2 2 0,←rotate 0 2 2,swap 1 3 1,rotate 3 1 1]
  simp only [value,l0,l1,l2,l3',l4];ring
theorem mixed_integral:paired mixed mixed=8*(4849-1540*π)/(5*(π-3)):=by
  let B:=pairedBC mixed mixed
  have he(x:Config 3):B (coord x)=radius (coord x):=fixed_mixed _
  have hi:=gap_integrable B;simp_rw [he] at hi
  change (∫x:Config 3,QuantumGas.minor 1 x*B (coord x))/den 3=_
  simp_rw [he]
  have eq(p:ℝ×ℝ):g p.1*g p.2*g (p.1+p.2)*qnorm5 p.1 p.2=fs census p:=by
    simp [fs,fn,census,leg,qnorm5,pattern];ring
  rw [general_average (fun x=>radius (coord x)) qnorm5 (by unfold radius pattern sechG arg coord;fun_prop (disch:=intro x;positivity)) hi chart5]
  simp_rw [eq]
  rw [program,census_eval,gas_mass,integral_ggg,integral_jgg,integral_kgg,integral_jjg,integral_hhh,integral_lhh]
  have hp:pref≠0:=by unfold pref;positivity
  have hh:π-3≠0:=by linarith [pi_gt_three]
  field_simp [hp,pi_ne_zero,hh];ring

/-- Newton's identities in rank three force the nominal degree-five single trace
to be 5/6 times the M2QuinticFischer.mixed multitrace, not a second primitive state. -/
lemma newton_five (A:Mat 3 ℝ) (ht:A.trace=0):6*(A^5).trace=5*(A^2).trace*(A^3).trace:=by
  open M2TraceExclusion in
    have a:=real_newton A 0
    have b:=real_newton A 1
    have c:=real_newton A 2
    have d:=real_newton A 4
    have h4:minor A 4=0:=minor_large _ (by decide)
    have h5:minor A 5=0:=minor_large _ (by decide)
    norm_num [sum_range_succ,ht,h4,h5] at a b c d
    rw [a] at c d
    simp only [mul_zero,add_zero,zero_add,sub_zero] at c d
    rw [d,b,c];ring
theorem degree_five_exclusion:rel 3 5=(5/6:ℝ) • M2QuinticFischer.mixed:=by
  apply MvPolynomial.funext;intro v
  change aeval v (rel 3 5)=aeval v ((5/6:ℝ) • M2QuinticFischer.mixed)
  rw [M2QuinticFischer.mixed,map_smul,map_mul,smul_eq_mul]
  simp only [rel,primitive];rw [map_trPower,map_trPower,map_trPower];unfold trPower
  linear_combination (newton_five (strip ((generic 3).map (aeval v))) (strip_tr _ (by decide)))/6
def fused235 (z:Config 3):ℝ:=vacuum ((trR z e0 2*trR z e0 3)*(trR z e1 2*trR z e1 3))
lemma fused_fixed (z:Config 3):fused235 z=ev z (pairedBC M2QuinticFischer.mixed M2QuinticFischer.mixed):=by
  have hu:W z M2QuinticFischer.mixed=trR z e0 2*trR z e0 3:=by
    rw [M2QuinticFischer.mixed,W_lift,map_mul,←W_lift,←W_lift,cubic_up]
    exact congrArg (fun u=>u*trR z e0 3) (show W z (rel 3 2)=trR z e0 2 from actual_rel z 2)
  have hd:Wstar z M2QuinticFischer.mixed=trR z e1 2*trR z e1 3:=by
    rw [M2QuinticFischer.mixed,dlift_eq,map_mul,←dlift_eq,←dlift_eq,M2RankThreeExtremal.opposite,cubic_down]
  rw [fused235,←hu,←hd,operator_norm]
def three235:ℝ:=(∫x:Config 3,QuantumGas.minor 1 x*fused235 (coord x))/den 3
theorem physical_three235:three235=paired M2QuinticFischer.mixed M2QuinticFischer.mixed:=by
  unfold three235;simp_rw [fused_fixed];rfl
theorem normalized235:three235^2/(paired (rel 3 2) (rel 3 2)*paired (primitive 3) (primitive 3)*paired M2QuinticFischer.mixed M2QuinticFischer.mixed)=
    4*(4849-1540*π)*(π-3)/(5*(111-35*π)*(10*π-31)):=by
  rw [physical_three235,mixed_integral,M2RankThreeStress.relative_quadratic,exact_cubic_pairing]
  have hh:π-3≠0:=by linarith [pi_gt_three]
  have h2:10*π-31≠0:=by linarith [pi_gt_d2]
  have h3:111-35*π≠0:=by linarith [pi_lt_d2]
  have h5:4849-1540*π≠0:=by linarith [pi_lt_d4]
  field_simp [hh,h2,h3,h5] <;>ring
section Projector
variable {I:Type*} [Fintype I] [DecidableEq I]
def rowUp (s:Finset I) (i:I):Spinor:=if i∈s then e0 else e1
def rowDual (s:Finset I) (i:I):Spinor:=if i∈s then e1 else -e0
lemma unitPair (s t:Finset I):∏i,skew (rowUp s i) (rowDual t i)=if s=t then 1 else 0:=by
  by_cases he:s=t
  · subst t;rw [if_pos rfl];apply prod_eq_one;intro i _
    by_cases hi:i∈s <;>norm_num [rowUp,rowDual,hi,skew,e0,e1]
  · rw [if_neg he];have hx:∃i,¬(i∈s ↔ i∈t):=by by_contra! hf;exact he (Finset.ext hf)
    obtain ⟨i,hi⟩:=hx;apply prod_eq_zero (mem_univ i)
    by_cases hs:i∈s <;>by_cases ht:i∈t <;>simp_all [rowUp,rowDual,skew,e0,e1]
/-- Exact maximal-spin symmetric tensor projector in the reflected (p,q ; q,p)
extremal weight frame, averaging all inequivalent slots. -/
def shuffle (s:Finset I):ℝ:=
    (∑t∈(univ:Finset I).powersetCard s.card,∏i,skew (rowUp s i) (rowDual t i))/
    (((univ:Finset I).powersetCard s.card).card:ℝ)
theorem highest_shuffle (s:Finset I):shuffle s=1/((Fintype.card I).choose s.card:ℝ):=by
  have hs:s∈(univ:Finset I).powersetCard s.card:=mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  simp [shuffle,unitPair,hs,eq_comm,Finset.card_powersetCard]
end Projector
def twoslots:Finset (Fin 5):={0,1}
lemma clebsch235:(2:ℝ)^5*shuffle twoslots=16/5:=by
  rw [highest_shuffle];norm_num [twoslots,Nat.choose]
/-- The factor 2^(2Δ) is the external 3d/1d block convention (Agmon et al. (3.13));
the highest-weight projector and matrix-theory three-point function are calculated,
not taken from the quoted OPE table. -/
theorem Bplus235:(2:ℝ)^5*shuffle twoslots*
    (three235^2/(paired (rel 3 2) (rel 3 2)*paired (primitive 3) (primitive 3)*paired M2QuinticFischer.mixed M2QuinticFischer.mixed))=
    64*(4849-1540*π)*(π-3)/(25*(111-35*π)*(10*π-31)):=by
  rw [clebsch235,normalized235]
  have h2:10*π-31≠0:=by linarith [pi_gt_d2]
  have h3:111-35*π≠0:=by linarith [pi_lt_d2]
  field_simp [h2,h3] <;>ring
#print axioms degree_five_exclusion
#print axioms mixed_integral
#print axioms Bplus235

end
end AdS4CFT3.M2RankThreeMixed

