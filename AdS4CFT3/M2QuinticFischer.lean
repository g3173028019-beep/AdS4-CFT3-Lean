import AdS4CFT3.M2RankThreeExtremal
/-! # Sparse, balanced three-color Fischer words for a mixed protected norm -/
namespace AdS4CFT3.M2QuinticFischer
noncomputable section
open M2MatrixWard M2CubicPrimitive M2FiniteCenter M2RankThreeCubic MvPolynomial GaussianWickQuadratic Real AddMonoidAlgebra
abbrev Row:=List (Color 3)×ℤ
def coeff (r:Row):ℝ:=(r.2:ℝ)/27
def asPoly (r:Row):P 3:=C (coeff r)*GaussianWickQuadratic.word r.1
def formal (l:List Row):P 3:=(l.map asPoly).sum
lemma asMono (r:Row):asPoly r=monomial (ex r.1) (coeff r):=by rw [asPoly,word_mono,C_mul_monomial,mul_one]
lemma entry (r:Row) (e:Index 3):(asPoly r).coeff e=if ex r.1=e then coeff r else 0:=by
  rw [asMono,coeff_monomial];simp only [eq_comm]
lemma vanish (l:List Row) (e:Index 3) (hh:∀r∈l,ex r.1≠e):(formal l).coeff e=0:=by
  induction l with
  | nil=>simp [formal]
  | cons r l ih=>
    change (asPoly r+formal l).coeff e=0
    rw [coeff_add,Finsupp.add_apply,entry,if_neg (hh _ (by simp)),zero_add];exact ih (fun a ha=>hh a (by simp [ha]))
lemma extract (l:List Row) (hh:l.Pairwise (fun a b=>ex a.1≠ex b.1)) (r:Row) (hr:r∈l):
    (formal l).coeff (ex r.1)=coeff r:=by
  induction l with
  | nil=>simp at hr
  | cons a l ih=>
    obtain ⟨ha,hl⟩:=List.pairwise_cons.mp hh
    rcases List.mem_cons.mp hr with rfl|hr
    · change (asPoly r+formal l).coeff (ex r.1)=_
      rw [coeff_add,Finsupp.add_apply,entry,if_pos rfl,vanish l _ (fun b hb=>(ha b hb).symm),add_zero]
    · change (asPoly a+formal l).coeff (ex r.1)=_
      rw [coeff_add,Finsupp.add_apply,entry,if_neg (ha r hr),zero_add,ih hl hr]
def code (s:List (Color 3)):ℕ:=(s.map fun c=>6^num c).sum
lemma code_ex {s t:List (Color 3)} (hh:ex s=ex t):code s=code t:=by
  let L:Index 3→ₗ[ℕ]ℕ:=Finsupp.linearCombination ℕ (fun c:Color 3=>6^(num c))
  have cs (v:List (Color 3)):L (ex v)=code v:=by
    induction v with
    | nil=>simp [code,ex_nil]
    | cons c v ih=>rw [ex_cons,map_add,ih];simp only [code,List.map_cons,List.sum_cons];congr 1;simp [L]
  rw [←cs,←cs,hh]
def mult:List (Color 3)→ℕ | []=>1 | c::l=>(l.count c+1)*mult l
lemma ex_count (l:List (Color 3)) (i:Color 3):ex l i=l.count i:=by simp [ex,Multiset.toFinsupp_apply]
lemma mass_word (z:Config 3) (l:List (Color 3)):mass z (ex l)=
    (mult l:ℝ)*(l.map (k z)).prod:=by
  induction l with
  | nil=>simp [ex_nil,mass_zero,mult]
  | cons c l ih=>
    rw [ex_cons,add_comm,mass_step,ih,ex_count];simp only [mult,List.map_cons,List.prod_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_one,k];ring
def balanced (w:List (Color 3)):Prop:=∀i:Fin 3,(w.map Prod.fst).count i=(w.map Prod.snd).count i
instance(w:List (Color 3)):Decidable (balanced w):=Fintype.decidableForallFintype
lemma frequencies (f:Fin 3→ℝ) (w:List (Fin 3)):(w.map f).sum=
    w.count 0*f 0+w.count 1*f 1+w.count 2*f 2:=by
  induction w with
  | nil=>simp
  | cons c w ih=>fin_cases c <;>simp [List.count_cons,ih] <;>ring
lemma flow (z:Config 3) (w:List (Color 3)) (wh:balanced w):
    (w.map fun c=>arg z c.1 c.2).sum=0:=by
  have full(l:List (Color 3)):(l.map fun c=>arg z c.1 c.2).sum=
      π*((l.map (z ∘ Prod.fst)).sum-(l.map (z ∘ Prod.snd)).sum):=by
    induction l with | nil=>simp | cons c l ih=>rw [List.map_cons,List.sum_cons,ih];simp only [List.map_cons,List.sum_cons,arg,Function.comp_apply];ring
  rw [full,←List.map_map,←List.map_map,frequencies,frequencies,wh 0,wh 1,wh 2,sub_self,mul_zero]
def edge (a b c:ℝ):Color 3→ℝ
| (0,1) | (1,0)=>a
| (0,2) | (2,0)=>b
| (1,2) | (2,1)=>c
| _=>1
lemma edge_val (z:Config 3) (r:Color 3):sechG z r.1 r.2=edge (sechG z 0 1) (sechG z 0 2) (sechG z 1 2) r:=by
  obtain ⟨i,j⟩:=r;fin_cases i <;>fin_cases j
  · norm_num [edge,sechG,arg]
  · rfl
  · rfl
  · exact sech_swap z 0 1
  · norm_num [edge,sechG,arg]
  · rfl
  · exact sech_swap z 0 2
  · exact sech_swap z 1 2
  · norm_num [edge,sechG,arg]
lemma edge_prod (z:Config 3) (w:List (Color 3)) (wh:balanced w):
    (w.map (k z)).prod=(w.map (edge (sechG z 0 1) (sechG z 0 2) (sechG z 1 2))).prod:=by
  have h(l:List (Color 3)):(l.map (k z)).prod=exp ((l.map (fun c=>arg z c.1 c.2)).sum)*
      (l.map (edge (sechG z 0 1) (sechG z 0 2) (sechG z 1 2))).prod:=by
    induction l with | nil=>simp | cons a w ih=>simp only [List.map_cons,List.prod_cons,List.sum_cons,exp_add,ih];rw [show k z a=exp (arg z a.1 a.2)*sechG z a.1 a.2 from cand _ _ _,edge_val];ring
  rw [h,flow _ _ wh,exp_zero,one_mul]
def gram (a b c:ℝ) (l:List Row):ℝ:= (l.map fun r=>(coeff r)^2 * (mult r.1:ℝ) * (r.1.map (edge a b c)).prod).sum
lemma diagonal (z:Config 3) (l:List Row) (hh:l.Pairwise (fun r t=>ex r.1≠ex t.1))
    (hbal:∀r∈l,balanced r.1):
    ev z (pairedBC (formal l) (formal l))=gram (sechG z 0 1) (sechG z 0 2) (sechG z 1 2) l:=by
  rw [score_eq];change score z (formal l) (l.map asPoly).sum=_
  rw [map_list_sum,gram,List.map_map];apply congrArg List.sum;apply List.map_congr_left
  intro r hr
  rw [Function.comp_apply,asMono]
  change Finsupp.linearCombination ℝ (fun e:Index 3=>(formal l).coeff e*mass z e) (Finsupp.single _ _)=_
  simp only [Finsupp.linearCombination_single,smul_eq_mul,extract _ hh r hr,mass_word,edge_prod z _ (hbal r hr)];ring

def batch0:List Row:=[
  ([(0,0),(0,0),(0,0),(0,0),(0,0)],4),
  ([(0,0),(0,0),(0,0),(0,0),(1,1)],(-10)),
  ([(0,0),(0,0),(0,0),(0,0),(2,2)],(-10)),
  ([(0,0),(0,0),(0,0),(0,1),(1,0)],30),
  ([(0,0),(0,0),(0,0),(0,2),(2,0)],30),
  ([(0,0),(0,0),(0,0),(1,1),(1,1)],4),
  ([(0,0),(0,0),(0,0),(1,1),(2,2)],32),
  ([(0,0),(0,0),(0,0),(1,2),(2,1)],(-24)),
  ([(0,0),(0,0),(0,0),(2,2),(2,2)],4),
  ([(0,0),(0,0),(0,1),(1,0),(1,1)],(-18)),
  ([(0,0),(0,0),(0,1),(1,0),(2,2)],(-72)),
  ([(0,0),(0,0),(0,1),(1,2),(2,0)],54)]
def batch1:List Row:=[
  ([(0,0),(0,0),(0,2),(1,0),(2,1)],54),
  ([(0,0),(0,0),(0,2),(1,1),(2,0)],(-72)),
  ([(0,0),(0,0),(0,2),(2,0),(2,2)],(-18)),
  ([(0,0),(0,0),(1,1),(1,1),(1,1)],4),
  ([(0,0),(0,0),(1,1),(1,1),(2,2)],(-24)),
  ([(0,0),(0,0),(1,1),(1,2),(2,1)],36),
  ([(0,0),(0,0),(1,1),(2,2),(2,2)],(-24)),
  ([(0,0),(0,0),(1,2),(2,1),(2,2)],36),
  ([(0,0),(0,0),(2,2),(2,2),(2,2)],4),
  ([(0,0),(0,1),(0,1),(1,0),(1,0)],54),
  ([(0,0),(0,1),(0,2),(1,0),(2,0)],108),
  ([(0,0),(0,1),(1,0),(1,1),(1,1)],(-18))]
def batch2:List Row:=[
  ([(0,0),(0,1),(1,0),(1,1),(2,2)],72),
  ([(0,0),(0,1),(1,0),(1,2),(2,1)],(-54)),
  ([(0,0),(0,1),(1,0),(2,2),(2,2)],36),
  ([(0,0),(0,1),(1,1),(1,2),(2,0)],(-54)),
  ([(0,0),(0,1),(1,2),(2,0),(2,2)],(-54)),
  ([(0,0),(0,2),(0,2),(2,0),(2,0)],54),
  ([(0,0),(0,2),(1,0),(1,1),(2,1)],(-54)),
  ([(0,0),(0,2),(1,0),(2,1),(2,2)],(-54)),
  ([(0,0),(0,2),(1,1),(1,1),(2,0)],36),
  ([(0,0),(0,2),(1,1),(2,0),(2,2)],72),
  ([(0,0),(0,2),(1,2),(2,0),(2,1)],(-54)),
  ([(0,0),(0,2),(2,0),(2,2),(2,2)],(-18))]
def batch3:List Row:=[
  ([(0,0),(1,1),(1,1),(1,1),(1,1)],(-10)),
  ([(0,0),(1,1),(1,1),(1,1),(2,2)],32),
  ([(0,0),(1,1),(1,1),(1,2),(2,1)],(-72)),
  ([(0,0),(1,1),(1,1),(2,2),(2,2)],(-24)),
  ([(0,0),(1,1),(1,2),(2,1),(2,2)],72),
  ([(0,0),(1,1),(2,2),(2,2),(2,2)],32),
  ([(0,0),(1,2),(1,2),(2,1),(2,1)],(-108)),
  ([(0,0),(1,2),(2,1),(2,2),(2,2)],(-72)),
  ([(0,0),(2,2),(2,2),(2,2),(2,2)],(-10)),
  ([(0,1),(0,1),(1,0),(1,0),(1,1)],54),
  ([(0,1),(0,1),(1,0),(1,0),(2,2)],(-108)),
  ([(0,1),(0,1),(1,0),(1,2),(2,0)],162)]
def batch4:List Row:=[
  ([(0,1),(0,2),(1,0),(1,0),(2,1)],162),
  ([(0,1),(0,2),(1,0),(1,1),(2,0)],(-54)),
  ([(0,1),(0,2),(1,0),(2,0),(2,2)],(-54)),
  ([(0,1),(0,2),(1,2),(2,0),(2,0)],162),
  ([(0,1),(1,0),(1,1),(1,1),(1,1)],30),
  ([(0,1),(1,0),(1,1),(1,1),(2,2)],(-72)),
  ([(0,1),(1,0),(1,1),(1,2),(2,1)],108),
  ([(0,1),(1,0),(1,1),(2,2),(2,2)],36),
  ([(0,1),(1,0),(1,2),(2,1),(2,2)],(-54)),
  ([(0,1),(1,0),(2,2),(2,2),(2,2)],(-24)),
  ([(0,1),(1,1),(1,1),(1,2),(2,0)],54),
  ([(0,1),(1,1),(1,2),(2,0),(2,2)],(-54))]
def batch5:List Row:=[
  ([(0,1),(1,2),(1,2),(2,0),(2,1)],162),
  ([(0,1),(1,2),(2,0),(2,2),(2,2)],54),
  ([(0,2),(0,2),(1,0),(2,0),(2,1)],162),
  ([(0,2),(0,2),(1,1),(2,0),(2,0)],(-108)),
  ([(0,2),(0,2),(2,0),(2,0),(2,2)],54),
  ([(0,2),(1,0),(1,1),(1,1),(2,1)],54),
  ([(0,2),(1,0),(1,1),(2,1),(2,2)],(-54)),
  ([(0,2),(1,0),(1,2),(2,1),(2,1)],162),
  ([(0,2),(1,0),(2,1),(2,2),(2,2)],54),
  ([(0,2),(1,1),(1,1),(1,1),(2,0)],(-24)),
  ([(0,2),(1,1),(1,1),(2,0),(2,2)],36),
  ([(0,2),(1,1),(1,2),(2,0),(2,1)],(-54))]
def batch6:List Row:=[
  ([(0,2),(1,1),(2,0),(2,2),(2,2)],(-72)),
  ([(0,2),(1,2),(2,0),(2,1),(2,2)],108),
  ([(0,2),(2,0),(2,2),(2,2),(2,2)],30),
  ([(1,1),(1,1),(1,1),(1,1),(1,1)],4),
  ([(1,1),(1,1),(1,1),(1,1),(2,2)],(-10)),
  ([(1,1),(1,1),(1,1),(1,2),(2,1)],30),
  ([(1,1),(1,1),(1,1),(2,2),(2,2)],4),
  ([(1,1),(1,1),(1,2),(2,1),(2,2)],(-18)),
  ([(1,1),(1,1),(2,2),(2,2),(2,2)],4),
  ([(1,1),(1,2),(1,2),(2,1),(2,1)],54),
  ([(1,1),(1,2),(2,1),(2,2),(2,2)],(-18)),
  ([(1,1),(2,2),(2,2),(2,2),(2,2)],(-10))]
def batch7:List Row:=[
  ([(1,2),(1,2),(2,1),(2,1),(2,2)],54),
  ([(1,2),(2,1),(2,2),(2,2),(2,2)],30),
  ([(2,2),(2,2),(2,2),(2,2),(2,2)],4)]
def rows:List Row:=batch0++batch1++batch2++batch3++batch4++batch5++batch6++batch7
def mixed:P 3:=rel 3 2*primitive 3
set_option maxRecDepth 9000 in
set_option maxHeartbeats 2400000 in
lemma literal_mixed:mixed=formal rows:=by
  unfold mixed;rw [M2RankThreeCubic.literal,rel_raw];apply MvPolynomial.funext;intro v
  norm_num [formal,rows,batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,asPoly,coeff,GaussianWickQuadratic.word,M2RankThreeCubic.poly,M2RankThreeCubic.labels,M2RankThreeCubic.polyT,M2RankThreeCubic.coeffT,
    scalar,M2TraceExclusion.p,generic,Matrix.trace,Matrix.diag,Finset.sum_range_succ,Fin.sum_univ_succ,
    pow_succ,Matrix.mul_apply,Matrix.one_apply,algebraMap_eq] <;>ring
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
lemma rows_sep:rows.Pairwise (fun r t=>ex r.1≠ex t.1):=by
  have hh:rows.Pairwise (fun r t=>code r.1≠code t.1):=by decide +kernel
  exact hh.imp (fun {_ _} h he=>h (code_ex he))
lemma rows_bal:∀r∈rows,balanced r.1:=by decide +kernel
def pattern (a b c:ℝ):ℝ:=64+64*(a^2+b^2+c^2)+96*(a^4+b^4+c^4)+24*(a^2*b^2+a^2*c^2+b^2*c^2)+
    72*a*b*c+144*a*b*c*(a^2+b^2+c^2)
lemma radial0 (a b c:ℝ):gram a b c batch0=5832/729*a*b*c+16416/729*a^2+13248/729+5400/729*b^2+3456/729*c^2:=by
  norm_num [gram,batch0,coeff,mult,List.count_cons,edge] <;>ring
lemma radial1 (a b c:ℝ):gram a b c batch1=5832/729*a*b*c+648/729*a^2+11664/729*a^2*b^2+11664/729*a^4+11016/729*b^2+4992/729+5184/729*c^2:=by
  norm_num [gram,batch1,coeff,mult,List.count_cons,edge] <;>ring
lemma radial2 (a b c:ℝ):gram a b c batch2=11664/729*a*b*c+7776/729*a^2+2916/729*a^2*c^2+11664/729*b^4+8424/729*b^2+2916/729*b^2*c^2:=by
  norm_num [gram,batch2,coeff,mult,List.count_cons,edge] <;>ring
lemma radial3 (a b c:ℝ):gram a b c batch3=52488/729*a^3*b*c+58320/729*a^4+19392/729+25920/729*c^2+46656/729*c^4:=by
  norm_num [gram,batch3,coeff,mult,List.count_cons,edge] <;>ring
lemma radial4 (a b c:ℝ):gram a b c batch4=8748/729*a*b*c+52488/729*a*b^3*c+21816/729*a^2+14580/729*a^2*c^2+5832/729*a^2*b^2+52488/729*a^3*b*c:=by
  norm_num [gram,batch4,coeff,mult,List.count_cons,edge] <;>ring
lemma radial5 (a b c:ℝ):gram a b c batch5=20412/729*a*b*c+104976/729*a*b*c^3+52488/729*a*b^3*c+58320/729*b^4+6048/729*b^2+2916/729*b^2*c^2:=by
  norm_num [gram,batch5,coeff,mult,List.count_cons,edge] <;>ring
lemma radial6 (a b c:ℝ):gram a b c batch6=15768/729*b^2+11664/729*b^2*c^2+7104/729+6696/729*c^2+11664/729*c^4:=by
  norm_num [gram,batch6,coeff,mult,List.count_cons,edge] <;>ring
lemma radial7 (a b c:ℝ):gram a b c batch7=11664/729*c^4+5400/729*c^2+1920/729:=by
  norm_num [gram,batch7,coeff,mult,List.count_cons,edge] <;>ring
lemma gram_join (a b c:ℝ) (l r:List Row):gram a b c (l++r)=gram a b c l+gram a b c r:=by simp [gram]
lemma gram_rows (a b c:ℝ):gram a b c rows=pattern a b c:=by
  simp only [rows,gram_join,radial0,radial1,radial2,radial3,radial4,radial5,radial6,radial7,pattern];ring
theorem fixed_mixed (z:Config 3):ev z (pairedBC mixed mixed)=pattern (sechG z 0 1) (sechG z 0 2) (sechG z 1 2):=by
  rw [literal_mixed,diagonal z rows rows_sep rows_bal,gram_rows]
#print axioms fixed_mixed

end
end AdS4CFT3.M2QuinticFischer

