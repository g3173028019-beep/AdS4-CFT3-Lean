import AdS4CFT3.M2RankThreeIntegral
/-! # The genuine finite-three-brane relative quadratic stress norm -/
namespace AdS4CFT3.M2RankThreeStress
noncomputable section
open M2MatrixWard M2CubicPrimitive M2FiniteCenter M2RankThreeCubic M2RankThreeMeasure
open MvPolynomial AddMonoidAlgebra Finset Real MeasureTheory
open scoped BigOperators
abbrev Sh:=Color 3×Color 3
abbrev Lb:=Sh×ℤ
def terms:List Lb:=[(((0,0),(0,0)),2),(((1,1),(1,1)),2),(((2,2),(2,2)),2),
  (((0,0),(1,1)),-2),(((0,0),(2,2)),-2),(((1,1),(2,2)),-2),
  (((0,1),(1,0)),6),(((0,2),(2,0)),6),(((1,2),(2,1)),6)]
def occ2 (s:Sh):Index 3:=Finsupp.single s.1 1+Finsupp.single s.2 1
def c2 (l:Lb):ℝ:=l.2/3
def T2 (l:Lb):P 3:=monomial (occ2 l.1) (c2 l)
def P2 (ls:List Lb):P 3:=(ls.map T2).sum
lemma variable_form (l:Lb):T2 l=C (c2 l)*X l.1.1*X l.1.2:=by
  simp [T2,occ2,X,C_mul_monomial,monomial_mul_monomial]
lemma literal:rel 3 2=P2 terms:=by
  rw [rel_raw];apply MvPolynomial.funext;intro v
  norm_num [P2,terms,variable_form,c2,scalar,M2TraceExclusion.p,generic,Matrix.trace,Matrix.diag,
    Finset.sum_range_succ,Fin.sum_univ_succ,pow_succ,Matrix.mul_apply,Matrix.one_apply,algebraMap_eq] <;>ring
def key (s:Sh):ℕ:=3^(num s.1)+3^(num s.2)
lemma distinct:terms.Pairwise (fun u v=>occ2 u.1≠occ2 v.1):=by
  have h:terms.Pairwise (fun u v=>key u.1≠key v.1):=by decide +kernel
  apply h.imp;intro u v hn he;apply hn
  let L:Index 3→ₗ[ℕ]ℕ:=Finsupp.linearCombination ℕ (fun c:Color 3=>3^(num c))
  simpa [L,occ2,key] using congrArg L he
lemma coeff_T2 (e:Index 3) (l:Lb):(T2 l).coeff e=if occ2 l.1=e then c2 l else 0:=by
  rw [T2,coeff_monomial];simp only [eq_comm]
lemma read_off (ls:List Lb) (e:Index 3) (h:∀l∈ls,occ2 l.1≠e):(P2 ls).coeff e=0:=by
  induction ls with
  | nil=>simp [P2]
  | cons a t ih=>change (T2 a+P2 t).coeff e=_
                 rw [coeff_add,Finsupp.add_apply,coeff_T2,if_neg (h _ (by simp)),zero_add];exact ih (fun v hv=>h v (by simp [hv]))
lemma read_on (ls:List Lb) (h:ls.Pairwise (fun u v=>occ2 u.1≠occ2 v.1)) (u:Lb) (hu:u∈ls):
    (P2 ls).coeff (occ2 u.1)=c2 u:=by
  induction ls with
  | nil=>simp at hu
  | cons v vs ih=>
    obtain ⟨hv,hs⟩:=List.pairwise_cons.mp h
    rcases List.mem_cons.mp hu with rfl|hu
    · change (T2 u+P2 vs).coeff (occ2 u.1)=_
      rw [coeff_add,Finsupp.add_apply,coeff_T2,if_pos rfl,read_off vs _ (fun b hb=>(hv b hb).symm),add_zero]
    · change (T2 v+P2 vs).coeff (occ2 u.1)=_
      rw [coeff_add,Finsupp.add_apply,coeff_T2,if_neg (hv u hu),zero_add,ih hs hu]
lemma score2 (z:Config 3) (f:P 3) (l:Lb):score z f (T2 l)=c2 l*(f.coeff (occ2 l.1)*mass z (occ2 l.1)):=by
  change Finsupp.linearCombination ℝ (fun e:Index 3=>f.coeff e*mass z e) (Finsupp.single (occ2 l.1) (c2 l))=_
  simp [smul_eq_mul]
lemma mass2 (z:Config 3) (s:Sh):mass z (occ2 s)=k z s.1*k z s.2*((if s.1=s.2 then 1 else 0)+1):=by
  have hh:mass z (Finsupp.single s.1 1)=k z s.1:=by simpa [k,mass_zero] using mass_step z (0:Index 3) s.1
  rw [occ2,mass_step,hh];by_cases h:s.1=s.2 <;>simp_all [k,Finsupp.single_apply,eq_comm] <;>ring
def radial2 (z:Config 3):ℝ:=4+4*((sechG z 0 1)^2+(sechG z 0 2)^2+(sechG z 1 2)^2)
theorem fixed (z:Config 3):ev z (pairedBC (rel 3 2) (rel 3 2))=radial2 z:=by
  rw [score_eq,literal];change score z (P2 terms) (terms.map T2).sum=_
  rw [map_list_sum,List.map_map]
  have hh:(terms.map ((score z (P2 terms)) ∘ T2))=terms.map (fun l=>c2 l*(c2 l*mass z (occ2 l.1))):=by
    apply List.map_congr_left;intro l hl
    rw [Function.comp_apply,score2,read_on terms distinct l hl]
  rw [hh];simp only [mass2]
  unfold radial2;rw [←pair_sech,←pair_sech,←pair_sech]
  norm_num [terms,c2,pairK,kd] <;>ring
def qnorm (u v:ℝ):ℝ:=4+4*(M2RankThreeMeasure.S u^2+M2RankThreeMeasure.S v^2+M2RankThreeMeasure.S (u+v)^2)
lemma qchart (u v s:ℝ):radial2 (coord (xyz u v s))=qnorm u v:=by
  have a(i j:Fin 3):arg (coord (xyz u v s)) i j=((xyz u v s) i-(xyz u v s) j)/2:=by
    unfold arg coord;field_simp [ne_of_gt Real.pi_pos] <;>ring
  simp only [radial2,sechG,a]
  have e₁:(xyz u v s 0-xyz u v s 1)/2= -u:=by dsimp [xyz];ring
  have e₂:(xyz u v s 0-xyz u v s 2)/2= -(u+v):=by dsimp [xyz];ring
  have e₃:(xyz u v s 1-xyz u v s 2)/2= -v:=by dsimp [xyz];ring
  rw [e₁,e₂,e₃];simp only [Real.cosh_neg,qnorm,M2RankThreeMeasure.S];ring
lemma qreduced:(∫p:ℝ×ℝ,g p.1*g p.2*g (p.1+p.2)*qnorm p.1 p.2)=4*Tri g g g+12*Tri j g g:=by
  let f (a b c:ℝ→ℝ) (p:ℝ×ℝ):=a p.1*b p.2*c (p.1+p.2)
  have bg(u:ℝ):‖g u‖≤1:=by rw [Real.norm_of_nonneg (gb u).1];exact g_le u
  have bj(u:ℝ):‖j u‖≤1:=by rw [Real.norm_of_nonneg (j_bound u).1];exact (j_bound u).2.trans (g_le u)
  have i0:Integrable (f g g g):=tri_int g_int g_int cont_g bg
  have i1:Integrable (f j g g):=tri_int j_int g_int cont_g bg
  have i2:Integrable (f g j g):=tri_int g_int j_int cont_g bg
  have i3:Integrable (f g g j):=tri_int g_int g_int cont_j bj
  have he(p:ℝ×ℝ):g p.1*g p.2*g (p.1+p.2)*qnorm p.1 p.2=
      4*f g g g p+4*(f j g g p+f g j g p+f g g j p):=by unfold f qnorm j;ring
  simp_rw [he]
  erw [integral_add (i0.const_mul 4) (((i1.add i2).add i3).const_mul 4),integral_const_mul,integral_const_mul,
    integral_add (i1.add i2) i3,integral_add i1 i2]
  change 4*Tri g g g+4*(Tri j g g+Tri g j g+Tri g g j)=_
  rw [tri_permute.1,tri_permute.2];ring
theorem relative_quadratic:paired (rel 3 2) (rel 3 2)=2*(10*π-31)/(π-3):=by
  let B:=pairedBC (rel 3 2) (rel 3 2)
  have eq(x:Config 3):B (coord x)=radial2 (coord x):=fixed _
  have hi:=gap_integrable B
  simp_rw [eq] at hi
  change (∫x:Config 3,QuantumGas.minor 1 x* B (coord x))/den 3=_
  simp_rw [eq]
  rw [general_average (fun x=>radial2 (coord x)) qnorm (by unfold radial2 sechG arg coord;fun_prop (disch:=intro x;positivity)) hi qchart,
    qreduced,gas_mass,M2RankThreeIntegral.integral_ggg,M2RankThreeIntegral.integral_jgg]
  have h:pref≠0:=by unfold pref;positivity
  have hh:π-3≠0:=sub_ne_zero.mpr (by linarith [pi_gt_three])
  field_simp [h,pi_ne_zero,hh];ring
#print axioms fixed
#print axioms relative_quadratic
end
end AdS4CFT3.M2RankThreeStress

