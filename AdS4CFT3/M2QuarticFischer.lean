import AdS4CFT3.M2RankThreeStress
import AdS4CFT3.GaussianWickQuadratic
/-! # Exact quartic protected Fischer norms as quadratic Wick trace invariants -/
namespace AdS4CFT3.M2QuarticFischer
noncomputable section
open M2MatrixWard M2CubicPrimitive MvPolynomial AddMonoidAlgebra Finset
open GaussianWickQuadratic (quad lap wick heat genCoeff transfer)
open scoped BigOperators
variable {N:ℕ}
def Kc (z:Config N) (a:Color N):ℝ:=K z (up a)
def F (z:Config N):P N→ₗ[ℝ](P N→ₗ[ℝ]ℝ):=
  (Finsupp.linearCombination ℝ (fun e:Index N=>mass z e • (lcoeff ℝ e:P N→ₗ[ℝ]ℝ))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap
lemma Fmon (z:Config N) (h:P N) (e:Index N) (c:ℝ):F z (monomial e c) h=c*h.coeff e*mass z e:=by
  change (Finsupp.linearCombination ℝ (fun t:Index N=>mass z t • (lcoeff ℝ t:P N→ₗ[ℝ]ℝ)) (Finsupp.single e c)) h=_
  simp [lcoeff,smul_eq_mul];ring
lemma Factual (z:Config N) (f g:P N):ev z (pairedBC f g)=F z f g:=by
  rw [fischer]
  calc _=F z (∑e∈f.support,monomial e (f.coeff e)) g:=by simp only [map_sum,LinearMap.sum_apply,Fmon]
       _=F z f g:=by rw [←f.as_sum]
lemma Funit (z:Config N) (h:P N):F z 1 h=constantCoeff h:=by
  rw [show (1:P N)=monomial 0 1 from by rw [monomial_zero',map_one]]
  rw [Fmon,mass_zero];simp [constantCoeff]
lemma xa (z:Config N) (a:Color N) (f h:P N):F z (X a*f) h=Kc z a*F z f (pderiv a h):=by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg=>simp only [mul_add,map_add,LinearMap.add_apply,hf,hg]
  | monomial e c=>
    rw [X,monomial_mul_monomial,one_mul,add_comm (Finsupp.single a 1),Fmon,Fmon,coeff_pderiv,mass_step];unfold Kc;push_cast;ring
lemma fc (z:Config N) (c:ℝ) (f g:P N):F z (C c*f) g=c*F z f g:=by
  rw [show C c*f=c • f by simp [Algebra.smul_def,algebraMap_eq],map_smul,LinearMap.smul_apply,smul_eq_mul]
def W (z:Config N) (A:Matrix (Color N) (Color N) ℝ):Matrix (Color N) (Color N) ℝ:=
  fun i j=>A i j*Kc z i*Kc z j
lemma sym {A:Matrix (Color N) (Color N) ℝ} (hA:A.IsSymm) (z:Config N):(W z A).IsSymm:=by
  apply Matrix.ext;intro i j;change A j i*Kc z j*Kc z i=_
  rw [show A j i=A i j from congrFun (congrFun hA i) j];unfold W;ring
lemma lap_entries (V:Matrix (Color N) (Color N) ℝ) (p:P N):
    lap V p=∑i,∑j,C (V i j)*pderiv i (pderiv j p):=by
  simp [GaussianWickQuadratic.lap_apply,GaussianWickQuadratic.dir_apply,pderiv_C_mul]
lemma adjoint (z:Config N) (A:Matrix (Color N) (Color N) ℝ) (f h:P N):
    F z (quad A*f) h=F z f (lap (W z A) h):=by
  simp only [quad,Finset.sum_mul,map_sum,LinearMap.sum_apply,lap_entries]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  rw [mul_assoc,fc,mul_assoc,xa,xa,show C (W z A i j)*pderiv i (pderiv j h)=
    W z A i j • pderiv i (pderiv j h) by simp [Algebra.smul_def,algebraMap_eq],map_smul,smul_eq_mul]
  rw [MvPolynomial.pderiv_comm];unfold W;ring
lemma gen0 {ι:Type*} [Fintype ι] [DecidableEq ι] (A B:Matrix ι ι ℝ):genCoeff A B 0=1:=by
  simp [genCoeff,GaussianWickQuadratic.wick_apply,heat]
lemma quadFourth (z:Config N) (A B:Matrix (Color N) (Color N) ℝ) (ha:A.IsSymm) (hb:B.IsSymm):
    F z (quad A^2) (quad B^2)=8*((W z A)*B).trace^2+16*(((W z A)*B)^2).trace:=by
  let V:=W z A;have hv:V.IsSymm:=sym ha z
  have h1:=GaussianWickQuadratic.trace_rec V B hv hb 0
  have h2:=GaussianWickQuadratic.trace_rec V B hv hb 1
  simp [gen0,transfer,Matrix.trace_smul,smul_eq_mul] at h1
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at h2
  simp only [Nat.cast_one,zero_add,one_add_one_eq_two,Nat.sub_zero,Nat.sub_self,pow_one,gen0,mul_one] at h2
  have tr2:(transfer V B^2).trace=4*((V*B)^2).trace:=by
    rw [transfer,pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,pow_two];norm_num
  rw [tr2,transfer,Matrix.trace_smul,smul_eq_mul] at h2
  have hg:F z (quad A^2) (quad B^2)=16*genCoeff V B 2:=by
    rw [show quad A^2=quad A*(quad A*1) by rw [mul_one,pow_two],adjoint,adjoint,Funit]
    norm_num [genCoeff,GaussianWickQuadratic.wick_apply,heat,pow_succ,Module.End.mul_apply,V,MvPolynomial.aeval_zero']
    <;>ring
  rw [hg];change _=8*(V*B).trace^2+16*((V*B)^2).trace
  rw [h1] at h2;linarith
open M2FiniteCenter
def mkD (a:Color N):ℝ:=if a.1=a.2 then 1 else 0
def cell (e:Color N≃Color N) (w:Color N→ℝ):Matrix (Color N) (Color N) ℝ:=
  fun a b=>(if b=e a then w a else 0)-(N:ℝ)⁻¹*mkD a*mkD b
def flip (n:ℕ):Color n≃Color n:=Equiv.prodComm _ _
def proj (n:ℕ):Matrix (Color n) (Color n) ℝ:=cell (flip n) (fun _=>1)
def cyc (z:Config N) (a:Color N):ℝ:=Kc z a*Kc z a.swap
lemma mark_count (N:ℕ):(∑a:Color N,mkD a)=(N:ℝ):=by rw [Fintype.sum_prod_type];simp [mkD]
lemma mark_sq (a:Color N):mkD a*mkD a=mkD a:=by by_cases h:a.1=a.2 <;>simp [mkD,h]
lemma mark_swap (a:Color N):mkD a.swap=mkD a:=by simp [mkD,eq_comm]
lemma diag_weight (z:Config N) (i:Fin N):Kc z (i,i)=1:=by simp [Kc,K,up,field,M2RankTwoMoments.H]
lemma mark_k (z:Config N) (a:Color N):Kc z a*mkD a=mkD a:=by
  obtain ⟨i,j⟩:=a;by_cases h:i=j <;>simp [mkD,h,diag_weight]
lemma mark_cyc (z:Config N) (a:Color N):cyc z a*mkD a=mkD a:=by
  obtain ⟨i,j⟩:=a;by_cases h:i=j <;>simp [mkD,cyc,h,diag_weight,Prod.swap]
lemma symmetric (n:ℕ):(proj n).IsSymm:=by
  apply Matrix.ext;intro a b
  have he:(a=flip n b) ↔ (b=flip n a):=by change (a=b.swap)↔(b=a.swap);constructor <;>intro h <;>simp [h]
  change cell (flip n) (fun _=>1) b a=cell (flip n) (fun _=>1) a b
  unfold cell
  by_cases h:a=flip n b
  · rw [if_pos h,if_pos (he.mp h)];ring
  · rw [if_neg h,if_neg (fun w=>h (he.mpr w))];ring
lemma weighted (z:Config N):W z (proj N)=cell (flip N) (cyc z):=by
  apply Matrix.ext;intro a b
  change ((if b=a.swap then 1 else 0)-(N:ℝ)⁻¹*mkD a*mkD b)*Kc z a*Kc z b=
    (if b=a.swap then cyc z a else 0)-(N:ℝ)⁻¹*mkD a*mkD b
  have he:(N:ℝ)⁻¹*mkD a*mkD b*Kc z a*Kc z b=(N:ℝ)⁻¹*mkD a*mkD b:=by
    calc _=(N:ℝ)⁻¹*(Kc z a*mkD a)*(Kc z b*mkD b):=by ring
         _=_:=by rw [mark_k,mark_k]
  rw [sub_mul,sub_mul,he];split_ifs with h
  · subst b;simp [cyc]
  · simp
lemma row (e:Color N≃Color N) (w f:Color N→ℝ) (a:Color N):
    (∑c,cell e w a c*f c)=w a*f (e a)-(N:ℝ)⁻¹*mkD a*(∑c,mkD c*f c):=by
  simp [cell,sub_mul,Finset.sum_sub_distrib,ite_mul,Finset.mul_sum,mul_assoc]
lemma column [NeZero N] (e:Color N≃Color N) (w:Color N→ℝ)
    (he:∀a,mkD (e a)=mkD a) (hw:∀a,w a*mkD a=mkD a) (b:Color N):
    (∑c,mkD c*cell e w c b)=0:=by
  have ha(c:Color N):mkD c*cell e w c b=(if c=e.symm b then mkD c*w c else 0)-
      ((N:ℝ)⁻¹*mkD b)*mkD c:=by
    unfold cell
    have h:(b=e c)↔c=e.symm b:=by constructor <;>intro h <;>simp [h]
    rw [mul_sub,mul_ite,mul_zero,if_congr h rfl rfl]
    linear_combination -(N:ℝ)⁻¹*mkD b*mark_sq c
  simp_rw [ha,Finset.sum_sub_distrib,←Finset.mul_sum,mark_count]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hh:mkD (e.symm b)=mkD b:=by rw [←he (e.symm b),e.apply_symm_apply]
  rw [mul_comm (mkD _),hw,hh]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast NeZero.ne N] <;>ring
lemma compose [NeZero N] (e d:Color N≃Color N) (w u:Color N→ℝ)
    (he:∀a,mkD (e a)=mkD a) (hd:∀a,mkD (d a)=mkD a)
    (hw:∀a,w a*mkD a=mkD a) (hu:∀a,u a*mkD a=mkD a):
    cell e w*cell d u=cell (e.trans d) (fun a=>w a*u (e a)):=by
  apply Matrix.ext;intro a b
  rw [Matrix.mul_apply,row e w (fun c=>cell d u c b) a,column d u hd hu,mul_zero,sub_zero]
  change w a*((if b=d (e a) then u (e a) else 0)-(N:ℝ)⁻¹*mkD (e a)*mkD b)=
    (if b=d (e a) then w a*u (e a) else 0)-(N:ℝ)⁻¹*mkD a*mkD b
  rw [he,mul_sub,mul_ite,mul_zero]
  linear_combination -(N:ℝ)⁻¹*mkD b*(hw a)
lemma ctr [NeZero N] (w:Color N→ℝ):(cell (Equiv.refl _) w).trace=(∑a,w a)-1:=by
  simp only [Matrix.trace,Matrix.diag,cell,Equiv.refl_apply,if_true]
  simp_rw [mul_assoc,mark_sq,Finset.sum_sub_distrib,←Finset.mul_sum,mark_count,
    inv_mul_cancel₀ (show (N:ℝ)≠0 by exact_mod_cast NeZero.ne N)]
lemma operator [NeZero N] (z:Config N):W z (proj N)*proj N=cell (Equiv.refl _) (cyc z):=by
  rw [weighted];unfold proj
  rw [compose _ _ _ _ mark_swap mark_swap (mark_cyc z) (fun _=>one_mul _)]
  have he:(flip N).trans (flip N)=Equiv.refl _:=by apply Equiv.ext;intro a;rfl
  rw [he];congr 1;funext a;exact mul_one _
lemma op_sq [NeZero N] (z:Config N):(W z (proj N)*proj N)^2=cell (Equiv.refl _) (fun a=>cyc z a^2):=by
  rw [operator,pow_two,compose _ _ _ _ (fun _=>rfl) (fun _=>rfl) (mark_cyc z) (mark_cyc z)]
  have he:(Equiv.refl (Color N)).trans (Equiv.refl _)=Equiv.refl _:=by apply Equiv.ext;intro a;rfl
  rw [he];congr 1;funext a;exact (pow_two _).symm
theorem projected_quartic [NeZero N] (z:Config N):
    ev z (pairedBC (quad (proj N)^2) (quad (proj N)^2))=
      8*((∑a,cyc z a)-1)^2+16*((∑a,cyc z a^2)-1):=by
  rw [Factual,quadFourth _ _ _ (symmetric _) (symmetric _),op_sq,operator,ctr,ctr]
lemma sum_mark (f:Color N→ℝ):(∑a,mkD a*f a)=∑i,f (i,i):=by
  rw [Fintype.sum_prod_type];simp [mkD,ite_mul]
lemma qeval (v:Color N→ℝ):aeval v (quad (proj N))=
    (∑c,v c*v c.swap)-(N:ℝ)⁻¹*(∑i,v (i,i))^2:=by
  simp only [quad,map_sum,map_mul,aeval_C,Algebra.algebraMap_self_apply,aeval_X]
  have hc(a:Color N):(∑b,proj N a b*(v a*v b))=v a*v a.swap-
      (N:ℝ)⁻¹*(∑i,v (i,i))*(mkD a*v a):=by
    simp_rw [show ∀b,proj N a b*(v a*v b)=v a*(proj N a b*v b) from fun b=>by ring,←Finset.mul_sum]
    rw [proj,row,sum_mark];change v a*(1*v a.swap-(N:ℝ)⁻¹*mkD a*(∑i,v (i,i)))=_
    ring
  simp_rw [hc,Finset.sum_sub_distrib,←Finset.mul_sum,sum_mark];ring
lemma true_projector [NeZero N]:quad (proj N)=rel N 2:=by
  apply MvPolynomial.funext;intro v;change aeval v (quad (proj N))=aeval v (rel N 2);rw [qeval,rel_raw]
  have ht:(aeval v) (generic N).trace=∑i,v (i,i):=by simp [Matrix.trace,Matrix.diag,generic]
  have hh:aeval v ((generic N)^2).trace=∑c,v c*v c.swap:=by
    simp [Matrix.trace,Matrix.diag,pow_two,Matrix.mul_apply,Fintype.sum_prod_type,generic]
  have hN:(N:ℝ)≠0:=by exact_mod_cast NeZero.ne N
  norm_num [Finset.sum_range_succ,M2TraceExclusion.p,scalar,ht,hh]
  change (∑ c,v c*v c.swap)-(N:ℝ)⁻¹*(∑i,v (i,i))^2=_
  simp only [show MvPolynomial.eval v (generic N).trace=∑i,v (i,i) from ht,show MvPolynomial.eval v ((generic N)^2).trace=∑c,v c*v c.swap from hh]
  field_simp [hN];ring
theorem all_rank_fixed [NeZero N] (z:Config N):
    ev z (pairedBC ((rel N 2)^2) ((rel N 2)^2))=
      8*((∑a,cyc z a)-1)^2+16*((∑a,cyc z a^2)-1):=by rw [←true_projector];exact projected_quartic z
open M2RankThreeCubic (sechG)
def b (z:Config 3) (i j:Fin 3):ℝ:=(sechG z i j)^2
lemma sums (z:Config 3) (d:ℕ):(∑a,cyc z a^d)=3+2*(b z 0 1^d+b z 0 2^d+b z 1 2^d):=by
  have hp(i j:Fin 3):cyc z (i,j)=b z i j:=M2RankThreeCubic.pair_sech z i j
  have diag(i:Fin 3):b z i i=1:=by simp [b,sechG,M2RankThreeCubic.arg]
  have sw(i j:Fin 3):b z j i=b z i j:=by rw [b,b,M2RankThreeCubic.sech_swap z i j]
  rw [Fintype.sum_prod_type];norm_num [Fin.sum_univ_succ,hp,diag]
  rw [sw 0 1,sw 0 2,sw 1 2];ring
def pattern (x y u:ℝ):ℝ:=64*(1+(x+y+u)+(x^2+y^2+u^2)+(x*y+x*u+y*u))
def radial (z:Config 3):ℝ:=pattern (b z 0 1) (b z 0 2) (b z 1 2)
theorem fixed_three (z:Config 3):ev z (pairedBC ((rel 3 2)^2) ((rel 3 2)^2))=radial z:=by
  rw [all_rank_fixed,show (∑a,cyc z a)=∑a,cyc z a^1 by simp,sums,sums];simp only [pow_one,radial,pattern];ring
#print axioms quadFourth
#print axioms all_rank_fixed
#print axioms fixed_three
end
end AdS4CFT3.M2QuarticFischer

