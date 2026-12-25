import AdS4CFT3.M2RankThreeCubic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! # Exact reduction of the rank-three mirror measure
Integrating the common eigenvalue produces a three-edge translation-invariant
convolution. Only positive absolutely convergent integrals are used. -/
namespace AdS4CFT3.M2RankThreeMeasure
noncomputable section
open Real MeasureTheory Set Filter M2RankThreeCubic M2CubicPrimitive M2MatrixWard Finset
open scoped BigOperators Topology
def R (a x:ℝ):ℝ:=(x^2+a^2)⁻¹
lemma ray_scale {a:ℝ} (ha:0<a) (x:ℝ):R a x=(a^2)⁻¹*(1+(a⁻¹*x)^2)⁻¹:=by
  unfold R;field_simp [ha.ne'];ring
lemma ray_int {a:ℝ} (ha:0<a):Integrable (R a):=by
  have h:=((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne'))).const_mul (a^2)⁻¹
  exact h.congr (.of_forall fun x=>(ray_scale ha x).symm)
lemma ray_val {a:ℝ} (ha:0<a):(∫x:ℝ in Ioi 0,R a x)=π/(2*a):=by
  simp_rw [ray_scale ha];rw [integral_const_mul]
  rw [integral_comp_mul_left_Ioi (fun t:ℝ=>(1+t^2)⁻¹) 0 (inv_pos.mpr ha)]
  simp [integral_Ioi_inv_one_add_sq];field_simp [ha.ne'] <;>ring
def res (a b c:ℝ):ℝ:= -a^2/((b^2-a^2)*(c^2-a^2))
def tripleRay (a b c x:ℝ):ℝ:=x^2/((x^2+a^2)*(x^2+b^2)*(x^2+c^2))
lemma sep_sq {a b:ℝ} (ha:0<a) (hb:0<b) (h:a≠b):a^2-b^2≠0:=by
  rw [sq_sub_sq];exact mul_ne_zero (by positivity) (sub_ne_zero.mpr h)
lemma ray_split {a b c:ℝ} (ha:0<a) (hb:0<b) (hc:0<c)
    (h₁:a≠b) (h₂:b≠c) (h₃:a≠c) (x:ℝ):tripleRay a b c x=
    res a b c*R a x+res b a c*R b x+res c a b*R c x:=by
  have hA:0<x^2+a^2:=by positivity
  have hB:0<x^2+b^2:=by positivity
  have hC:0<x^2+c^2:=by positivity
  unfold tripleRay res R
  field_simp [hA.ne',hB.ne',hC.ne',sep_sq ha hb h₁,sep_sq hb ha h₁.symm,
    sep_sq hb hc h₂,sep_sq hc hb h₂.symm,sep_sq ha hc h₃,sep_sq hc ha h₃.symm];ring
lemma triple_ray {a b c:ℝ} (ha:0<a) (hb:0<b) (hc:0<c)
    (h₁:a≠b) (h₂:b≠c) (h₃:a≠c):
    (∫x:ℝ in Ioi 0,tripleRay a b c x)=π/(2*(a+b)*(a+c)*(b+c)):=by
  simp_rw [ray_split ha hb hc h₁ h₂ h₃]
  have iA:=((ray_int ha).const_mul (res a b c)).integrableOn (s:=Ioi 0)
  have iB:=((ray_int hb).const_mul (res b a c)).integrableOn (s:=Ioi 0)
  have iC:=((ray_int hc).const_mul (res c a b)).integrableOn (s:=Ioi 0)
  erw [integral_add (μ:=volume.restrict (Ioi (0:ℝ))) (f:=fun x:ℝ=>res a b c*R a x+res b a c*R b x) (g:=fun x:ℝ=>res c a b*R c x) (iA.add iB) iC,
    integral_add (μ:=volume.restrict (Ioi (0:ℝ))) iA iB]
  simp only [integral_const_mul,ray_val ha,ray_val hb,ray_val hc,res]
  field_simp [ha.ne',hb.ne',hc.ne',sep_sq ha hb h₁,sep_sq hb ha h₁.symm,
    sep_sq hb hc h₂,sep_sq hc hb h₂.symm,sep_sq ha hc h₃,sep_sq hc ha h₃.symm,
    show a+b≠0 by positivity,show a+c≠0 by positivity,show b+c≠0 by positivity];ring
def S (x:ℝ):ℝ:=(cosh x)⁻¹
lemma cosh_ray (s a:ℝ):S (s-a)=2*exp s*exp a/((exp s)^2+(exp a)^2):=by
  rw [S,cosh_eq,exp_sub,exp_neg,exp_sub];field_simp [exp_ne_zero] <;>ring
lemma centered {a b c:ℝ} (h₁:a≠b) (h₂:b≠c) (h₃:a≠c):
    (∫s:ℝ,S (s-a)*S (s-b)*S (s-c))=
      4*π*exp a*exp b*exp c/((exp a+exp b)*(exp a+exp c)*(exp b+exp c)):=by
  have hx(s:ℝ):S (s-a)*S (s-b)*S (s-c)=(8*exp a*exp b*exp c)*
      (exp s • tripleRay (exp a) (exp b) (exp c) (exp s)):=by
    simp only [cosh_ray,smul_eq_mul,tripleRay,div_eq_mul_inv,mul_inv];ring
  simp_rw [hx];rw [integral_const_mul,integral_comp_exp,triple_ray (exp_pos _) (exp_pos _) (exp_pos _)
    (fun h=>h₁ (exp_injective h)) (fun h=>h₂ (exp_injective h)) (fun h=>h₃ (exp_injective h))];field_simp <;>ring
lemma half_factor (a b:ℝ):S ((a-b)/2)=
    2*exp (a/2)*exp (b/2)/(exp a+exp b):=by
  have ha:exp a=(exp (a/2))^2:=by rw [sq,←exp_add];congr 1;ring
  have hb:exp b=(exp (b/2))^2:=by rw [sq,←exp_add];congr 1;ring
  rw [sub_div,cosh_ray,ha,hb]
theorem triple_center {a b c:ℝ} (h₁:a≠b) (h₂:b≠c) (h₃:a≠c):
    (∫s:ℝ,S (s-a)*S (s-b)*S (s-c))=π/2*S ((a-b)/2)*S ((a-c)/2)*S ((b-c)/2):=by
  rw [centered h₁ h₂ h₃];simp_rw [half_factor]
  have h (x:ℝ):exp (x/2)*exp (x/2)=exp x:=by rw [←exp_add];congr 1;ring
  field_simp [show exp a+exp b≠0 by positivity,show exp a+exp c≠0 by positivity,
     show exp b+exp c≠0 by positivity]
  rw [←h a,←h b,←h c];ring
def xyz (u v s:ℝ):Config 3:=![2*s,2*(s+u),2*(s+u+v)]
def M:Mat 3 ℝ:=!![0,0,2;2,0,2;2,2,2]
lemma detM:M.det=8:=by norm_num [M,Matrix.det_fin_three]
lemma chart (x:Config 3):M.mulVecLin x=xyz (x 0) (x 1) (x 2):=by
  funext i;fin_cases i <;> norm_num [M,xyz,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>ring
lemma nest (F:Config 3→ℝ) (hi:Integrable F):(∫x:Config 3,F x)=
    ∫p:ℝ×ℝ,∫s:ℝ,F ![p.1,p.2,s]:=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) (2:Fin 3)
  have he:=MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℝ) (2:Fin 3))
  have he2:=MeasurePreserving.symm MeasurableEquiv.finTwoArrow (volume_preserving_finTwoArrow ℝ)
  rw [←he.integral_comp' F]
  change (∫x:ℝ×Config 2,(F ∘ e.symm) x ∂(volume.prod volume))=_
  rw [integral_prod_symm _ (he.integrable_comp_of_integrable hi)]
  change (∫t:Config 2,∫s:ℝ,F (e.symm (s,t)))=_
  rw [←he2.integral_comp' (fun t:Config 2=>∫s:ℝ,F (e.symm (s,t)))]
  apply integral_congr_ae;apply Eventually.of_forall;intro p
  apply integral_congr_ae;apply Eventually.of_forall;intro s
  apply congrArg F;funext i;fin_cases i <;>rfl
lemma gap_coordinates (F:Config 3→ℝ) (hf:Integrable F) (hc:Continuous F):
    (∫x:Config 3,F x)=8*(∫p:ℝ×ℝ,∫s:ℝ,F (xyz p.1 p.2 s)):=by
  have ht:M.det≠0:=by rw [detM];norm_num
  have hmap:Measure.map M.mulVecLin volume=ENNReal.ofReal (1/8:ℝ) • volume:=by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi ht,detM];norm_num
  have m:=M.mulVecLin.continuous_of_finiteDimensional.measurable.aemeasurable (μ:=volume)
  have hI:Integrable F (Measure.map M.mulVecLin volume):=by rw [hmap];exact hf.smul_measure ENNReal.ofReal_ne_top
  have ho:Integrable (F ∘ M.mulVecLin):=(integrable_map_measure hI.aestronglyMeasurable m).mp hI
  have hp:(∫x:Config 3,(F ∘ M.mulVecLin) x)= (1/8:ℝ)*(∫x:Config 3,F x):=by
    change (∫x:Config 3,F (M.mulVecLin x))=_
    rw [←integral_map m hc.aestronglyMeasurable,hmap,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
  rw [nest _ ho] at hp
  simp only [Function.comp_apply,chart,Matrix.cons_val_zero,Matrix.cons_val_one,
     Matrix.cons_val_two,Matrix.cons_val_fin_one] at hp
  change (∫p:ℝ×ℝ,∫s:ℝ,F (xyz p.1 p.2 s))=(1/8:ℝ)*(∫x:Config 3,F x) at hp
  linarith
def D (u v:ℝ):ℝ:=(tanh u*tanh v*tanh (u+v))^2
def g (u:ℝ):ℝ:=S (u/2)*tanh u^2
def h (u:ℝ):ℝ:=g u*S u
def j (u:ℝ):ℝ:=g u*(S u)^2
def calcNorm (u v:ℝ):ℝ:=4+6*((S u)^2+(S v)^2+(S (u+v))^2)+18*S u*S v*S (u+v)
lemma center_fixed (u v:ℝ):(∫s:ℝ,S s*S (s+u)*S (s+u+v)*D u v)=
    π/2*g u*g v*g (u+v):=by
  by_cases hu:u=0
  · subst u;simp [g,D]
  by_cases hv:v=0
  · subst v;simp [g,D]
  by_cases huv:u+v=0
  · simp [huv,g,D]
  rw [integral_mul_const]
  have e:=triple_center (a:=0) (b:= -u) (c:= -(u+v)) (by intro w;apply hu;linarith)
    (by intro he;apply hv;linarith) (by intro w;apply huv;linarith)
  simp only [sub_zero,sub_neg_eq_add,zero_add,←add_assoc] at e
  rw [show -u+u+v=v by ring] at e
  rw [e];unfold g D;ring
lemma AS (u:ℝ):S (-u)=S u:=by simp [S]
lemma observable_chart (u v s:ℝ):radial (coord (xyz u v s))=calcNorm u v:=by
  have a(i j:Fin 3):arg (coord (xyz u v s)) i j=((xyz u v s) i-(xyz u v s) j)/2:=by
    unfold arg coord;field_simp [ne_of_gt Real.pi_pos] <;>ring
  simp only [radial,sechG,a]
  have e₁:(xyz u v s 0-xyz u v s 1)/2= -u:=by dsimp [xyz];ring
  have e₂:(xyz u v s 0-xyz u v s 2)/2= -(u+v):=by dsimp [xyz];ring
  have e₃:(xyz u v s 1-xyz u v s 2)/2= -v:=by dsimp [xyz];ring
  rw [e₁,e₂,e₃];simp only [Real.cosh_neg,calcNorm,S];ring
lemma gas_chart (u v s:ℝ):QuantumGas.minor 1 (xyz u v s)=
    (8*π)⁻¹^3*(S s*S (s+u)*S (s+u+v)*D u v):=by
  rw [QuantumGas.minor_eq_reduced (by decide)]
  unfold QuantumGas.reducedIntegrand
  have prod (f:Fin 3→Fin 3→ℝ):QuantumGas.pairProd f=f 0 1*f 0 2*f 1 2:=by
    simp only [QuantumGas.pairProd,Finset.prod_filter];norm_num [Fin.prod_univ_succ] <;>ring
  rw [prod];simp only [Fin.prod_univ_succ,Fin.isValue,Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two,Fin.prod_univ_zero,mul_one,Nat.cast_one,mul_one]
  norm_num [xyz,QuantumGas.weight,QuantumGas.boltz,S,D,
    show (2*(s+u)-2*s)/2=u by ring,
    show (2*(s+u+v)-2*s)/2=u+v by ring,
    show (2*(s+u+v)-2*(s+u))/2=v by ring]
  <;> field_simp <;>ring
def Tri (a b c:ℝ→ℝ):ℝ:=∫p:ℝ×ℝ,a p.1*b p.2*c (p.1+p.2)
lemma major_int:Integrable (fun x:ℝ=>S (x/2)):=by
  apply (QuantumGas.boltz_integrable.const_mul 2).congr
  exact .of_forall fun x=>by simp [S,QuantumGas.boltz,mul_inv];ring
lemma Sb (u:ℝ):0<S u ∧ S u≤1:=⟨inv_pos.mpr (cosh_pos _),(inv_le_one₀ (cosh_pos _)).mpr (one_le_cosh _)⟩
lemma gb (u:ℝ):0≤g u ∧ g u≤S (u/2):=by
  unfold g
  refine ⟨mul_nonneg (Sb _).1.le (sq_nonneg _),?_⟩
  have h₀:=abs_lt.mp (abs_tanh_lt_one u)
  have h₁:tanh u^2≤1:=by nlinarith [mul_nonneg (by linarith :0≤1-tanh u) (by linarith :0≤1+tanh u)]
  exact mul_le_of_le_one_right (Sb _).1.le h₁
@[fun_prop] lemma cont_S:Continuous S:=Real.continuous_cosh.inv₀ (fun x=>(Real.cosh_pos x).ne')
@[fun_prop] lemma cont_g:Continuous g:=by
  have ht:Continuous tanh:=by
    rw [show tanh=(fun x=>sinh x/cosh x) from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x=>(Real.cosh_pos x).ne')
  exact (cont_S.comp (continuous_id.div_const 2)).mul (ht.pow 2)
@[fun_prop] lemma cont_h:Continuous h:=by unfold h;fun_prop
@[fun_prop] lemma cont_j:Continuous j:=by unfold j;fun_prop
lemma g_int:Integrable g:=by
  apply major_int.mono' cont_g.aestronglyMeasurable
  exact .of_forall fun u=>by rw [Real.norm_of_nonneg (gb _).1];exact (gb _).2
lemma h_bound (u:ℝ):0≤h u ∧ h u≤g u:=⟨mul_nonneg (gb _).1 (Sb _).1.le,mul_le_of_le_one_right (gb _).1 (Sb _).2⟩
lemma j_bound (u:ℝ):0≤j u ∧ j u≤g u:=⟨mul_nonneg (gb _).1 (sq_nonneg _),mul_le_of_le_one_right (gb _).1 (pow_le_one₀ (Sb _).1.le (Sb _).2)⟩
lemma h_int:Integrable h:=g_int.mono' cont_h.aestronglyMeasurable (.of_forall fun u=>by
  rw [Real.norm_of_nonneg (h_bound u).1];exact (h_bound u).2)
lemma j_int:Integrable j:=g_int.mono' cont_j.aestronglyMeasurable (.of_forall fun u=>by
  rw [Real.norm_of_nonneg (j_bound u).1];exact (j_bound u).2)
lemma g_le (u:ℝ):g u≤1:=(gb u).2.trans (Sb _).2
lemma tri_int {a b c:ℝ→ℝ} (ha:Integrable a) (hb:Integrable b) (hc:Continuous c) (h₁:∀u,‖c u‖≤1):
    Integrable (fun p:ℝ×ℝ=>a p.1*b p.2*c (p.1+p.2)):=by
  have h:Integrable (fun p:ℝ×ℝ=>a p.1*b p.2):=ha.mul_prod hb
  refine h.norm.mono' (h.aestronglyMeasurable.mul (hc.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable) ?_
  exact .of_forall fun p=>by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (h₁ _)
lemma g_even (u:ℝ):g (-u)=g u:=by simp [g,neg_div,AS]
set_option maxHeartbeats 700000 in
lemma tri_permute:Tri g j g=Tri j g g ∧ Tri g g j=Tri j g g:=by
  let F:ℝ×ℝ→ℝ:=fun p=>j p.1*g p.2*g (p.1+p.2)
  have hc:Continuous F:=by unfold F;fun_prop
  constructor
  · have hp:MeasurePreserving (Prod.swap:ℝ×ℝ→ℝ×ℝ) ((volume:Measure ℝ).prod volume) ((volume:Measure ℝ).prod volume):=Measure.measurePreserving_swap
    have hh:=integral_map (μ:=(volume:Measure ℝ).prod volume) hp.measurable.aemeasurable hc.aestronglyMeasurable
    rw [hp.map_eq] at hh
    calc
      _=∫p:ℝ×ℝ,F p.swap:=by
        apply integral_congr_ae;apply Eventually.of_forall;intro x
        change g x.1*j x.2*g (x.1+x.2)=j x.2*g x.1*g (x.2+x.1)
        rw [add_comm x.2 x.1];ring
      _=_:=hh.symm
  · have hp:=measurePreserving_add_prod_neg_right (volume:Measure ℝ) volume
    have hh:=integral_map (μ:=(volume:Measure ℝ).prod volume) hp.measurable.aemeasurable hc.aestronglyMeasurable
    rw [hp.map_eq] at hh
    calc
      _=∫p:ℝ×ℝ,F (p.1+p.2,-p.1):=by
        apply integral_congr_ae;apply Eventually.of_forall;intro p
        change g p.1*g p.2*j (p.1+p.2)=j (p.1+p.2)*g (-p.1)*g (p.1+p.2+-p.1)
        rw [g_even,show p.1+p.2+-p.1=p.2 by ring];ring
      _=_:=hh.symm
set_option maxHeartbeats 800000 in
lemma reduced_numerator:(∫p:ℝ×ℝ,g p.1*g p.2*g (p.1+p.2)*calcNorm p.1 p.2)=
    4*Tri g g g+18*Tri j g g+18*Tri h h h:=by
  let f(a b c:ℝ→ℝ)(p:ℝ×ℝ):=a p.1*b p.2*c (p.1+p.2)
  have cg:Continuous g:=cont_g
  have cj:Continuous j:=cont_j
  have ch:Continuous h:=cont_h
  have bg(u:ℝ):‖g u‖≤1:=by rw [Real.norm_of_nonneg (gb u).1];exact g_le u
  have bj(u:ℝ):‖j u‖≤1:=by rw [Real.norm_of_nonneg (j_bound u).1];exact (j_bound u).2.trans (g_le u)
  have bh(u:ℝ):‖h u‖≤1:=by rw [Real.norm_of_nonneg (h_bound u).1];exact (h_bound u).2.trans (g_le u)
  have i0:Integrable (f g g g):=tri_int g_int g_int cg bg
  have i1:Integrable (f j g g):=tri_int j_int g_int cg bg
  have i2:Integrable (f g j g):=tri_int g_int j_int cg bg
  have i3:Integrable (f g g j):=tri_int g_int g_int cj bj
  have i4:Integrable (f h h h):=tri_int h_int h_int ch bh
  have eq(p:ℝ×ℝ):g p.1*g p.2*g (p.1+p.2)*calcNorm p.1 p.2=
      4*f g g g p+6*(f j g g p+f g j g p+f g g j p)+18*f h h h p:=by
    unfold f calcNorm j h;ring
  simp_rw [eq]
  erw [integral_add ((i0.const_mul 4).add (((i1.add i2).add i3).const_mul 6)) (i4.const_mul 18),
    integral_add (i0.const_mul 4) (((i1.add i2).add i3).const_mul 6),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add (i1.add i2) i3,integral_add i1 i2]
  change 4*Tri g g g+6*(Tri j g g+Tri g j g+Tri g g j)+18*Tri h h h=_
  rw [tri_permute.1,tri_permute.2];ring
def pref:ℝ:=8*(8*π)⁻¹^3*(π/2)
lemma general_average (V:Config 3→ℝ) (v:ℝ→ℝ→ℝ)
    (cV:Continuous V) (hi:Integrable (fun x:Config 3=>QuantumGas.minor 1 x*V x))
    (h:∀u t s,V (xyz u t s)=v u t):
    (∫x:Config 3,QuantumGas.minor 1 x*V x)=pref*(∫p:ℝ×ℝ,g p.1*g p.2*g (p.1+p.2)*v p.1 p.2):=by
  have hc:Continuous (fun x:Config 3=>QuantumGas.minor 1 x*V x):=(QuantumGas.continuous_minor (by decide)).mul cV
  rw [gap_coordinates _ hi hc]
  have he(p:ℝ×ℝ):(∫s:ℝ,QuantumGas.minor 1 (xyz p.1 p.2 s)*V (xyz p.1 p.2 s))=
      ((8*π)⁻¹^3*(π/2))*(g p.1*g p.2*g (p.1+p.2)*v p.1 p.2):=by
    simp_rw [gas_chart,h];rw [integral_mul_const,integral_const_mul,center_fixed];ring
  simp_rw [he];rw [integral_const_mul];unfold pref;ring
theorem gas_mass:den 3=pref*Tri g g g:=by
  simpa [den,Tri] using general_average (fun _=>1) (fun _ _=>1) continuous_const
    (by simpa using QuantumGas.minor_integrable (n:=3) (k:=1) (by decide)) (fun _ _ _=>rfl)
theorem numerator:(∫x:Config 3,QuantumGas.minor 1 x*radial (coord x))=
    pref*(4*Tri g g g+18*Tri j g g+18*Tri h h h):=by
  let B:=pairedBC (primitive 3) (primitive 3)
  have eq(x:Config 3):B (coord x)=radial (coord x):=fixed_radial _
  have hi:=gap_integrable B
  simp_rw [eq] at hi
  rw [general_average (fun x=>radial (coord x)) calcNorm (by unfold radial sechG arg coord;fun_prop (disch:=intro x;positivity)) hi observable_chart,reduced_numerator]
theorem cubic_convolutions:paired (primitive 3) (primitive 3)=
    (4*Tri g g g+18*Tri j g g+18*Tri h h h)/Tri g g g:=by
  rw [exact_average,gas_mass,numerator]
  have h:pref≠0:=by unfold pref;positivity
  exact mul_div_mul_left _ _ h
#print axioms triple_center
#print axioms gas_mass
#print axioms cubic_convolutions
end
end AdS4CFT3.M2RankThreeMeasure

