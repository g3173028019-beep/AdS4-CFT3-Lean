import AdS4CFT3.M2RankThreeIntegral
/-! # Seventh-order tilted moments and the Fourier side of the finite-rank quartic -/
namespace AdS4CFT3.M2QuarticTransform
noncomputable section
open Real MeasureTheory
open M2RankThreeFourier M2RankThreeMeasure M2RankThreeMoments M2RankThreeIntegral
open scoped BigOperators
def k4 (x:ℝ):ℝ:=g x*(S x)^4
lemma k4_int:Integrable k4:=by
  have hc:Continuous k4:=by unfold k4;fun_prop
  apply g_int.mono' hc.aestronglyMeasurable;exact Filter.Eventually.of_forall fun x=>by
    rw [k4,Real.norm_of_nonneg (mul_nonneg (gb _).1 (pow_nonneg (Sb _).1.le _))]
    exact mul_le_of_le_one_right (gb x).1 (pow_le_one₀ (Sb _).1.le (Sb _).2)
lemma five (q:ℝ):(∫x:ℝ,ker 5 (vp q) x)=(9-vp q^2)/12*(∫x:ℝ,ker 3 (vp q) x):=by
  have hA:A 3 (vp q)≠0:=by intro h;have hh:=congrArg Complex.re h;norm_num [A,vpRe] at hh
  have hB:B 3 (vp q)≠0:=by intro h;have hh:=congrArg Complex.re h;norm_num [B,vpRe] at hh
  rw [bilateral_beta (m:=5) (by rw [vpRe];norm_num),stepAB hA hB,bilateral_beta (m:=3) (by rw [vpRe];norm_num)]
  norm_num [Complex.Gamma_nat_eq_factorial];ring
lemma six (q:ℝ):(∫x:ℝ,ker 6 (vp q) x)=(16-vp q^2)/20*(∫x:ℝ,ker 4 (vp q) x):=by
  have hA:A 4 (vp q)≠0:=by intro h;have hh:=congrArg Complex.re h;norm_num [A,vpRe] at hh
  have hB:B 4 (vp q)≠0:=by intro h;have hh:=congrArg Complex.re h;norm_num [B,vpRe] at hh
  rw [bilateral_beta (m:=6) (by rw [vpRe];norm_num),stepAB hA hB,bilateral_beta (m:=4) (by rw [vpRe];norm_num)]
  norm_num [Complex.Gamma_nat_eq_factorial];ring
def KK (q:ℝ):ℝ:=(q^4/24+11*q^2/48+7/128)*Cc q-(q^5/60+q^3/8+29*q/960)*Ss q
lemma difference (q:ℝ):2*(L 5 q-L 6 q)=rr q*KK q:=by
  unfold L;rw [five,six,third (by rw [vpRe];norm_num) (by simpa using neReal q (-1) (by norm_num))
    (by simpa using neReal q 1 (by norm_num)),dnform,
    fourth (by rw [vpRe];norm_num) (by simpa using neReal q (-2) (by norm_num))
    (by simpa using neReal q 2 (by norm_num)) (by simpa using neReal q 0 (by norm_num)),
    show (Real.pi:ℂ)*vp q/Complex.sin (Real.pi*vp q/2)=vp q*((Real.pi:ℂ)/Complex.sin (Real.pi*vp q/2)) by ring,dsform]
  norm_num [pow_two,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,vpRe,vpIm,KK];ring
theorem transform_k4 (q:ℝ):M2RankThreeFourier.F k4 q=((rr q*KK q:ℝ):ℂ):=by
  have he:k4=(fun x=>mid 4 x-mid (4+2) x):=by funext x;rw [same];simp [k4,g,mid];ring
  rw [he,gap];exact congrArg Complex.ofReal (difference q)
def last₁:ℝ:=((73833:ℝ)*π^2+(-154728:ℝ)*π+(-242592:ℝ))/1024
lemma lead7₁:lead a₁ 7=last₁:=by
  have ht:=rec₁ 7
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,quad,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6] at ht
  unfold last₁;linear_combination ht
lemma seventh₁:(∫q:ℝ,mon 3 7 a₁ q)=sqrt 2/π^2*last₁:=by
  have h:co a₁≠0:=by rw [faces1.1];positivity
  calc _=lead a₁ 7/(π^2*co a₁):=by rw [mon_val,lead];field_simp [pi_ne_zero,h]
       _=_:=by rw [lead7₁,faces1.1];field_simp [pi_ne_zero,(sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne'];linear_combination -last₁*sq_sqrt (by norm_num:0≤(2:ℝ))
def last₃:ℝ:=((123055:ℝ)*π^2+(-464184:ℝ)*π+(242592:ℝ))/1024
lemma lead7₃:lead a₃ 7=last₃:=by
  have ht:=rec₃ 7
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,quad,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6] at ht
  unfold last₃;linear_combination ht
lemma seventh₃:(∫q:ℝ,mon 3 7 a₃ q)=-sqrt 2/π^2*last₃:=by
  have h:co a₃≠0:=by rw [faces3.1];exact div_ne_zero (neg_ne_zero.mpr (sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne') (by norm_num)
  calc _=lead a₃ 7/(π^2*co a₃):=by rw [mon_val,lead];field_simp [pi_ne_zero,h]
       _=_:=by rw [lead7₃,faces3.1];field_simp [pi_ne_zero,(sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne'];linear_combination last₃*sq_sqrt (by norm_num:0≤(2:ℝ))
def check7 (x:Atom):Prop:=(x.k=1 ∨ x.k= -1 ∨ x.k=3 ∨ x.k= -3) ∧ x.d≤7
instance (x:Atom):Decidable (check7 x):=inferInstanceAs (Decidable ((_ ∨ _ ∨ _ ∨ _) ∧ _))
def mag7 (x:Atom):ℝ:=if x.d=7 then if x.k=1 then last₁ else if x.k= -1 then -last₁ else
  if x.k=3 then -last₃ else last₃ else mag x
def val7 : List Atom→ℝ
|[]=>0
|x::xs=>(x.c:ℝ)*mag7 x+val7 xs
lemma atom7 {x:Atom} (hx:check7 x):(∫q:ℝ,mon 3 x.d ((x.k:ℝ)/2) q)=sqrt 2/π^2*mag7 x:=by
  by_cases h7:x.d=7
  · simp only [mag7,if_pos h7,h7]
    rcases hx.1 with h|h|h|h
    · rw [h];simpa [a₁] using seventh₁
    · rw [h,show (((-1:ℤ):ℝ)/2)= -a₁ by norm_num [a₁],reflected,seventh₁];norm_num <;>ring
    · rw [h];simpa [a₃,neg_div,neg_mul] using seventh₃
    · rw [h,show (((-3:ℤ):ℝ)/2)= -a₃ by norm_num [a₃],reflected,seventh₃];norm_num <;>ring
  · rw [mag7,if_neg h7];exact atom_val ⟨hx.1,by have hd:=hx.2;omega⟩
lemma cert7 {x:Atom} (hx:check7 x):sound 3 x:=by rcases hx.1 with h|h|h|h <;>norm_num [sound,h]
lemma integral7 {L:List Atom} (hL:∀x∈L,check7 x):(∫q:ℝ,eval 3 L q)=sqrt 2/π^2*val7 L:=by
  induction L with
  | nil=>simp [eval,val7]
  | cons x xs ih=>
    have hx:=hL x List.mem_cons_self
    have hs(y) (hy:y∈xs):check7 y:=hL y (List.mem_cons_of_mem _ hy)
    simp only [eval,val7,integral_add ((mon_int (strip (cert7 hx)) x.d).const_mul (x.c:ℝ)) (eval_int (fun y h=>cert7 (hs y h))),integral_const_mul,atom7 hx,ih hs]
    ring
lemma assemble7 {a b c:ℝ→ℝ} {L:List Atom} (ha:Integrable a) (hb:Integrable b) (hc:Integrable c)
    (hC:Continuous c) (he:∀x,c (-x)=c x) (hF:Integrable (F c))
    (hL:∀x∈L,check7 x) (hp:∀q,F a q*F b q*F c q=((amp^3*eval 3 L q:ℝ):ℂ)):
    Tri a b c=2*val7 L:=by
  have h:=tri_fourier ha hb hc hC he hF
  have hI:(∫q:ℝ,((amp^3*eval 3 L q:ℝ):ℂ))=((amp^3*(sqrt 2/π^2*val7 L):ℝ):ℂ):=by
    calc _=((∫q:ℝ,amp^3*eval 3 L q:ℝ):ℂ):=integral_ofReal
         _=_:=by rw [integral_const_mul,integral7 hL]
  simp_rw [hp] at h;rw [hI] at h
  have hs:(sqrt 2)^4=4:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (by norm_num:0≤(2:ℝ))];norm_num
  have hK:twoP⁻¹*(amp^3*(sqrt 2/π^2))=2:=by unfold twoP amp;field_simp [pi_ne_zero];linear_combination hs
  apply Complex.ofReal_injective
  calc _=_:=h
       _=((twoP⁻¹*(amp^3*(sqrt 2/π^2))*val7 L:ℝ):ℂ):=by push_cast;ring
       _=_:=by rw [hK]
def lkgg:List Atom:=[⟨-3,0,7/1024⟩,⟨-3,1,239/7680⟩,⟨-3,2,91/1280⟩,⟨-3,3,93/640⟩,⟨-3,4,35/192⟩,⟨-3,5,41/480⟩,⟨-3,6,7/240⟩,⟨-3,7,1/120⟩,⟨-1,0,21/1024⟩,⟨-1,1,239/7680⟩,⟨-1,2,167/3840⟩,⟨-1,3,163/1920⟩,⟨-1,4,-31/192⟩,⟨-1,5,-79/480⟩,⟨-1,6,-7/240⟩,⟨-1,7,-1/40⟩,⟨1,0,21/1024⟩,⟨1,1,-239/7680⟩,⟨1,2,167/3840⟩,⟨1,3,-163/1920⟩,⟨1,4,-31/192⟩,⟨1,5,79/480⟩,⟨1,6,-7/240⟩,⟨1,7,1/40⟩,⟨3,0,7/1024⟩,⟨3,1,-239/7680⟩,⟨3,2,91/1280⟩,⟨3,3,-93/640⟩,⟨3,4,35/192⟩,⟨3,5,-41/480⟩,⟨3,6,7/240⟩,⟨3,7,-1/120⟩]
set_option maxHeartbeats 900000 in
lemma model_kgg (q:ℝ):eval 3 lkgg q=(Dd q)⁻¹^3*(KK q*G q^2):=by
  have hn:E q≠0:=Real.exp_ne_zero _
  simp only [lkgg,eval,monZ,G,J,KK,ce,se];norm_num <;>field_simp [hn] <;>ring
lemma safe_kgg:∀x∈lkgg,check7 x:=by decide
lemma value_kgg:val7 lkgg=π*(570*π-1787)/60:=by norm_num [lkgg,val7,mag7,mag,tab₁,tab₃,last₁,last₃] <;>ring
theorem integral_kgg:Tri k4 g g=2*(π*(570*π-1787)/60):=by
  rw [←value_kgg];apply assemble7 k4_int g_int g_int cont_g g_even (F_integrable safe_lg model_lg transform_g) safe_kgg
  intro q;simp only [transform_g,transform_j,transform_k4,←Complex.ofReal_mul];apply congrArg Complex.ofReal
  rw [model_kgg];unfold rr amp;ring
def ljjg:List Atom:=[⟨-3,0,1/512⟩,⟨-3,1,5/768⟩,⟨-3,2,25/1152⟩,⟨-3,3,31/576⟩,⟨-3,4,23/288⟩,⟨-3,5,17/144⟩,⟨-3,6,7/72⟩,⟨-3,7,1/36⟩,⟨-1,0,3/512⟩,⟨-1,1,5/768⟩,⟨-1,2,47/1152⟩,⟨-1,3,3/64⟩,⟨-1,4,13/288⟩,⟨-1,5,1/16⟩,⟨-1,6,-7/72⟩,⟨-1,7,-1/12⟩,⟨1,0,3/512⟩,⟨1,1,-5/768⟩,⟨1,2,47/1152⟩,⟨1,3,-3/64⟩,⟨1,4,13/288⟩,⟨1,5,-1/16⟩,⟨1,6,-7/72⟩,⟨1,7,1/12⟩,⟨3,0,1/512⟩,⟨3,1,-5/768⟩,⟨3,2,25/1152⟩,⟨3,3,-31/576⟩,⟨3,4,23/288⟩,⟨3,5,-17/144⟩,⟨3,6,7/72⟩,⟨3,7,-1/36⟩]
set_option maxHeartbeats 900000 in
lemma model_jjg (q:ℝ):eval 3 ljjg q=(Dd q)⁻¹^3*(J q^2*G q):=by
  have hn:E q≠0:=Real.exp_ne_zero _
  simp only [ljjg,eval,monZ,G,J,KK,ce,se];norm_num <;>field_simp [hn] <;>ring
lemma safe_jjg:∀x∈ljjg,check7 x:=by decide
lemma value_jjg:val7 ljjg=π*(135*π-424)/6:=by norm_num [ljjg,val7,mag7,mag,tab₁,tab₃,last₁,last₃] <;>ring
theorem integral_jjg:Tri j j g=2*(π*(135*π-424)/6):=by
  rw [←value_jjg];apply assemble7 j_int j_int g_int cont_g g_even (F_integrable safe_lg model_lg transform_g) safe_jjg
  intro q;simp only [transform_g,transform_j,transform_k4,←Complex.ofReal_mul];apply congrArg Complex.ofReal
  rw [model_jjg];unfold rr amp;ring
#print axioms transform_k4
#print axioms integral_kgg
#print axioms integral_jjg
end
end AdS4CFT3.M2QuarticTransform

