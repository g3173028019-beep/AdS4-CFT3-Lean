import AdS4CFT3.M2QuarticTransform
/-! # Unbounded-degree spectral moment machine and the mixed three-brane master integral -/
namespace AdS4CFT3.M2QuinticTransform
noncomputable section
open Real MeasureTheory
open M2RankThreeFourier M2RankThreeMeasure M2RankThreeMoments M2RankThreeIntegral M2QuarticTransform
open scoped BigOperators
def l3 (x:ℝ):ℝ:=g x*(S x)^3
lemma l3_int:Integrable l3:=by
  have hc:Continuous l3:=by unfold l3;fun_prop
  apply g_int.mono' hc.aestronglyMeasurable;exact Filter.Eventually.of_forall fun x=>by
    rw [l3,Real.norm_of_nonneg (mul_nonneg (gb _).1 (pow_nonneg (Sb _).1.le _))]
    exact mul_le_of_le_one_right (gb x).1 (pow_le_one₀ (Sb _).1.le (Sb _).2)
def U3 (q:ℝ):ℝ:=(-q^4/12-5*q^2/24+5/64)*Cc q+(q^3/6+7*q/24)*Ss q
lemma difference3 (q:ℝ):2*(L 4 q-L 5 q)=rr q*U3 q:=by
  unfold L;rw [five,third (by rw [vpRe];norm_num) (by simpa using neReal q (-1) (by norm_num))
    (by simpa using neReal q 1 (by norm_num)),dnform,
    fourth (by rw [vpRe];norm_num) (by simpa using neReal q (-2) (by norm_num))
    (by simpa using neReal q 2 (by norm_num)) (by simpa using neReal q 0 (by norm_num)),
    show (Real.pi:ℂ)*vp q/Complex.sin (Real.pi*vp q/2)=vp q*((Real.pi:ℂ)/Complex.sin (Real.pi*vp q/2)) by ring,dsform]
  norm_num [pow_two,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,vpRe,vpIm,U3];ring
theorem transform_l3 (q:ℝ):F l3 q=((rr q*U3 q:ℝ):ℂ):=by
  have he:l3=(fun x=>mid 3 x-mid (3+2) x):=by funext x;rw [same];simp [l3,g,mid];ring
  rw [he,gap];exact congrArg Complex.ofReal (difference3 q)
def eighth₁:ℝ:=(752211*π^2-1575104*π-2475648)/2048
def eighth₃:ℝ:=(-1253685*π^2+4725312*π-2475648)/2048
lemma lead8₁:lead a₁ 8=eighth₁:=by
  have hh:=rec₁ 8
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,quad,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,lead7₁,last₁] at hh
  unfold eighth₁;linear_combination hh
lemma lead8₃:lead a₃ 8=eighth₃:=by
  have hh:=rec₃ 8
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,quad,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,lead7₃,last₃] at hh
  unfold eighth₃;linear_combination hh
/-- No cutoff on the spectral derivative degree. The two half-integral tilts suffice
for the triple convolution of mirror-gap Fourier kernels of any polynomial degree. -/
def admissible (x:Atom):Prop:=x.k=1 ∨ x.k= -1 ∨ x.k=3 ∨ x.k= -3
instance(x:Atom):Decidable (admissible x):=inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
def mval (x:Atom):ℝ:=if x.k=1 then lead a₁ x.d else if x.k= -1 then (-1:ℝ)^x.d*lead a₁ x.d else
    if x.k=3 then -lead a₃ x.d else -((-1:ℝ)^x.d*lead a₃ x.d)
lemma half1 (d:ℕ):(∫q:ℝ,mon 3 d a₁ q)=sqrt 2/π^2*lead a₁ d:=by
  have h:co a₁≠0:=by rw [faces1.1];positivity
  calc _=lead a₁ d/(π^2*co a₁):=by rw [mon_val,lead];field_simp [pi_ne_zero,h]
       _=_:=by rw [faces1.1];field_simp [pi_ne_zero,(sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne'];linear_combination -lead a₁ d*sq_sqrt (by norm_num:0≤(2:ℝ))
lemma half3 (d:ℕ):(∫q:ℝ,mon 3 d a₃ q)= -sqrt 2/π^2*lead a₃ d:=by
  have h:co a₃≠0:=by rw [faces3.1];exact div_ne_zero (neg_ne_zero.mpr (sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne') (by norm_num)
  calc _=lead a₃ d/(π^2*co a₃):=by rw [mon_val,lead];field_simp [pi_ne_zero,h]
       _=_:=by rw [faces3.1];field_simp [pi_ne_zero,(sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne'];linear_combination lead a₃ d*sq_sqrt (by norm_num:0≤(2:ℝ))
lemma unchecked_degree {x:Atom} (hx:admissible x):(∫q:ℝ,mon 3 x.d ((x.k:ℝ)/2) q)=sqrt 2/π^2*mval x:=by
  rcases hx with h|h|h|h
  · rw [mval,if_pos h,h];simpa [a₁] using half1 x.d
  · rw [mval,if_neg (by omega),if_pos h,h,show (((-1:ℤ):ℝ)/2)= -a₁ by norm_num [a₁],reflected,half1];ring
  · rw [mval,if_neg (by omega),if_neg (by omega),if_pos h,h];simp only [Int.cast_ofNat];rw [show (3:ℝ)/2=a₃ from rfl,half3];ring
  · rw [mval,if_neg (by omega),if_neg (by omega),if_neg (by omega),h,show (((-3:ℤ):ℝ)/2)= -a₃ by norm_num [a₃],reflected,half3];ring
lemma certified {x:Atom} (hx:admissible x):sound 3 x:=by rcases hx with h|h|h|h <;>norm_num [sound,h]
def net : List Atom→ℝ
| []=>0
| x::xs=>(x.c:ℝ)*mval x+net xs
theorem moment_program {l:List Atom} (hl:∀x∈l,admissible x):(∫q:ℝ,eval 3 l q)=sqrt 2/π^2*net l:=by
  induction l with
  | nil=>simp [eval,net]
  | cons x xs ih=>
    have hx:=hl x List.mem_cons_self
    have hs(y) (hy:y∈xs):admissible y:=hl y (List.mem_cons_of_mem _ hy)
    simp only [eval,net,integral_add ((mon_int (strip (certified hx)) x.d).const_mul (x.c:ℝ)) (eval_int (fun y h=>certified (hs y h))),integral_const_mul,unchecked_degree hx,ih hs]
    ring
theorem master {a b c:ℝ→ℝ} {l:List Atom} (ha:Integrable a) (hb:Integrable b) (hc:Integrable c)
    (hC:Continuous c) (he:∀x,c (-x)=c x) (hF:Integrable (F c))
    (hl:∀x∈l,admissible x) (hp:∀q,F a q*F b q*F c q=((amp^3*eval 3 l q:ℝ):ℂ)):
    Tri a b c=2*net l:=by
  have h:=tri_fourier ha hb hc hC he hF
  have hI:(∫q:ℝ,((amp^3*eval 3 l q:ℝ):ℂ))=((amp^3*(sqrt 2/π^2*net l):ℝ):ℂ):=by
    calc _=((∫q:ℝ,amp^3*eval 3 l q:ℝ):ℂ):=integral_ofReal
         _=_:=by rw [integral_const_mul,moment_program hl]
  simp_rw [hp] at h;rw [hI] at h
  have hs:(sqrt 2)^4=4:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (by norm_num:0≤(2:ℝ))];norm_num
  have hK:twoP⁻¹*(amp^3*(sqrt 2/π^2))=2:=by unfold twoP amp;field_simp [pi_ne_zero];linear_combination hs
  apply Complex.ofReal_injective
  calc _=_:=h
       _=((twoP⁻¹*(amp^3*(sqrt 2/π^2))*net l:ℝ):ℂ):=by push_cast;ring
       _=_:=by rw [hK]
def lhh:List Atom:=[⟨-3,0,5/8192⟩,⟨-3,1,-11/1536⟩,⟨-3,2,11/512⟩,⟨-3,3,5/384⟩,⟨-3,4,-17/256⟩,⟨-3,5,-3/32⟩,⟨-3,6,-7/96⟩,⟨-3,7,-1/24⟩,⟨-3,8,-1/96⟩,⟨-1,0,15/8192⟩,⟨-1,1,-11/1536⟩,⟨-1,2,-73/1536⟩,⟨-1,3,61/384⟩,⟨-1,4,119/768⟩,⟨-1,5,-1/96⟩,⟨-1,6,-1/96⟩,⟨-1,7,-1/24⟩,⟨-1,8,-1/32⟩,⟨1,0,15/8192⟩,⟨1,1,11/1536⟩,⟨1,2,-73/1536⟩,⟨1,3,-61/384⟩,⟨1,4,119/768⟩,⟨1,5,1/96⟩,⟨1,6,-1/96⟩,⟨1,7,1/24⟩,⟨1,8,-1/32⟩,⟨3,0,5/8192⟩,⟨3,1,11/1536⟩,⟨3,2,11/512⟩,⟨3,3,-5/384⟩,⟨3,4,-17/256⟩,⟨3,5,3/32⟩,⟨3,6,-7/96⟩,⟨3,7,1/24⟩,⟨3,8,-1/96⟩]
lemma sound_lhh:∀x∈lhh,admissible x:=by decide
set_option maxHeartbeats 1000000 in
lemma model_lhh (q:ℝ):eval 3 lhh q=(Dd q)⁻¹^3*(U3 q*H q^2):=by
  have hn:E q≠0:=Real.exp_ne_zero _
  simp only [lhh,eval,monZ,U3,H,ce,se];norm_num <;>field_simp [hn] <;>ring
lemma value_lhh:net lhh=π*(1706-543*π)/12:=by
  norm_num [lhh,net,mval,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,
    lead7₁,lead7₃,lead8₁,lead8₃,last₁,last₃,eighth₁,eighth₃] <;>ring
theorem integral_lhh:Tri l3 h h=2*(π*(1706-543*π)/12):=by
  rw [←value_lhh];apply master l3_int h_int h_int cont_h eh (F_integrable safe_lh model_lh transform_h) sound_lhh
  intro q;rw [transform_l3,transform_h,model_lhh];unfold rr amp;push_cast;ring
#print axioms moment_program
#print axioms integral_lhh
end
end AdS4CFT3.M2QuinticTransform

