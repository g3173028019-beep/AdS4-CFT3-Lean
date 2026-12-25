import AdS4CFT3.M2RankThreeMoments
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
/-! # Evaluation of the genuine rank-three three-eigenvalue integral -/
namespace AdS4CFT3.M2RankThreeIntegral
noncomputable section
open Real Filter MeasureTheory Set
open M2RankThreeFourier M2RankThreeMeasure M2RankThreeMoments
open scoped FourierTransform RealInnerProductSpace BigOperators
def twoP:ℝ:=2*π
lemma twoP_pos:0<twoP:=by unfold twoP;positivity
lemma evenF {u:ℝ→ℝ} (he:∀x,u (-x)=u x) (q:ℝ):F u (-q)=F u q:=by
  unfold F
  calc _=(∫x:ℝ,phase (-q) (-x)*(u (-x):ℂ)):=(integral_neg_eq_self (fun x:ℝ=>phase (-q) x*(u x:ℂ)) volume).symm
       _=_:=by simp [phase,he]
lemma charF (u:ℝ→ℝ) (q:ℝ):𝓕 (fun x:ℝ=>(u x:ℂ)) q=F u (-twoP*q):=by
  rw [Real.fourier_eq'];unfold F phase twoP
  apply integral_congr_ae;exact .of_forall fun x=>by dsimp only;rw [Real.inner_apply];push_cast;simp only [smul_eq_mul];congr 2;ring
lemma inversion {u:ℝ→ℝ} (he:∀x,u (-x)=u x) (hu:Integrable u) (hc:Continuous u)
    (hi:Integrable (F u)) (x:ℝ):(u x:ℂ)=(twoP:ℂ)⁻¹*∫q:ℝ,phase q x*F u q:=by
  have ff:𝓕 (fun x:ℝ=>(u x:ℂ))=fun q=>F u (-twoP*q):=funext (charF u)
  have hf:Integrable (𝓕 (fun x:ℝ=>(u x:ℂ))):=by rw [ff];exact hi.comp_mul_left' (neg_ne_zero.mpr twoP_pos.ne')
  have h0:=hu.ofReal.fourierInv_fourier_eq hf ((Complex.continuous_ofReal.comp hc).continuousAt (x:=x))
  rw [Real.fourierInv_eq] at h0
  have hh(q:ℝ): 𝐞 (inner ℝ q x) • (𝓕 (fun t:ℝ=>(u t:ℂ)) q)=phase (twoP*q) x*F u (twoP*q):=by
    rw [charF,neg_mul,evenF he,Real.inner_apply,Circle.smul_def,Real.fourierChar_apply]
    unfold phase twoP;simp only [smul_eq_mul];push_cast;congr 2;ring
  rw [←h0];simp_rw [hh]
  rw [Measure.integral_comp_mul_left (fun q=>phase q x*F u q) twoP,abs_of_pos (inv_pos.mpr twoP_pos),Complex.real_smul,Complex.ofReal_inv]
lemma phase_add (q x y:ℝ):phase q (x+y)=phase q x*phase q y:=by simp [phase,mul_add,Complex.exp_add]
def prodK (a b c:ℝ→ℝ) (p:ℝ×ℝ) (q:ℝ):ℂ:=(a p.1:ℂ)*(b p.2:ℂ)*(phase q (p.1+p.2)*F c q)
lemma trip_int {a b c:ℝ→ℝ} (ha:Integrable a) (hb:Integrable b) (hc:Integrable (F c)):
    Integrable (Function.uncurry (prodK a b c)) ((volume:Measure (ℝ×ℝ)).prod volume):=by
  have h1:Integrable (fun p:ℝ×ℝ=>(a p.1:ℂ)*(b p.2:ℂ)):=ha.ofReal.mul_prod hb.ofReal
  have h2:=h1.mul_prod hc
  have h3:Continuous (fun v:(ℝ×ℝ)×ℝ=>phase v.2 (v.1.1+v.1.2)):=by unfold phase;fun_prop
  apply (h2.bdd_mul (c:=1) h3.aestronglyMeasurable (.of_forall fun v=>(phase_norm _ _).le)).congr
  exact .of_forall fun v=>by unfold Function.uncurry prodK;ring
theorem tri_fourier {a b c:ℝ→ℝ} (ha:Integrable a) (hb:Integrable b) (hc:Integrable c)
    (hC:Continuous c) (he:∀x,c (-x)=c x) (hF:Integrable (F c)):
    ((Tri a b c:ℝ):ℂ)=(twoP:ℂ)⁻¹*∫q:ℝ,F a q*F b q*F c q:=by
  have hx(p:ℝ×ℝ):(a p.1:ℂ)*(b p.2:ℂ)*(c (p.1+p.2):ℂ)=(twoP:ℂ)⁻¹*∫q:ℝ,prodK a b c p q:=by
    rw [inversion he hc hC hF];unfold prodK;rw [integral_const_mul];ring
  have hy(q:ℝ):(∫p:ℝ×ℝ,prodK a b c p q)=F a q*F b q*F c q:=by
    have h0(p:ℝ×ℝ):prodK a b c p q=((phase q p.1*(a p.1:ℂ))*(phase q p.2*(b p.2:ℂ)))*F c q:=by
      rw [prodK,phase_add];ring
    simp_rw [h0];rw [integral_mul_const,show (volume:Measure (ℝ×ℝ))=volume.prod volume from rfl,integral_prod_mul (fun x=>phase q x*(a x:ℂ)) (fun y=>phase q y*(b y:ℂ))];rfl
  have hz:(∫p:ℝ×ℝ,((a p.1*b p.2*c (p.1+p.2):ℝ):ℂ))=((Tri a b c:ℝ):ℂ):=
    integral_ofReal (𝕜:=ℂ) (μ:=volume) (f:=fun p:ℝ×ℝ=>a p.1*b p.2*c (p.1+p.2))
  rw [←hz];simp_rw [Complex.ofReal_mul,hx,integral_const_mul]
  rw [integral_integral_swap (trip_int ha hb hF)];simp_rw [hy]
structure Atom where
  k:ℤ
  d:ℕ
  c:ℚ
  deriving DecidableEq,Repr
def eval (m:ℕ) : List Atom→ℝ→ℝ
|[],_=>0
|x::xs,q=>(x.c:ℝ)*mon m x.d ((x.k:ℝ)/2) q+eval m xs q
def sound (m:ℕ) (x:Atom):Prop:=x.k.natAbs<2*m
instance (m:ℕ) (x:Atom):Decidable (sound m x):=inferInstanceAs (Decidable (x.k.natAbs<2*m))
lemma strip {m:ℕ} {x:Atom} (hx:sound m x):|(x.k:ℝ)/2|<(m:ℝ):=by
  have h:(x.k.natAbs:ℝ)<2*(m:ℝ):=by exact_mod_cast hx
  rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
  have hi:|(x.k:ℝ)|=(x.k.natAbs:ℝ):=by rw [Nat.cast_natAbs,Int.cast_abs]
  rw [hi];linarith
lemma eval_int {m:ℕ} {L:List Atom} (hL:∀x∈L,sound m x):Integrable (eval m L):=by
  induction L with
  | nil=>exact integrable_zero _ _ _
  | cons x xs ih=>
    exact ((mon_int (strip (hL _ List.mem_cons_self)) x.d).const_mul (x.c:ℝ)).add
      (ih (fun y hy=>hL _ (List.mem_cons_of_mem _ hy)))
def checkA (x:Atom):Prop:=(x.k=1 ∨ x.k= -1 ∨ x.k=3 ∨ x.k= -3) ∧ x.d≤6
instance (x:Atom):Decidable (checkA x):=inferInstanceAs (Decidable ((_ ∨ _ ∨ _ ∨ _) ∧ _))
def mag (x:Atom):ℝ:=if x.k=1 then tab₁ x.d else if x.k= -1 then (-1:ℝ)^x.d*tab₁ x.d else
  if x.k=3 then -tab₃ x.d else -((-1:ℝ)^x.d*tab₃ x.d)
def val : List Atom→ℝ
|[]=>0
|x::xs=>(x.c:ℝ)*mag x+val xs
lemma atom_val {x:Atom} (hx:checkA x):(∫q:ℝ,mon 3 x.d ((x.k:ℝ)/2) q)=sqrt 2/π^2*mag x:=by
  rcases hx with ⟨hx,hd⟩;rcases hx with h|h|h|h
  · rw [h];simpa [mag,h,a₁] using moment₁ hd
  · rw [h,show (((-1:ℤ):ℝ)/2)= -a₁ by norm_num [a₁],reflected,moment₁ hd];simp [mag,h];ring
  · rw [h];simpa [mag,h,a₃,neg_div,neg_mul] using moment₃ hd
  · rw [h,show (((-3:ℤ):ℝ)/2)= -a₃ by norm_num [a₃],reflected,moment₃ hd];simp [mag,h];ring
lemma cert_sound {x:Atom} (hx:checkA x):sound 3 x:=by
  rcases hx.1 with h|h|h|h <;>norm_num [sound,h]
theorem eval_val {L:List Atom} (hL:∀x∈L,checkA x):(∫q:ℝ,eval 3 L q)=sqrt 2/π^2*val L:=by
  induction L with
  | nil=>simp [eval,val]
  | cons x xs ih=>
    have hx:=hL x List.mem_cons_self
    have hs(y) (hy:y∈xs):checkA y:=hL y (List.mem_cons_of_mem _ hy)
    simp only [eval,val,integral_add ((mon_int (strip (cert_sound hx)) x.d).const_mul (x.c:ℝ)) (eval_int (fun y h=>cert_sound (hs y h))),integral_const_mul,atom_val hx,ih hs]
    ring
def E (q:ℝ):ℝ:=exp (t q)
lemma ez (k:ℤ) (q:ℝ):exp (((k:ℝ)/2)*(π*q))=E q^k:=by
  rw [show ((k:ℝ)/2)*(π*q)=(k:ℝ)*t q by unfold t;ring,exp_intCast_mul];rfl
lemma ce (q:ℝ):Cc q=(E q+(E q)⁻¹)/2:=by rw [Cc,E,cosh_eq,exp_neg]
lemma se (q:ℝ):Ss q=(E q-(E q)⁻¹)/2:=by rw [Ss,E,sinh_eq,exp_neg]
lemma monatom (m:ℕ) (x:Atom) (q:ℝ):mon m x.d ((x.k:ℝ)/2) q=(Dd q)⁻¹^m*(q^x.d*(E q)^x.k):=by rw [mon,ez]
lemma monZ (m n:ℕ) (k:ℤ) (q:ℝ):mon m n ((k:ℝ)/2) q=(Dd q)⁻¹^m*(q^n*(E q)^k):=by rw [mon,ez]
def lg:List Atom:=[⟨-1,0,1/2⟩,⟨-1,1,1⟩,⟨1,0,1/2⟩,⟨1,1,-1⟩]
set_option maxHeartbeats 650000 in
lemma model_lg (q:ℝ):eval 1 lg q=(Dd q)⁻¹^1*(G q):=by
  have hn:E q≠0:=exp_ne_zero _
  simp only [lg,eval,monZ,G,H,J,ce,se];norm_num <;>field_simp [hn] <;>ring
lemma safe_lg:∀x∈lg,sound 1 x:=by decide
def lh:List Atom:=[⟨-1,0,1/8⟩,⟨-1,1,-1/2⟩,⟨-1,2,-1/2⟩,⟨1,0,1/8⟩,⟨1,1,1/2⟩,⟨1,2,-1/2⟩]
set_option maxHeartbeats 650000 in
lemma model_lh (q:ℝ):eval 1 lh q=(Dd q)⁻¹^1*(H q):=by
  have hn:E q≠0:=exp_ne_zero _
  simp only [lh,eval,monZ,G,H,J,ce,se];norm_num <;>field_simp [hn] <;>ring
lemma safe_lh:∀x∈lh,sound 1 x:=by decide
def lggg:List Atom:=[⟨-3,0,1/8⟩,⟨-3,1,3/4⟩,⟨-3,2,3/2⟩,⟨-3,3,1⟩,⟨-1,0,3/8⟩,⟨-1,1,3/4⟩,⟨-1,2,-3/2⟩,⟨-1,3,-3⟩,⟨1,0,3/8⟩,⟨1,1,-3/4⟩,⟨1,2,-3/2⟩,⟨1,3,3⟩,⟨3,0,1/8⟩,⟨3,1,-3/4⟩,⟨3,2,3/2⟩,⟨3,3,-1⟩]
set_option maxHeartbeats 650000 in
lemma model_lggg (q:ℝ):eval 3 lggg q=(Dd q)⁻¹^3*(G q^3):=by
  have hn:E q≠0:=exp_ne_zero _
  simp only [lggg,eval,monZ,G,H,J,ce,se];norm_num <;>field_simp [hn] <;>ring
lemma safe_lggg:∀x∈lggg,checkA x:=by decide
def ljgg:List Atom:=[⟨-3,0,1/64⟩,⟨-3,1,7/96⟩,⟨-3,2,1/6⟩,⟨-3,3,1/3⟩,⟨-3,4,5/12⟩,⟨-3,5,1/6⟩,⟨-1,0,3/64⟩,⟨-1,1,7/96⟩,⟨-1,2,1/12⟩,⟨-1,3,1/6⟩,⟨-1,4,-5/12⟩,⟨-1,5,-1/2⟩,⟨1,0,3/64⟩,⟨1,1,-7/96⟩,⟨1,2,1/12⟩,⟨1,3,-1/6⟩,⟨1,4,-5/12⟩,⟨1,5,1/2⟩,⟨3,0,1/64⟩,⟨3,1,-7/96⟩,⟨3,2,1/6⟩,⟨3,3,-1/3⟩,⟨3,4,5/12⟩,⟨3,5,-1/6⟩]
set_option maxHeartbeats 650000 in
lemma model_ljgg (q:ℝ):eval 3 ljgg q=(Dd q)⁻¹^3*(J q*G q^2):=by
  have hn:E q≠0:=exp_ne_zero _
  simp only [ljgg,eval,monZ,G,H,J,ce,se];norm_num <;>field_simp [hn] <;>ring
lemma safe_ljgg:∀x∈ljgg,checkA x:=by decide
def lhhh:List Atom:=[⟨-3,0,1/512⟩,⟨-3,1,-3/128⟩,⟨-3,2,9/128⟩,⟨-3,3,1/16⟩,⟨-3,4,-9/32⟩,⟨-3,5,-3/8⟩,⟨-3,6,-1/8⟩,⟨-1,0,3/512⟩,⟨-1,1,-3/128⟩,⟨-1,2,-21/128⟩,⟨-1,3,9/16⟩,⟨-1,4,21/32⟩,⟨-1,5,-3/8⟩,⟨-1,6,-3/8⟩,⟨1,0,3/512⟩,⟨1,1,3/128⟩,⟨1,2,-21/128⟩,⟨1,3,-9/16⟩,⟨1,4,21/32⟩,⟨1,5,3/8⟩,⟨1,6,-3/8⟩,⟨3,0,1/512⟩,⟨3,1,3/128⟩,⟨3,2,9/128⟩,⟨3,3,-1/16⟩,⟨3,4,-9/32⟩,⟨3,5,3/8⟩,⟨3,6,-1/8⟩]
set_option maxHeartbeats 650000 in
lemma model_lhhh (q:ℝ):eval 3 lhhh q=(Dd q)⁻¹^3*(H q^3):=by
  have hn:E q≠0:=exp_ne_zero _
  simp only [lhhh,eval,monZ,G,H,J,ce,se];norm_num <;>field_simp [hn] <;>ring
lemma safe_lhhh:∀x∈lhhh,checkA x:=by decide
def amp:ℝ:=sqrt 2*π
lemma F_integrable {L:List Atom} {u:ℝ→ℝ} {U:ℝ→ℝ}
    (hL:∀x∈L,sound 1 x) (h1:∀q,eval 1 L q=(Dd q)⁻¹^1*U q)
    (ht:∀q,F u q=((rr q*U q:ℝ):ℂ)):Integrable (F u):=by
  have hR:Integrable (fun q:ℝ=>amp*eval 1 L q):=(eval_int hL).const_mul _
  apply hR.ofReal.congr
  exact .of_forall fun q=>by
    change ((amp*eval 1 L q:ℝ):ℂ)=F u q
    rw [ht,h1];apply congrArg Complex.ofReal;unfold amp rr;ring
lemma assemble {a b c:ℝ→ℝ} {L:List Atom} (ha:Integrable a) (hb:Integrable b) (hc:Integrable c)
    (hC:Continuous c) (he:∀x,c (-x)=c x) (hF:Integrable (F c))
    (hL:∀x∈L,checkA x) (hp:∀q,F a q*F b q*F c q=((amp^3*eval 3 L q:ℝ):ℂ)):
    Tri a b c=2*val L:=by
  have h:=tri_fourier ha hb hc hC he hF
  have hI:(∫q:ℝ,((amp^3*eval 3 L q:ℝ):ℂ))=((amp^3*(sqrt 2/π^2*val L):ℝ):ℂ):=by
    calc _=((∫q:ℝ,amp^3*eval 3 L q:ℝ):ℂ):=integral_ofReal
         _=_:=by rw [integral_const_mul,eval_val hL]
  simp_rw [hp] at h;rw [hI] at h
  have hs:(sqrt 2)^4=4:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (by norm_num:0≤(2:ℝ))];norm_num
  have hK:twoP⁻¹*(amp^3*(sqrt 2/π^2))=2:=by unfold twoP amp;field_simp [pi_ne_zero];linear_combination hs
  apply Complex.ofReal_injective
  calc _=_:=h
       _=((twoP⁻¹*(amp^3*(sqrt 2/π^2))*val L:ℝ):ℂ):=by push_cast;ring
       _=_:=by rw [hK]
lemma eh (q:ℝ):h (-q)=h q:=by rw [h,h,g_even];simp [S]
lemma val_ggg:val lggg=6*π*(π-3):=by norm_num [lggg,val,mag,tab₁,tab₃] <;>ring
theorem integral_ggg:Tri g g g=2*(6*π*(π-3)):=by
  rw [←val_ggg];apply assemble g_int g_int g_int cont_g g_even (F_integrable safe_lg model_lg transform_g) safe_lggg
  intro q;simp only [transform_g,transform_j,transform_h,←Complex.ofReal_mul];apply congrArg Complex.ofReal
  rw [model_lggg];unfold rr amp;ring
lemma val_jgg:val ljgg=π*(8*π-25):=by norm_num [ljgg,val,mag,tab₁,tab₃] <;>ring
theorem integral_jgg:Tri j g g=2*(π*(8*π-25)):=by
  rw [←val_jgg];apply assemble j_int g_int g_int cont_g g_even (F_integrable safe_lg model_lg transform_g) safe_ljgg
  intro q;simp only [transform_g,transform_j,transform_h,←Complex.ofReal_mul];apply congrArg Complex.ofReal
  rw [model_ljgg];unfold rr amp;ring
lemma val_hhh:val lhhh=3*π*(22-7*π):=by norm_num [lhhh,val,mag,tab₁,tab₃] <;>ring
theorem integral_hhh:Tri h h h=2*(3*π*(22-7*π)):=by
  rw [←val_hhh];apply assemble h_int h_int h_int cont_h eh (F_integrable safe_lh model_lh transform_h) safe_lhhh
  intro q;simp only [transform_g,transform_j,transform_h,←Complex.ofReal_mul];apply congrArg Complex.ofReal
  rw [model_lhhh];unfold rr amp;ring
open M2CubicPrimitive
theorem exact_cubic_pairing:paired (primitive 3) (primitive 3)=(111-35*π)/(π-3):=by
  rw [cubic_convolutions,integral_ggg,integral_jgg,integral_hhh]
  have he:π-3≠0:=sub_ne_zero.mpr (by linarith [Real.pi_gt_d4])
  field_simp [pi_ne_zero,he];ring
#print axioms tri_fourier
#print axioms integral_jgg
#print axioms integral_hhh
#print axioms exact_cubic_pairing
end
end AdS4CFT3.M2RankThreeIntegral

