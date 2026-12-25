import AdS4CFT3.MellinOddKKDiagonal
/-! # Full independently reconstructed odd OPE in physical normalization

Match the inverted bulk rows to the signed ACR (2.19) for every allowed
odd charge and twist. External charge normalization uses Gamma duplication
in p; the three-dimensional scalar superblock normalization uses a separate
duplication in t. The factors of π and 2 are not calibrated on a sample. -/
namespace AdS4CFT3.MellinOddKKAllOPE
open Real MellinOddKKR4 MellinOddKKSource MellinOddKKThreshold MellinOddKKDiagonal
open MellinOddKKChu MellinEvenKKR4Physical
noncomputable section
def dy (s:ℝ):ℝ:=(2:ℝ)^s
theorem dpos (s:ℝ):0<dy s:=by unfold dy;positivity
theorem add (s t:ℝ):dy (s+t)=dy s*dy t:=by unfold dy;rw [Real.rpow_add (by norm_num)]
theorem neg (s:ℝ):dy (-s)=(dy s)⁻¹:=by unfold dy;rw [Real.rpow_neg (by norm_num)]
theorem pnorm (p:ℝ)(hp:1<p):(p^2-1)/(Gamma (p/2)*Gamma ((p+3)/2))=dy p/(sqrt π*Gamma (p-1)):=by
  have f:=Gamma_mul_Gamma_add_half (p/2)
  rw [show p/2+1/2=(p+1)/2 by ring,show 2*(p/2)=p by ring] at f
  change Gamma (p/2)*Gamma ((p+1)/2)=Gamma p*dy (1-p)*sqrt π at f
  rw [show 1-p=1+(-p) by ring,add,neg,show dy 1=2 by norm_num [dy]] at f
  have gp:Gamma p=(p-1)*Gamma (p-1):=by simpa using Gamma_add_one (by linarith:p-1≠0)
  rw [gp] at f
  have d:dy p*(Gamma (p/2)*Gamma ((p+1)/2))=2*(p-1)*Gamma (p-1)*sqrt π:=by rw [f];field_simp [(dpos p).ne'] <;>ring
  have e:Gamma ((p+3)/2)=(p+1)/2*Gamma ((p+1)/2):=by rw [show (p+3)/2=(p+1)/2+1 by ring,Gamma_add_one (by linarith)]
  apply (div_eq_div_iff (mul_ne_zero (Gamma_pos_of_pos (by linarith)).ne' (Gamma_pos_of_pos (by linarith)).ne')
    (mul_ne_zero (sqrt_pos.mpr pi_pos).ne' (Gamma_pos_of_pos (by linarith)).ne')).2
  rw [e];linear_combination -((p+1)/2)*d
theorem dnorm (T:ℝ)(h:1<T):Gamma (T+4)=4*dy T*(T+3)*Gamma ((T+3)/2)*Gamma (A T)/sqrt π:=by
  have f:=Gamma_mul_Gamma_add_half ((T+3)/2)
  rw [show (T+3)/2+1/2=A T by unfold A;ring,show 2*((T+3)/2)=T+3 by ring] at f
  change Gamma ((T+3)/2)*Gamma (A T)=Gamma (T+3)*dy (1-(T+3))*sqrt π at f
  rw [show 1-(T+3)= -(T+2) by ring,neg,add,show dy 2=4 by norm_num [dy]] at f
  have gp:Gamma (T+4)=(T+3)*Gamma (T+3):=by rw [show T+4=T+3+1 by ring,Gamma_add_one (by linarith)]
  rw [gp,show 4*dy T*(T+3)*Gamma ((T+3)/2)*Gamma (A T)=4*dy T*(T+3)*(Gamma ((T+3)/2)*Gamma (A T)) by ring,f]
  field_simp [(dpos T).ne',(sqrt_pos.mpr pi_pos).ne'] <;>ring
theorem et (b r:ℕ):o (b+r)=t b r:=by unfold t o;push_cast;ring
theorem dyn (b:ℕ):dy (o b)=(2:ℝ)^(2*b+3):=by unfold dy;rw [show o b=((2*b+3:ℕ):ℝ) by unfold o;push_cast;ring,Real.rpow_natCast]
def scalar (b r:ℕ):ℝ:=W (b+r)*Gamma (t b r+4)/Gamma (A (t b r))^4
theorem scalar_eq (b r:ℕ):let T:=t b r;scalar b r=
    (2/3)*(T-1)*Gamma ((T+3)/2)/(dy T*sqrt π*Gamma (A T)^3):=by
  dsimp only
  have g:1<t b r:=by unfold t;linarith [hp b,Nat.cast_nonneg (α:=ℝ) r]
  have pwr:(4:ℝ)^(2*(b+r)+7)=256*dy (t b r)^2:=by
    rw [←et,dyn,←show (2:ℝ)^2=4 by norm_num,←pow_mul,←pow_mul]
    rw [show (2:ℝ)^ (2*(2*(b+r)+7))=2^((2*(b+r)+3)*2+8) by congr 1 <;>omega,pow_add]
    norm_num;ring
  unfold scalar W;rw [dnorm _ g,et,pwr]
  field_simp [(dpos _).ne',(sqrt_pos.mpr pi_pos).ne',(Gamma_pos_of_pos (show 0<A (t b r) by unfold A;linarith)).ne',
    (show t b r+3≠0 by linarith)] <;>ring
theorem ope_eq (b r:ℕ):let p:=o b;let T:=t b r;
    ope (b+r) b=128*sgn b*π*C₄ 1*dy p*dy T*(T+1)*Gamma (A T)*Gamma (A T+2)*
      Gamma (p+r+5/2)/(Gamma (p-1)*Gamma (T+5/2)*r.factorial):=by
  dsimp only;unfold ope treeΓ;rw [et]
  rw [show (o b+t b r+5)/2=o b+r+5/2 by unfold t;ring,
    show (-o b+t b r+2)/2=(r:ℝ)+1 by unfold t;ring,Gamma_nat_eq_factorial,
    show t b r/2+2=A (t b r) by rfl,show t b r/2+4=A (t b r)+2 by unfold A;ring]
  rw [show (2:ℝ)^(o b+t b r+25/3)=dy (o b)*dy (t b r)*dy (1/3)*256 by
    change dy (o b+t b r+25/3)=_
    rw [show o b+t b r+25/3=o b+t b r+1/3+8 by ring,add,add,add];norm_num [dy]]
  unfold C₄ sgn dy;ring
theorem reduced (b r:ℕ):let p:=o b;let T:=t b r;result b r=
    (64/3)*C₄ 1*(sgn b*π)*dy p*a₀ T*Gamma (p+r+5/2)*Gamma ((T+3)/2)/
      (sqrt π*Gamma (p-1)*r.factorial*Gamma (T+5/2)*Gamma (A T)):=by
  dsimp only;unfold result common amp;dsimp only
  calc
    _=(64/3)*C₄ 1*(sgn b*π)*((o b^2-1)/(Gamma (o b/2)*Gamma ((o b+3)/2)))*
      a₀ (t b r)*Gamma (o b+r+5/2)*Gamma ((t b r+3)/2)/
      (r.factorial*Gamma (t b r+5/2)*Gamma (A (t b r))):=by unfold A;ring
    _=_:=by rw [pnorm _ (hp b)];ring
theorem matching (b r:ℕ):result b r=scalar b r*ope (b+r) b:=by
  have g:1<t b r:=by unfold t;linarith [hp b,Nat.cast_nonneg (α:=ℝ) r]
  have h:0<A (t b r):=by unfold A;linarith
  have plus:Gamma (A (t b r)+2)=((t b r+6)*(t b r+4)/4)*Gamma (A (t b r)):=by
    rw [show A (t b r)+2=(A (t b r)+1)+1 by ring,Gamma_add_one (by positivity),Gamma_add_one h.ne'];unfold A;ring
  rw [reduced,scalar_eq,ope_eq,plus];unfold a₀
  field_simp [(dpos _).ne',(Gamma_pos_of_pos h).ne'] <;>ring
theorem infer_all (b:ℕ)(prim:ℕ→ℝ)
    (rows:∀i,raw b i=MellinOddKKInverse.K (B (o b)) (fun u=>scalar b u*prim u) i)(r:ℕ):
    prim r=ope (b+r) b:=by
  have e:=MellinOddKKDiagonal.inferred b (fun u=>scalar b u*prim u) rows r
  rw [matching] at e;apply mul_left_cancel₀ _ e
  have ht:0<t b r:=by unfold t;linarith [hp b,Nat.cast_nonneg (α:=ℝ) r]
  unfold scalar
  exact (div_pos (mul_pos (wt _) (Gamma_pos_of_pos (by positivity))) (pow_pos (Gamma_pos_of_pos (show 0<A (t b r) by unfold A;positivity)) _)).ne'
#print axioms infer_all
end
end AdS4CFT3.MellinOddKKAllOPE
