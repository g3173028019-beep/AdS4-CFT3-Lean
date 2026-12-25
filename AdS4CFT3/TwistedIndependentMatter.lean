import AdS4CFT3.TwistedIndependentGenuine
import AdS4CFT3.TwistedFlavorPositive
/-! # Two unequal flavor pairs: different diagonal Hermitian factors
Let q_i denote twice the physical logarithmic half-angle. At independent
splittings α,β the true diagonal factors are proportional to
cos α+sin q_i and cos β−sin q_i. Both are positive for exactly the
asymmetric strip above. The off-diagonal factors are conjugates after
transposition; neither equality of the two factors nor an equal-mass
square is assumed. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Finset Chamber Chamber.Homotopy Physical
def word {N:ℕ}(ε c:ℝ)(x:Fin N→ℂ)(i j:Fin N):ℂ:=(ε:ℂ)*I*(x i^2-(starRingEnd ℂ (x j))^2)+2*(c:ℂ)*x i*starRingEnd ℂ (x j)
theorem wordHerm {N:ℕ}(ε c:ℝ)(x:Fin N→ℂ)(i j:Fin N):starRingEnd ℂ (word ε c x i j)=word ε c x j i:=by
  simp only [word,map_add,map_mul,map_sub,map_pow,Complex.conj_I,Complex.conj_ofReal,Complex.conj_conj,map_ofNat];ring
private theorem pairQuad {e:ℂ}(n:e≠0){c:ℝ}(h:e+e⁻¹=2*(c:ℂ))(x y:ℂ):
    (y-I*e*x)*(y-I*e⁻¹*x)=y^2-2*I*(c:ℂ)*x*y-x^2:=by
  calc
    _=y^2-I*(e+e⁻¹)*x*y+I^2*(e*e⁻¹)*x^2:=by ring
    _=_:=by rw [h,Complex.I_sq,mul_inv_cancel₀ n];ring
theorem matterWords {N:ℕ}(p:Region)(x:Fin N→ℂ)(i j:Fin N):
    fourMatter (fug (lift p)) (paired x) i j= -word (-1) (a p) x i j*word 1 (b p) x i j:=by
  let P:=fun c:ℝ=>Complex.exp (Strip.imShift c)
  have pair(c:ℝ):P c+(P c)⁻¹=2*(Real.cos c:ℂ):=by unfold P Strip.imShift;rw [Complex.ofReal_cos,Complex.cos];simp only [neg_mul,Complex.exp_neg];ring
  have p0:fug (lift p) 0=I*P p.α:=by simp [fug,lift,raw,P]
  have p1:fug (lift p) 1=I*(P p.α)⁻¹:=by simp [fug,lift,raw,P,Complex.exp_neg]
  have p2:fug (lift p) 2=I*P p.β:=by simp [fug,lift,raw,P]
  have p3:fug (lift p) 3=I*(P p.β)⁻¹:=by simp [fug,lift,raw,P,fourth,Complex.exp_neg]
  let X:=x i;let Y:=starRingEnd ℂ (x j)
  unfold fourMatter;rw [p0,p1,p2,p3]
  change (Y-I*P p.α*X)*(Y-I*(P p.α)⁻¹*X)*(X-I*P p.β*Y)*(X-I*(P p.β)⁻¹*Y)=_
  rw [mul_assoc ((Y-I*P p.α*X)*(Y-I*(P p.α)⁻¹*X)),pairQuad (Complex.exp_ne_zero _) (pair p.α),pairQuad (Complex.exp_ne_zero _) (pair p.β)]
  change (Y^2-2*I*(a p:ℂ)*X*Y-X^2)*(X^2-2*I*(b p:ℂ)*Y*X-Y^2)= -((-1:ℂ)*I*(X^2-Y^2)+2*(a p:ℂ)*X*Y)*((1:ℂ)*I*(X^2-Y^2)+2*(b p:ℂ)*X*Y)
  ring_nf;simp only [Complex.I_sq];ring
theorem diagWord {N:ℕ}(ε c:ℝ)(w:Point N)(i:Fin N):
    (word ε c (fun j=>hol w (low j)) i i).re=2*Real.exp (2*rpart w i)*(c-ε*Real.sin (2*apart w i)):=by
  let x:=hol w (low i)
  have alg:(word ε c (fun j=>hol w (low j)) i i).re=2*(c*Complex.normSq x-ε*(x^2).im):=by
    unfold word;change ((ε:ℂ)*I*(x^2-(starRingEnd ℂ x)^2)+2*(c:ℂ)*x*starRingEnd ℂ x).re=_
    simp [pow_two,Complex.normSq_apply,Complex.mul_re,Complex.mul_im];ring
  have n:Complex.normSq x=Real.exp (2*rpart w i):=by
    rw [Complex.normSq_eq_norm_sq];simp [x,hol,rpart,Complex.norm_exp,pow_two,two_mul,Real.exp_add]
  have j:(x^2).im=Real.exp (2*rpart w i)*Real.sin (2*apart w i):=by
    change ((Complex.exp (w (low i)))^2).im=_
    rw [pow_two,←Complex.exp_add,Complex.exp_im,Complex.add_re,Complex.add_im,show (w (low i)).im+(w (low i)).im=2*apart w i+2*Real.pi by unfold apart;ring,Real.sin_add_two_pi]
    unfold rpart;simp only [two_mul]
  rw [alg,n,j];ring
theorem signedMatter {N:ℕ}{p:Region}{w:Point N}(h:∀i,allowed p (2*apart w i)):
    ∃r:ℝ,0≤r ∧ (-1:ℂ)^(N^2)*(∏i,∏j,fourMatter (fug (lift p)) (paired (fun l=>hol w (low l))) i j)=(r:ℂ):=by
  let x:=fun l=>hol w (low l)
  have P(i:Fin N):0≤(word (-1) (a p) x i i).re:=by
    rw [diagWord];apply mul_nonneg (by positivity);linarith [(sin_range (h i)).1]
  have Q(i:Fin N):0≤(word 1 (b p) x i i).re:=by
    rw [diagWord];apply mul_nonneg (by positivity);linarith [(sin_range (h i)).2]
  obtain ⟨r,r0,R⟩:=Strip.hermitian_product (word (-1) (a p) x) (wordHerm _ _ _) P
  obtain ⟨s,s0,T⟩:=Strip.hermitian_product (word 1 (b p) x) (wordHerm _ _ _) Q
  refine ⟨r*s,mul_nonneg r0 s0,?_⟩
  change (-1:ℂ)^(N^2)*(∏i,∏j,fourMatter (fug (lift p)) (paired x) i j)=_
  have part(i j:Fin N):fourMatter (fug (lift p)) (paired x) i j=(-1:ℂ)*(word (-1) (a p) x i j*word 1 (b p) x i j):=by rw [matterWords];ring
  simp_rw [part,prod_mul_distrib];simp only [prod_const,card_univ,Fintype.card_fin,←pow_mul,←sq,R,T,Complex.ofReal_mul]
  have e:((-1:ℂ)^(N^2))^2=1:=by rw [←pow_mul,Nat.mul_comm (N^2) 2,pow_mul];norm_num
  linear_combination ((r:ℂ)*(s:ℂ))*e
#print axioms signedMatter
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
