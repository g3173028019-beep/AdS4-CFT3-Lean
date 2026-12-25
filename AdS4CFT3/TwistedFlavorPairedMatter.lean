import AdS4CFT3.TwistedFlavorGenuine
/-! # The paired four-chiral matter product has the correct physical sign
At a split flavor the matter factor is *not* the undeformed square.
It factors instead as -P(+m) P(-m), with two different Hermitian arrays.
Both arrays have positive diagonal precisely inside both translated strip
walls. Pairing strictly upper/lower entries proves positivity of the full
signed product, including finite-N signs. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip
open Complex Finset Set Chamber Chamber.Homotopy Physical
def phaseM (m:ℝ):ℂ:=Complex.exp (imShift m)
def modeP {N:ℕ}(m:ℝ)(x:Fin N→ℂ)(i j:Fin N):ℂ:=
  phaseM m*x i^2+starRingEnd ℂ (phaseM m*x j^2)
theorem phase_nz (m:ℝ):phaseM m≠0:=Complex.exp_ne_zero _
theorem phase_neg (m:ℝ):phaseM (-m)=(phaseM m)⁻¹:=by
  unfold phaseM;rw [show imShift (-m)= -imShift m by unfold imShift;push_cast;ring,Complex.exp_neg]
theorem phase_bar (m:ℝ):starRingEnd ℂ (phaseM m)=(phaseM m)⁻¹:=by
  unfold phaseM;rw [←Complex.exp_conj,←Complex.exp_neg];congr 1;simp [imShift]
private theorem paircross {e:ℂ}(en:e≠0)(x y:ℂ):
    (y-I*e*x)*(x-I*e⁻¹*y)= -I*(e*x^2+e⁻¹*y^2):=by
  calc
    _=y*x-I*(e⁻¹*y^2+e*x^2)+I^2*(e*e⁻¹)*(x*y):=by ring
    _=_:=by rw [Complex.I_sq,mul_inv_cancel₀ en];ring
theorem matter_modes {N:ℕ}(m:ℝ)(x:Fin N→ℂ)(i j:Fin N):
    fourMatter (fug (mass m)) (paired x) i j= -modeP m x i j*modeP (-m) x i j:=by
  let u:=phaseM m
  have p0:fug (mass m) 0=I*u:=by simp [u,phaseM,fug,mass,raw]
  have p1:fug (mass m) 1=I*u⁻¹:=by simp [u,phaseM,fug,mass,raw,Complex.exp_neg]
  have p2:fug (mass m) 2=I*u:=by simp [u,phaseM,fug,mass,raw]
  have p3:fug (mass m) 3=I*u⁻¹:=by simp [u,phaseM,fug,mass,raw,fourth,Complex.exp_neg]
  let a:=x i;let b:=starRingEnd ℂ (x j)
  have p:modeP m x i j=u*a^2+u⁻¹*b^2:=by simp [modeP,u,a,b,phase_bar]
  have q:modeP (-m) x i j=u⁻¹*a^2+u*b^2:=by simp [modeP,u,a,b,phase_neg,phase_bar]
  unfold fourMatter;rw [p0,p1,p2,p3,p,q]
  change (b-I*u*a)*(b-I*u⁻¹*a)*(a-I*u*b)*(a-I*u⁻¹*b)=_
  calc
    _=((b-I*u*a)*(a-I*u⁻¹*b))*((b-I*u⁻¹*a)*(a-I*u*b)):=by ring
    _=_:=by rw [paircross (phase_nz m),show (b-I*u⁻¹*a)*(a-I*u*b)= -I*(u⁻¹*a^2+u*b^2) by simpa only [inv_inv] using paircross (inv_ne_zero (phase_nz m)) a b]
            linear_combination ((u*a^2+u⁻¹*b^2)*(u⁻¹*a^2+u*b^2))*Complex.I_sq
theorem modeHermitian {N:ℕ}(m:ℝ)(x:Fin N→ℂ)(i j:Fin N):starRingEnd ℂ (modeP m x i j)=modeP m x j i:=by
  unfold modeP;rw [map_add,Complex.conj_conj,add_comm]
private theorem diag_positive {N:ℕ}{m θ t:ℝ}{w:Point N}(S:mState m t w)(ht:|θ|≤|m|)(i:Fin N):
    0<(modeP θ (fun j=>hol w (low j)) i i).re:=by
  have an:=stateAngles (abs_nonneg m) (state_abs.mpr S) i
  have a:=abs_le.mp ht
  have tangle:angle (2*apart w i+θ):=by unfold height at an;constructor <;>linarith [an.1,an.2,a.1,a.2]
  have p:phaseM θ*hol w (low i)^2=Complex.exp (imShift θ+(w (low i)+w (low i))):=by
    rw [Complex.exp_add,Complex.exp_add,phaseM,hol,pow_two]
  have angleid:(imShift θ+(w (low i)+w (low i))).im=(2*apart w i+θ)+2*Real.pi:=by
    simp [imShift,apart,Complex.mul_im];ring
  have pos:0<(phaseM θ*hol w (low i)^2).re:=by
    rw [p,Complex.exp_re,angleid,Real.cos_add_two_pi]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo tangle)
  simp only [modeP,Complex.add_re,Complex.conj_re];linarith
theorem hermitian_product {N:ℕ}(A:Fin N→Fin N→ℂ)(h:∀i j,starRingEnd ℂ (A i j)=A j i)
    (d:∀i,0≤(A i i).re):∃x:ℝ,0≤x ∧ (∏i,∏j,A i j)=(x:ℂ):=by
  classical
  let U:=fun i j:Fin N=>if i<j then A i j else 1
  let D:=fun i j:Fin N=>if j=i then A i i else 1
  let p:ℂ:=∏i,∏j,U i j
  let r:ℝ:=∏i,(A i i).re
  have di(i:Fin N):∏j,D i j=A i i:=by simp [D]
  have diag:(∏i,∏j,D i j)=(r:ℂ):=by simp_rw [di];dsimp [r];push_cast;exact prod_congr rfl fun i _=>(Complex.conj_eq_iff_re.mp (h i i)).symm
  have Uc:(∏i,∏j,starRingEnd ℂ (U j i))=starRingEnd ℂ p:=by simp only [p,map_prod];rw [Finset.prod_comm]
  have pair(i j:Fin N):A i j=D i j*(U i j*starRingEnd ℂ (U j i)):=by
    rcases lt_trichotomy i j with l|e|r
    · simp [D,U,l,l.ne.symm,l.not_gt]
    · subst j;simp [D,U]
    · simp [D,U,r,r.ne,r.not_gt,h]
  refine ⟨r*‖p‖^2,mul_nonneg (prod_nonneg fun i _=>d i) (sq_nonneg _),?_⟩
  calc
    (∏i,∏j,A i j)=∏i,∏j,D i j*(U i j*starRingEnd ℂ (U j i)):=by exact prod_congr rfl fun i _=>prod_congr rfl fun j _=>pair i j
    _=(r:ℂ)*(p*starRingEnd ℂ p):=by simp_rw [prod_mul_distrib,diag,Uc];rfl
    _=_:=by rw [Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]
theorem signedMatter_positive {N:ℕ}{m t:ℝ}{w:Point N}(S:mState m t w):
    ∃v:ℝ,0≤v ∧ (-1:ℂ)^(N^2)*(∏i,∏j,fourMatter (fug (mass m)) (paired (fun l=>hol w (low l))) i j)=(v:ℂ):=by
  let x:=fun l=>hol w (low l)
  obtain ⟨p,p0,P⟩:=hermitian_product (modeP m x) (modeHermitian m x) (fun i=>(diag_positive S le_rfl i).le)
  obtain ⟨q,q0,Q⟩:=hermitian_product (modeP (-m) x) (modeHermitian (-m) x) (fun i=>(diag_positive S (by rw [abs_neg]:|-m|≤|m|) i).le)
  refine ⟨p*q,mul_nonneg p0 q0,?_⟩
  change (-1:ℂ)^(N^2)*(∏i,∏j,fourMatter (fug (mass m)) (paired x) i j)=_
  have part(i j:Fin N):fourMatter (fug (mass m)) (paired x) i j=(-1:ℂ)*(modeP m x i j*modeP (-m) x i j):=by rw [matter_modes];ring
  simp_rw [part,prod_mul_distrib]
  simp only [prod_const,card_univ,Fintype.card_fin,←pow_mul,←sq,P,Q,Complex.ofReal_mul]
  have e:((-1:ℂ)^(N^2))^2=1:=by rw [←pow_mul,Nat.mul_comm (N^2) 2,pow_mul];norm_num
  linear_combination ((p:ℂ)*(q:ℂ))*e
#print axioms signedMatter_positive
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip

