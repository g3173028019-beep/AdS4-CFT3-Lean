import AdS4CFT3.TwistedFlavorPhysical
import AdS4CFT3.TwistedGeneralLevel
/-! # Genuine angular-flavor Bethe branch: exact scattering and dissipativity
On the classically flat flavor line y=(i exp(im),i exp(-im),i exp(im),
i exp(-im)), the four elementary logarithms are the average of two
*translated* undeformed scattering logs. Their true common holomorphic
strip shrinks to |Im z| < pi/2-|m|. The secant is strictly dissipative,
giving global uniqueness for every fixed integer label and nonzero level;
this is not an existence claim. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip
open Complex Finset Set AlgebraicBethe.Chamber
def imShift (m:ℝ):ℂ:=(m:ℂ)*I
def mass (m:ℝ):Mass:=raw 0 (imShift m) (imShift m)
def win (m:ℝ)(z:ℂ):Prop:=InStrip (z+imShift m) ∧ InStrip (z-imShift m)
def height (m:ℝ):ℝ:=(Real.pi/2-m)/2
def space {N:ℕ}(m:ℝ)(w:Point N):Prop:=∀i j,win m (dif w i j)
def pairLog (m:ℝ)(z:ℂ):ℂ:=(Chamber.L (z+imShift m)+Chamber.L (z-imShift m))/2
def conduct (m:ℝ)(a b:ℂ):ℂ:=(avg (a+imShift m) (b+imShift m)+avg (a-imShift m) (b-imShift m))/2
def slope (m:ℝ)(z:ℂ):ℂ:=(scatter (Complex.exp (z+imShift m))+scatter (Complex.exp (z-imShift m)))/2
def forceRow {N:ℕ}(m:ℝ)(w:Point N)(u:Cartan N):ℂ:=match u with
  | .inl i=>∑j,pairLog m (dif w i j)
  | .inr j=>∑i,pairLog m (dif w i j)
def logBAE {N:ℕ}(m k:ℝ)(w:Point N)(u:Cartan N):ℂ:=k*w u+forceRow m w u
theorem win_bound {m:ℝ}(hm:0≤m)(z:ℂ):win m z↔|z.im|<2*height m:=by
  unfold win InStrip height imShift;rw [abs_lt];simp only [Set.mem_Ioo,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_zero,zero_mul,add_zero,mul_one]
  constructor
  · rintro ⟨⟨_,p⟩,⟨n,_⟩⟩;constructor <;>linarith
  · rintro ⟨p,q⟩;constructor <;>constructor <;>linarith
theorem local_secant {m:ℝ}{a b:ℂ}(ha:win m a)(hb:win m b):
    pairLog m b-pairLog m a=conduct m a b*(b-a) ∧ (conduct m a b).im<0:=by
  obtain ⟨p,pn⟩:=averaged_dissipative ha.1 hb.1
  obtain ⟨q,qn⟩:=averaged_dissipative ha.2 hb.2
  constructor
  · unfold pairLog conduct;linear_combination p/2+q/2
  · simp only [conduct,Complex.div_ofNat_im,Complex.add_im];linarith
set_option maxHeartbeats 1600000 in
attribute [local irreducible] Chamber.L scatter in
theorem pair_deriv {m:ℝ}{z:ℂ}(h:win m z):HasDerivAt (pairLog m) (slope m z) z:=by
  have p:HasDerivAt (fun x:ℂ=>x+imShift m) 1 z:=(hasDerivAt_id' z).add_const _
  have q:HasDerivAt (fun x:ℂ=>x-imShift m) 1 z:=(hasDerivAt_id' z).sub_const _
  have x:HasDerivAt (fun u=>Chamber.L (u+imShift m)) (scatter (Complex.exp (z+imShift m))) z:=by simpa only [Function.comp_def,mul_one] using (L_deriv (a:=z+imShift m) h.1).comp z p
  have y:HasDerivAt (fun u=>Chamber.L (u-imShift m)) (scatter (Complex.exp (z-imShift m))) z:=by simpa only [Function.comp_def,mul_one] using (L_deriv (a:=z-imShift m) h.2).comp z q
  exact (x.fun_add y).div_const (2:ℂ)
theorem slope_im {m:ℝ}{z:ℂ}(h:win m z):(slope m z).im<0:=by
  have p:=scatter_dissipative (inside h.1);have q:=scatter_dissipative (inside h.2)
  simp only [slope,Complex.div_ofNat_im,Complex.add_im];linarith
theorem finite_secant {N:ℕ}(m k:ℝ){a b:Point N}(ha:space m a)(hb:space m b):
    logBAE m k b-logBAE m k a=(jMatrix k (fun i j=>conduct m (dif a i j) (dif b i j))).mulVec (b-a):=by
  have e(i j:Fin N):conduct m (dif a i j) (dif b i j)*((b (high j)-a (high j))-(b (low i)-a (low i)))=pairLog m (dif b i j)-pairLog m (dif a i j):=by
    rw [show (b (high j)-a (high j))-(b (low i)-a (low i))=dif b i j-dif a i j by unfold dif;ring]
    exact (local_secant (ha i j) (hb i j)).1.symm
  funext u;rw [jac_action];cases u <;>simp only [Pi.sub_apply,logBAE,forceRow,tangent,e,sum_sub_distrib] <;>ring
theorem unique_logs {N:ℕ}(m:ℝ){k:ℝ}(hk:k≠0):Set.InjOn (logBAE (N:=N) m k) {w|space m w}:=by
  intro a ha b hb eq
  let g:=fun i j=>conduct m (dif a i j) (dif b i j)
  have D:=det_ne_zero_dissipative (g:=g) hk (fun i j=>neg_pos.mpr (local_secant (ha i j) (hb i j)).2)
  have inj:Function.Injective (jMatrix k g).mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr ((jMatrix k _).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr D))
  have sec:=finite_secant m k ha hb;rw [eq,sub_self] at sec
  exact (sub_eq_zero.mp (inj (sec.symm.trans (Matrix.mulVec_zero _).symm))).symm
private theorem half_exp {z:ℂ}(w:InStrip z):Complex.exp (Chamber.L z/2)=(1-I*Complex.exp z)/(1+I*Complex.exp z):=by
  obtain ⟨m,p⟩:=right_regular (inside w);unfold Chamber.L;rw [mul_div_cancel_left₀ _ (by norm_num: (2:ℂ)≠0),Complex.exp_sub,Complex.exp_log m,Complex.exp_log p]
theorem exp_pair {m:ℝ}{z:ℂ}(h:win m z):Complex.exp (pairLog m z)=kernel (mass m) (Complex.exp z):=by
  rw [pairLog,add_div,Complex.exp_add,half_exp h.1,half_exp h.2,div_mul_div_comm,Complex.exp_add,Complex.exp_sub]
  have f:fourth (mass m)= -imShift m:=by simp [mass,raw,fourth]
  have h0:mass m 0=imShift m:=by simp [mass,raw]
  have h1:mass m 1= -imShift m:=by simp [mass,raw]
  have h2:mass m 2=imShift m:=by simp [mass,raw]
  simp only [kernel,h0,h1,h2,f,neg_neg,Complex.exp_neg,div_eq_mul_inv]
  congr 1 <;>ring
theorem exp_rows {N k:ℕ}{m:ℝ}{w:Point N}(h:space m w)(u:Cartan N):
    Complex.exp (logBAE m k w u)=rows k (mass m) (hol w) u:=by
  have p(i j:Fin N):Complex.exp (pairLog m (dif w i j))=kernel (mass m) (hol w (high j)/hol w (low i)):=by
    rw [exp_pair (h i j),dif,Complex.exp_sub];rfl
  cases u <;>simp only [logBAE,rows,forceRow,Complex.exp_add,Complex.exp_sum,Complex.ofReal_natCast,Complex.exp_natCast_mul,hol,p,low,high]
theorem jac_regular {N:ℕ}{m k:ℝ}(hk:k≠0){w:Point N}(h:space m w):
    (jMatrix k (fun i j=>slope m (dif w i j))).det≠0:=det_ne_zero_dissipative hk (fun i j=>neg_pos.mpr (slope_im (h i j)))
#print axioms unique_logs
#print axioms exp_rows
#print axioms jac_regular
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Strip
