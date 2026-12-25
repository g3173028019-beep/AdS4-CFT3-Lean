import AdS4CFT3.PlanarTransportMetric
/-! # Charged brane: the Maxwell photon really mixes with transverse momentum
In EF gauge the exact metric is u⁻²(−f dv²−2dvdu+dx²+dy²+2H dvdx).
Its determinant is independent of H. The x-translation is Killing; the standard
identity −2√−g Rᵃₓ=∂ᵦ(√−g (d k♭)ᵇᵃ) provides the two mixed Einstein components.
We compute both sides' actual raised two-forms, not an imposed graviton-photon
constraint. Complex profiles are the complexification of two real linear responses. -/
noncomputable section
namespace AdS4CFT3.Planar.Mix
open Complex
def sym(i j k l:I4):Prop:=(i=k ∧ j=l) ∨ (i=l ∧ j=k)
instance (i j k l:I4):Decidable (sym i j k l):=by unfold sym;infer_instance
def cov(F H:ℂ)(i j:I4):ℂ:=if i=0 ∧ j=0 then -F else if sym i j 0 1 then -1 else if sym i j 0 2 then H
  else if i=j ∧ (i=2 ∨ i=3) then 1 else 0
def inv(F H:ℂ)(i j:I4):ℂ:=if i=1 ∧ j=1 then F+H^2 else if sym i j 0 1 then -1 else if sym i j 1 2 then H
  else if i=j ∧ (i=2 ∨ i=3) then 1 else 0
theorem inverse(F H:ℂ)(i j:I4):(∑l:I4,inv F H i l*cov F H l j)=if i=j then 1 else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num [cov,inv,sym,Fin.sum_univ_four] <;> ring
lemma det(F H:ℂ):-(cov F H 0 1)*(cov F H 1 0)*(cov F H 2 2)*(cov F H 3 3)= -1:=by norm_num [cov,sym]
def biv(c b p:ℂ)(i j:I4):ℂ:=
  if i=1 ∧ j=0 then c else if i=0 ∧ j=1 then -c else if i=1 ∧ j=2 then b else if i=2 ∧ j=1 then -b
  else if i=0 ∧ j=2 then p else if i=2 ∧ j=0 then -p else 0
def raised(F H:ℂ)(T:I4→I4→ℂ)(a b:I4):ℂ:=∑i:I4,∑j:I4,inv F H a i*inv F H b j*T i j
/-- The full √−g F with two indices raised, and its coupling to the shear. -/
theorem photon_tensor(F H μ U P:ℂ):
    raised F H (biv (-μ) U P) 1 2=F*U-P-μ*H ∧ raised F H (biv (-μ) U P) 0 2= -U ∧
    raised F H (biv (-μ) U P) 1 0=μ+H*U:=by
  constructor
  · norm_num [raised,Fin.sum_univ_four,inv,biv,sym];ring
  · constructor <;> norm_num [raised,Fin.sum_univ_four,inv,biv,sym] <;> ring
/-- Lowered Killing field k♭=u⁻²(dx+H dv): c=∂ᵤ(H/u²), b=∂ᵤ(1/u²).
The terms in H from the inverse metric cancel; only the radial shear gradient remains. -/
theorem killing_tensor {u:ℝ}(z:u≠0)(F H d:ℂ):
    raised F H (biv (d/(u:ℂ)^2-2*H/(u:ℂ)^3) (-2/(u:ℂ)^3) 0) 1 0= -d/(u:ℂ)^2 ∧
    raised F H (biv (d/(u:ℂ)^2-2*H/(u:ℂ)^3) (-2/(u:ℂ)^3) 0) 0 1=d/(u:ℂ)^2:=by
  constructor <;> norm_num [raised,Fin.sum_univ_four,inv,biv,sym] <;> ring
def source(F H μ U P:ℂ)(i:I4):ℂ:=∑j:I4,raised F H (biv (-μ) U P) i j*biv (-μ) U P 2 j
theorem mixed_source(F H μ U P:ℂ)(e:ℝ):
    source F (e*H) μ (e*U) (e*P) 0=e*μ*U+(e:ℂ)^3*H*U^2 ∧
    source F (e*H) μ (e*U) (e*P) 1= -(e*μ*P)-(e:ℂ)^3*H*U*P:=by
  constructor <;> norm_num [source,raised,Fin.sum_univ_four,inv,biv,sym] <;> ring
theorem sourceD(F H μ U P:ℂ):
    HasDerivAt (fun e:ℝ=>source F (e*H) μ (e*U) (e*P) 0) (μ*U) 0 ∧
    HasDerivAt (fun e:ℝ=>source F (e*H) μ (e*U) (e*P) 1) (-μ*P) 0:=by
  have x:HasDerivAt (fun e:ℝ=>(e:ℂ)) 1 0:=by simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
  constructor
  · simp_rw [(mixed_source F H μ U P _).1];apply ((((x.mul_const μ).mul_const U).fun_add (((x.fun_pow 3).mul_const H).mul_const (U^2)))).congr_deriv;norm_num
  · simp_rw [(mixed_source F H μ U P _).2]
    have e:=((x.mul_const μ).mul_const P).neg.fun_sub ((((x.fun_pow 3).mul_const H).mul_const U).mul_const P)
    simpa only [Pi.neg_apply,Complex.ofReal_zero,zero_pow (by decide:3-1≠0),mul_zero,zero_mul,sub_zero,one_mul,neg_mul] using e
/-- The mixed-u Einstein equation at nonzero frequency removes the uniform boost mode. -/
lemma constraint{ω μ b d:ℂ}{u:ℝ}(w:ω≠0)(z:u≠0):
    (-I*ω)*(d/(u:ℂ)^2)=μ*((-I*ω)*b) ↔ d=μ*(u:ℂ)^2*b:=by
  have c:(u:ℂ)≠0:=by exact_mod_cast z
  have ii:I≠0:=Complex.I_ne_zero
  constructor <;> intro h
  · have h':d/(u:ℂ)^2=μ*b:=mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr ii) w) (by linear_combination (norm:=ring) h)
    field_simp [c] at h';linear_combination (norm:=ring) h'
  · rw [h];field_simp [c] <;> ring
def radial(a:ℝ)(ω:ℂ)(B:ℝ→ℂ)(u:ℝ):=deriv (fun t=>(f a t:ℂ)*deriv B t) u+2*I*ω*deriv B u-(4*a*u^2:ℝ)*B u
/-- The two remaining equations of the homogeneous vector sector: the Maxwell
divergence and frequency-fixed Killing momentum, in the boundary frame of zero
metric source. Here μ²=4a follows from the RN background normalization. -/
theorem coupled {u:ℝ}(z:u≠0){a:ℝ}{ω μ:ℂ}(w:ω≠0)(background:μ^2=(4*a:ℝ))(B:ℝ→ℂ)(d:ℂ):
    (deriv (fun t=>(f a t:ℂ)*deriv B t) u+2*I*ω*deriv B u-μ*d=0 ∧
      (-I*ω)*(d/(u:ℂ)^2)=μ*((-I*ω)*B u)) ↔ radial a ω B u=0 ∧ d=μ*(u:ℂ)^2*B u:=by
  rw [constraint w z];unfold radial;have e:μ*(μ*(u:ℂ)^2*B u)=((4*a*u^2:ℝ):ℂ)*B u:=by push_cast at background ⊢;linear_combination (norm:=ring) (u:ℂ)^2*B u*background
  constructor <;> rintro ⟨h,rfl⟩ <;> exact ⟨by simpa only [e] using h,rfl⟩
end AdS4CFT3.Planar.Mix
