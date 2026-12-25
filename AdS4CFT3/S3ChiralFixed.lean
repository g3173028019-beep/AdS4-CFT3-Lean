import AdS4CFT3.S3Gaugino
/-! # The conformal chiral saddle vanishes by a Hopf-circle argument
In the flat Cartan gauge the upper component of δψ is already sufficient.
Along the actual periodic right quaternion circle, the +1/2 curvature shift
has monodromy −1, while the real mass only contributes a positive factor.
Thus no determinant or assumed completeness is needed for matter vanishing. -/
noncomputable section
namespace AdS4CFT3.OneLoop.BPS
open Frame Matrix MatrixModes Complex
open scoped Matrix
def chiralUp (m:ℝ)(f:Sm)(q:S3):ℂ:=
  -I*E 2 f.val q.val-I*(m:ℂ)*f.val q.val+(1/2:ℂ)*f.val q.val
theorem flow_direction (i:Fin 3)(q:H)(t:ℝ):HasDerivAt (fun u=>q*rotor i u) (frame i (q*rotor i t)) t := by
  have h:=(ContinuousLinearMap.mul ℝ H q).hasFDerivAt.comp_hasDerivAt t (rotor_deriv i t)
  change HasDerivAt (fun s=>q*rotor i s) (q*(rotor i t*axis i)) t at h
  simpa only [frame,mul_assoc] using h
theorem chiral_scalar_zero (m:ℝ)(f:Sm)(h:∀q:S3,chiralUp m f q=0):
    ∀q:S3,f.val q.val=0 := by
  intro q
  let a:ℂ:=(m:ℂ)+I/2
  let v(t:ℝ):=f.val (q.val*rotor 2 t)
  let W(t:ℝ):=Complex.exp (a*(t:ℂ))*v t
  have hv(t:ℝ):HasDerivAt v (-a*v t) t:=by
    let u:S3:=⟨q.val*rotor 2 t,mem_sphere_zero_iff_norm.mpr (by rw [norm_mul,norm_rotor,mem_sphere_zero_iff_norm.mp q.property,one_mul])⟩
    have hh:=h u
    change -I*E 2 f.val u.val-I*(m:ℂ)*f.val u.val+(1/2:ℂ)*f.val u.val=0 at hh
    have he:E 2 f.val u.val= -a*f.val u.val:=by
      calc
        _=I*(-I*E 2 f.val u.val-I*(m:ℂ)*f.val u.val+(1/2:ℂ)*f.val u.val)+(-a)*f.val u.val:=by
          dsimp [a];ring_nf;simp [I_sq] <;> ring
        _=_:=by rw [hh,mul_zero,zero_add]
    rw [show -a*v t=E 2 f.val u.val from he.symm]
    exact ((sc f).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (flow_direction 2 q.val t)
  have hW(t:ℝ):HasDerivAt W 0 t:=by
    have hc:HasDerivAt (fun t:ℝ=>a*(t:ℂ)) a t:=by
      simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul a
    convert hc.cexp.mul (hv t) using 1 <;> ring
  have hc:=is_const_of_deriv_eq_zero (fun t=>(hW t).differentiableAt) (fun t=>(hW t).deriv) (2*Real.pi) 0
  have he:Complex.exp (a*((2*Real.pi:ℝ):ℂ))= -(Real.exp (m*(2*Real.pi)):ℂ):=by
    rw [show a*((2*Real.pi:ℝ):ℂ)=((m*(2*Real.pi):ℝ):ℂ)+(Real.pi:ℂ)*I by dsimp [a];push_cast;ring,
      Complex.exp_add,Complex.exp_pi_mul_I,←Complex.ofReal_exp];ring
  change Complex.exp (a*((2*Real.pi:ℝ):ℂ))*v (2*Real.pi)=Complex.exp (a*((0:ℝ):ℂ))*v 0 at hc
  rw [he] at hc
  simp only [v,rotor,Real.cos_two_pi,Real.sin_two_pi,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero,mul_one,ofReal_zero,mul_zero,Complex.exp_zero,one_mul] at hc
  have hn: (-(Real.exp (m*(2*Real.pi)):ℂ)-1)≠0:=by
    intro e;have t:=congrArg Complex.re e
    simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.one_re,Complex.zero_re] at t;have:=Real.exp_pos (m*(2*Real.pi));linarith
  exact (mul_eq_zero.mp (show (-(Real.exp (m*(2*Real.pi)):ℂ)-1)*f.val q.val=0 by
    linear_combination hc)).resolve_left hn
/-- Bosonic δψ for a bifundamental in constant real diagonal Coulomb matrices;
the overall sign conventions match KWY (3.37). -/
def matterVariation {N:ℕ}(L R:Fin N→ℝ)(f:M N)(q:S3)(a:Fin 2):CM N :=
  -(∑i:Fin 3,clif i a 0 • evalM q.val (md i f))+
   (if a=0 then (-I) • (Matrix.diagonal (fun j=>(L j:ℂ))*evalM q.val f-
     evalM q.val f*Matrix.diagonal (fun j=>(R j:ℂ)))+(1/2:ℂ) • evalM q.val f else 0)
theorem matter_upper {N:ℕ}(L R:Fin N→ℝ)(f:M N)(q:S3)(j k:Fin N):
    matterVariation L R f q 0 j k=chiralUp (L j-R k) (f j k) q := by
  simp [matterVariation,Fin.sum_univ_three,clif,Matrix.diagonal_mul,Matrix.mul_diagonal,chiralUp,
    Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,md,evalM,ev,dv]
  ring
theorem bifundamental_upper_zero {N:ℕ}(L R:Fin N→ℝ)(f:M N)
    (h:∀q:S3,matterVariation L R f q 0=0):∀q:S3,evalM q.val f=0 := by
  intro q;apply Matrix.ext;intro j k
  apply chiral_scalar_zero (L j-R k) (f j k) _ q
  intro u;rw [←matter_upper L R f u j k,h];rfl
theorem intrinsic_zero (i:Fin 3)(f:Sm)(hf:∀u:S3,f.val u.val=0)(q:S3):E i f.val q.val=0 := by
  let g:ℝ→H:=fun t=>q.val*rotor i t
  have Dg:HasDerivAt g (frame i (g 0)) 0:=flow_direction i q.val 0
  have Df:HasFDerivAt f.val (fderiv ℝ f.val (g 0)) (g 0) := ((sc f).differentiable (by simp) _).hasFDerivAt
  have hh:HasDerivAt (fun t:ℝ=>f.val (q.val*rotor i t)) (E i f.val (q.val*rotor i 0)) 0:=Df.comp_hasDerivAt 0 Dg
  have he:(fun t:ℝ=>f.val (q.val*rotor i t))=fun _=>0:=by
    funext t;exact hf ⟨q.val*rotor i t,mem_sphere_zero_iff_norm.mpr (by rw [norm_mul,norm_rotor,mem_sphere_zero_iff_norm.mp q.property,one_mul])⟩
  rw [he] at hh;simpa [rotor] using hh.unique (hasDerivAt_const _ _)
theorem bifundamental_fixed_iff_zero {N:ℕ}(L R:Fin N→ℝ)(f:M N):
    (∀q:S3,∀a:Fin 2,matterVariation L R f q a=0) ↔ ∀q:S3,evalM q.val f=0 := by
  constructor
  · exact fun h=>bifundamental_upper_zero L R f (fun q=>h q 0)
  · intro hf q a
    have hd(i:Fin 3):evalM q.val (md i f)=0:=by
      apply Matrix.ext;intro j k
      exact intrinsic_zero i (f j k) (fun u=>congrArg (fun X:CM N=>X j k) (hf u)) q
    simp [matterVariation,hd,hf]
#print axioms chiral_scalar_zero
#print axioms bifundamental_fixed_iff_zero
end AdS4CFT3.OneLoop.BPS
