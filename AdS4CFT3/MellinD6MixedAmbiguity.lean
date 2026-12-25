import AdS4CFT3.MellinD6MixedCurvature
/-! # Both low-spin ambiguities survive full Ward symmetry and 11D flat matching

Two explicit curvature tensors vary the two remaining twist-four 2244
measurements independently. Neither changes *any* angle or polarization
of the fixed degree-seven flat symbol. No assertion is made that the
physical M-theory coefficients are free: their determination needs
further input beyond these constraints. -/
namespace AdS4CFT3.MellinD6MixedAmbiguity
open Polynomial MellinWard MellinR4Vertex MellinD6MixedWard
open MellinD6MixedCurvature MellinD6MixedSupport
noncomputable section
def blend (a b:ℂ)(P Q:Quad ℂ):Quad ℂ:=
  ⟨a*P.xx+b*Q.xx,a*P.xy+b*Q.xy,a*P.xz+b*Q.xz,a*P.yy+b*Q.yy,a*P.yz+b*Q.yz,a*P.zz+b*Q.zz⟩
def family (a b e s t:ℂ):Quad ℂ:=blend (-a*e^3) (b*e) (four e s t) (six e s t)
theorem ev (a b x y z:ℂ)(P Q:Quad ℂ):MellinWard.eval (blend a b P Q) x y z=
    a*MellinWard.eval P x y z+b*MellinWard.eval Q x y z:=by unfold MellinWard.eval blend;ring
theorem homogeneous (a b w e s t x y z:ℂ):
    MellinWard.eval (family a b (w*e) (w*s) (w*t)) x y z=
    w^7*MellinWard.eval (family a b e s t) x y z:=by
  simp only [family,ev,(MellinR4Vertex.homogeneous w e s t x y z).2,
    MellinD6MixedCurvature.homogeneous w e s t x y z];ring
theorem invisible (a b s t x y z:ℂ):MellinWard.eval (family a b 0 s t) x y z=0:=by simp [family,ev]
theorem crossing (a b e s t:ℂ):family a b e s (6*e-s-t)=swap (family a b e s t):=by
  simp only [family,(MellinR4Vertex.crossing e s t).2.1,MellinD6MixedCurvature.crossing];rfl
def lin (a b:ℂ)(M N:Amp):Amp:=fun s t=>blend a b (M s t) (N s t)
theorem homogeneous_blend (w a b:ℂ)(P Q:Quad ℂ):times w (blend a b P Q)=blend a b (times w P) (times w Q):=by
  unfold times blend;congr 1 <;>ring
theorem shift (a b:ℂ):lift (family a b 1)=lin (-a) b (lift (four 1)) (lift (six 1)):=by
  funext s t;simp only [lift,family,lin,one_pow,mul_one,homogeneous_blend]
theorem ward_lin (a b s t v:ℂ)(M N:Amp):
    ward₀ (lin a b M N) s t v=a*ward₀ M s t v+b*ward₀ N s t v ∧
    ward₁ (lin a b M N) s t v=a*ward₁ M s t v+b*ward₁ N s t v:=by
  constructor <;> simp only [ward₀,ward₁,lin,blend,a00,a10,a20,a11,b00,b01,b02] <;>ring
theorem global (a b s t v:ℂ)(h:4-s-t≠0)(h':4-s-t+2≠0):
    ward₀ (lift (family a b 1)) s t v=0 ∧ ward₁ (lift (family a b 1)) s t v=0:=by
  have f:ward₀ (lift (four 1)) s t v=0 ∧ ward₁ (lift (four 1)) s t v=0:=
    MellinR4Ward.inelastic s t v h h'
  have g:=MellinD6MixedCurvature.global s t v h h'
  have l:=ward_lin (-a) b s t v (lift (four 1)) (lift (six 1))
  rw [shift,l.1,l.2,f.1,f.2,g.1,g.2];simp
theorem wards (a b:ℂ):Ward (family a b 1):=by
  have W (v c:ℂ)(g:Good v):=global a b 4 (2*v) c
    (by intro h;apply g.1;linear_combination -h/2) (by intro h;apply g.2;linear_combination -h/2)
  exact ⟨fun v c g=>(W v c g).1,fun v c g=>(W v c g).2⟩
def px (a b:ℂ):Polynomial ℂ:=
  C a*(16*X^4-C (1040/21)*X^2+C (704/21))+
  C b*(256*X^6-C (111680/143)*X^4+C (1293632/3003)*X^2+C (21760/231))
def py (a b:ℂ):Polynomial ℂ:=
  C a*(-C (320/3)*X^3+C (6400/21)*X^2-C (5440/21)*X+C (1280/21))+
  C b*(-C (28672/13)*X^5+C (1204224/143)*X^4-C (5866240/429)*X^3+
     C (39050240/3003)*X^2-C (20849408/3003)*X+C (4197376/3003))
def localData (a b:ℂ):Local (family a b 1) where
  PX:=px a b
  PY:=py a b
  dx:=by unfold px;compute_degree <;> decide
  dy:=by unfold py;compute_degree <;> decide
  xx v:=by simp only [on,family,blend,six,four,ba,make,times,ca,px,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_pow,eval_ofNat];ring
  xy v:=by simp only [on,family,blend,six,four,bb,make,times,cb,py,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_pow,eval_neg];ring
  crossing v:=by unfold on;rw [show 1+2*(-v)=6*1-4-(1+2*v) by ring];exact crossing a b 1 4 _
theorem coeffs (a b:ℂ):
    (py a b).coeff 2=6400/21*a+39050240/3003*b ∧ (py a b).coeff 4=1204224/143*b:=by
  constructor <;>norm_num [py,coeff_add,coeff_sub,coeff_C_mul,coeff_mul_X,coeff_mul_X_pow,coeff_X_pow,coeff_C] <;>ring
theorem measured (a b:ℂ):
    measure (family a b 1) 0=(128/49)*a-(5632/637)*b ∧ measure (family a b 1) 2=(40960/4719)*b:=by
  have H:=low (localData a b) (wards a b);change measure _ 0=_*(py a b).coeff 2-(py a b).coeff 4/_ ∧ measure _ 2=_*(py a b).coeff 4 at H
  rw [(coeffs a b).1,(coeffs a b).2] at H
  exact ⟨by rw [H.1];ring,by rw [H.2];ring⟩
/-- The ambiguity persists over the reals: these are not complex or
nonunitary choices used merely to prove algebraic independence. Whether
a particular real completion is realized by M-theory is not claimed. -/
theorem independent (m₀ m₂:ℝ):∃a b:ℝ,
    (∀s t x y z:ℂ,MellinWard.eval (family a b 0 s t) x y z=0) ∧
    (∀s t v:ℂ,4-s-t≠0→4-s-t+2≠0→
       ward₀ (lift (family a b 1)) s t v=0 ∧ ward₁ (lift (family a b 1)) s t v=0) ∧
    measure (family a b 1) 0=m₀ ∧ measure (family a b 1) 2=m₂:=by
  let b:ℝ:=4719/40960*m₂
  let a:ℝ:=49/128*(m₀+5632/637*b)
  refine ⟨a,b,invisible _ _,global _ _,?_,?_⟩
  · rw [(measured a b).1];dsimp [a,b];push_cast;ring
  · rw [(measured a b).2];dsimp [b];push_cast;ring
#print axioms independent
end
end AdS4CFT3.MellinD6MixedAmbiguity
