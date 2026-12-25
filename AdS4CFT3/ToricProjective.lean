import AdS4CFT3.ToricLift
/-! The moment-simplex and n independent primitive angle coordinates
cover actual complex projective space (including its lower-dimensional
faces). On the strict interior the coordinates are injective modulo
the displayed 2π periods. -/
noncomputable section
namespace AdS4CFT3.ToricProjective
open Complex ToricGram ToricLift HopfMetric
open scoped LinearAlgebra.Projectivization BigOperators
abbrev P (n:ℕ):=ℙ ℂ (E n)
def point {n:ℕ} (t p:Vec n) (ht:∀i,0≤t i) (h0:0≤head t):P n:=Projectivization.mk ℂ (z t p) (by intro e;have H:=sphere t p ht h0;rw [e,norm_zero] at H;norm_num at H)
def moments {n:ℕ} (v:E n):Vec n:=fun i=>‖v i.succ‖^2
def angles {n:ℕ} (v:E n):Vec n:=fun i=>(v i.succ).arg
theorem omitted {n:ℕ} (v:E n) (h:‖v‖=1):head (moments v)=‖v 0‖^2:=by
  have e:=EuclideanSpace.norm_sq_eq v;rw [h,one_pow,Fin.sum_univ_succ] at e;unfold head moments;linarith
theorem restore {n:ℕ} (v:E n) (h:‖v‖=1) (hz:v 0=(‖v 0‖:ℂ)):z (moments v) (angles v)=v:=by
  apply PiLp.ext;intro i;refine Fin.cases ?_ (fun j=>?_) i
  · change W (head (moments v)) 0=v 0
    rw [omitted v h,W,Real.sqrt_sq (norm_nonneg _)];simp only [expz,Circle.exp_zero,Circle.coe_one,mul_one];exact hz.symm
  · change (Real.sqrt (‖v j.succ‖^2):ℂ)*expz (v j.succ).arg=v j.succ
    rw [Real.sqrt_sq (norm_nonneg _)];exact Complex.norm_mul_exp_arg_mul_I _
theorem positive_head (a:ℂ):expz (-a.arg)*a=(‖a‖:ℂ):=by
  have U:expz (-a.arg)*expz a.arg=1:=by change ((Circle.exp (-a.arg)*Circle.exp a.arg:Circle):ℂ)=_;rw [←Circle.exp_add,neg_add_cancel,Circle.exp_zero,Circle.coe_one]
  calc _=expz (-a.arg)*((‖a‖:ℂ)*expz a.arg):=congrArg (fun b:ℂ=>expz (-a.arg)*b) (Complex.norm_mul_exp_arg_mul_I a).symm
       _=_:=by linear_combination (‖a‖:ℂ)*U
theorem cover {n:ℕ} (x:P n):∃(t p:Vec n)(ht:∀i,0≤t i)(h0:0≤head t),point t p ht h0=x:=by
  let v:=NormedSpace.normalize x.rep
  have hv:‖v‖=1:=NormedSpace.norm_normalize x.rep_ne_zero
  let g:=expz (-(v 0).arg)
  let u:=g • v
  have hN:‖u‖=1:=by rw [show ‖u‖=‖g‖*‖v‖ from norm_smul _ _,hv,ew,mul_one]
  have hp:u 0=(‖u 0‖:ℂ):=by change g*v 0=(‖g*v 0‖:ℂ);rw [norm_mul,show ‖g‖=1 from ew _,one_mul];exact positive_head _
  refine ⟨moments u,angles u,fun i=>sq_nonneg _,(omitted u hN).symm ▸ sq_nonneg _,?_⟩
  conv_rhs=>rw [←x.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨g*(‖x.rep‖⁻¹:ℝ),?_⟩
  rw [restore u hN hp,mul_smul,Complex.coe_smul];rfl
theorem mom_z {n:ℕ} (t p:Vec n) (ht:∀i,0≤t i):moments (z t p)=t:=by funext i;exact norm_W (ht i) _
theorem unique_interior {n:ℕ} {t t' p p':Vec n} (ht:∀i,0<t i) (ht':∀i,0<t' i) (h0:0<head t) (h0':0<head t')
    (h:point t p (fun i=>(ht i).le) h0.le=point t' p' (fun i=>(ht' i).le) h0'.le):
    t=t' ∧ ∀i,Circle.exp (p i)=Circle.exp (p' i):=by
  obtain ⟨a,ha⟩:=(Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
  have hn:=congrArg norm ha
  simp only [norm_smul,sphere t p (fun i=>(ht i).le) h0.le,sphere t' p' (fun i=>(ht' i).le) h0'.le,mul_one] at hn
  have zer:=congrArg (fun v:E n=>v 0) ha
  change a*W (head t') 0=W (head t) 0 at zer
  simp only [W,expz,Circle.exp_zero,Circle.coe_one,mul_one] at zer
  have hm:=congrArg norm zer
  simp only [norm_mul,hn,one_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hm
  rw [←hm] at zer
  have aa:a=1:=mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h0').ne') (zer.trans (one_mul _).symm)
  rw [aa,one_smul] at ha
  have same:=congrArg moments ha
  rw [mom_z t p (fun i=>(ht i).le),mom_z t' p' (fun i=>(ht' i).le)] at same
  subst t';refine ⟨rfl,fun i=>?_⟩
  have eq:=congrArg (fun v:E n=>v i.succ) ha
  change (Real.sqrt (t i):ℂ)*expz (p' i)=(Real.sqrt (t i):ℂ)*expz (p i) at eq
  exact Circle.ext ((mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ht i)).ne') eq).symm)
end AdS4CFT3.ToricProjective
#print axioms AdS4CFT3.ToricProjective.cover
#print axioms AdS4CFT3.ToricProjective.unique_interior
