import AdS4CFT3.LensFundamental
import Mathlib.Topology.Algebra.Projectivization
/-! The internal ABJM space reduces to *actual complex projective
three-space*. The residual compact circle acts freely and transitively
on each projective fiber; its normalization is fixed by g↦g^k, with
no chosen root affecting the action. ABJM (0806.1218), §4.1. -/
noncomputable section
namespace AdS4CFT3.HopfReduction
open Gravity LensCover Complex
open scoped LinearAlgebra.Projectivization Topology
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
abbrev CP3:=ℙ ℂ Transverse
theorem norm_one (u:SevenSphere):‖u.val‖=1:=mem_sphere_zero_iff_norm.mp u.property
theorem nonzero (u:SevenSphere):u.val≠0:=by intro h;have n:=norm_one u;rw [h,norm_zero] at n;norm_num at n
def base (u:SevenSphere):CP3:=Projectivization.mk ℂ u.val (nonzero u)
theorem continuous_base:Continuous base:=Projectivization.continuous_mk continuous_subtype_val _
theorem fiber (u v:SevenSphere):base u=base v ↔ ∃a:Circle,a • v=u:=by
  rw [base,base,Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨z,h⟩
    have hz:‖z‖=1:=by have e:=congrArg norm h;simpa only [norm_smul,norm_one,mul_one] using e
    exact ⟨⟨z,mem_sphere_zero_iff_norm.mpr hz⟩,Subtype.ext h⟩
  · rintro ⟨a,h⟩;exact ⟨a.val,congrArg Subtype.val h⟩
theorem sphere_onto:Function.Surjective base:=by
  intro x
  let u:=SevenSphereTopology.wrap x.rep x.rep_ne_zero
  refine ⟨u,?_⟩
  conv_rhs=>rw [←x.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  exact ⟨((‖x.rep‖⁻¹:ℝ):ℂ),by change ((‖x.rep‖⁻¹:ℝ):ℂ) • x.rep=‖x.rep‖⁻¹ • x.rep;exact Complex.coe_smul _ _⟩
def toCP (k:ℕ):Lens k→CP3:=Quotient.lift base (by
  rintro u v ⟨g,h⟩;exact (fiber _ _).2 ⟨g.val,h⟩)
theorem continuous_toCP (k:ℕ):Continuous (toCP k):=continuous_quot_lift _ continuous_base
theorem onto (k:ℕ):Function.Surjective (toCP k):=by intro x;obtain ⟨u,h⟩:=sphere_onto x;exact ⟨projection k u,h⟩
def turn (k:ℕ) (g:Circle):Lens k→Lens k:=Quotient.map' (g • ·) (by
  rintro u v ⟨a,h⟩;exact ⟨a,by change a.val • (g • v)=g • u;rw [smul_comm,←h];rfl⟩)
theorem turn_one (k:ℕ) (x:Lens k):turn k 1 x=x:=by induction x using Quotient.inductionOn with | _ v=>change projection k (1 • v)=_;rw [one_smul];rfl
theorem turn_mul (k:ℕ) (g h:Circle) (x:Lens k):turn k (g*h) x=turn k g (turn k h x):=by
  induction x using Quotient.inductionOn with | _ v=>exact congrArg (projection k) (mul_smul g h v)
theorem same_scalar (u:SevenSphere) {g h:Circle} (A:g • u=h • u):g=h:=by
  obtain ⟨i,hi⟩:=sphere_has_nonzero_coord u
  apply Circle.ext;apply mul_right_cancel₀ hi
  exact congrArg (fun p:SevenSphere=>p.val i) A
theorem effective (k:ℕ) (g h:Circle) (x:Lens k):turn k g x=turn k h x ↔ g^k=h^k:=by
  induction x using Quotient.inductionOn with | _ u=>
    change projection k (g • u)=projection k (h • u) ↔ _
    constructor
    · intro e;obtain ⟨d,hd⟩:=Quotient.exact e
      change d.val • (h • u)=g • u at hd
      rw [←mul_smul] at hd;rw [←same_scalar u hd,mul_pow,show d.val^k=1 from d.property,one_mul]
    · intro e
      let d:HopfGroup k:=⟨g/h,by change (g/h)^k=1;rw [div_pow,e];simp⟩
      apply Quotient.sound;use d;change (g/h) • (h • u)=g • u;rw [←mul_smul,div_mul_cancel]

def root (k:ℕ) (z:Circle):Circle:=Circle.exp (Complex.arg (z:ℂ)/k)
theorem root_pow (k:ℕ) [NeZero k] (z:Circle):root k z^k=z:=by
  unfold root;rw [←Circle.exp_nsmul,nsmul_eq_mul,show (k:ℝ)*((z:ℂ).arg/k)=(z:ℂ).arg by field_simp [show (k:ℝ)≠0 by exact_mod_cast NeZero.ne k],Circle.exp_arg]
def action (k:ℕ) [NeZero k] (z:Circle):Lens k→Lens k:=turn k (root k z)
theorem action_pow (k:ℕ) [NeZero k] (g:Circle) (x:Lens k):action k (g^k) x=turn k g x:=(effective k _ _ _).2 (root_pow _ _)
theorem action_one (k:ℕ) [NeZero k] (x:Lens k):action k 1 x=x:=by
  calc action k 1 x=turn k 1 x:=(effective k (root k 1) 1 x).2 (by rw [root_pow,one_pow])
       _=x:=turn_one k x
theorem action_mul (k:ℕ) [NeZero k] (g h:Circle) (x:Lens k):action k (g*h) x=action k g (action k h x):=by
  unfold action;rw [←turn_mul];exact (effective _ _ _ _).2 (by rw [root_pow,mul_pow,root_pow,root_pow])
theorem fiber_torsor (k:ℕ) [NeZero k] (x y:Lens k):toCP k x=toCP k y ↔ ∃!c:Circle,action k c y=x:=by
  induction x,y using Quotient.inductionOn₂ with | _ u v=>
    change base u=base v ↔ ∃!c:Circle,action k c (projection k v)=projection k u
    constructor
    · intro e;obtain ⟨g,h⟩:=(fiber _ _).mp e
      have w:action k (g^k) (projection k v)=projection k u:=by rw [action_pow];exact congrArg (projection k) h
      refine ⟨g^k,w,?_⟩;intro c hc
      have q:=(effective k (root k c) (root k (g^k)) (projection k v)).1 (hc.trans w.symm)
      simpa only [root_pow] using q
    · rintro ⟨c,h,_⟩
      have eq:projection k (root k c • v)=projection k u:=h
      exact (congrArg (toCP k) eq).symm.trans ((fiber _ _).2 ⟨root k c,rfl⟩)

end AdS4CFT3.HopfReduction
#print axioms AdS4CFT3.HopfReduction.fiber_torsor
#print axioms AdS4CFT3.HopfReduction.continuous_toCP
