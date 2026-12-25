import AdS4CFT3.LensWinding
import AdS4CFT3.TransverseDetour
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Connected
/-! Every loop in the actual round S⁷ contracts. Fix one basepoint and
use a small transverse complex detour on the second coordinate of an
arbitrary continuous (not necessarily smooth) loop. The first
nonvanishing straight path joins the original to the perturbed loop;
the second nonvanishing cone contracts it. Radial normalization turns
both into honest based path homotopies on S⁷. -/
noncomputable section
namespace AdS4CFT3.SevenSphereTopology
open Gravity LensWinding NormedSpace
open scoped unitInterval Topology
abbrev b:SevenSphere:=axis 1
theorem bnorm:‖(b:Transverse)‖=1:=mem_sphere_zero_iff_norm.mp b.property
theorem bnz:(b:Transverse)≠0:=by intro z;have H:=bnorm;rw [z] at H;norm_num at H
theorem btrans:(b:Transverse) (1:Fin 4)=0:=by simp [b,axis,EuclideanSpace.single,PiLp.single_apply]
abbrev wrap (x:Transverse) (h:x≠0):SevenSphere:=⟨NormedSpace.normalize x,mem_sphere_zero_iff_norm.mpr (norm_normalize h)⟩
theorem wrap_sphere (x:SevenSphere) {h}:wrap x.val h=x:=Subtype.ext (normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property))
theorem cont_wrap {X:Type*} [TopologicalSpace X] (f:X→Transverse) (hf:Continuous f) (hn:∀x,f x≠0):
    Continuous (fun x=>wrap (f x) (hn x)):=by
  apply Continuous.subtype_mk
  exact (hf.norm.inv₀ (fun x=>norm_ne_zero_iff.mpr (hn x))).smul hf
structure Raw where
  p:C(I,Transverse)
  nonzero:∀t,p t≠0
  src:p 0=b.val
  tgt:p 1=b.val
def Raw.path (A:Raw):Path b b where
  toFun t:=wrap (A.p t) (A.nonzero t)
  continuous_toFun:=cont_wrap _ A.p.continuous _
  source':=by apply Subtype.ext;change NormedSpace.normalize (A.p 0)=_;rw [A.src,normalize_eq_self_of_norm_eq_one bnorm]
  target':=by apply Subtype.ext;change NormedSpace.normalize (A.p 1)=_;rw [A.tgt,normalize_eq_self_of_norm_eq_one bnorm]
def liftH (A B:Raw) (F:I×I→Transverse) (C:Continuous F) (N:∀x,F x≠0)
    (S:∀t,F (0,t)=A.p t) (E:∀t,F (1,t)=B.p t) (L:∀s,F (s,0)=b.val) (R:∀s,F (s,1)=b.val):
    A.path.Homotopy B.path where
  toFun x:=wrap (F x) (N x)
  continuous_toFun:=cont_wrap F C N
  map_zero_left t:=Subtype.ext (congrArg NormedSpace.normalize (S t))
  map_one_left t:=Subtype.ext (congrArg NormedSpace.normalize (E t))
  prop' s t ht:=by
    apply Subtype.ext;change NormedSpace.normalize (F (s,t))=NormedSpace.normalize (A.p t)
    have U:t=0∨t=1:=ht
    rcases U with rfl|rfl <;>simp [L,R,A.src,A.tgt]

def fromSphere (γ:Path b b):Raw where
  p:=⟨fun t=>(γ t).val,continuous_subtype_val.comp γ.continuous⟩
  nonzero t:=by intro e;change (γ t).val=0 at e;have H:=mem_sphere_zero_iff_norm.mp (γ t).property;rw [e] at H;norm_num at H
  src:=congrArg Subtype.val γ.source
  tgt:=congrArg Subtype.val γ.target
theorem fromSphere_path (γ:Path b b):(fromSphere γ).path=γ:=by
  apply DFunLike.ext;intro t;exact wrap_sphere (γ t) (h:=(fromSphere γ).nonzero t)
def constRaw:Raw:=fromSphere (Path.refl b)
def coord (γ:Path b b):C(I,ℂ):=⟨fun t=>(γ t).val (1:Fin 4),(PiLp.continuous_apply _ _ _).comp (fromSphere γ).p.continuous⟩
theorem coord_src (γ:Path b b):coord γ 0=0:=by change (γ 0).val (1:Fin 4)=0;rw [γ.source,btrans]
theorem coord_tgt (γ:Path b b):coord γ 1=0:=by change (γ 1).val (1:Fin 4)=0;rw [γ.target,btrans]
def step (γ:Path b b) (g:C(I,ℂ)) (t:I):Transverse:=EuclideanSpace.single 1 (g t-coord γ t)
theorem cont_step (γ:Path b b) (g:C(I,ℂ)):Continuous (step γ g):=by
  apply (PiLp.continuous_toLp 2 _).comp;apply continuous_pi;intro i
  by_cases e:i=1 <;>simp [step,EuclideanSpace.single,PiLp.single,Pi.single_apply,e] <;>fun_prop
theorem step_norm (γ:Path b b) (g:C(I,ℂ)) (t:I):‖step γ g t‖=‖g t-coord γ t‖:=by simp [step]
theorem straighten (γ:Path b b):γ.Homotopic (Path.refl b):=by
  obtain ⟨g,g0,g1,gfree,gclose⟩:=TransverseDetour.detour (coord γ) (coord_src γ) (coord_tgt γ)
  let A:=fromSphere γ
  let W:=step γ g
  have cw:Continuous W:=cont_step γ g
  have e0:W 0=0:=by simp [W,step,g0,coord_src]
  have e1:W 1=0:=by simp [W,step,g1,coord_tgt]
  have close (t:I):‖W t‖<1/2:=(step_norm γ g t).symm ▸ gclose t
  let F (x:I×I):Transverse:=A.p x.2+(x.1:ℝ) • W x.2
  have cf:Continuous F:=(A.p.continuous.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul (cw.comp continuous_snd))
  have nf (x:I×I):F x≠0:=by
    intro z;have e:A.p x.2= -((x.1:ℝ) • W x.2):=eq_neg_of_add_eq_zero_left z
    have hnorm:‖A.p x.2‖=1:=mem_sphere_zero_iff_norm.mp (γ x.2).property
    rw [e,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg x.1.property.1] at hnorm
    have le:(x.1:ℝ)*‖W x.2‖≤‖W x.2‖:=mul_le_of_le_one_left (norm_nonneg _) x.1.property.2
    linarith [close x.2]
  let B:Raw:={p:=⟨fun t=>F (1,t),cf.comp (continuous_const.prodMk continuous_id)⟩,nonzero:=fun t=>nf (1,t),src:=by simp [F,e0,A.src],tgt:=by simp [F,e1,A.tgt]}
  have H₁:=liftH A B F cf nf (fun t=>by simp [F]) (fun _=>rfl) (fun s=>by simp [F,e0,A.src]) (fun s=>by simp [F,e1,A.tgt])
  have values (t:I):B.p t (1:Fin 4)=g t:=by
    change ((γ t).val+((1:I):ℝ) • step γ g t) (1:Fin 4)=_
    simp [step,EuclideanSpace.single,PiLp.single_apply,coord,PiLp.add_apply]
  let G (x:I×I):Transverse:=(1-(x.1:ℝ)) • B.p x.2+(x.1:ℝ) • b.val
  have cG:Continuous G:=by dsimp [G];fun_prop
  have fixed (s:I):(1-(s:ℝ)) • b.val+(s:ℝ) • b.val=b.val:=by rw [←add_smul,sub_add_cancel,one_smul]
  have L (s:I):G (s,0)=b.val:=by dsimp only [G];rw [B.src,fixed]
  have R (s:I):G (s,1)=b.val:=by dsimp only [G];rw [B.tgt,fixed]
  have nG (x:I×I):G x≠0:=by
    rcases x with ⟨s,t⟩;by_cases T0:t=0
    · subst t;rw [L];exact bnz
    by_cases T1:t=1
    · subst t;rw [R];exact bnz
    by_cases S:s=1
    · subst s;simpa [G] using bnz
    intro z;have E:=congrArg (fun v:Transverse=>v (1:Fin 4)) z
    simp only [G,PiLp.add_apply,PiLp.smul_apply,values,btrans,smul_zero,add_zero,PiLp.zero_apply,Complex.real_smul] at E
    have eqr:1-(s:ℝ)≠0:=sub_ne_zero.mpr (fun e=>S (Subtype.ext e.symm))
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr eqr) (gfree t T0 T1) E
  have H₂:=liftH B constRaw G cG nG (fun t=>by simp [G]) (fun t=>by simp [G];rfl) L R
  have H: A.path.Homotopic constRaw.path:=⟨H₁.trans H₂⟩
  simpa only [A,constRaw,fromSphere_path] using H
end AdS4CFT3.SevenSphereTopology
#print axioms AdS4CFT3.SevenSphereTopology.straighten
