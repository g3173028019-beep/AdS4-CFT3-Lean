import AdS4CFT3.AdSSpinConnection
import Mathlib.LinearAlgebra.Reflection

/-! Explicit *even* Clifford frame changes from the reference normal to
every unit timelike normal. They remove the reference-point restriction in
the identification of the four-gamma volume in the gravitino coupling. The
chosen frame need not vary smoothly across the auxiliary switch; the
normal formula for the resulting operator does. -/
noncomputable section
namespace AdS4CFT3.AdSSpinTransport
open Geometry GravitinoClifford AdSSpinConnection FreundRubin

def form (u : Ambient) : Ambient →ₗ[ℝ] ℝ where
  toFun x := B u x
  map_add' x y := by simp [B];ring
  map_smul' r x := by simp [B];ring

theorem Badd (u v x : Ambient) : B (u+v) x=B u x+B v x := by simp [B];ring
theorem Bscale (r : ℝ) (u v : Ambient) : B (r • u) v=r*B u v := by simp [B];ring

def covector (u : Ambient) : Ambient →ₗ[ℝ] ℝ := (2/(B u u)) • form u
theorem pairing_two (u : Ambient) (hu : B u u≠0) : covector u u=2 := by
  change (2/B u u)*B u u=2;field_simp

def reflect (u : Ambient) (hu : B u u≠0) : Ambient ≃ₗ[ℝ] Ambient :=
  Module.reflection (pairing_two u hu)

theorem reflect_apply (u : Ambient) (hu : B u u≠0) (x : Ambient) :
    reflect u hu x=x-((2/B u u)*B u x) • u := Module.reflection_apply _ _

theorem reflect_isometry (u : Ambient) (hu : B u u≠0) (x y : Ambient) :
    B (reflect u hu x) (reflect u hu y)=B x y := by
  have sub (a b c : Ambient) : B (a-b) c=B a c-B b c := by simp [B];ring
  have sub' (a b c : Ambient) : B a (b-c)=B a b-B a c := (form a).map_sub b c
  have scale' (a b : Ambient) (r : ℝ) : B a (r • b)=r*B a b := (form a).map_smul r b
  rw [reflect_apply,reflect_apply,sub,sub',sub',Bscale,Bscale,scale',scale',B_symmetric x u]
  field_simp;ring

def conjugate (S : RMatˣ) (M : RMat) := (S:RMat)*M*(↑S⁻¹:RMat)

theorem conj_neg (S : RMatˣ) (M : RMat) : conjugate S (-M) = -conjugate S M := by simp [conjugate]
theorem conj_mul (S : RMatˣ) (A B : RMat) : conjugate S (A*B)=conjugate S A*conjugate S B := by
  unfold conjugate
  calc _ = (S*A)*((↑S⁻¹:RMat)*(S:RMat))*B*(↑S⁻¹:RMat) := by simp [mul_assoc]
       _ = _ := by simp only [mul_assoc]
theorem conj_twice (S T : RMatˣ) (A : RMat) : conjugate (S*T) A=conjugate S (conjugate T A) := by
  simp [conjugate,mul_assoc]

def cliffUnit (u : Ambient) (hu : B u u≠0) : RMatˣ where
  val := slash u
  inv := (B u u)⁻¹ • slash u
  val_inv := by rw [mul_smul_comm,slash_square,smul_smul,inv_mul_cancel₀ hu,one_smul]
  inv_val := by rw [smul_mul_assoc,slash_square,smul_smul,inv_mul_cancel₀ hu,one_smul]

private theorem slash_sub (x y : Ambient) : slash (x-y)=slash x-slash y := by
  have h := slash_add (x-y) y
  rw [sub_add_cancel] at h;exact eq_sub_of_add_eq h.symm

theorem cliff_reflect (u : Ambient) (hu : B u u≠0) (x : Ambient) :
    conjugate (cliffUnit u hu) (slash x) = -slash (reflect u hu x) := by
  have h : (slash u*slash x)*slash u=(2*B u x) • slash u-(B u u) • slash x := by
    rw [eq_sub_of_add_eq (ambient_Clifford u x),sub_mul,smul_mul_assoc,one_mul,mul_assoc,
      slash_square,mul_smul_comm,mul_one]
  change (slash u*slash x)*((B u u)⁻¹ • slash u) = _
  rw [mul_smul_comm,h,smul_sub,smul_smul,smul_smul,inv_mul_cancel₀ hu,one_smul,reflect_apply,slash_sub,slash_smul]
  have sc : (B u u)⁻¹*(2*B u x)=(2/B u u)*B u x := by ring
  rw [sc];abel

structure Motion where
  vec : Ambient ≃ₗ[ℝ] Ambient
  spin : RMatˣ
  metric : ∀ x y, B (vec x) (vec y)=B x y
  compatible : ∀ x, slash (vec x)=conjugate spin (slash x)

def pair (u v : Ambient) (hu : B u u≠0) (hv : B v v≠0) : Motion where
  vec := (reflect v hv).trans (reflect u hu)
  spin := cliffUnit u hu * cliffUnit v hv
  metric x y := (reflect_isometry u hu _ _).trans (reflect_isometry v hv x y)
  compatible x := by rw [conj_twice,cliff_reflect,conj_neg,cliff_reflect,neg_neg];rfl

def join (s t : Motion) : Motion where
  vec := t.vec.trans s.vec
  spin := s.spin*t.spin
  metric x y := (s.metric _ _).trans (t.metric x y)
  compatible x := (s.compatible (t.vec x)).trans ((congrArg (conjugate s.spin) (t.compatible x)).trans
    (conj_twice s.spin t.spin (slash x)).symm)

/-- Two non-null reflections send p to n whenever their sum is nonnull. -/
theorem move_pair (p n : Ambient) (hp : B p p = -1) (hn : B n n = -1) (hw : B n p≠1) :
    ∃ T : Motion, T.vec p=n := by
  have hh : B (n+p) (n+p)=2*(B n p-1) := by
    rw [Badd,show B n (n+p)=B n n+B n p from (form n).map_add n p,
      show B p (n+p)=B p n+B p p from (form p).map_add n p,hp,hn,B_symmetric p n];ring
  have hne : B (n+p) (n+p)≠0 := by rw [hh];exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hw)
  have hp' : B p p≠0 := by rw [hp];norm_num
  refine ⟨pair (n+p) p hne hp',?_⟩
  change reflect (n+p) hne (reflect p hp' p)=n
  rw [show reflect p hp' p = -p from Module.reflection_apply_self _,reflect_apply,hh,
    show B (n+p) (-p) = -(B n p-1) by rw [show B (n+p) (-p)= -B (n+p) p from (form _).map_neg _,Badd,hp];ring]
  have h : (2/(2*(B n p-1)))*(-(B n p-1))=(-1:ℝ) := by field_simp [sub_ne_zero.mpr hw]
  rw [h,neg_one_smul];abel

private theorem ref_norm : B refNormal refNormal = -1 := by norm_num [refNormal,B,Pi.single_apply]

theorem every_normal (n : Ambient) (hn : B n n = -1) : ∃ T : Motion, T.vec refNormal=n := by
  by_cases h : B n refNormal=1
  · let q : Ambient := Pi.single 1 1
    have hq : B q q≠0 := by norm_num [q,B,Pi.single_apply]
    have hp : B refNormal refNormal≠0 := by rw [ref_norm];norm_num
    have h1 : (pair q refNormal hq hp).vec refNormal = -refNormal := by
      change reflect q hq (reflect refNormal hp refNormal) = _
      rw [show reflect refNormal hp refNormal= -refNormal from Module.reflection_apply_self _,
        reflect_apply,show B q (-refNormal)=0 by norm_num [q,refNormal,B,Pi.single_apply]];simp
    have hpn : B (-refNormal) (-refNormal) = -1 := by simpa [refNormal,B,Pi.single_apply] using ref_norm
    have ht : B n (-refNormal) ≠ 1 := by rw [show B n (-refNormal)= -B n refNormal from (form n).map_neg _,h];norm_num
    obtain ⟨t,ht⟩:=move_pair (-refNormal) n hpn hn ht
    exact ⟨join t (pair q refNormal hq hp),by change t.vec ((pair q refNormal hq hp).vec refNormal)=_;rw [h1,ht]⟩
  · exact move_pair refNormal n ref_norm hn h

def externalAxis (i : I4) : Ambient := Pi.single (frameIndex i) 1
def frame (m : Motion) (i : I4) := m.vec (externalAxis i)
def volume (e : I4 → Ambient) : RMat := -(slash (e 0)*slash (e 1)*slash (e 2)*slash (e 3))

theorem ref_volume : volume externalAxis=slash refNormal := by
  have ev (i : Fin 5) : slash (Pi.single i 1)=realMat (G i) := by
    unfold slash;rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj;simp [Pi.single_apply,hj,Ne.symm hj]
    · simp
  have he : -(G (frameIndex 0)*G (frameIndex 1)*G (frameIndex 2)*G (frameIndex 3))=G 0 := by decide
  simp only [volume,externalAxis,refNormal,ev,←matmap_mul]
  rw [←he];ext i j;simp [real_entries]

theorem frame_volume (T : Motion) : volume (frame T)=slash (T.vec refNormal) := by
  unfold volume frame;rw [T.compatible,T.compatible,T.compatible,T.compatible,T.compatible]
  rw [←conj_mul,←conj_mul,←conj_mul,←conj_neg]
  exact congrArg (conjugate T.spin) ref_volume

/-- At *every* timelike-normal point there exists a full orthonormal
tangent frame whose raised Clifford volume is Γ(n). Thus for every tangent
vector, the physical Γ(X)Γ^(z t x y) agrees with the globally defined
geometric effective gamma, even when a Poincaré chart does not cover it. -/
theorem gravitino_frames_at (n : Ambient) (hn : B n n = -1) :
    ∃ T : Motion, T.vec refNormal=n ∧ volume (frame T)=slash n ∧
      (∀ i j, B (frame T i) (frame T j)=(diag4 i j:ℝ)) ∧
      (∀ i, B n (frame T i)=0) ∧
      ∀ x, B n x=0 → effective n x = slash x*volume (frame T) := by
  obtain ⟨T,hT⟩:=every_normal n hn
  have hV := frame_volume T;rw [hT] at hV
  refine ⟨T,hT,hV,?_,?_,fun x hx => by rw [hV,effective_flux n x hx]⟩
  · intro i j;rw [frame,frame,T.metric]
    fin_cases i <;> fin_cases j <;> norm_num [externalAxis,frameIndex,B,Pi.single_apply,diag4,sign4,Fin.isValue]
  · intro i;rw [←hT,frame,T.metric]
    fin_cases i <;> norm_num [externalAxis,frameIndex,refNormal,B,Pi.single_apply,Fin.isValue]

end AdS4CFT3.AdSSpinTransport
#print axioms AdS4CFT3.AdSSpinTransport.gravitino_frames_at
