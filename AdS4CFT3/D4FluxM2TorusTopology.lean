import AdS4CFT3.D4FluxM2TorusMeridian
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Homeomorphism of the positive-winding giant worldvolume to a torus

The radial first integral produces two sheets, not a single graph in
polar angle. Here the actual real level set (log r,θ) is homeomorphic
to a circle, by retaining the real coordinate of an auxiliary unit circle
as the radial interval coordinate and using the sign of its imaginary
part to select one of the two polar angles. Gluing is continuous at
the two equatorial endpoints, and there are no other identifications.
Since r>0 and 0<θ<π throughout, adjoining the azimuthal circle introduces
no collapsing rotations: the coordinate worldvolume is a two-torus. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusTopology
open Real Set Complex
open D4FluxM2TorusFirstIntegral
open D4FluxM2TorusMeridian
structure Window (w C:ℝ) where
  lo:ℝ
  hi:ℝ
  gap:lo<hi
  low:shape w lo=C
  high:shape w hi=C
  roots:∀x,shape w x=C ↔ x=lo ∨ x=hi
  inside:∀x,shape w x<C ↔ lo<x ∧ x<hi
theorem window {w C:ℝ} (h:0<w) (c:shape w (pivot w)<C) : Nonempty (Window w C) := by
  obtain ⟨l,u,lp,pu,L,U,Z,I⟩:=disks h c
  exact ⟨⟨l,u,lp.trans pu,L,U,Z,I⟩⟩
variable {w C:ℝ}
theorem within (W:Window w C) (x:ℝ) : shape w x≤C ↔ W.lo≤x ∧ x≤W.hi := by
  constructor
  · intro z;rcases z.lt_or_eq with s|eq
    · exact ⟨((W.inside x).mp s).1.le,((W.inside x).mp s).2.le⟩
    · rcases (W.roots x).mp eq with rfl|rfl <;> simp [W.gap.le]
  · rintro ⟨l,u⟩;rcases l.lt_or_eq with ls|rfl
    · rcases u.lt_or_eq with us|rfl
      · exact ((W.inside x).mpr ⟨ls,us⟩).le
      · exact W.high.le
    · exact W.low.le
abbrev Meridian (w C:ℝ):={p:ℝ×ℝ // lies w C p.1 p.2}
def mid (W:Window w C):ℝ:=(W.lo+W.hi)/2
def half (W:Window w C):ℝ:=(W.hi-W.lo)/2
theorem half_pos (W:Window w C):0<half W:=by unfold half;linarith [W.gap]
def pos (W:Window w C) (z:Circle):ℝ:=mid W+half W*(z:ℂ).re
theorem coords (z:Circle): (z:ℂ).re^2+(z:ℂ).im^2=1:=by
  simpa [Complex.normSq_apply,pow_two] using Circle.normSq_coe z
theorem real_range (z:Circle): -1≤(z:ℂ).re ∧ (z:ℂ).re≤1:=by
  have H:=Complex.abs_re_le_norm (z:ℂ);rw [Circle.norm_coe] at H;exact abs_le.mp H
theorem in_range (W:Window w C) (z:Circle):W.lo≤pos W z ∧ pos W z≤W.hi := by
  obtain ⟨a,b⟩:=real_range z;have h:=half_pos W
  have l:=mul_le_mul_of_nonneg_left a h.le;have u:=mul_le_mul_of_nonneg_left b h.le
  change W.lo≤mid W+half W*(z:ℂ).re ∧ mid W+half W*(z:ℂ).re≤W.hi
  constructor <;> unfold mid half at * <;>linarith
theorem at_end (W:Window w C) (z:Circle) (im:(z:ℂ).im=0) :
    pos W z=W.lo ∨ pos W z=W.hi := by
  have e:=coords z
  have s:(z:ℂ).re^2=(1:ℝ)^2:=by rw [im] at e;nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with r|r
  · right;unfold pos mid half;rw [r];ring
  · left;unfold pos mid half;rw [r];ring
theorem end_im (W:Window w C) (z:Circle) (p:pos W z=W.lo ∨ pos W z=W.hi) :
    (z:ℂ).im=0 := by
  have v:=half_pos W
  have eq (x:ℝ) (e:pos W z=mid W+half W*x) : (z:ℂ).re=x:=by
    apply mul_left_cancel₀ v.ne';unfold pos at e;linarith
  have c:=coords z
  rcases p with l|h
  · have e:(z:ℂ).re= -1:=eq (-1) (by rw [l];unfold mid half;ring)
    rw [e] at c;nlinarith
  · have e:(z:ℂ).re=1:=eq 1 (by rw [h];unfold mid half;ring)
    rw [e] at c;nlinarith
def angle (W:Window w C) (z:Circle):ℝ:=if (z:ℂ).im≤0 then northAngle w C (pos W z) else southAngle w C (pos W z)
def map (W:Window w C) (z:Circle):Meridian w C:=
  ⟨(pos W z,angle W z),by
    obtain ⟨l,r⟩:=arcs ((within W _).mpr (in_range W z))
    by_cases h:(z:ℂ).im≤0 <;> simp [angle,h,l,r]⟩
theorem continuous_pos (W:Window w C):Continuous (pos W) := by unfold pos;fun_prop
theorem cont_angle (W:Window w C):Continuous (angle W) := by
  have A:Continuous (amplitude w C):=Real.continuous_exp.comp ((shape_continuous w).sub continuous_const)
  have N:Continuous (fun z:Circle=>northAngle w C (pos W z)):=Real.continuous_arcsin.comp (A.comp (continuous_pos W))
  have S:Continuous (fun z:Circle=>southAngle w C (pos W z)):=continuous_const.sub N
  apply N.if_le S (show Continuous (fun z:Circle=>(z:ℂ).im) by fun_prop) continuous_const
  intro z e;apply (meeting ((within W _).mpr (in_range W z))).mpr
  rcases at_end W z e with z0|z1
  · rw [z0,W.low]
  · rw [z1,W.high]
theorem continuous_map (W:Window w C):Continuous (map W):=
  ((continuous_pos W).prodMk (cont_angle W)).subtype_mk _
theorem injective (W:Window w C):Function.Injective (map W) := by
  intro a b H
  have X:pos W a=pos W b:=congrArg (fun p:Meridian w C=>p.val.1) H
  have Y:angle W a=angle W b:=congrArg (fun p:Meridian w C=>p.val.2) H
  have E:(a:ℂ).re=(b:ℂ).re:=by apply mul_left_cancel₀ (half_pos W).ne';unfold pos at X;linarith
  have s:(a:ℂ).im^2=(b:ℂ).im^2:=by have a':=coords a;have b':=coords b;rw [E] at a';linarith
  apply Subtype.ext;apply Complex.ext E
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with z|z
  · exact z
  · have common:northAngle w C (pos W a)=southAngle w C (pos W a)→(a:ℂ).im=0:=by
      intro m;exact end_im W a ((W.roots _).mp ((meeting ((within W _).mpr (in_range W a))).mp m))
    by_cases u:(a:ℂ).im≤0 <;> by_cases v:(b:ℂ).im≤0
    · linarith
    · simp only [angle,if_pos u,if_neg v,←X] at Y;linarith [common Y]
    · simp only [angle,if_neg u,if_pos v,←X] at Y;linarith [common Y.symm]
    · linarith

def circlePoint (x y:ℝ) (u:x^2+y^2=1):Circle:=⟨⟨x,y⟩,by
  change dist (⟨x,y⟩:ℂ) 0=1;rw [dist_zero_right]
  have n:‖(⟨x,y⟩:ℂ)‖^2=1:=by
    rw [←Complex.normSq_eq_norm_sq];simpa [Complex.normSq_apply,pow_two] using u
  nlinarith [norm_nonneg (⟨x,y⟩:ℂ)]⟩
theorem surjective (W:Window w C):Function.Surjective (map W) := by
  rintro ⟨⟨x,θ⟩,H⟩
  have p:lies w C x θ:=H
  have X:=(within W x).mp ((exists_latitude ..).mp ⟨θ,p⟩)
  let c:ℝ:=(x-mid W)/half W
  have P:=half_pos W
  have cx:mid W+half W*c=x:=by dsimp [c];field_simp [P.ne'];ring
  have cL:-1≤c:=by
    apply (le_div_iff₀ P).mpr;unfold mid half;linarith [X.1]
  have cR:c≤1:=by
    apply (div_le_iff₀ P).mpr;unfold mid half;linarith [X.2]
  let d:ℝ:=Real.sqrt (1-c^2)
  have d0:0≤d:=Real.sqrt_nonneg _
  have dd:d^2=1-c^2:=Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr cR) (show 0≤1+c by linarith)])
  have ch (sg:ℝ) (sg2:sg^2=1):c^2+(sg*d)^2=1:=by rw [mul_pow,sg2,one_mul,dd];ring
  rcases all_points p with low|high
  · let z:=circlePoint c (-d) (by nlinarith only [dd])
    refine ⟨z,Subtype.ext (Prod.ext cx ?_)⟩
    change angle W z=θ
    have im:(z:ℂ).im≤0:=neg_nonpos.mpr d0
    rw [angle,if_pos im,show pos W z=x from cx,←low]
  · let z:=circlePoint c d (by linarith only [dd])
    refine ⟨z,Subtype.ext (Prod.ext cx ?_)⟩
    change angle W z=θ
    by_cases im:(z:ℂ).im≤0
    · have i0:(z:ℂ).im=0:=le_antisymm im d0
      have fin:=at_end W z i0
      have m:=(meeting ((within W _).mpr (in_range W z))).mpr ((W.roots _).mpr fin)
      rw [angle,if_pos im,m,show pos W z=x from cx,←high]
    · rw [angle,if_neg im,show pos W z=x from cx,←high]

def meridianHomeo (W:Window w C):Circle≃ₜMeridian w C:=
  (show Continuous (Equiv.ofBijective (map W) ⟨injective W,surjective W⟩) from continuous_map W).homeoOfEquivCompactToT2
def torus (W:Window w C):(Circle×Circle)≃ₜ(Meridian w C×Circle):=
  (meridianHomeo W).prodCongr (Homeomorph.refl Circle)
theorem full_shape {w C:ℝ} (h:0<w) (c:shape w (pivot w)<C) :
    Nonempty ((Circle×Circle)≃ₜ(Meridian w C×Circle)):=by
  obtain ⟨W⟩:=window h c;exact ⟨torus W⟩
end AdS4CFT3.D4FluxM2TorusTopology
#print axioms AdS4CFT3.D4FluxM2TorusTopology.full_shape
