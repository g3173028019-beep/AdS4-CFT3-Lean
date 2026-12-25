import AdS4CFT3.LensWinding
import AdS4CFT3.RankOnePolarABJM
/-! Actual Hopf wrapping charge: the k-fold lift closes in S⁷ and
bounds an explicit disk using its second complex coordinate. Combined
with covering monodromy, this proves an iff for these loops, not merely
a lower bound on their order. The boundary Wilson selection is compared
only after both sides were computed independently. -/
noncomputable section
namespace AdS4CFT3.HopfWrapping
open Gravity LensCover LensWinding Complex
open scoped unitInterval Topology
def diskVec (z:ℂ):Transverse:=WithLp.toLp 2 ![z,(Real.sqrt (1-‖z‖^2):ℝ),0,0]
theorem continuous_diskVec:Continuous diskVec:=by
  apply (PiLp.continuous_toLp 2 _).comp;apply continuous_pi;intro i;fin_cases i <;>simp <;>fun_prop
theorem norm_diskVec {z:ℂ} (hz:‖z‖≤1):‖diskVec z‖=1:=by
  have h:0≤1-‖z‖^2:=by nlinarith [norm_nonneg z]
  have E:=EuclideanSpace.norm_sq_eq (diskVec z)
  simp [diskVec,PiLp.toLp_apply,Fin.sum_univ_succ,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt h] at E
  change ‖diskVec z‖=1 ∨ ‖diskVec z‖= -1 at E
  rcases E with j|j;exact j;linarith [norm_nonneg (diskVec z)]
def mixed (s:I) (a:Circle):ℂ:=(s:ℝ)+(1-(s:ℝ):ℝ)*(a:ℂ)
theorem mixed_le (s:I) (a:Circle):‖mixed s a‖≤1:=by
  calc
    _≤‖((s:ℝ):ℂ)‖+‖((1-(s:ℝ):ℝ):ℂ)*(a:ℂ)‖:=norm_add_le _ _
    _=1:=by rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg s.property.1,abs_of_nonneg (sub_nonneg.mpr s.property.2)];ring
def cap (s:I) (a:Circle):SevenSphere:=⟨diskVec (mixed s a),mem_sphere_zero_iff_norm.mpr (norm_diskVec (mixed_le s a))⟩
theorem continuous_cap:Continuous (fun p:I×Circle=>cap p.1 p.2):=by
  apply Continuous.subtype_mk;apply continuous_diskVec.comp;unfold mixed;fun_prop
theorem cap_axis {s:I} {a b:Circle} (h:mixed s a=(b:ℂ)):cap s a=axis b:=by
  apply Subtype.ext;apply PiLp.ext;intro i;fin_cases i <;>
    simp [cap,axis,diskVec,h,EuclideanSpace.single,PiLp.single_apply]
theorem cap_zero (a:Circle):cap 0 a=axis a:=cap_axis (by simp [mixed])
theorem cap_one (a:Circle):cap 1 a=axis 1:=cap_axis (by simp [mixed])
theorem cap_fixed (s:I):cap s 1=axis 1:=cap_axis (by simp [mixed])
set_option maxHeartbeats 600000 in
def fill (k:ℕ) [NeZero k] (q:ℤ) (h:(k:ℤ)∣q):(loop k q).Homotopy (Path.refl (point k)) where
  toFun x:=projection k (cap x.1 (spin k q x.2))
  continuous_toFun:=by
    have S:Continuous (spin k q):=by unfold spin;fun_prop
    have A:Continuous (fun x:I×I=>(x.1,spin k q x.2)):=continuous_fst.prodMk (S.comp continuous_snd)
    have C:Continuous (fun x:I×I=>cap x.1 (spin k q x.2)):=Continuous.comp (f:=fun x:I×I=>(x.1,spin k q x.2)) (g:=fun p:I×Circle=>cap p.1 p.2) continuous_cap A
    exact Continuous.comp (f:=fun x:I×I=>cap x.1 (spin k q x.2)) (g:=projection k) (lens_cover k).continuous C
  map_zero_left t:=congrArg (projection k) (cap_zero (spin k q t))
  map_one_left t:=congrArg (projection k) (cap_one (spin k q t))
  prop' t x hx:=by
    change projection k (cap t (spin k q x))=projection k (axis (spin k q x))
    have A:spin k q 1=1:=congrArg (fun g:HopfGroup k=>g.val) ((deck_one k q).mpr h)
    have U:x=0∨x=1:=hx
    rcases U with h0|h1
    · obtain rfl:=h0;rw [spin_zero,cap_fixed]
    · have e:x=1:=h1;subst x;rw [A,cap_fixed]
theorem winding_null_iff (k:ℕ) [NeZero k] (q:ℤ):
    (loop k q).Homotopic (Path.refl (point k)) ↔ (k:ℤ)∣q:=⟨detects k q,fun h=>⟨fill k q h⟩⟩
/-- A boundary defect can satisfy the integer CS flux constraint if and
only if its total wrapped Hopf loop has a based null-homotopy in the actual lens. -/
theorem bulk_boundary_charge (k:ℕ) [NeZero k] (Q Qt:ℤ):
    (loop k (Q+Qt)).Homotopic (Path.refl (point k)) ↔ ∃d:ℤ,(k:ℤ)*d+Q+Qt=0:=by
  rw [winding_null_iff]
  constructor
  · rintro ⟨a,ha⟩;exact ⟨-a,by linear_combination ha⟩
  · rintro ⟨d,hd⟩;exact ⟨-d,by linear_combination hd⟩
theorem unscreened_zero (k:ℕ) [NeZero k] (Q Qt:ℤ) (north south:Bool) (α β:ℝ) (D:ℕ→Finset ℤ)
    {n:TwistedABJMMatter.Fl→ℤ} {a:TwistedABJMMatter.Fl→ℂ} (tw:RankOneTwistedABJM.twist n)
    (h:RankOneTwistedABJM.contour n a (RankOnePolarABJM.omega k β)) (M:ℕ)
    (bulk:¬(loop k (Q+Qt)).Homotopic (Path.refl (point k))):
    RankOnePolarABJM.level k Q Qt north south α β D tw h M=0:=
  RankOnePolarABJM.forbidden k Q Qt north south α β D tw h (fun z=>bulk ((winding_null_iff ..).2 z)) M
end AdS4CFT3.HopfWrapping
#print axioms AdS4CFT3.HopfWrapping.winding_null_iff
#print axioms AdS4CFT3.HopfWrapping.unscreened_zero
