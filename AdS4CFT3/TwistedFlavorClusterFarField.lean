import AdS4CFT3.TwistedFlavorSmallGapPhaseCap
import AdS4CFT3.TwistedFlavorCrowdingCensus
/-!
# Far-field phase variation across a near-wall cluster

Two probe sites in a radius-R box, at depth at most R from the same
open chemical wall, may move along their whole straight segment. A
scatterer outside the enlarged box of radius U remains at joint clearance
at least c U along the segment. The true analytic logarithm then bounds
its phase variation by C R/U. Constants depend only on the potentials;
no angular or radial smoothness of a sequence of Bethe roots is used.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Complex Chamber Chamber.Homotopy Independent Baryonic
open Set

def pointDepth (p : Region) (side : Bool) (a : ℝ) : ℝ :=
  if side then upper p/2-a else a-lower p/2
def halfStrip (p : Region) : Set ℝ := Ioo (lower p/2) (upper p/2)
def slabFactor (p : Region) : ℝ := min (1/2) (cosFloor p)
def affineCoord (θ a b : ℝ) : ℝ := (1-θ)*a+θ*b
def farPrefactor (p : Region) : ℝ := 3*jointScoreConst p*(1+(slabFactor p)⁻¹)

theorem halfStrip_sum {p : Region} {a b : ℝ} (ha : a∈halfStrip p) (hb : b∈halfStrip p) :
    Independent.allowed p (a+b) := ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩

theorem affine_in {a b θ : ℝ} {s : Set ℝ} (conv : Convex ℝ s) (ha : a∈s) (hb : b∈s)
    (hθ : θ∈Icc 0 1) : affineCoord θ a b∈s :=
  conv ha hb (sub_nonneg.mpr hθ.2) hθ.1 (by ring)

theorem depth_affine (p : Region) (side : Bool) (θ a b : ℝ) :
    pointDepth p side (affineCoord θ a b)=affineCoord θ (pointDepth p side a) (pointDepth p side b) := by
  cases side <;> simp [pointDepth,affineCoord] <;> ring

theorem pair_far_floor {p : Region} (ha : 0<p.α) (hb : 0<p.β) (side : Bool)
    {r u y x R U c : ℝ} (xInside : |r-c|≤R) (aInside : pointDepth p side x≤R)
    (ax : x∈halfStrip p) (ay : y∈halfStrip p) (U0 : 0≤U)
    (twice : 2*R≤U) (narrow : R+U≤(upper p-lower p)/2)
    (out : U < |u-c| ∨ U<pointDepth p side y) :
    pairSafe p (slabFactor p*U) (r-u) (x+y) := by
  have small := mul_le_mul_of_nonneg_right (min_le_left (1/2:ℝ) (cosFloor p)) U0
  have cmax := mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (cosFloor p)) U0
  rcases out with radial|ang
  · left
    have tri := abs_sub_le u r c
    rw [abs_sub_comm u r] at tri
    dsimp [slabFactor]
    linarith only [tri,xInside,radial,small,twice]
  · right
    have gap := sine_gaps p ha hb (halfStrip_sum ax ay)
    have upperGap : U≤upper p-(x+y) ∧ U≤x+y-lower p := by
      cases side <;> simp [pointDepth] at aInside ang <;>
        constructor <;> linarith [ax.1,ax.2,ay.1,ay.2]
    exact ⟨cmax.trans ((mul_le_mul_of_nonneg_left upperGap.1 (floor_positive p ha hb).le).trans gap.1),
      cmax.trans ((mul_le_mul_of_nonneg_left upperGap.2 (floor_positive p ha hb).le).trans gap.2.2.1)⟩

theorem affine_chord (s q b c θ : ℝ) : Chamber.line (sa s q) (sa b c) θ =
    sa (affineCoord θ s b) (affineCoord θ q c) := by
  unfold Chamber.line sa affineCoord
  push_cast
  ring

attribute [local irreducible] Independent.logChi Independent.coeff in
set_option maxHeartbeats 650000 in
theorem phase_lipschitz_chord {p : Region} {s q s' q' B : ℝ}
    (allowed : ∀ θ∈Icc (0:ℝ) 1,Independent.allowed p (affineCoord θ q q'))
    (bounded : ∀ θ∈Icc (0:ℝ) 1,‖coeff p (sa (affineCoord θ s s') (affineCoord θ q q'))‖≤B) :
    |phK p s' q'-phK p s q|≤B*(|s'-s|+|q'-q|) := by
  let x := sa s q
  let y := sa s' q'
  let f := fun t : ℝ=>logChi p (Chamber.line x y t)
  let g := fun t : ℝ=>coeff p (Chamber.line x y t)*(y-x)
  have deriv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have line : window p (Chamber.line x y t) := by
      rw [show Chamber.line x y t=_ from affine_chord s q s' q' t]
      exact sa_window (allowed t ht) _
    have tangent : HasDerivAt (fun v:ℂ=>x+v*(y-x)) (y-x) (t:ℂ) :=
      by simpa using ((hasDerivAt_id' (t:ℂ)).mul_const (y-x)).const_add x
    exact ((log_deriv line).comp (t:ℂ) tangent).comp_ofReal
  have B0 : 0≤B := (norm_nonneg _).trans (bounded 0 ⟨le_rfl,zero_le_one⟩)
  have bound (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖g t‖≤B*(|s'-s|+|q'-q|) := by
    dsimp [g,x,y]
    rw [norm_mul,affine_chord]
    apply mul_le_mul (bounded t ⟨ht.1,ht.2.le⟩) _ (norm_nonneg _) B0
    have c := Complex.norm_le_abs_re_add_abs_im (sa s' q'-sa s q)
    calc
      _ ≤ |s'-s|+|q-q'| := by simpa [sa,Complex.mul_re,Complex.mul_im,show -q'+q = q-q' by ring] using c
      _ = _ := by rw [abs_sub_comm q q']
  have endBound := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t ht=>(deriv t ht).hasDerivWithinAt) bound
  have absIm := Complex.abs_im_le_norm (f 1-f 0)
  have e : |phK p s' q'-phK p s q|=|(f 1-f 0).im| := by
    unfold phK
    simp only [f,Chamber.line,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero,
      add_sub_cancel_left,Complex.sub_im,x,y]
    rw [show -(logChi p (sa s' q')).im-Real.pi-(-(logChi p (sa s q)).im-Real.pi)=
      -((logChi p (sa s' q')).im-(logChi p (sa s q)).im) by ring,abs_neg,show sa s q+(sa s' q'-sa s q)=sa s' q' by abel]
  exact e ▸ absIm.trans endBound

theorem far_geometry_bound {p : Region} (ha : 0<p.α) (hb : 0<p.β) (side : Bool)
    {r r' u x x' y c R U : ℝ} (R0 : 0≤R) (U0 : 0<U) (U1 : U≤1)
    (twice : 2*R≤U) (narrow : R+U≤(upper p-lower p)/2)
    (rbox : |r-c|≤R) (rbox' : |r'-c|≤R) (dbox : pointDepth p side x≤R)
    (dbox' : pointDepth p side x'≤R) (ax : x∈halfStrip p) (ax' : x'∈halfStrip p) (ay : y∈halfStrip p)
    (out : U < |u-c| ∨ U<pointDepth p side y) :
    |phK p (r'-u) (x'+y)-phK p (r-u) (x+y)| ≤ farPrefactor p*R/U := by
  have γ : 0<slabFactor p := lt_min (by norm_num) (floor_positive p ha hb)
  let δ := slabFactor p*U
  have pos : 0<δ := mul_pos γ U0
  have interp (a b z θ : ℝ) : affineCoord θ (a+z) (b+z)=affineCoord θ a b+z := by
    unfold affineCoord;ring
  have intX (θ : ℝ) (hθ : θ∈Icc 0 1) : affineCoord θ x x'∈halfStrip p :=
    affine_in (convex_Ioo ..) ax ax' hθ
  have dom (θ : ℝ) (hθ : θ∈Icc 0 1) : Independent.allowed p (affineCoord θ (x+y) (x'+y)) := by
    rw [interp];exact halfStrip_sum (intX θ hθ) ay
  have bd (θ : ℝ) (hθ : θ∈Icc 0 1) :
      ‖coeff p (sa (affineCoord θ (r-u) (r'-u)) (affineCoord θ (x+y) (x'+y)))‖≤
        jointScoreConst p*(1+δ⁻¹) := by
    apply score_by_joint_clearance ha hb pos (dom θ hθ)
    simp only [sub_eq_add_neg,interp]
    have ri : |affineCoord θ r r'-c|≤R := by
      obtain ⟨l,h⟩ := abs_le.mp rbox
      obtain ⟨l',h'⟩ := abs_le.mp rbox'
      have bound := affine_in (convex_Icc (c-R) (c+R)) (show r∈Icc (c-R) (c+R) by constructor <;> linarith)
        (show r'∈Icc (c-R) (c+R) by constructor <;> linarith) hθ
      exact abs_le.mpr ⟨by linarith [bound.1],by linarith [bound.2]⟩
    have di : pointDepth p side (affineCoord θ x x')≤R := by
      rw [depth_affine]
      exact affine_in (convex_Iic R) dbox dbox' hθ
    exact pair_far_floor ha hb side ri di (intX θ hθ) ay U0.le twice narrow out
  have main := phase_lipschitz_chord dom bd
  have dr : |r'-r|≤2*R := by
    have tri := abs_sub_le r' c r
    rw [abs_sub_comm c r] at tri
    linarith
  have dx : |x'-x|≤R := by
    apply abs_le.mpr
    cases side <;> simp [pointDepth] at dbox dbox' <;> constructor <;> linarith [ax.1,ax.2,ax'.1,ax'.2]
  simp only [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] at main
  have fac : 0≤jointScoreConst p*(1+δ⁻¹) := mul_nonneg (jointScoreConst_pos p).le (by positivity)
  apply main.trans
  calc
    _ ≤ (jointScoreConst p*(1+δ⁻¹))*(3*R) := mul_le_mul_of_nonneg_left (by linarith) fac
    _ ≤ _ := by
      unfold farPrefactor
      dsimp [δ];rw [mul_inv_rev]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right U1
        (mul_nonneg (mul_nonneg γ.le (jointScoreConst_pos p).le) R0)]

#print axioms far_geometry_bound
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
