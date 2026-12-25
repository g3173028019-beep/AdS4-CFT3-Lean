import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Scalar CFT₃ kinematics on the separated Euclidean chart

`logSep x y` is log of the squared distance when the points are distinct.  On
a projective null-cone lift a change of section adds one real parameter per
insertion to the logarithms of pairings.  This file solves the resulting
finite Ward (homogeneity) equations for arbitrary functions, *not* a monomial
ansatz, then specializes them to the physical chart and actual sphere inversion.

The input is a scalar correlator depending on the positive Gram pairings,
with negative ray weight at each insertion. Neither that input for a quantum
field theory nor any bulk/boundary duality is deduced here. There are no
distributions at coincident points, spinning insertions or Lorentzian branch
prescriptions. See Costa et al., arXiv:1107.3554, §§2.1–2.2.
-/

namespace AdS4CFT3.CFT

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- On disjoint insertions, `log (|x-y|²)`. -/
def logSep (x y : E3) : ℝ := 2 * Real.log (dist x y)

theorem exp_logSep {x y : E3} (h : x ≠ y) :
    Real.exp (logSep x y) = (dist x y) ^ 2 := by
  rw [logSep, two_mul, Real.exp_add, Real.exp_log (dist_pos.mpr h)]
  ring

/-- Sphere inversion in the unit sphere centered at c; a chart of Euclidean CFT₃. -/
abbrev invert (c : E3) : E3 → E3 := EuclideanGeometry.inversion c 1

/-- Endpoint-factor transformation of squared separations from an actual map of E³.
    Points, including both distances in the denominator, are separated. -/
theorem logSep_invert {x y c : E3} (hx : x ≠ c) (hy : y ≠ c) (hxy : x ≠ y) :
    logSep (invert c x) (invert c y) = logSep x y - logSep x c - logSep y c := by
  have hx' := (dist_pos.mpr hx).ne'
  have hy' := (dist_pos.mpr hy).ne'
  have hxy' := (dist_pos.mpr hxy).ne'
  rw [logSep, invert, EuclideanGeometry.dist_inversion_inversion hx hy, one_pow,
    Real.log_mul (div_ne_zero one_ne_zero (mul_ne_zero hx' hy')) hxy',
    Real.log_div one_ne_zero (mul_ne_zero hx' hy'), Real.log_one, Real.log_mul hx' hy']
  unfold logSep
  ring

/-- Isometries include translations and rotations. -/
theorem logSep_isometry (f : E3 → E3) (hf : Isometry f) (x y : E3) :
    logSep (f x) (f y) = logSep x y := by
  simp only [logSep, hf.dist_eq]

/-- Positive similarities act by a constant log length scale. -/
theorem logSep_similarity (f : E3 → E3) {k : ℝ} (hk : 0 < k)
    (hf : ∀ x y, dist (f x) (f y) = k * dist x y) {x y : E3} (hxy : x ≠ y) :
    logSep (f x) (f y) = logSep x y + Real.log k + Real.log k := by
  simp only [logSep, hf, Real.log_mul hk.ne' (dist_pos.mpr hxy).ne']
  ring

/-- For one Gram entry, negative degree in each of its two rays. -/
def Hom2 (F : ℝ → ℝ) (d1 d2 : ℝ) : Prop :=
  ∀ s a b : ℝ, F (s + a + b) = Real.exp (-d1 * a - d2 * b) * F s

/-- A nonzero scalar two-point function forces equal scaling dimensions. -/
theorem two_weight_selection {F : ℝ → ℝ} {d1 d2 s : ℝ}
    (h : Hom2 F d1 d2) (hn : F s ≠ 0) : d1 = d2 := by
  have he := h s 1 (-1)
  have he' : F s = Real.exp (-d1 + d2) * F s := by
    convert he using 1 <;> ring_nf
  have hz : (Real.exp (-d1 + d2) - 1) * F s = 0 := by linarith
  have hh := (mul_eq_zero.mp hz).resolve_right hn
  have heq : Real.exp (-d1 + d2) = Real.exp 0 := by rw [Real.exp_zero]; linarith
  have ha := Real.exp_injective heq
  linarith

theorem two_vanish_of_ne {F : ℝ → ℝ} {d1 d2 : ℝ}
    (h : Hom2 F d1 d2) (hd : d1 ≠ d2) (s : ℝ) : F s = 0 := by
  by_contra hne
  exact hd (two_weight_selection h hne)

/-- All compatible two-point functions are determined from F(0), not an
    assumed distance-power ansatz. s=0 means squared Gram pairing one. -/
theorem two_classify {F : ℝ → ℝ} {d1 d2 : ℝ} (h : Hom2 F d1 d2) (s : ℝ) :
    F s = Real.exp (-d1 * s) * F 0 := by
  simpa using h 0 s 0

def threeExponent (d1 d2 d3 s12 s13 s23 : ℝ) : ℝ :=
  -((d1 + d2 - d3) / 2) * s12 - ((d1 + d3 - d2) / 2) * s13
    - ((d2 + d3 - d1) / 2) * s23

def Hom3 (F : ℝ → ℝ → ℝ → ℝ) (d1 d2 d3 : ℝ) : Prop :=
  ∀ s12 s13 s23 a b c : ℝ,
    F (s12 + a + b) (s13 + a + c) (s23 + b + c) =
      Real.exp (-d1 * a - d2 * b - d3 * c) * F s12 s13 s23

/-- All functions of the three Gram coordinates with these weights have the
    familiar three-point form; no continuity or power-law assumption. -/
theorem three_classify {F : ℝ → ℝ → ℝ → ℝ} {d1 d2 d3 : ℝ}
    (hf : Hom3 F d1 d2 d3) (s12 s13 s23 : ℝ) :
    F s12 s13 s23 = Real.exp (threeExponent d1 d2 d3 s12 s13 s23) * F 0 0 0 := by
  let a := (s12 + s13 - s23) / 2
  let b := (s12 + s23 - s13) / 2
  let c := (s13 + s23 - s12) / 2
  have ha : 0 + a + b = s12 := by dsimp [a,b]; ring
  have hb : 0 + a + c = s13 := by dsimp [a,c]; ring
  have hc : 0 + b + c = s23 := by dsimp [b,c]; ring
  have hz : -d1 * a - d2 * b - d3 * c = threeExponent d1 d2 d3 s12 s13 s23 := by
    dsimp [a,b,c,threeExponent]; ring
  simpa only [ha,hb,hc,hz] using hf 0 0 0 a b c

/-- Converse: for arbitrary normalization, the derived structure solves exactly these Ward equations. -/
theorem three_is_homogeneous (C d1 d2 d3 : ℝ) :
    Hom3 (fun s t u => Real.exp (threeExponent d1 d2 d3 s t u) * C) d1 d2 d3 := by
  intro s t u a b c
  have h : threeExponent d1 d2 d3 (s + a + b) (t + a + c) (u + b + c) =
      (-d1 * a - d2 * b - d3 * c) + threeExponent d1 d2 d3 s t u := by
    unfold threeExponent
    ring
  dsimp only
  rw [h, Real.exp_add]
  ring

/-- Physical three-point scalar kernel on distinct Euclidean points. -/
def scalar3 (C d1 d2 d3 : ℝ) (x y z : E3) : ℝ :=
  Real.exp (threeExponent d1 d2 d3 (logSep x y) (logSep x z) (logSep y z)) * C

/-- The three-point kernel evaluated at the inverted physical points transforms
    with the individual primary factors |x_i-c|^(2 Δ_i). -/
theorem scalar3_invert (C d1 d2 d3 : ℝ) {x y z c : E3}
    (hx : x ≠ c) (hy : y ≠ c) (hz : z ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    scalar3 C d1 d2 d3 (invert c x) (invert c y) (invert c z) =
      Real.exp (d1 * logSep x c + d2 * logSep y c + d3 * logSep z c) *
        scalar3 C d1 d2 d3 x y z := by
  unfold scalar3
  rw [logSep_invert hx hy hxy, logSep_invert hx hz hxz, logSep_invert hy hz hyz]
  have h := three_is_homogeneous C d1 d2 d3 (logSep x y) (logSep x z) (logSep y z)
    (-logSep x c) (-logSep y c) (-logSep z c)
  convert h using 1; simp only [sub_eq_add_neg, neg_mul, mul_neg, neg_neg]

/-- Six logarithms of off-diagonal Gram pairings. These range over an abstract
    positive Gram chart; not every quadruple of cross-ratios is Euclidean-realizable. -/
@[ext] structure Gram4 where
  ab : ℝ
  ac : ℝ
  ad : ℝ
  bc : ℝ
  bd : ℝ
  cd : ℝ

def Gram4.shift (g : Gram4) (a b c d : ℝ) : Gram4 :=
  ⟨g.ab+a+b, g.ac+a+c, g.ad+a+d, g.bc+b+c, g.bd+b+d, g.cd+c+d⟩

def Gram4.logU (g : Gram4) : ℝ := g.ab + g.cd - g.ac - g.bd
def Gram4.logV (g : Gram4) : ℝ := g.ad + g.bc - g.ac - g.bd

theorem Gram4.logU_shift (g : Gram4) (a b c d : ℝ) :
    (g.shift a b c d).logU = g.logU := by
  unfold Gram4.shift Gram4.logU
  ring

theorem Gram4.logV_shift (g : Gram4) (a b c d : ℝ) :
    (g.shift a b c d).logV = g.logV := by
  unfold Gram4.shift Gram4.logV
  ring

/-- Completeness, not just invariance: equal (u,v) is equivalent to changing
    the four ray representatives on the log-Gram chart. This is NOT a claim
    that arbitrary ambient vectors with these pairings are isometric. -/
theorem Gram4.same_invariants_iff (g h : Gram4) :
    (g.logU = h.logU ∧ g.logV = h.logV) ↔ ∃ a b c d, g.shift a b c d = h := by
  constructor
  · rintro ⟨hu,hv⟩
    let a := ((h.ab-g.ab)+(h.ac-g.ac)-(h.bc-g.bc))/2
    refine ⟨a, h.ab-g.ab-a, h.ac-g.ac-a, h.ad-g.ad-a, ?_⟩
    ext <;> dsimp [Gram4.shift,Gram4.logU,Gram4.logV,a] at * <;> linarith
  · rintro ⟨a,b,c,d,rfl⟩
    exact ⟨(g.logU_shift a b c d).symm, (g.logV_shift a b c d).symm⟩

/-- Canonical representative with four pairings equal to one (logs equal zero).
    It lives in the ray-coordinate orbit, not necessarily a physical unit section. -/
def normal4 (u v : ℝ) : Gram4 := ⟨0,0,0,0,-v,u-v⟩

theorem normal4_invariants (u v : ℝ) :
    (normal4 u v).logU = u ∧ (normal4 u v).logV = v := by
  constructor <;> dsimp [normal4,Gram4.logU,Gram4.logV] <;> ring

/-- Every weight-zero function of four Gram data factors through the two cross
    ratios, without assuming smoothness and without counting dimensions. -/
theorem four_factor (F : Gram4 → ℝ) (hf : ∀ g a b c d, F (g.shift a b c d) = F g) :
    ∃ G : ℝ → ℝ → ℝ, ∀ g, F g = G g.logU g.logV := by
  refine ⟨fun u v => F (normal4 u v), ?_⟩
  intro g
  have hn := normal4_invariants g.logU g.logV
  obtain ⟨a,b,c,d,he⟩ := (Gram4.same_invariants_iff g (normal4 g.logU g.logV)).mp
    ⟨hn.1.symm,hn.2.symm⟩
  change F g = F (normal4 g.logU g.logV)
  rw [← he, hf]

def chart4 (x y z w : E3) : Gram4 :=
  ⟨logSep x y,logSep x z,logSep x w,logSep y z,logSep y w,logSep z w⟩

/-- Physical sphere inversion is a change of Gram section. -/
theorem chart4_invert {x y z w c : E3}
    (hx : x ≠ c) (hy : y ≠ c) (hz : z ≠ c) (hw : w ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    chart4 (invert c x) (invert c y) (invert c z) (invert c w) =
      (chart4 x y z w).shift (-logSep x c) (-logSep y c) (-logSep z c) (-logSep w c) := by
  ext <;> simp [chart4, Gram4.shift, logSep_invert hx hy hxy, logSep_invert hx hz hxz,
    logSep_invert hx hw hxw, logSep_invert hy hz hyz, logSep_invert hy hw hyw,
    logSep_invert hz hw hzw, sub_eq_add_neg]

theorem chart4_invert_invariants {x y z w c : E3}
    (hx : x ≠ c) (hy : y ≠ c) (hz : z ≠ c) (hw : w ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    let before := chart4 x y z w
    let after := chart4 (invert c x) (invert c y) (invert c z) (invert c w)
    after.logU = before.logU ∧ after.logV = before.logV := by
  dsimp only
  rw [chart4_invert hx hy hz hw hxy hxz hxw hyz hyw hzw]
  exact ⟨Gram4.logU_shift ..,Gram4.logV_shift ..⟩

/-- With real powers and separated insertions the two-point dependence is
    |x−y|^(-2Δ), derived from `Hom2`. -/
theorem two_on_chart {F : ℝ → ℝ} {d1 d2 : ℝ} (h : Hom2 F d1 d2)
    {x y : E3} (hxy : x ≠ y) :
    F (logSep x y) = dist x y ^ (-2 * d1) * F 0 := by
  have he : -d1 * logSep x y = Real.log (dist x y) * (-2 * d1) := by unfold logSep; ring
  rw [two_classify h, Real.rpow_def_of_pos (dist_pos.mpr hxy), he]

theorem scalar3_as_distance_powers (C d1 d2 d3 : ℝ) {x y z : E3}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    scalar3 C d1 d2 d3 x y z = (dist x y ^ (d3-d1-d2) * dist x z ^ (d2-d1-d3) *
      dist y z ^ (d1-d2-d3)) * C := by
  rw [scalar3, Real.rpow_def_of_pos (dist_pos.mpr hxy), Real.rpow_def_of_pos (dist_pos.mpr hxz),
    Real.rpow_def_of_pos (dist_pos.mpr hyz), ← Real.exp_add, ← Real.exp_add]
  unfold threeExponent logSep
  congr 2; ring

/-- All four insertions have the same dimension. -/
def Hom4Identical (F : Gram4 → ℝ) (dim : ℝ) : Prop :=
  ∀ g a b c d, F (g.shift a b c d) = Real.exp (-dim * (a+b+c+d)) * F g

theorem four_identical_structure {F : Gram4 → ℝ} {dim : ℝ} (hf : Hom4Identical F dim) :
    ∃ G : ℝ → ℝ → ℝ, ∀ g, F g =
      Real.exp (-dim * (g.ab + g.cd)) * G g.logU g.logV := by
  let N : Gram4 → ℝ := fun g => Real.exp (dim * (g.ab + g.cd)) * F g
  have hN : ∀ g a b c d, N (g.shift a b c d) = N g := by
    intro g a b c d
    unfold N
    rw [hf, ← mul_assoc, ← Real.exp_add]
    dsimp [Gram4.shift]
    congr 2; ring
  obtain ⟨G,hG⟩ := four_factor N hN
  refine ⟨G,fun g => ?_⟩
  rw [← hG]
  dsimp [N]
  rw [← mul_assoc, ← Real.exp_add, show -dim * (g.ab+g.cd) + dim * (g.ab+g.cd) = 0 by ring,
    Real.exp_zero, one_mul]

/-- Exchange point 1 with point 3, holding 2,4 fixed. -/
def Gram4.swap13 (g : Gram4) : Gram4 := ⟨g.bc,g.ac,g.cd,g.ab,g.bd,g.ad⟩

theorem Gram4.invariants_swap13 (g : Gram4) : g.swap13.logU = g.logV ∧ g.swap13.logV = g.logU := by
  constructor <;> dsimp [Gram4.swap13,Gram4.logU,Gram4.logV] <;> ring

/-- Identical-scalar permutation symmetry yields the reduced crossing equation.
    u,v here are *logarithms* of the conventional squared-distance ratios.
    The full ℝ² conclusion matches the abstract full-domain homogeneity input. -/
theorem four_identical_crossing {F : Gram4 → ℝ} {dim : ℝ} (hf : Hom4Identical F dim)
    (hs : ∀ g, F g.swap13 = F g) :
    ∃ G : ℝ → ℝ → ℝ,
      (∀ g, F g = Real.exp (-dim * (g.ab + g.cd)) * G g.logU g.logV) ∧
      (∀ u v, G u v = Real.exp (dim * (u-v)) * G v u) := by
  obtain ⟨G,hG⟩ := four_identical_structure hf
  refine ⟨G,hG,fun u v => ?_⟩
  let g := normal4 u v
  have huv : g.logU = u ∧ g.logV = v := normal4_invariants u v
  have hs' := hs g
  rw [hG g.swap13, hG g, g.invariants_swap13.1, g.invariants_swap13.2, huv.1, huv.2] at hs'
  have ha : g.swap13.ab + g.swap13.cd = 0 := by dsimp [g,normal4,Gram4.swap13]; ring
  have hb : g.ab + g.cd = u-v := by dsimp [g,normal4]; ring
  rw [ha,hb,mul_zero,Real.exp_zero,one_mul] at hs'
  rw [hs', ← mul_assoc, ← Real.exp_add, show dim*(u-v) + -dim*(u-v) = 0 by ring,
    Real.exp_zero, one_mul]

/-- Reduced disconnected generalized-free-field four-point function, written in
    logarithms of u and v. This tests crossing, not reflection positivity, the
    existence of the GFF, or ABJM dynamics. -/
def disconnected (dim u v : ℝ) : ℝ := 1 + Real.exp (dim*u) + Real.exp (dim*(u-v))

theorem disconnected_crossing (dim u v : ℝ) :
    disconnected dim u v = Real.exp (dim*(u-v)) * disconnected dim v u := by
  unfold disconnected
  rw [mul_add, mul_add, mul_one, ← Real.exp_add, ← Real.exp_add,
    show dim*(u-v) + dim*v = dim*u by ring,
    show dim*(u-v) + dim*(v-u) = 0 by ring, Real.exp_zero]
  ring

/-! ### Geometry behind the Gram input and the geodesic two-point dictionary

In ambient light-cone coordinates the pairing below is minus twice the usual
ambient inner product. Its overall scaling has no effect on the null cone.
A boundary lift has diagonal pairing zero; the radius-one Euclidean bulk
lift has diagonal pairing two. The `arcosh` length agrees with Mathlib's
actual hyperbolic distance in the vertical upper half-plane slice. -/

@[ext] structure LightCoordinates where
  plus : ℝ
  minus : ℝ
  space : E3

def LightCoordinates.pair (p q : LightCoordinates) : ℝ :=
  p.plus * q.minus + p.minus * q.plus - 2 * (inner ℝ p.space q.space)

def LightCoordinates.scale (k : ℝ) (p : LightCoordinates) : LightCoordinates :=
  ⟨k*p.plus,k*p.minus,k • p.space⟩

def boundaryRay (x : E3) : LightCoordinates := ⟨1,‖x‖^2,x⟩

theorem boundaryRay_pair (x y : E3) :
    (boundaryRay x).pair (boundaryRay y) = dist x y ^ 2 := by
  dsimp [LightCoordinates.pair,boundaryRay]
  rw [dist_eq_norm, norm_sub_sq_real]
  ring

theorem boundaryRay_null (x : E3) : (boundaryRay x).pair (boundaryRay x) = 0 := by
  simp [boundaryRay_pair]

theorem LightCoordinates.pair_scale (p q : LightCoordinates) (a b : ℝ) :
    (scale a p).pair (scale b q) = a*b*(p.pair q) := by
  dsimp [scale,pair]
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- The log-ray-rescaling rule used in all Hom* hypotheses follows from
    concrete null lifts, away from coincident boundary points. -/
theorem boundaryRay_log_pair_scale {x y : E3} (hxy : x ≠ y) (a b : ℝ) :
    Real.log ((LightCoordinates.scale (Real.exp a) (boundaryRay x)).pair
      (LightCoordinates.scale (Real.exp b) (boundaryRay y))) = logSep x y + a + b := by
  rw [LightCoordinates.pair_scale,boundaryRay_pair,
    Real.log_mul (mul_ne_zero (Real.exp_pos a).ne' (Real.exp_pos b).ne')
      (pow_ne_zero _ (dist_pos.mpr hxy).ne'),
    Real.log_mul (Real.exp_pos a).ne' (Real.exp_pos b).ne',Real.log_exp,Real.log_exp,Real.log_pow]
  unfold logSep
  push_cast
  ring

def bulkLift (z : ℝ) (x : E3) : LightCoordinates :=
  ⟨1/z, (‖x‖^2+z^2)/z,z⁻¹ • x⟩

theorem bulkLift_pair {z w : ℝ} (hz : 0<z) (hw : 0<w) (x y : E3) :
    (bulkLift z x).pair (bulkLift w y) =
      (dist x y ^ 2 + z^2+w^2)/(z*w) := by
  dsimp [bulkLift,LightCoordinates.pair]
  rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
  field_simp
  ring

theorem bulkLift_shell {z : ℝ} (hz : 0<z) (x : E3) :
    (bulkLift z x).pair (bulkLift z x) = 2 := by
  rw [bulkLift_pair hz hz]
  simp only [dist_self,zero_pow (by decide : 2≠0),zero_add]
  field_simp
  ring

open scoped UpperHalfPlane Topology
open Filter

def planePoint (x z : ℝ) (hz : 0 < z) : UpperHalfPlane :=
  ⟨(⟨x,z⟩ : ℂ),hz⟩

/-- Dimensionless distance formula (AdS radius one). z,w are two *independent*
    radial cutoffs; r is horizontal Euclidean separation. -/
def bulkLength (r z w : ℝ) := Real.arcosh ((r^2+z^2+w^2)/(2*z*w))

theorem bulkLength_from_ambient {z w : ℝ} (hz : 0<z) (hw : 0<w) (x y : E3) :
    bulkLength (dist x y) z w = Real.arcosh ((bulkLift z x).pair (bulkLift w y) / 2) := by
  rw [bulkLift_pair hz hw,bulkLength]
  congr 1; ring

/-- This is a distance, not just a declaration of an arcosh expression: recover
    the exact hyperbolic metric in the vertical slice through the insertions. -/
theorem bulkLength_eq_plane_dist (r : ℝ) {z w : ℝ} (hz : 0<z) (hw : 0<w) :
    bulkLength r z w = dist (planePoint 0 z hz) (planePoint r w hw) := by
  let p := planePoint 0 z hz
  let q := planePoint r w hw
  have h : dist (p:ℂ) (q:ℂ) ^ 2 = r^2 + (z-w)^2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    dsimp [p,q,planePoint]
    ring
  have hc : Real.cosh (dist p q) = (r^2+z^2+w^2)/(2*z*w) := by
    rw [UpperHalfPlane.cosh_dist,h]
    change 1 + (r^2+(z-w)^2)/(2*z*w) = _
    field_simp
    ring
  rw [bulkLength, ← hc,Real.arcosh_cosh dist_nonneg]

private def regNum (r z w : ℝ) := r^2+z^2+w^2

/-- Finite-cutoff identity that removes all divergent log terms *before* taking
    the limit. It is regular in both cutoffs at (0,0) for r≠0. -/
theorem bulkLength_subtract_exact (r : ℝ) {z w : ℝ} (hz : 0<z) (hw : 0<w) :
    bulkLength r z w + Real.log z + Real.log w =
    Real.log (((r^2+z^2+w^2) + Real.sqrt ((r^2+z^2+w^2)^2-(2*z*w)^2))/2) := by
  let A := regNum r z w
  let B := 2*z*w
  have hA : 0<A := by dsimp [A,regNum]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hAB : B ≤ A := by dsimp [A,B,regNum]; nlinarith [sq_nonneg (z-w),sq_nonneg r]
  have hD : 0 ≤ A^2-B^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hAB) (add_nonneg hA.le hB.le)]
  have hr : (A/B)^2-1 = (A^2-B^2)/B^2 := by field_simp
  have hs : Real.sqrt ((A/B)^2-1) = Real.sqrt (A^2-B^2)/B := by
    rw [hr,Real.sqrt_div hD,Real.sqrt_sq hB.le]
  have hsum : 0<A+Real.sqrt (A^2-B^2) := by positivity
  change Real.arcosh (A/B) + Real.log z + Real.log w = Real.log ((A+Real.sqrt (A^2-B^2))/2)
  rw [Real.arcosh,hs,← add_div,Real.log_div hsum.ne' hB.ne',Real.log_div hsum.ne' (by norm_num)]
  dsimp [B]
  rw [Real.log_mul (mul_ne_zero (by norm_num) hz.ne') hw.ne',
    Real.log_mul (by norm_num) hz.ne']
  ring

/-- Path-independent renormalization for arbitrary filters: the two cutoffs
    may tend to zero at unrelated rates. At separated points one obtains
    precisely the boundary log-squared-distance. -/
theorem bulkLength_boundary {ι : Type*} {l : Filter ι} {z w : ι → ℝ}
    (hz : Tendsto z l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (hpz : ∀ᶠ t in l, 0 < z t) (hpw : ∀ᶠ t in l, 0 < w t)
    {x y : E3} (hxy : x ≠ y) :
    Tendsto (fun t => bulkLength (dist x y) (z t) (w t) + Real.log (z t) + Real.log (w t))
      l (𝓝 (logSep x y)) := by
  let r := dist x y
  have hr : 0<r := dist_pos.mpr hxy
  let A := fun t => r^2 + z t ^ 2 + w t ^ 2
  let B := fun t => 2*z t*w t
  have hA : Tendsto A l (𝓝 (r^2)) := by
    simpa [A] using ((tendsto_const_nhds (x:=r^2) (f:=l)).add (hz.pow 2)).add (hw.pow 2)
  have hB : Tendsto B l (𝓝 0) := by
    simpa [B] using ((tendsto_const_nhds (x:=(2:ℝ)) (f:=l)).mul hz).mul hw
  have hD : Tendsto (fun t => Real.sqrt (A t ^ 2-B t ^ 2)) l (𝓝 (r^2)) := by
    simpa [Real.sqrt_sq (sq_nonneg r)] using ((hA.pow 2).sub (hB.pow 2)).sqrt
  have hN : Tendsto (fun t => (A t + Real.sqrt (A t ^ 2-B t ^ 2))/2) l (𝓝 (r^2)) := by
    convert (hA.add hD).div_const (2:ℝ) using 1; congr 1; ring
  have hl := hN.log (pow_ne_zero 2 hr.ne')
  have he : Real.log (r^2) = logSep x y := by simp [logSep,r,Real.log_pow]
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards [hpz,hpw] with t hzt hwt
  exact (bulkLength_subtract_exact r hzt hwt).symm

/-- Bridge theorem: the classical renormalized bulk geodesic weight times the
    boundary normalization converges to the *same* arbitrary 2-point Gram
    function characterized by its primary homogeneity. This is an equality of
    shapes, not an identification of the full quantum propagator with a saddle. -/
theorem geodesic_weight_to_scalar2 {ι : Type*} {l : Filter ι} {z w : ι → ℝ}
    (hz : Tendsto z l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (hpz : ∀ᶠ t in l, 0 < z t) (hpw : ∀ᶠ t in l, 0 < w t)
    {x y : E3} (hxy : x ≠ y) {F : ℝ → ℝ} {dim : ℝ} (hF : Hom2 F dim dim) :
    Tendsto (fun t => Real.exp (-dim * (bulkLength (dist x y) (z t) (w t) +
      Real.log (z t) + Real.log (w t))) * F 0) l (𝓝 (F (logSep x y))) := by
  have h := bulkLength_boundary hz hw hpz hpw hxy
  rw [two_classify hF (logSep x y)]
  exact ((tendsto_const_nhds.mul h).rexp).mul tendsto_const_nhds

/-- Uniform, non-asymptotic error estimate for the two independent cutoffs.
    The renormalized length approaches its boundary value from above. -/
theorem bulkLength_error_bound {r z w : ℝ} (hr : 0<r) (hz : 0<z) (hw : 0<w) :
    let err := bulkLength r z w + Real.log z + Real.log w - 2 * Real.log r
    0 ≤ err ∧ err ≤ (z^2+w^2)/r^2 := by
  dsimp only
  let A := r^2+z^2+w^2
  let B := 2*z*w
  let R := (A+Real.sqrt (A^2-B^2))/2
  have ha : 0 < A := by dsimp [A]; positivity
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hbase : r^2 ≤ A := by dsimp [A]; nlinarith [sq_nonneg z,sq_nonneg w]
  have hsq : (r^2)^2 ≤ A^2-B^2 := by
    dsimp [A,B]
    nlinarith [sq_nonneg (z^2 - w^2), mul_nonneg (sq_nonneg r) (sq_nonneg z),
      mul_nonneg (sq_nonneg r) (sq_nonneg w)]
  have hl : r^2 ≤ Real.sqrt (A^2-B^2) := Real.le_sqrt_of_sq_le hsq
  have hu : Real.sqrt (A^2-B^2) ≤ A := Real.sqrt_le_iff.mpr ⟨ha.le,sub_le_self _ (sq_nonneg B)⟩
  have hrl : r^2 ≤ R := by dsimp [R]; linarith
  have hru : R ≤ A := by dsimp [R]; linarith
  have hrp : 0<R := lt_of_lt_of_le hr2 hrl
  have he : bulkLength r z w + Real.log z + Real.log w - 2 * Real.log r = Real.log (R/r^2) := by
    rw [bulkLength_subtract_exact r hz hw,Real.log_div hrp.ne' hr2.ne',Real.log_pow]
    dsimp [R,A,B]
  rw [he]
  constructor
  · exact Real.log_nonneg ((one_le_div hr2).mpr hrl)
  · calc
      _ ≤ R/r^2-1 := Real.log_le_sub_one_of_pos (div_pos hrp hr2)
      _ ≤ A/r^2-1 := by gcongr
      _ = _ := by dsimp [A]; field_simp; ring

def LightCoordinates.flip (p : LightCoordinates) : LightCoordinates := ⟨p.minus,p.plus,p.space⟩

theorem LightCoordinates.pair_flip (p q : LightCoordinates) : p.flip.pair q.flip = p.pair q := by
  dsimp [flip,pair]
  ring

def inversionDen (z : ℝ) (x : E3) : ℝ := ‖x‖^2+z^2
def invHeight (z : ℝ) (x : E3) : ℝ := z/(inversionDen z x)
def invHorizontal (z : ℝ) (x : E3) : E3 := (inversionDen z x)⁻¹ • x

theorem invHeight_pos {z : ℝ} (hz : 0<z) (x : E3) : 0 < invHeight z x := by
  unfold invHeight inversionDen
  positivity

/-- The H⁴ extension of the boundary inversion acts by the same ambient
    linear light-coordinate swap regardless of the insertion. -/
theorem bulkLift_invert {z : ℝ} (hz : 0 < z) (x : E3) :
    bulkLift (invHeight z x) (invHorizontal z x) = (bulkLift z x).flip := by
  let D := inversionDen z x
  have hd : 0 < D := by dsimp [D,inversionDen]; positivity
  have hnorm : ‖D⁻¹ • x‖^2 = (D⁻¹)^2 * ‖x‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),mul_pow]
  apply LightCoordinates.ext
  · change 1 / (z/D) = D / z
    field_simp
  · change (‖D⁻¹ • x‖ ^ 2 + (z/D)^2)/(z/D) = 1/z
    rw [hnorm]
    field_simp
    dsimp [D,inversionDen]
  · change (z/D)⁻¹ • (D⁻¹ • x) = z⁻¹ • x
    rw [smul_smul,show (z/D)⁻¹ * D⁻¹ = z⁻¹ by field_simp]

theorem bulkLength_invert {z w : ℝ} (hz : 0<z) (hw : 0<w) (x y : E3) :
    bulkLength (dist (invHorizontal z x) (invHorizontal w y)) (invHeight z x) (invHeight w y)
      = bulkLength (dist x y) z w := by
  rw [bulkLength_from_ambient (invHeight_pos hz x) (invHeight_pos hw y),
    bulkLength_from_ambient hz hw,bulkLift_invert hz, bulkLift_invert hw,LightCoordinates.pair_flip]

theorem invert_origin (x : E3) : invert 0 x = (‖x‖^2)⁻¹ • x := by
  simp [invert,EuclideanGeometry.inversion,one_div,inv_pow]

theorem boundaryRay_flip {x : E3} (hx : x ≠ 0) :
    (boundaryRay x).flip =
      LightCoordinates.scale (‖x‖^2) (boundaryRay (invert 0 x)) := by
  let D := ‖x‖^2
  have hd : 0 < D := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [invert_origin]
  apply LightCoordinates.ext
  · dsimp [boundaryRay,LightCoordinates.flip,LightCoordinates.scale]; ring
  · change 1 = D * ‖D⁻¹ • x‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),mul_pow]
    change 1 = D * ((D⁻¹)^2 * D)
    field_simp
  · change x = D • (D⁻¹ • x)
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]

theorem bulkLift_pair_boundary {z : ℝ} (hz : 0<z) (x y : E3) :
    (bulkLift z x).pair (boundaryRay y) = (dist x y ^ 2+z^2)/z := by
  dsimp [bulkLift,LightCoordinates.pair,boundaryRay]
  rw [dist_eq_norm, norm_sub_sq_real,real_inner_smul_left]
  field_simp
  ring

theorem bulkLift_pair_boundary_pos {z : ℝ} (hz : 0<z) (x y : E3) :
    0 < (bulkLift z x).pair (boundaryRay y) := by
  rw [bulkLift_pair_boundary hz]
  positivity

/-- Without its conventional normalization constant, the separated scalar
    bulk-to-boundary kernel K_Δ=(z/(z²+r²))^Δ, written via the ambient pairing. -/
def scalarBulkKernel (dim z : ℝ) (x y : E3) : ℝ :=
  Real.exp (-dim * Real.log ((bulkLift z x).pair (boundaryRay y)))

theorem scalarBulkKernel_formula (dim : ℝ) {z : ℝ} (hz : 0<z) (x y : E3) :
    scalarBulkKernel dim z x y = (z/(dist x y ^ 2+z^2))^dim := by
  have hA : 0 < dist x y ^ 2+z^2 := by positivity
  rw [scalarBulkKernel,bulkLift_pair_boundary hz,Real.log_div hA.ne' hz.ne',
    Real.rpow_def_of_pos (div_pos hz hA),Real.log_div hz.ne' hA.ne']
  congr 1; ring

theorem LightCoordinates.pair_scale_right (p q : LightCoordinates) (a : ℝ) :
    p.pair (scale a q) = a * p.pair q := by
  dsimp [pair,scale]
  rw [real_inner_smul_right]
  ring

/-- Exact finite-cutoff intertwining: an actual isometry of the bulk acts on
    the external primary as the scalar boundary conformal factor. -/
theorem scalarBulkKernel_invert (dim : ℝ) {z : ℝ} (hz : 0 < z) (x : E3) {y : E3} (hy : y ≠ 0) :
    scalarBulkKernel dim (invHeight z x) (invHorizontal z x) (invert 0 y) =
      (‖y‖^2)^dim * scalarBulkKernel dim z x y := by
  let D := ‖y‖^2
  have hd : 0<D := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hh := LightCoordinates.pair_flip (bulkLift z x) (boundaryRay y)
  rw [boundaryRay_flip hy,LightCoordinates.pair_scale_right] at hh
  have hk : (bulkLift z x).flip.pair (boundaryRay (invert 0 y)) =
      (bulkLift z x).pair (boundaryRay y) / D := by
    apply (eq_div_iff hd.ne').mpr
    simpa only [mul_comm] using hh
  change scalarBulkKernel _ _ _ _ = D^dim * _
  unfold scalarBulkKernel
  rw [bulkLift_invert hz,hk,Real.log_div (bulkLift_pair_boundary_pos hz x y).ne' hd.ne',
    Real.rpow_def_of_pos hd,← Real.exp_add]
  congr 1; ring

end

end AdS4CFT3.CFT
