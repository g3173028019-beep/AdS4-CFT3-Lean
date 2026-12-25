import AdS4CFT3.FreundRubin

/-!
# Round S⁷ from its ambient projection connection

The four-form module used the model constant-curvature tensor. Here it is
derived from the standard sphere in Euclidean eight-space, using the induced
connection ∇=P d. We verify the differentiated projection with Lean's
`HasDerivAt`; mixed derivatives cancel. Norm, sphere constraint and
orthogonal projector are not curvature assumptions.
-/

noncomputable section
namespace AdS4CFT3.SphereGeometry
open FreundRubin
abbrev E := Fin 8 → ℝ
def dot (x y : E) : ℝ := ∑ i, x i * y i

theorem dot_comm (x y : E) : dot x y = dot y x := by simp [dot, mul_comm]
theorem dot_sub_right (x y z : E) : dot x (y-z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]
theorem dot_smul_right (x y : E) (a : ℝ) : dot x (a • y) = a * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring
theorem dot_sub_left (x y z : E) : dot (x-y) z = dot x z - dot y z := by
  rw [dot_comm, dot_sub_right, dot_comm z x, dot_comm z y]
theorem dot_smul_left (x y : E) (a : ℝ) : dot (a • x) y = a * dot x y := by
  rw [dot_comm, dot_smul_right, dot_comm]

theorem dot_hasDerivAt {x y : ℝ → E} {u v : E} {t : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => dot (x s) (y s)) (dot u (y t) + dot (x t) v) t := by
  simp only [dot, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pi.mp hx i).fun_mul (hasDerivAt_pi.mp hy i))

/-- Orthogonally project a vector to the tangent at x, for x·x=R². -/
def proj (R : ℝ) (x v : E) : E := v - (dot x v/R^2) • x

theorem proj_sub (R : ℝ) (x u v : E) : proj R x (u-v) = proj R x u - proj R x v := by
  ext i; simp [proj, dot_sub_right]; ring
theorem proj_smul (R : ℝ) (x u : E) (a : ℝ) : proj R x (a • u) = a • proj R x u := by
  ext i; simp [proj, dot_smul_right]; ring
theorem proj_normal (R : ℝ) (hR : R ≠ 0) (x : E) (hx : dot x x=R^2) : proj R x x=0 := by
  simp [proj, hx, hR]
theorem proj_is_tangent (R : ℝ) (hR : R ≠ 0) (x v : E) (hx : dot x x=R^2) :
    dot x (proj R x v)=0 := by rw [proj,dot_sub_right,dot_smul_right,hx]; field_simp; ring
theorem proj_of_tangent (R : ℝ) (x u : E) (hu : dot x u=0) : proj R x u=u := by simp [proj,hu]
theorem proj_twice (R : ℝ) (hR : R ≠ 0) (x v : E) (hx : dot x x=R^2) :
    proj R x (proj R x v) = proj R x v := proj_of_tangent R x _ (proj_is_tangent R hR x v hx)

theorem dot_proj_tangent (R : ℝ) (x u v : E) (hv : dot x v=0) :
    dot (proj R x u) v = dot u v := by
  simp [proj,dot_sub_left,dot_smul_left,hv]

/-- Product rule for differentiating P_x(y) with x'=u and y'=w. -/
def projDiff (R : ℝ) (x u y w : E) : E :=
  proj R x w - (dot u y / R^2) • x - (dot x y / R^2) • u

theorem proj_hasDerivAt {x y : ℝ → E} {u w : E} {t : ℝ} (R : ℝ)
    (hx : HasDerivAt x u t) (hy : HasDerivAt y w t) :
    HasDerivAt (fun s => proj R (x s) (y s)) (projDiff R (x t) u (y t) w) t := by
  apply hasDerivAt_pi.mpr; intro i
  have h := ((hasDerivAt_pi.mp hy i).fun_sub (((dot_hasDerivAt hx hy).div_const (R^2)).fun_mul
    (hasDerivAt_pi.mp hx i)))
  convert h using 1 <;> first | rfl | (simp [projDiff, proj]; ring)

/-- Differentiating the tangency of an actual section y(t) gives its normal
first derivative. -/
theorem tangent_section_constraint {x y : ℝ → E} {u w : E} {t : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y w t)
    (hxy : ∀ s, dot (x s) (y s)=0) : dot (x t) w = -dot u (y t) := by
  have h := (dot_hasDerivAt hx hy).deriv
  simp_rw [hxy] at h
  simp at h; linarith

/-- Compatibility of the projected connection with the induced metric on
tangent sections with arbitrary ambient first derivatives (v',w'). -/
theorem metric_compatibility (R : ℝ) (x v w v' w' : E) (hv : dot x v=0) (hw : dot x w=0) :
    dot (proj R x v') w + dot v (proj R x w') = dot v' w + dot v w' := by
  rw [dot_proj_tangent _ _ _ _ hw, dot_comm v, dot_proj_tangent _ _ _ _ hv, dot_comm w' v]

/-- Torsion vanishes: for derivatives dV(U),dU(V) of tangent fields, the
normal parts cancel because differentiating x·V=x·U=0 gives a symmetric
normal second fundamental form. -/
theorem torsion_free (R : ℝ) (x u v dVu dUv : E)
    (hv : dot x dVu = -dot u v) (hu : dot x dUv = -dot v u) :
    proj R x dVu - proj R x dUv = dVu - dUv := by
  rw [← proj_sub]; apply proj_of_tangent
  rw [dot_sub_right,hv,hu,dot_comm]; ring

private theorem proj_projDiff (R : ℝ) (hR : R ≠ 0) (x u y p : E)
    (hx : dot x x=R^2) (hu : dot x u=0) :
    proj R x (projDiff R x u y p) = proj R x p - (dot x y / R^2) • u := by
  simp [projDiff, proj_sub, proj_smul, proj_twice R hR x p hx, proj_normal R hR x hx,
    proj_of_tangent R x u hu]

/-- ∇ₛ∇ₜW−∇ₜ∇ₛW on commuting coordinates, expressed in derivative jets
of an ambient representative of a tangent field. p=Wₛ,q=Wₜ,st=Wₛₜ,
ts=Wₜₛ. Each projected differentiated inner section uses proj_hasDerivAt. -/
def curvatureJet (R : ℝ) (x u v p q st ts : E) : E :=
  proj R x (projDiff R x u q st) - proj R x (projDiff R x v p ts)

/-- Sphere curvature, deduced from P d and the necessary differentiated
tangency constraints. No constant-sectional-curvature hypothesis. -/
theorem sphere_curvature (R : ℝ) (hR : R ≠ 0) (x u v w p q st ts : E)
    (hx : dot x x=R^2) (hu : dot x u=0) (hv : dot x v=0)
    (hp : dot x p = -dot u w) (hq : dot x q = -dot v w) (hmix : st=ts) :
    curvatureJet R x u v p q st ts =
      (dot v w/R^2) • u - (dot u w/R^2) • v := by
  rw [curvatureJet, proj_projDiff R hR _ _ _ _ hx hu, proj_projDiff R hR _ _ _ _ hx hv,
    hq,hp,hmix]
  ext i; simp; ring

/-- Every orthonormal tangent seven-frame of the actual sphere produces
the exact tensor entering the Freund–Rubin computation. -/
theorem sphere_frame_riemann (R : ℝ) (hR : R ≠ 0) (x : E) (hx : dot x x=R^2)
    (e : I7 → E) (ht : ∀ i, dot x (e i)=0)
    (ho : ∀ i j, dot (e i) (e j) = (delta7 i j : ℝ))
    (i j k l : I7) (p q st ts : E) (hp : dot x p = -dot (e k) (e j))
    (hq : dot x q = -dot (e l) (e j)) (hmix : st=ts) :
    dot (e i) (curvatureJet R x (e k) (e l) p q st ts) = sphereRiemann R i j k l := by
  rw [sphere_curvature R hR x _ _ (e j) p q st ts hx (ht _) (ht _) hp hq hmix,
    dot_sub_right, dot_smul_right, dot_smul_right, ho, ho, ho, ho, sphereRiemann]
  have h₁ : delta7 l j = delta7 j l := by simp [delta7, eq_comm]
  have h₂ : delta7 k j = delta7 j k := by simp [delta7, eq_comm]
  rw [h₁,h₂]; ring


/-- On an actual parametrized sphere surface X(s,t), take ambient derivatives
of the two projected tangent sections P·∂ₜW and P·∂ₛW, then take their tangent
parts. Equal mixed first-derivative jets (as for a C² section) cancel. -/
theorem surface_commutator (R : ℝ) (hR : R ≠ 0) (X W : ℝ → ℝ → E) (u v p q m : E)
    (hX : dot (X 0 0) (X 0 0)=R^2) (hu : dot (X 0 0) u=0) (hv : dot (X 0 0) v=0)
    (hXu : HasDerivAt (fun s => X s 0) u 0) (hXv : HasDerivAt (fun t => X 0 t) v 0)
    (hWp : HasDerivAt (fun s => W s 0) p 0) (hWq : HasDerivAt (fun t => W 0 t) q 0)
    (hW : ∀ s t, dot (X s t) (W s t) = 0)
    (h₁ : HasDerivAt (fun s => deriv (fun t => W s t) 0) m 0)
    (h₂ : HasDerivAt (fun t => deriv (fun s => W s t) 0) m 0) :
    proj R (X 0 0) (deriv (fun s => proj R (X s 0) (deriv (fun t => W s t) 0)) 0) -
    proj R (X 0 0) (deriv (fun t => proj R (X 0 t) (deriv (fun s => W s t) 0)) 0) =
      (dot v (W 0 0)/R^2) • u - (dot u (W 0 0)/R^2) • v := by
  rw [(proj_hasDerivAt R hXu h₁).deriv, (proj_hasDerivAt R hXv h₂).deriv, hWp.deriv, hWq.deriv]
  exact sphere_curvature R hR (X 0 0) u v (W 0 0) p q m m hX hu hv
    (tangent_section_constraint (x := fun s => X s 0) (y := fun s => W s 0) hXu hWp (fun s => hW s 0))
    (tangent_section_constraint hXv hWq (hW 0)) rfl

def unit (i : Fin 8) : E := fun j => if j=i then 1 else 0
theorem dot_unit_right (x : E) (i : Fin 8) : dot x (unit i) = x i := by
  simp [dot, unit, mul_ite]
theorem dot_unit (i j : Fin 8) : dot (unit i) (unit j) = if j=i then 1 else 0 := by
  rw [dot_unit_right]; rfl

theorem dot_self_nonneg (x : E) : 0 ≤ dot x x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
theorem dot_self_pos (x : E) (hn : x ≠ 0) : 0 < dot x x := by
  by_contra! h
  apply hn; funext i; change x i = (0 : ℝ)
  have h₁ : x i * x i ≤ dot x x :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  nlinarith [mul_self_nonneg (x i)]

/-- Householder reflection across the hyperplane h⊥, implemented over ℝ. -/
def mirror (h y : E) : E := y - (2*dot h y / dot h h) • h

theorem mirror_inner (h : E) (hn : h ≠ 0) (a b : E) :
    dot (mirror h a) (mirror h b) = dot a b := by
  have hp := (dot_self_pos h hn).ne'
  simp only [mirror, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right]
  rw [dot_comm a h]
  field_simp; ring

theorem mirror_swap (x n : E) (hn : x ≠ n) (he : dot x x = dot n n) :
    mirror (n-x) n = x := by
  have hh : n-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have hc : 2*dot (n-x) n / dot (n-x) (n-x) = 1 := by
    apply (div_eq_iff (dot_self_pos _ hh).ne').2
    simp only [dot_sub_left, dot_sub_right, he, one_mul]
    rw [dot_comm n x]; ring
  rw [mirror, hc, one_smul]; abel

/-- A tangent orthonormal frame exists at every actual sphere point.
It is transported from the north pole by an explicit ambient reflection. -/
theorem exists_frame (R : ℝ) (x : E) (hx : dot x x = R^2) :
    ∃ e : I7 → E, (∀ i, dot x (e i)=0) ∧
      (∀ i j, dot (e i) (e j) = (delta7 i j : ℝ)) := by
  let north : E := R • unit (Fin.last 7)
  let b : I7 → E := fun i => unit i.castSucc
  have hnorm : dot north north = R^2 := by simp [north, dot_smul_left, dot_smul_right, dot_unit]; ring
  have horth (i : I7) : dot north (b i) = 0 := by
    change dot (R • unit (Fin.last 7)) (unit i.castSucc) = 0
    rw [dot_smul_left, dot_unit, ite_eq_right (Fin.castSucc_ne_last i), mul_zero]
  have hbase (i j : I7) : dot (b i) (b j) = (delta7 i j : ℝ) := by
    by_cases h : i=j <;> simp [b,dot_unit,delta7,h, Ne.symm]
  by_cases hn : x=north
  · exact ⟨b, hn ▸ horth, hbase⟩
  · let h := north-x
    have hn' : h ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
    have hs : mirror h north = x := mirror_swap x north hn (hx.trans hnorm.symm)
    refine ⟨fun i => mirror h (b i), ?_, ?_⟩
    · intro i; rw [← hs, mirror_inner h hn']; exact horth i
    · intro i j; rw [mirror_inner h hn']; exact hbase i j

/-- Explicit first jets of a projected constant tangent field W,
allowing a tensor evaluation without choosing arbitrary second jets. -/
def normalJet (R : ℝ) (x u w : E) : E := -(dot u w/R^2) • x

theorem normalJet_constraint (R : ℝ) (hR : R ≠ 0) (x u w : E) (hx : dot x x=R^2) :
    dot x (normalJet R x u w) = -dot u w := by
  rw [normalJet, dot_smul_right, hx]; field_simp

/-- Pointwise geometric check of the entire internal Riemann tensor at every
radius-R sphere point, rather than assuming that tensor to determine R. -/
theorem round_sphere_realizes_tensor (R : ℝ) (hR : R ≠ 0) (x : E) (hx : dot x x=R^2) :
    ∃ e : I7 → E, (∀ i, dot x (e i)=0) ∧
      (∀ i j, dot (e i) (e j) = (delta7 i j : ℝ)) ∧ ∀ i j k l,
      dot (e i) (curvatureJet R x (e k) (e l)
        (normalJet R x (e k) (e j)) (normalJet R x (e l) (e j)) 0 0) =
        sphereRiemann R i j k l := by
  obtain ⟨e, ht, ho⟩ := exists_frame R x hx
  refine ⟨e, ht, ho, fun i j k l => ?_⟩
  exact sphere_frame_riemann R hR x hx e ht ho i j k l _ _ 0 0
    (normalJet_constraint R hR x (e k) (e j) hx) (normalJet_constraint R hR x (e l) (e j) hx) rfl


/-- Trace the Riemann tensor of the embedded sphere's projection connection
itself in an orthonormal tangent frame (the formal parameter `st=ts` cancels). -/
def inducedFrameRicci (R : ℝ) (x : E) (e : I7 → E) (i j : I7) : ℝ :=
  ∑ k : I7, dot (e k) (curvatureJet R x (e k) (e j)
    (normalJet R x (e k) (e i)) (normalJet R x (e j) (e i)) 0 0)

theorem geometric_sphere_ricci (R : ℝ) (hR : R ≠ 0) (x : E) (hx : dot x x = R^2) :
    ∃ e : I7 → E, (∀ i, dot x (e i)=0) ∧
      (∀ i j, dot (e i) (e j) = (delta7 i j : ℝ)) ∧
      ∀ i j, inducedFrameRicci R x e i j = 6/R^2 * metric (.inr i) (.inr j) := by
  obtain ⟨e,ht,ho,hr⟩ := round_sphere_realizes_tensor R hR x hx
  refine ⟨e,ht,ho,fun i j => ?_⟩
  calc
    _ = sphereRicci R i j := by simp only [inducedFrameRicci, sphereRicci, hr]
    _ = _ := sphereRicci_eq R i j

/-- Both Ricci blocks of the explicit Freund--Rubin configuration are now
realized by local metric calculations: Lorentzian AdS and the standard
embedded round sphere, not an assumed internal Einstein coefficient. -/
theorem geometric_freund_rubin (L z : ℝ) (hL : 0<L) (hz : z ≠ 0)
    (x : E) (hx : dot x x=(2*L)^2) :
    (∀ i j, adsFrameRicci L z i j = fluxRicci (3/L) (.inl i) (.inl j)) ∧
    ∃ e : I7 → E, (∀ i, dot x (e i)=0) ∧
      (∀ i j, dot (e i) (e j) = (delta7 i j : ℝ)) ∧
      ∀ i j, inducedFrameRicci (2*L) x e i j = fluxRicci (3/L) (.inr i) (.inr j) := by
  obtain ⟨ha,hs⟩ := positive_solution L z hL hz
  obtain ⟨e,ht,ho,he⟩ := geometric_sphere_ricci (2*L) (by positivity) x hx
  exact ⟨ha,e,ht,ho,fun i j => (he i j).trans ((sphereRicci_eq (2*L) i j).symm.trans (hs i j))⟩

end AdS4CFT3.SphereGeometry
