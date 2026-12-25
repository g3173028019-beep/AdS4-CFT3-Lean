import AdS4CFT3.CFT
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Euclidean AdS₄ bulk-to-boundary scalar solves the KG equation in position space

In unit radius let S=(z²+|x−y|²)/z. For any C² profile on the positive
axis, the actual-coordinate derivatives give □Φ(S)=S²Φ''(S)+4SΦ'(S).
Apply this to Φ(S)=S^(-Δ) to get the eigenvalue Δ(Δ−3) at every bulk point
z>0, even x=y. The conclusion concerns a free field on the fixed metric; it
does not assert interacting GKPW or normalize the source distribution.
-/
namespace AdS4CFT3.CFT.Position

open Filter
open scoped Topology

noncomputable section

/-- Radius-one Laplace–Beltrami operator in four actual Poincaré coordinates.
    All derivatives below are ordinary Lean real derivatives, not formal jets. -/
def laplacian (F : ℝ → ℝ → ℝ → ℝ → ℝ) (z a b c : ℝ) : ℝ :=
  z ^ 2 * (deriv (deriv (fun t => F t a b c)) z +
    deriv (deriv (fun t => F z t b c)) a +
    deriv (deriv (fun t => F z a t c)) b +
    deriv (deriv (fun t => F z a b t)) c) -
    2*z * deriv (fun t => F t a b c) z

def sectionValue (z a b c : ℝ) := z + (a^2+b^2+c^2)/z

theorem sectionValue_pos {z : ℝ} (hz : 0<z) (a b c : ℝ) : 0 < sectionValue z a b c := by
  unfold sectionValue
  positivity

private theorem scalarChain {Φ Φ₁ Φ₂ u u₁ : ℝ → ℝ} {t u₂ : ℝ}
    (hΦ : ∀ s, 0<s → HasDerivAt Φ (Φ₁ s) s)
    (hdΦ : ∀ s, 0<s → HasDerivAt Φ₁ (Φ₂ s) s)
    (hu : ∀ᶠ q in 𝓝 t, HasDerivAt u (u₁ q) q)
    (hu₂ : HasDerivAt u₁ u₂ t) (hpos : 0 < u t) :
    deriv (fun q => Φ (u q)) t = Φ₁ (u t)*u₁ t ∧
    deriv (deriv (fun q => Φ (u q))) t = Φ₂ (u t)*(u₁ t)^2 + Φ₁ (u t)*u₂ := by
  have hut := hu.self_of_nhds
  have epos : ∀ᶠ q in 𝓝 t, 0<u q := hut.continuousAt.eventually (Ioi_mem_nhds hpos)
  have he : deriv (fun q => Φ (u q)) =ᶠ[𝓝 t] fun q => Φ₁ (u q)*u₁ q := by
    filter_upwards [hu,epos] with q hq hp
    exact ((hΦ _ hp).comp q hq).deriv
  refine ⟨he.self_of_nhds,?_⟩
  have h := ((((hdΦ _ hpos).comp t hut).mul hu₂).congr_of_eventuallyEq he).deriv
  convert h using 1; simp only [Function.comp_apply]; ring

private def vertical (s t : ℝ) := t + s/t
private def verticalD (s t : ℝ) := 1 - s/t^2
private def horizontal (z s t : ℝ) := z + (t^2+s)/z
private def horizontalD (z t : ℝ) := 2*t/z

private theorem vertical_has (s : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (vertical s) (verticalD s t) t := by
  have h := (hasDerivAt_id t).add ((hasDerivAt_const t s).fun_div (hasDerivAt_id t) ht.ne')
  convert h using 1
  · rfl
  · dsimp [verticalD]; ring

private theorem verticalD_has (s : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (verticalD s) (2*s/t^3) t := by
  have hd := (hasDerivAt_id t).pow 2
  have h := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_const t s).fun_div hd (pow_ne_zero _ ht.ne'))
  convert h using 1
  · rfl
  · dsimp; field_simp; ring

private theorem horizontal_has (z s t : ℝ) :
    HasDerivAt (horizontal z s) (horizontalD z t) t := by
  have h := (hasDerivAt_const t z).add ((((hasDerivAt_id t).pow 2).add_const s).div_const z)
  convert h using 1
  · rfl
  · dsimp [horizontalD]; ring

private theorem horizontalD_has (z t : ℝ) :
    HasDerivAt (horizontalD z) (2/z) t := by
  change HasDerivAt (fun v : ℝ => 2*v/z) _ t
  convert ((hasDerivAt_id t).const_mul (2:ℝ)).div_const z using 1 <;> first | rfl | ring

/-- Exact dimensional reduction on profiles of an actual ambient bulk/null
    pairing; all four derivatives on the left are coordinate derivatives. -/
theorem laplacian_profile (Φ Φ₁ Φ₂ : ℝ → ℝ)
    (hΦ : ∀ s, 0<s → HasDerivAt Φ (Φ₁ s) s)
    (hdΦ : ∀ s, 0<s → HasDerivAt Φ₁ (Φ₂ s) s)
    {z : ℝ} (hz : 0<z) (a b c : ℝ) :
    laplacian (fun t x y w => Φ (sectionValue t x y w)) z a b c =
      (sectionValue z a b c)^2 * Φ₂ (sectionValue z a b c)
        + 4*(sectionValue z a b c)*Φ₁ (sectionValue z a b c) := by
  let R := a^2+b^2+c^2
  let S := sectionValue z a b c
  have hs : 0 < S := sectionValue_pos hz a b c
  have epz : ∀ᶠ t in 𝓝 z, 0<t := Ioi_mem_nhds hz
  have hz' := scalarChain (u:=vertical R) (u₁:=verticalD R) hΦ hdΦ
    (epz.mono (fun t ht => vertical_has R ht)) (verticalD_has R hz) hs
  have hxS : horizontal z (b^2+c^2) a = S := by dsimp [S,horizontal,sectionValue]; ring
  have hyS : horizontal z (a^2+c^2) b = S := by dsimp [S,horizontal,sectionValue]; ring
  have hwS : horizontal z (a^2+b^2) c = S := by dsimp [S,horizontal,sectionValue]; ring
  have horiz (s v : ℝ) (hev : horizontal z s v = S) :
      deriv (deriv (fun t => Φ (horizontal z s t))) v =
        Φ₂ S*(horizontalD z v)^2 + Φ₁ S*(2/z) := by
    have hp : 0<horizontal z s v := hev.symm ▸ hs
    simpa only [hev] using (scalarChain (u:=horizontal z s) (u₁:=horizontalD z) hΦ hdΦ
      (Eventually.of_forall (horizontal_has z s)) (horizontalD_has z v) hp).2
  have hx (t : ℝ) : sectionValue z t b c = horizontal z (b^2+c^2) t := by
    dsimp [sectionValue,horizontal]; ring
  have hy (t : ℝ) : sectionValue z a t c = horizontal z (a^2+c^2) t := by
    dsimp [sectionValue,horizontal]; ring
  have hw (t : ℝ) : sectionValue z a b t = horizontal z (a^2+b^2) t := by
    dsimp [sectionValue,horizontal]; ring
  have hv (t : ℝ) : sectionValue t a b c = vertical R t := rfl
  unfold laplacian
  simp only [hv,hz'.1,hz'.2,hx,hy,hw,horiz _ _ hxS,horiz _ _ hyS,horiz _ _ hwS]
  change z^2*(Φ₂ S*(verticalD R z)^2+Φ₁ S*(2*R/z^3)+
    (Φ₂ S*(horizontalD z a)^2+Φ₁ S*(2/z))+
    (Φ₂ S*(horizontalD z b)^2+Φ₁ S*(2/z))+
    (Φ₂ S*(horizontalD z c)^2+Φ₁ S*(2/z)))-2*z*(Φ₁ S*verticalD R z) =
      S^2*Φ₂ S+4*S*Φ₁ S
  have h1 : z^2*((verticalD R z)^2 + (horizontalD z a)^2+
      (horizontalD z b)^2+(horizontalD z c)^2) = S^2 := by
    dsimp [S,R,sectionValue,verticalD,horizontalD]
    field_simp; ring
  have h2 : z^2*(2*R/z^3+2/z+2/z+2/z)-2*z*verticalD R z = 4*S := by
    dsimp [S,R,sectionValue,verticalD]
    field_simp; ring
  rw [← h1, ← h2]
  ring

/-- Position-space solution in translated real coordinates; `ambient_kernel_KG`
    below identifies this with the actual bulk/null-pairing kernel. -/
theorem power_profile_KG (dim : ℝ) {z : ℝ} (hz : 0<z) (a b c : ℝ) :
    laplacian (fun t x y w => (sectionValue t x y w)^(-dim)) z a b c =
      dim*(dim-3)*(sectionValue z a b c)^(-dim) := by
  let p := -dim
  let S := sectionValue z a b c
  have hs : 0<S := sectionValue_pos hz a b c
  have h1 : ∀ s : ℝ, 0<s → HasDerivAt (fun v => v^p) (p*s^(p-1)) s :=
    fun s h => Real.hasDerivAt_rpow_const (Or.inl h.ne')
  have h2 : ∀ s : ℝ, 0<s → HasDerivAt (fun v => p*v^(p-1)) (p*((p-1)*s^((p-1)-1))) s :=
    fun s h => (Real.hasDerivAt_rpow_const (p:=p-1) (Or.inl h.ne')).const_mul p
  rw [laplacian_profile _ _ _ h1 h2 hz a b c]
  change S^2*(p*((p-1)*S^((p-1)-1)))+4*S*(p*S^(p-1)) = dim*(dim-3)*S^p
  rw [Real.rpow_sub hs (p-1) 1,Real.rpow_sub hs p 1,Real.rpow_one]
  dsimp [p]
  field_simp
  ring

/-- Cartesian displacement from a boundary source, in Mathlib Euclidean space. -/
def displacement (a b c : ℝ) : E3 := WithLp.toLp 2 ![a,b,c]

theorem displacement_dist_sq (y : E3) (a b c : ℝ) :
    dist (displacement a b c + y) y ^ 2 = a^2+b^2+c^2 := by
  rw [dist_eq_norm,add_sub_cancel_right,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp [displacement]

/-- Identification with the concrete generic-Δ bulk-to-boundary kernel, without
    any hypothesis about its derivatives or its field equation. -/
theorem ambient_scalar_eq (dim : ℝ) (source : E3) {z : ℝ} (hz : 0<z) (a b c : ℝ) :
    scalarBulkKernel dim z (displacement a b c + source) source =
      (sectionValue z a b c)^(-dim) := by
  rw [scalarBulkKernel,bulkLift_pair_boundary hz,displacement_dist_sq,
    Real.rpow_def_of_pos (sectionValue_pos hz a b c)]
  have h : (a^2+b^2+c^2+z^2)/z = sectionValue z a b c := by
    unfold sectionValue
    field_simp; ring
  rw [h]
  congr 1; ring

private theorem laplacian_local {F G : ℝ→ℝ→ℝ→ℝ→ℝ}
    (heq : ∀ z, 0<z → ∀ a b c, F z a b c = G z a b c)
    {z : ℝ} (hz : 0<z) (a b c : ℝ) : laplacian F z a b c = laplacian G z a b c := by
  have e : (fun t => F t a b c) =ᶠ[𝓝 z] (fun t => G t a b c) := by
    filter_upwards [show ∀ᶠ t in 𝓝 z, 0<t from Ioi_mem_nhds hz] with t ht
    exact heq _ ht _ _ _
  have e₁ : (fun t => F z t b c) = fun t => G z t b c := funext (fun t => heq z hz t b c)
  have e₂ : (fun t => F z a t c) = fun t => G z a t c := funext (fun t => heq z hz a t c)
  have e₃ : (fun t => F z a b t) = fun t => G z a b t := funext (fun t => heq z hz a b t)
  rw [laplacian,laplacian,e.deriv.deriv_eq,e₁,e₂,e₃,e.deriv_eq]

/-- The actual real-space scalar kernel, at any boundary source y, any real
    weight Δ and every positive bulk height, solves the four-dimensional KG
    equation. The eigenvalue is m² L²=Δ(Δ−3), with no radial-mode restriction. -/
theorem ambient_kernel_KG (dim : ℝ) (y : E3) {z : ℝ} (hz : 0 < z) (a b c : ℝ) :
    laplacian (fun t i j k => scalarBulkKernel dim t (displacement i j k + y) y) z a b c =
    dim*(dim-3)*scalarBulkKernel dim z (displacement a b c+y) y := by
  rw [laplacian_local (fun t ht i j k => ambient_scalar_eq dim y ht i j k) hz a b c,
    power_profile_KG dim hz,ambient_scalar_eq dim y hz]

end
end AdS4CFT3.CFT.Position
