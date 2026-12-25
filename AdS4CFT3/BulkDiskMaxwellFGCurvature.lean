import AdS4CFT3.BulkDiskMaxwellRankOneSlicing

/-!
# Radial Einstein equation for timelike, spacelike and null current data

Use the standard flat-slice Gauss–Codazzi equations in proper radial
coordinates: Ricᵘᵤ=−(tr K)′−tr(K²), Ricⁱⱼ=−K′ⁱⱼ−(tr K)Kⁱⱼ.
The induced signature is Lorentzian and the radial normal spacelike.
Here K is the independently derived exact metric shape operator, not
a trial curvature. The common λ=εzⁿ variable implements
∂ᵤ=−(n/L)λ∂λ. The normalizable traceless n=3 mode is homogeneous
graviton data; the n=4 response is sourced by the Maxwell current.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.BulkDiskModular.Maxwell.FGSlice

def tangentRic (L n : ℝ) (T F : ℝ→ℝ) (x : ℝ) := n/L*(x*deriv F x)-T x*F x
def t2 (s : ℝ) (k p : ℝ→ℝ) (x : ℝ) := 3*(k x)^2+2*s*(k x)*(p x)+s^2*(p x)^2
def radialRic (L n s a b x : ℝ) := n/L*(x*deriv (trK L n s a b) x)-
  t2 s (kI L n a) (kP L n s a b) x+3/L^2
def tangI (L n s a b x : ℝ) := tangentRic L n (trK L n s a b) (kI L n a) x+3/L^2
def tangP (L n s a b x : ℝ) := tangentRic L n (trK L n s a b) (kP L n s a b) x

theorem weighted_slope {f : ℝ→ℝ} {v : ℝ} (C : ContDiffAt ℝ 2 f 0) (H : HasDerivAt f v 0) :
    HasDerivAt (fun x:ℝ=>x*deriv f x) v 0 := by
  have D : ContDiffAt ℝ 1 (deriv f) 0 := C.derivWithin (by norm_num)
  apply ((hasDerivAt_id' (0:ℝ)).fun_mul (D.differentiableAt (by norm_num)).hasDerivAt).congr_deriv
  simp [H.deriv]

theorem tangential_variation {T F : ℝ→ℝ} {A B : ℝ} (L n : ℝ)
    (C : ContDiffAt ℝ 2 F 0) (f : HasDerivAt F A 0) (t : HasDerivAt T B 0) :
    HasDerivAt (tangentRic L n T F) (n/L*A-(B*F 0+T 0*A)) 0 := by
  apply (((weighted_slope C f).const_mul (n/L)).fun_sub (t.fun_mul f)).congr_deriv; ring

theorem trace_square (j : Mode) (u v : ℝ) :
    (∑i:Fin 3,∑k:Fin 3,matrix j u v i k*matrix j u v k i)=
      3*u^2+2*fluxSquare j*u*v+(fluxSquare j)^2*v^2 := by
  simp_rw [matrix_product]; rw [trace]; ring

theorem normal_and_tangent {L : ℝ} (LP : 0<L) (n s a b : ℝ) :
    HasDerivAt (radialRic L n s a b) (n*(2-n)/(2*L^2)*(3*a+s*b)) 0 ∧
    HasDerivAt (tangI L n s a b) ((n*(3-n)*a+n*(3*a+s*b))/(2*L^2)) 0 ∧
    HasDerivAt (tangP L n s a b) (n*(3-n)*b/(2*L^2)) 0 := by
  obtain ⟨D,E⟩:=shape_jets L n s a b
  obtain ⟨C,H⟩:=shape_smooth L n s a b
  have T : HasDerivAt (trK L n s a b) (3*(-(n/(2*L))*a)+s*(-(n/(2*L))*b)) 0 :=
    (D.const_mul 3).fun_add (E.const_mul s)
  have TC : ContDiffAt ℝ 2 (trK L n s a b) 0 := (contDiffAt_const.mul C).add (contDiffAt_const.mul H)
  have U:=(((D.fun_pow 2).const_mul 3).fun_add ((D.const_mul (2*s)).fun_mul E)).fun_add ((E.fun_pow 2).const_mul (s^2))
  constructor
  · apply ((((weighted_slope TC T).const_mul (n/L)).fun_sub U).add_const (3/L^2)).congr_deriv
    simp [kI,kP]; field_simp [LP.ne'] <;> ring
  constructor
  · apply ((tangential_variation L n C D T).add_const (3/L^2)).congr_deriv
    simp [trK,kI,kP]; field_simp [LP.ne'] <;> ring
  · apply (tangential_variation L n H E T).congr_deriv
    simp [trK,kI,kP]; field_simp [LP.ne'] <;> ring

def coupling (L G g2 : ℝ) := π*G/(g2*L^2)

theorem charge_curvature {L g2 : ℝ} (LP : 0<L) (g : 0<g2) (G s : ℝ) :
    let c:=coupling L G g2
    HasDerivAt (radialRic L 4 s (c*s) (-4*c)) (8*π*G*s/(2*g2*L^4)) 0 ∧
    HasDerivAt (tangI L 4 s (c*s) (-4*c)) (-8*π*G*s/(2*g2*L^4)) 0 ∧
    HasDerivAt (tangP L 4 s (c*s) (-4*c)) (8*π*G/(g2*L^4)) 0 := by
  let c:=coupling L G g2
  obtain ⟨A,B,D⟩:=normal_and_tangent LP 4 s (c*s) (-4*c)
  dsimp only
  constructor
  · apply A.congr_deriv; dsimp [c,coupling]; field_simp [LP.ne',g.ne'] <;> ring
  constructor
  · apply B.congr_deriv; dsimp [c,coupling]; field_simp [LP.ne',g.ne'] <;> ring
  · apply D.congr_deriv; dsimp [c,coupling]; field_simp [LP.ne',g.ne'] <;> ring

theorem free_traceless {L : ℝ} (LP : 0<L) {s a b : ℝ} (free : 3*a+s*b=0) :
    deriv (radialRic L 3 s a b) 0=0 ∧ deriv (tangI L 3 s a b) 0=0 ∧ deriv (tangP L 3 s a b) 0=0 := by
  obtain ⟨A,B,C⟩:=normal_and_tangent LP 3 s a b
  rw [A.deriv,B.deriv,C.deriv,free]; norm_num

#print axioms charge_curvature
#print axioms free_traceless
end AdS4CFT3.BulkDiskModular.Maxwell.FGSlice
