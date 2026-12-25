import AdS4CFT3.D4FluxAnyRankPencilOperators

/-! # Independence at fixed bare determinant weight, for arbitrary U(n)

At A=1 the first binary coefficient is 1 and the remaining ones
are the elementary symmetric generators. The fundamental theorem
of symmetric polynomials therefore recovers the dehomogenized
operator polynomial. Homogeneity recovers the lost coefficient
away from its zero plane, and regularity extends across that plane.
No conjecture about the chiral quantum ring or diagonalizability of
a generic complex matrix is needed. -/
noncomputable section
namespace AdS4CFT3.D4FluxAnyRankPencilIndependence
open Matrix Complex MvPolynomial
open D4FluxTwoFlavorColorLaw (val)
open D4FluxAnyRankPencilOperators (Coords coefficients lift lift_eval elementary)
open D4FluxHolomorphicColorExtension (principal regular)
def dehom (n:ℕ):Coords n→ₐ[ℂ]MvPolynomial (Fin n) ℂ:=MvPolynomial.aeval (Fin.cases 1 MvPolynomial.X)
def basics {n:ℕ} (x:Fin n→ℂ) (i:Fin n):ℂ:=MvPolynomial.eval x (esymm (Fin n) ℂ (i.val+1))
theorem base_coeffs {n:ℕ} (x:Fin n→ℂ):coefficients 1 (diagonal x)=Fin.cases 1 (basics x) := by
  funext i;refine Fin.cases ?_ (fun j=>?_) i
  · rw [elementary];simp
  · exact elementary x _
theorem dehom_eval {n:ℕ} (Q:Coords n) (z:Fin n→ℂ):
    eval z (dehom n Q)=eval (Fin.cases 1 z) Q := by
  change eval z (eval₂Hom C (Fin.cases 1 X) Q)=_
  rw [map_eval₂Hom];congr 2
  · ext;simp
  · funext i;refine Fin.cases ?_ (fun j=>?_) i <;>simp
theorem symmetric_eval {n:ℕ} (P:MvPolynomial (Fin n) ℂ) (z:Fin n→ℂ):
    eval z ((esymmAlgHom (Fin n) ℂ n P).val)=eval (basics z) P := by
  rw [esymmAlgHom_apply]
  change eval z (eval₂Hom C _ P)=_
  rw [map_eval₂Hom];congr 2
  · ext;simp
theorem dehom_zero {n:ℕ} {Q:Coords n} (H:lift n Q=0):dehom n Q=0 := by
  apply esymmAlgHom_injective (R:=ℂ) (σ:=Fin n) (by simp : n≤Fintype.card (Fin n))
  rw [map_zero];apply Subtype.ext;apply MvPolynomial.funext;intro z
  change eval z ((esymmAlgHom (Fin n) ℂ n _).val)=eval z 0
  rw [symmetric_eval,dehom_eval,←base_coeffs,←lift_eval,H];simp [val]
theorem homogeneous_dehom {n p:ℕ} {Q:Coords n} (hom:Q.IsHomogeneous p) (zero:dehom n Q=0):Q=0 := by
  have chart (z:Fin n→ℂ):eval (Fin.cases 1 z) Q=0:=by rw [←dehom_eval,zero,map_zero]
  have openChart (v:Fin (n+1)→ℂ) (nz:v 0≠0):eval v Q=0:=by
    let x (j:Fin n):ℂ:=v j.succ/v 0
    have reconstruction:v=(fun i=>v 0*(Fin.cases (1:ℂ) x i)):=by
      funext i;refine Fin.cases ?_ (fun j=>?_) i
      · simp
      · simp [x];field_simp [nz]
    calc eval v Q=eval (fun i=>v 0*(Fin.cases (1:ℂ) x i)) Q:=congrArg (fun w=>eval w Q) reconstruction
         _=v 0^p*eval (Fin.cases 1 x) Q:=hom.eval_smul _ _
         _=0:=by rw [chart,mul_zero]
  apply MvPolynomial.funext;intro v;rw [map_zero]
  exact principal (f:=fun v=>eval v Q) ⟨Q,fun _=>rfl⟩ (D4FluxHolomorphicColorExtension.const 0)
    (D4FluxHolomorphicColorExtension.coord 0) ⟨fun _=>1,one_ne_zero⟩ openChart v
theorem kernel {n p:ℕ} {Q:Coords n} (hom:Q.IsHomogeneous p) (H:lift n Q=0):Q=0:=
  homogeneous_dehom hom (dehom_zero H)
end AdS4CFT3.D4FluxAnyRankPencilIndependence
#print axioms AdS4CFT3.D4FluxAnyRankPencilIndependence.kernel
