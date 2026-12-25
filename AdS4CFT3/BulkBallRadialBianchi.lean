import AdS4CFT3.BulkBallBoostedEinstein

/-!
# Radial Bianchi propagation of the AdS₄ residual

For the Poincaré background, direct contraction of both connection
terms gives the exact divergence of a linearized lower-index residual.
Once boundary-tangential components vanish, E_zμ/z² is constant
along z. The boundary momentum Ward coefficient sets this constant
to zero. Only then does E_zz/z become constant; the trace Ward
coefficient sets it to zero. Without the UV information the two
radial integration modes are real and must not be silently discarded.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.BulkBallGravity

def sgn4 (i : Fin 4) : ℝ := if i=0 then -1 else 1
def kr4 (i j : Fin 4) : ℝ := if i=j then 1 else 0
def adsGamma (z : ℝ) (k i j : Fin 4) :=
  (-kr4 k i*kr4 j 3-kr4 k j*kr4 i 3+kr4 k 3*sgn4 i*kr4 i j)/z
abbrev Jet4 := Fin 4→Tensor
def divLower (L z : ℝ) (E : Tensor) (D : Jet4) (j : Fin 4) :=
  z^2/L^2*∑i:Fin 4,sgn4 i*(D i i j-
    ∑k:Fin 4,(adsGamma z k i i*E k j+adsGamma z k i j*E i k))

theorem explicit_bianchi (L z : ℝ) (E : Tensor) (S : symmetric E) (D : Jet4) (j : Fin 4) :
    divLower L z E D j=z^2/L^2*(-D 0 0 j+D 1 1 j+D 2 2 j+D 3 3 j-
      2*E 3 j/z+(if j=3 then (-E 0 0+E 1 1+E 2 2+E 3 3)/z else 0)) := by
  fin_cases j <;> norm_num [divLower,adsGamma,sgn4,kr4,Fin.sum_univ_succ] <;>
    first | rw [S 0 3]; ring | rw [S 1 3]; ring | rw [S 2 3]; ring | ring
  all_goals exact Or.inl True.intro

abbrev Residual := Four→Tensor
def tensorD (E : Residual) (p : Four) (i j k : Fin 4) :=
  deriv (fun s=>E (Function.update p i s) j k) (p i)
def rayAt (p : Four) (z : ℝ) := Function.update p 3 z
def TransverseZero (E : Residual) := ∀p:Four,0<p 3→∀i j : Fin 3,E p i.castSucc j.castSucc=0
def MixedZero (E : Residual) := ∀p:Four,0<p 3→∀j : Fin 3,E p 3 j.castSucc=0
def divergenceFree (L : ℝ) (E : Residual) := ∀p:Four,0<p 3→∀j,divLower L (p 3) (E p) (tensorD E p) j=0
def radialRegular (E : Residual) := ∀p:Four,0<p 3→∀j,DifferentiableAt ℝ (fun s=>E (rayAt p s) 3 j) (p 3)

theorem not_rad (i:Fin 3) : i.castSucc≠(3:Fin 4) := by fin_cases i <;> decide

theorem tangent_derivative_zero {E : Residual} (T : TransverseZero E) {p : Four} (Z : 0<p 3)
    (i j k : Fin 3) : tensorD E p i.castSucc j.castSucc k.castSucc=0 := by
  have H : (fun s=>E (Function.update p i.castSucc s) j.castSucc k.castSucc)=fun _:ℝ=>0 := by
    funext s; apply T; simp [Function.update_of_ne (not_rad i).symm,Z]
  simp [tensorD,H]

theorem tangent_implies_mixed_ode {L : ℝ} (lp : 0<L) {E : Residual} (S : ∀p,symmetric (E p))
    (T : TransverseZero E) (D : divergenceFree L E) {p : Four} (Z : 0<p 3) (j : Fin 3) :
    p 3*tensorD E p 3 3 j.castSucc=2*E p 3 j.castSucc := by
  have B:=D p Z j.castSucc
  rw [explicit_bianchi _ _ _ (S p),if_neg (not_rad j)] at B
  have J:=tangent_derivative_zero T Z
  have J0 : tensorD E p 0 0 j.castSucc=0 := J 0 0 j
  have J1 : tensorD E p 1 1 j.castSucc=0 := J 1 1 j
  have J2 : tensorD E p 2 2 j.castSucc=0 := J 2 2 j
  rw [J0,J1,J2] at B
  have nz : (p 3)^2/L^2≠0 := by positivity
  have O:=(mul_eq_zero.mp B).resolve_left nz
  field_simp [Z.ne'] at O; linarith only [O]

theorem radial_const {f : ℝ→ℝ} {n : ℕ} (F : ∀z,0<z→DifferentiableAt ℝ f z)
    (O : ∀z,0<z→z*deriv f z=(n+1:ℕ)*f z) :
    ∃c:ℝ,∀z,0<z→f z/z^(n+1)=c := by
  let q:=fun z=>f z/z^(n+1)
  have h (z : ℝ) (Z : z∈Ioi (0:ℝ)) : HasDerivAt q 0 z := by
    apply ((F z Z).hasDerivAt.fun_div ((hasDerivAt_id' z).fun_pow (n+1)) (pow_ne_zero _ (ne_of_gt Z))).congr_deriv
    apply div_eq_zero_iff.mpr; left
    have A:=O z Z
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one,pow_succ] at A ⊢
    linear_combination z^n*A
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun z Z=>(h z Z).differentiableAt.differentiableWithinAt) (fun z Z=>(h z Z).deriv)

theorem uv_removes_mode {f : ℝ→ℝ} {n : ℕ} (F : ∀z,0<z→DifferentiableAt ℝ f z)
    (O : ∀z,0<z→z*deriv f z=(n+1:ℕ)*f z)
    (uv : Tendsto (fun z=>f z/z^(n+1)) (𝓝[>] 0) (𝓝 0)) (z : ℝ) (Z : 0<z) : f z=0 := by
  obtain ⟨c,C⟩:=radial_const F O
  have E : ∀ᶠ x:ℝ in 𝓝[>] 0,0<x := self_mem_nhdsWithin
  have J : Tendsto (fun z=>f z/z^(n+1)) (𝓝[>] 0) (𝓝 c) :=
    tendsto_const_nhds.congr' (E.mono (fun x hx=>(C x hx).symm))
  have h:=tendsto_nhds_unique uv J
  have Q:=C z Z; rw [←h] at Q; exact (div_eq_zero_iff.mp Q).resolve_right (pow_ne_zero _ Z.ne')

theorem ray_reg {E : Residual} (C : radialRegular E) (p : Four) (j : Fin 4) {z : ℝ} (Z : 0<z) :
    DifferentiableAt ℝ (fun s=>E (rayAt p s) 3 j) z := by
  have P : 0<rayAt p z 3 := by simpa [rayAt] using Z
  simpa [rayAt,Function.update_idem] using C (rayAt p z) P j

theorem ray_jet (E : Residual) (p : Four) (z : ℝ) (j : Fin 4) :
    tensorD E (rayAt p z) 3 3 j=deriv (fun s=>E (rayAt p s) 3 j) z := by
  simp [tensorD,rayAt,Function.update_idem]

def MomentumWardUV (E : Residual) := ∀p:Four,∀j:Fin 3,Tendsto
  (fun z=>E (rayAt p z) 3 j.castSucc/z^2) (𝓝[>] 0) (𝓝 0)
def TraceWardUV (E : Residual) := ∀p:Four,Tendsto
  (fun z=>E (rayAt p z) 3 3/z) (𝓝[>] 0) (𝓝 0)

theorem mixed_from_ward {L : ℝ} (lp : 0<L) {E : Residual} (S : ∀p,symmetric (E p))
    (C : radialRegular E) (T : TransverseZero E) (D : divergenceFree L E) (W : MomentumWardUV E) :
    MixedZero E := by
  intro p Z j
  have O (z : ℝ) (h : 0<z) := tangent_implies_mixed_ode lp S T D (p:=rayAt p z)
    (by simpa [rayAt] using h) j
  have F (z : ℝ) (h : 0<z) : z*deriv (fun s=>E (rayAt p s) 3 j.castSucc) z=((1+1:ℕ):ℝ)*E (rayAt p z) 3 j.castSucc := by
    have hh:=O z h; rw [ray_jet] at hh; simpa [rayAt] using hh
  have v:=uv_removes_mode (n:=1) (fun z h=>ray_reg C p j.castSucc h) F (W p j) (p 3) Z
  simpa [rayAt] using v

theorem normal_after_mixed {L : ℝ} (lp : 0<L) {E : Residual} (S : ∀p,symmetric (E p))
    (T : TransverseZero E) (M : MixedZero E) (D : divergenceFree L E) {p : Four} (Z : 0<p 3) :
    p 3*tensorD E p 3 3 3=E p 3 3 := by
  have M' (i : Fin 3) : tensorD E p i.castSucc i.castSucc 3=0 := by
    have Q : (fun s=>E (Function.update p i.castSucc s) i.castSucc 3)=fun _:ℝ=>0 := by
      funext s; rw [S _ i.castSucc 3]; apply M
      simp [Function.update_of_ne (not_rad i).symm,Z]
    simp [tensorD,Q]
  have B:=D p Z 3
  have M0 : tensorD E p 0 0 3=0 := M' 0
  have M1 : tensorD E p 1 1 3=0 := M' 1
  have M2 : tensorD E p 2 2 3=0 := M' 2
  have T0 : E p 0 0=0 := T p Z 0 0
  have T1 : E p 1 1=0 := T p Z 1 1
  have T2 : E p 2 2=0 := T p Z 2 2
  rw [explicit_bianchi _ _ _ (S p),if_pos rfl,M0,M1,M2,T0,T1,T2] at B
  have nz : (p 3)^2/L^2≠0 := by positivity
  have O:=(mul_eq_zero.mp B).resolve_left nz
  field_simp [Z.ne'] at O; linarith only [O]

theorem all_components_from_slices {L : ℝ} (lp : 0<L) {E : Residual} (S : ∀p,symmetric (E p))
    (C : radialRegular E) (D : divergenceFree L E) (W : MomentumWardUV E) (V : TraceWardUV E)
    (disks : ∀p:Four,0<p 3→∀k:Fin 6,spatialProbe L (p 3) (E p) k=0)
    (p : Four) (Z : 0<p 3) (i j : Fin 4) : E p i j=0 := by
  have T : TransverseZero E := fun p h=>tangent_vanish lp h (S p) (disks p h)
  have M:=mixed_from_ward lp S C T D W
  have O (z : ℝ) (h : 0<z) := normal_after_mixed lp S T M D (p:=rayAt p z) (by simpa [rayAt] using h)
  have F (z : ℝ) (h : 0<z) : z*deriv (fun s=>E (rayAt p s) 3 3) z=((0+1:ℕ):ℝ)*E (rayAt p z) 3 3 := by
    have hh:=O z h; rw [ray_jet] at hh; simpa [rayAt] using hh
  have last:=uv_removes_mode (n:=0) (fun z h=>ray_reg C p 3 h) F (by simpa using V p) (p 3) Z
  have N : E p 3 3=0 := by simpa [rayAt] using last
  have M' (k:Fin 3) : E p k.castSucc 3=0 := (S p _ _).trans (M p Z k)
  fin_cases i <;> fin_cases j <;>
    first | exact T p Z 0 0 | exact T p Z 0 1 | exact T p Z 0 2 | exact T p Z 1 0 |
      exact T p Z 1 1 | exact T p Z 1 2 | exact T p Z 2 0 | exact T p Z 2 1 | exact T p Z 2 2 |
      exact M p Z 0 | exact M p Z 1 | exact M p Z 2 | exact M' 0 | exact M' 1 | exact M' 2 | exact N

#print axioms all_components_from_slices
end AdS4CFT3.BulkBallGravity
