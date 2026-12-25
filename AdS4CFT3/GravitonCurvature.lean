import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Diagonal shear polarization from the coordinate Ricci tensor

Use (z,y₁,y₂,r) with all coefficients independent of y₁,y₂ and
g=diag(a,u,v,a). No radial wave equation is inserted into the Christoffel
or curvature definitions. A physical TT wave perturbs u=a(1+εh),
v=a(1−εh) and has momentum only along r. The curvature calculation below
keeps the nonlinear inverse-metric contributions before differentiating.
-/
noncomputable section
namespace AdS4CFT3.Graviton
open Real Filter
open scoped Topology

abbrev I := Fin 4

/-- Value and ordinary coordinate derivatives on the two-dimensional
    (z,r) chart, in derivative-outermost order. -/
structure Grid where
  v : ℝ
  z : ℝ
  r : ℝ
  zz : ℝ
  zr : ℝ
  rz : ℝ
  rr : ℝ

def d (p : Grid) (i : I) : ℝ := if i=0 then p.z else if i=3 then p.r else 0
def dd (p : Grid) (a b : I) : ℝ :=
  if a=0 then (if b=0 then p.zz else if b=3 then p.zr else 0)
  else if a=3 then (if b=0 then p.rz else if b=3 then p.rr else 0) else 0

def rows (a u v : Grid) (i : I) : Grid := if i=1 then u else if i=2 then v else a

/-- Twice the lowered Christoffel component of a diagonal metric. -/
def num (g : I→Grid) (i j k : I) : ℝ :=
  (if i=k then d (g i) j else 0)+(if i=j then d (g i) k else 0)-
   (if j=k then d (g j) i else 0)

def dnum (g : I→Grid) (l i j k : I) : ℝ :=
  (if i=k then dd (g i) l j else 0)+(if i=j then dd (g i) l k else 0)-
   (if j=k then dd (g j) l i else 0)

/-- Γⁱⱼₖ from the diagonal inverse matrix. -/
def gamma (g : I→Grid) (i j k : I) : ℝ := num g i j k/(2*(g i).v)

/-- Quotient-rule derivative of Γ with no curvature shortcut. -/
def dGamma (g : I→Grid) (l i j k : I) : ℝ :=
  (dnum g l i j k*(2*(g i).v)-num g i j k*(2*d (g i) l))/(2*(g i).v)^2

/-- Actual index contractions ∂Γ−∂Γ+ΓΓ−ΓΓ. -/
def ricci (g : I→Grid) (j k : I) : ℝ :=
  (∑ i, (dGamma g i i j k-dGamma g k i j i)) +
    ∑ i, ∑ m, (gamma g i i m*gamma g m j k - gamma g i k m*gamma g m j i)

/-- Exact nonlinear Ricci component, prior to specializing to AdS or
    linearizing. The y₁ and y₂ derivative blocks are genuinely contracted. -/
theorem ricci11 (a u v : Grid) (ha : a.v≠0) (hu : u.v≠0) (hv : v.v≠0) :
    ricci (rows a u v) 1 1 =
      -(u.zz+u.rr)/(2*a.v) +
      ((u.z^2/u.v-u.z*v.z/v.v)+(u.r^2/u.v-u.r*v.r/v.v))/(4*a.v) := by
  norm_num [ricci,Fin.sum_univ_four,gamma,dGamma,num,dnum,rows,d,dd]
  field_simp [ha,hu,hv]
  ring

/-! A grid field is certified on z>0 by derivative functions, rather than
presuming arbitrary numbers are coordinate jets. -/
structure Field where
  jet : ℝ→ℝ→Grid
  firstZ : ∀ z r, 0<z → HasDerivAt (fun t => (jet t r).v) (jet z r).z z
  firstR : ∀ z r, 0<z → HasDerivAt (fun t => (jet z t).v) (jet z r).r r
  zz : ∀ z r, 0<z → HasDerivAt (fun t => (jet t r).z) (jet z r).zz z
  zr : ∀ z r, 0<z → HasDerivAt (fun t => (jet t r).r) (jet z r).zr z
  rz : ∀ z r, 0<z → HasDerivAt (fun t => (jet z t).z) (jet z r).rz r
  rr : ∀ z r, 0<z → HasDerivAt (fun t => (jet z t).r) (jet z r).rr r

def eval (g : I→Field) (z r : ℝ) (i : I) : Grid := (g i).jet z r

/-- Standard Cartesian coordinate derivatives on functions of z and r only. -/
def coordD (i : I) (F : ℝ→ℝ→ℝ) (z r : ℝ) :=
  if i=0 then deriv (fun t => F t r) z else if i=3 then deriv (fun t => F z t) r else 0

lemma num_has_z (g : I→Field) {z r : ℝ} (hz : 0<z) (i j k : I) :
    HasDerivAt (fun t => num (eval g t r) i j k) (dnum (eval g z r) 0 i j k) z := by
  have D (m n : I) : HasDerivAt (fun t => d (eval g t r m) n) (dd (eval g z r m) 0 n) z := by
    by_cases h : n=0
    · subst n; simpa [d,dd,eval] using (g m).zz z r hz
    · by_cases h' : n=3
      · subst n; simpa [d,dd,eval] using (g m).zr z r hz
      · simpa [d,dd,h,h'] using hasDerivAt_const z (0:ℝ)
  unfold num dnum
  split_ifs <;> apply HasDerivAt.fun_sub <;> first
    | apply HasDerivAt.fun_add <;> first | exact D _ _ | apply hasDerivAt_const
    | exact D _ _
    | apply hasDerivAt_const

lemma num_has_r (g : I→Field) {z r : ℝ} (hz : 0<z) (i j k : I) :
    HasDerivAt (fun t => num (eval g z t) i j k) (dnum (eval g z r) 3 i j k) r := by
  have D (m n : I) : HasDerivAt (fun t => d (eval g z t m) n) (dd (eval g z r m) 3 n) r := by
    by_cases h : n=0
    · subst n; simpa [d,dd,eval] using (g m).rz z r hz
    · by_cases h' : n=3
      · subst n; simpa [d,dd,eval] using (g m).rr z r hz
      · simpa [d,dd,h,h'] using hasDerivAt_const r (0:ℝ)
  unfold num dnum
  split_ifs <;> apply HasDerivAt.fun_sub <;> first
    | apply HasDerivAt.fun_add <;> first | exact D _ _ | apply hasDerivAt_const
    | exact D _ _
    | apply hasDerivAt_const

lemma coordD_gamma (g : I→Field) {z r : ℝ} (hz : 0<z) (i j k l : I)
    (hg : ((g i).jet z r).v ≠ 0) :
    coordD l (fun s t => gamma (eval g s t) i j k) z r = dGamma (eval g z r) l i j k := by
  by_cases hl : l=0
  · subst l
    have hd := (num_has_z g (r:=r) hz i j k).fun_div (((g i).firstZ z r hz).const_mul 2) (by simpa using hg)
    simpa [coordD,gamma,dGamma,d,eval] using hd.deriv
  · by_cases hl' : l=3
    · subst l
      have hd := (num_has_r g (r:=r) hz i j k).fun_div (((g i).firstR z r hz).const_mul 2) (by simpa using hg)
      simpa [coordD,gamma,dGamma,d,eval] using hd.deriv
    · simp [coordD,dGamma,dnum,d,dd,hl,hl']

/-- The finite jet contraction equals the Ricci formula with actual Cartesian
    derivatives of the coordinate Christoffel functions. -/
theorem ricci_from_actual_derivatives (g : I→Field) {z r : ℝ} (hz : 0<z) (hg : ∀i, ((g i).jet z r).v≠0)
    (j k : I) :
    ricci (eval g z r) j k =
      (∑ i, (coordD i (fun t s => gamma (eval g t s) i j k) z r -
        coordD k (fun t s => gamma (eval g t s) i j i) z r)) +
      ∑ i, ∑ m, (gamma (eval g z r) i i m*gamma (eval g z r) m j k-
        gamma (eval g z r) i k m*gamma (eval g z r) m j i) := by
  simp only [coordD_gamma g hz _ _ _ _ (hg _),ricci]


def Grid.aff (a b : Grid) (e : ℝ) : Grid :=
 ⟨a.v+e*b.v,a.z+e*b.z,a.r+e*b.r,a.zz+e*b.zz,a.zr+e*b.zr,a.rz+e*b.rz,a.rr+e*b.rr⟩

def Field.aff (a b : Field) (e : ℝ) : Field where
 jet z r := (a.jet z r).aff (b.jet z r) e
 firstZ z r hz := (a.firstZ z r hz).fun_add ((b.firstZ z r hz).const_mul e)
 firstR z r hz := (a.firstR z r hz).fun_add ((b.firstR z r hz).const_mul e)
 zz z r hz := (a.zz z r hz).fun_add ((b.zz z r hz).const_mul e)
 zr z r hz := (a.zr z r hz).fun_add ((b.zr z r hz).const_mul e)
 rz z r hz := (a.rz z r hz).fun_add ((b.rz z r hz).const_mul e)
 rr z r hz := (a.rr z r hz).fun_add ((b.rr z r hz).const_mul e)

def Grid.prod (a b : Grid) : Grid :=
 ⟨a.v*b.v,a.z*b.v+a.v*b.z,a.r*b.v+a.v*b.r,
   (a.zz*b.v+a.z*b.z)+(a.z*b.z+a.v*b.zz),
   (a.zr*b.v+a.r*b.z)+(a.z*b.r+a.v*b.zr),
   (a.rz*b.v+a.z*b.r)+(a.r*b.z+a.v*b.rz),
   (a.rr*b.v+a.r*b.r)+(a.r*b.r+a.v*b.rr)⟩

def Field.prod (a b : Field) : Field where
 jet z r := (a.jet z r).prod (b.jet z r)
 firstZ z r hz := (a.firstZ z r hz).fun_mul (b.firstZ z r hz)
 firstR z r hz := (a.firstR z r hz).fun_mul (b.firstR z r hz)
 zz z r hz := ((a.zz z r hz).fun_mul (b.firstZ z r hz)).fun_add ((a.firstZ z r hz).fun_mul (b.zz z r hz))
 zr z r hz := ((a.zr z r hz).fun_mul (b.firstZ z r hz)).fun_add ((a.firstZ z r hz).fun_mul (b.zr z r hz))
 rz z r hz := ((a.rz z r hz).fun_mul (b.firstR z r hz)).fun_add ((a.firstR z r hz).fun_mul (b.rz z r hz))
 rr z r hz := ((a.rr z r hz).fun_mul (b.firstR z r hz)).fun_add ((a.firstR z r hz).fun_mul (b.rr z r hz))

def warp (z : ℝ) : Grid := ⟨1/z^2,-2/z^3,0,6/z^4,0,0,0⟩

def ads : Field where
 jet z _ := warp z
 firstZ z _ hz := by
   apply ((hasDerivAt_const z (1:ℝ)).fun_div ((hasDerivAt_id' z).fun_pow 2) (by positivity)).congr_deriv
   dsimp [warp]; field_simp [hz.ne']; ring
 firstR z r _ := hasDerivAt_const r (1/z^2)
 zz z _ hz := by
   apply ((hasDerivAt_const z (-2:ℝ)).fun_div ((hasDerivAt_id' z).fun_pow 3) (by positivity)).congr_deriv
   dsimp [warp]; field_simp [hz.ne']; ring
 zr z _ _ := hasDerivAt_const z 0
 rz z r _ := hasDerivAt_const r (-2/z^3)
 rr _ r _ := hasDerivAt_const r 0

def perturbed (h : Field) (e : ℝ) (i : I) : Field :=
  if i=1 then ads.aff (ads.prod h) e else if i=2 then ads.aff (ads.prod h) (-e) else ads

lemma perturbed_eval (h : Field) (e z r : ℝ) :
    eval (perturbed h e) z r =
      rows (warp z) ((warp z).aff ((warp z).prod (h.jet z r)) e)
        ((warp z).aff ((warp z).prod (h.jet z r)) (-e)) := by
  funext i; unfold eval perturbed rows; split_ifs <;> rfl

lemma cross_has {A : ℝ} (ha : A≠0) (B p q : ℝ) :
    HasDerivAt (fun e : ℝ => (p+e*q)^2/(A+e*B) - (p+e*q)*(p+(-e)*q)/(A+(-e)*B))
      (2*p*q/A-2*p^2*B/A^2) 0 := by
  have lin (x y : ℝ) : HasDerivAt (fun e : ℝ => x+e*y) y 0 := by
    simpa using (hasDerivAt_const (0:ℝ) x).fun_add ((hasDerivAt_id' 0).mul_const y)
  have neg (x y : ℝ) : HasDerivAt (fun e : ℝ => x+(-e)*y) (-y) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) x).fun_add ((hasDerivAt_id' 0).neg.mul_const y)
  apply (((lin p q).fun_pow 2).fun_div (lin A B) (by simpa using ha)).fun_sub
    (((lin p q).fun_mul (neg p q)).fun_div (neg A B) (by simpa using ha)) |>.congr_deriv
  simp; field_simp [ha]; ring

/-- First variation of the complete coordinate Ricci component in an arbitrary
    antisymmetric pair of diagonal warp perturbations, without any AdS assumption. -/
lemma ricci_variation (a b : Grid) (ha : a.v≠0) :
    HasDerivAt (fun e => ricci (rows a (a.aff b e) (a.aff b (-e))) 1 1)
      (-(b.zz+b.rr)/(2*a.v)+
        ((2*a.z*b.z/a.v-2*a.z^2*b.v/a.v^2)+(2*a.r*b.r/a.v-2*a.r^2*b.v/a.v^2))/(4*a.v)) 0 := by
  have lin (x y : ℝ) : HasDerivAt (fun e : ℝ => x+e*y) y 0 := by
    simpa using (hasDerivAt_const (0:ℝ) x).fun_add ((hasDerivAt_id' 0).mul_const y)
  have he := ((((lin a.zz b.zz).fun_add (lin a.rr b.rr)).neg.div_const (2*a.v))).fun_add
    (((cross_has ha b.v a.z b.z).fun_add (cross_has ha b.v a.r b.r)).div_const (4*a.v))
  apply he.congr_of_eventuallyEq
  have hp : ∀ᶠ e : ℝ in 𝓝 0, a.v+e*b.v≠0 :=
    (lin a.v b.v).continuousAt.eventually_ne (by simpa using ha)
  have hm : ∀ᶠ e : ℝ in 𝓝 0, a.v+(-e)*b.v≠0 := by
    have h : Continuous (fun e : ℝ => a.v+(-e)*b.v) := by fun_prop
    exact h.continuousAt.eventually_ne (by simpa using ha)
  filter_upwards [hp,hm] with e hp hm
  exact ricci11 _ _ _ ha hp hm

/-- The trace-reversed Einstein equation is Ric+3g=0 at radius one. -/
def einstein (g : I→Grid) (i j : I) : ℝ := ricci g i j + (if i=j then 3*(g i).v else 0)

/-- The TT spin-two operator is derived, not substituted: the z⁻² h terms
    from the exact Ricci variation cancel the variation of 3g₁₁. -/
theorem tt_linearized (h : Field) {z : ℝ} (hz : 0<z) (r : ℝ) :
    HasDerivAt (fun e => einstein (eval (perturbed h e) z r) 1 1)
      ((h.jet z r).z/z-((h.jet z r).zz+(h.jet z r).rr)/2) 0 := by
  let a := warp z
  let b := a.prod (h.jet z r)
  have h1 := ricci_variation a b (show a.v≠0 by dsimp [a,warp]; positivity)
  have h2 : HasDerivAt (fun e : ℝ => 3*(a.v+e*b.v)) (3*b.v) 0 := by
    simpa using ((hasDerivAt_const (0:ℝ) a.v).fun_add ((hasDerivAt_id' 0).mul_const b.v)).const_mul 3
  simp_rw [perturbed_eval]
  apply (h1.fun_add h2).congr_deriv
  dsimp [a,b,warp,Grid.prod]
  field_simp [hz.ne']
  ring


/-- Exchange of transverse directions is an exact index identity, not an
    assumption of equality of the two polarized field equations. -/
lemma ricci22_swap (a u v : Grid) :
    ricci (rows a u v) 2 2=ricci (rows a v u) 1 1 := by
  norm_num [ricci,Fin.sum_univ_four,gamma,dGamma,num,dnum,rows,d,dd]
  ring

set_option maxHeartbeats 1200000 in
lemma base_swap (a u v : Grid) {i j : I} (hi : i=0 ∨ i=3) (hj : j=0 ∨ j=3) :
    ricci (rows a u v) i j=ricci (rows a v u) i j := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    norm_num [ricci,Fin.sum_univ_four,gamma,dGamma,num,dnum,rows,d,dd] <;> ring

set_option maxHeartbeats 1200000 in
lemma fiber_offdiag (a u v : Grid) (i j : I) (hne : i≠j)
    (hf : i=1 ∨ i=2 ∨ j=1 ∨ j=2) : ricci (rows a u v) i j=0 := by
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | exact False.elim (by simpa using hf)
    | norm_num [ricci,Fin.sum_univ_four,gamma,dGamma,num,dnum,rows,d,dd]

/-- An algebraic check used only for the parity argument: the exact Ricci
    components vary differentiably in every small perturbation of
    nondegenerate diagonal entries. -/
lemma perturb_differentiable (a b : Grid) (ha : a.v≠0) (i j : I) :
    DifferentiableAt ℝ (fun e => einstein (rows a (a.aff b e) (a.aff b (-e))) i j) 0 := by
  let G := fun e => rows a (a.aff b e) (a.aff b (-e))
  have nh (i : I) : (G 0 i).v≠0 := by dsimp [G,rows]; split_ifs <;> simpa [Grid.aff] using ha
  have hval (i : I) : DifferentiableAt ℝ (fun e => (G e i).v) 0 := by
    dsimp [G,rows]; split_ifs <;> (try dsimp [Grid.aff]) <;> fun_prop
  have hd (i j : I) : DifferentiableAt ℝ (fun e => d (G e i) j) 0 := by
    dsimp [d,G,rows]; split_ifs <;> (try dsimp [Grid.aff]) <;> fun_prop
  have hdd (i j k : I) : DifferentiableAt ℝ (fun e => dd (G e i) j k) 0 := by
    dsimp [dd,G,rows]; split_ifs <;> (try dsimp [Grid.aff]) <;> fun_prop
  have hn (i j k : I) : DifferentiableAt ℝ (fun e => num (G e) i j k) 0 := by
    unfold num; split_ifs <;> fun_prop (disch:=first | exact hd _ _ | assumption)
  have hdn (l i j k : I) : DifferentiableAt ℝ (fun e => dnum (G e) l i j k) 0 := by
    unfold dnum; split_ifs <;> fun_prop (disch:=first | exact hdd _ _ _ | assumption)
  have hga (i j k : I) : DifferentiableAt ℝ (fun e => gamma (G e) i j k) 0 :=
    (hn i j k).div ((hval i).const_mul (2:ℝ)) (by simpa using nh i)
  have hdg (l i j k : I) : DifferentiableAt ℝ (fun e => dGamma (G e) l i j k) 0 := by
    have hp : DifferentiableAt ℝ (fun e : ℝ => (2*(G e i).v)^2) 0 := ((hval i).const_mul (2:ℝ)).fun_pow 2
    exact (((hdn l i j k).mul ((hval i).const_mul (2:ℝ))).sub ((hn i j k).mul ((hd i l).const_mul (2:ℝ)))).div hp
      (pow_ne_zero 2 (mul_ne_zero (by norm_num) (nh i)))
  change DifferentiableAt ℝ (fun e => einstein (G e) i j) 0
  apply DifferentiableAt.add
  · unfold ricci
    apply DifferentiableAt.add
    · apply DifferentiableAt.fun_sum; intro k _; exact (hdg k k i j).sub (hdg j k i k)
    · apply DifferentiableAt.fun_sum; intro k _; apply DifferentiableAt.fun_sum; intro m _
      exact ((hga k k m).mul (hga m i j)).sub ((hga k j m).mul (hga m i k))
  · split_ifs
    · exact (hval i).const_mul _
    · exact differentiableAt_const _

lemma even_deriv_zero {F : ℝ→ℝ} (h : DifferentiableAt ℝ F 0) (hs : ∀e, F (-e)=F e) :
    HasDerivAt F 0 0 := by
  have hc := h.hasDerivAt.comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have hh : HasDerivAt F (-deriv F 0) 0 := by simpa [Function.comp_def,hs] using hc
  have he := h.hasDerivAt.unique hh
  exact h.hasDerivAt.congr_deriv (by linarith)

/-- Every component of the first variation. The two diagonal transverse
    equations are opposite; all constrained/mixed components vanish, proved
    by the unchanged base-index parity and exact fiber-index contractions. -/
theorem tt_full_linearized (h : Field) {z : ℝ} (hz : 0<z) (r : ℝ) (i j : I) :
    let W := (h.jet z r).z/z-((h.jet z r).zz+(h.jet z r).rr)/2
    HasDerivAt (fun e => einstein (eval (perturbed h e) z r) i j)
      (if i=1 ∧ j=1 then W else if i=2 ∧ j=2 then -W else 0) 0 := by
  let a := warp z
  let b := a.prod (h.jet z r)
  dsimp only
  by_cases h11 : i=1 ∧ j=1
  · rcases h11 with ⟨rfl,rfl⟩; simpa using tt_linearized h hz r
  by_cases h22 : i=2 ∧ j=2
  · rcases h22 with ⟨rfl,rfl⟩
    have hh (e : ℝ) :
        einstein (eval (perturbed h e) z r) 2 2 = einstein (eval (perturbed h (-e)) z r) 1 1 := by
      simp only [perturbed_eval,einstein,neg_neg,ricci22_swap]
      rfl
    have hc := (tt_linearized h hz r).comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
    simpa [Function.comp_def,hh] using hc
  simp only [h11,h22,ite_false,perturbed_eval]
  by_cases hbase : (i=0 ∨ i=3) ∧ (j=0 ∨ j=3)
  · apply even_deriv_zero (perturb_differentiable a b (by dsimp [a,warp]; positivity) i j)
    intro e
    simp only [neg_neg,einstein,base_swap a (a.aff b (-e)) (a.aff b e) hbase.1 hbase.2]
    congr 1
    rcases hbase.1 with rfl|rfl <;> norm_num [rows]
  · have classify : ∀i j:I, ¬(i=1 ∧ j=1) → ¬(i=2 ∧ j=2) →
        ¬((i=0 ∨ i=3) ∧ (j=0 ∨ j=3)) → (i=1 ∨ i=2 ∨ j=1 ∨ j=2) ∧ i≠j := by decide
    obtain ⟨hf,hne⟩ := classify i j h11 h22 hbase
    have he (e : ℝ) : einstein (rows a (a.aff b e) (a.aff b (-e))) i j = 0 := by
      simp [einstein,hne,fiber_offdiag _ _ _ i j hne hf]
    change HasDerivAt (fun e => einstein (rows a (a.aff b e) (a.aff b (-e))) i j) 0 0
    simp_rw [he]
    exact hasDerivAt_const _ _

end AdS4CFT3.Graviton
