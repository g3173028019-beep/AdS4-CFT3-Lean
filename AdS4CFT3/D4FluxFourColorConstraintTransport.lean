import AdS4CFT3.D4FluxFourColorRadialPropagation
import Mathlib.Analysis.ODE.ExistUnique

/-! # One constrained latitude suffices on the entire open sphere

The four weighted constraints obey a finite-dimensional homogeneous
linear ODE even along a nonlinear radial solution. Its coefficients
are continuous on each compact interior subinterval. Grönwall
uniqueness extends vanishing at one latitude to every other interior
latitude: the algebraic SUSY equations do not have to be reimposed
at each step of a radial integration. Vanishing scalar tiles are
permitted; no division by f, x, or a flux difference is needed. -/
noncomputable section
namespace AdS4CFT3.D4FluxFourColorConstraintTransport
open Set
open D4FluxFourColorAxialCurrents (C Tile)
open D4FluxFourColorGaussOccupations (Profile MatrixProfile)
open D4FluxFourColorBPSConstraint (other constrain)
open D4FluxFourColorRadialPropagation (Evolution rate weighted weighted_propagation)
open D4FluxNonuniformMonopoleBPS (I w pos)
abbrev Idx:=C×C
abbrev Vec:=Idx→ℝ
def key (p q:Idx):Vec→L[ℝ]Vec:=(ContinuousLinearMap.single ℝ (fun _:Idx=>ℝ) p).comp (ContinuousLinearMap.proj q)
def op (a b:Vec):Vec→L[ℝ]Vec:=∑p:Idx,(a p•key p p+
    b p•(key p (p.1,other p.2)-key p (other p.1,p.2)))
theorem act (a b y:Vec) (i j:C):op a b y (i,j)=
    a (i,j)*y (i,j)+b (i,j)*(y (i,other j)-y (other i,j)) := by
  classical
  have ev (F:Idx→Vec→L[ℝ]Vec) (S:Finset Idx):(∑p∈S,F p) y (i,j)=∑p∈S,F p y (i,j):=by
    induction S using Finset.induction_on with
    | empty=>simp
    | insert z S h ih=>rw [Finset.sum_insert h,Finset.sum_insert h];change _ + (∑p∈S,F p) y (i,j)=_;rw [ih];rfl
  rw [op,ev,Finset.sum_eq_single (i,j)]
  · change a (i,j)*key (i,j) (i,j) y (i,j)+b (i,j)*(key (i,j) (i,other j) y (i,j)-key (i,j) (other i,j) y (i,j))=_
    simp [key]
  · intro k _ h
    have vanish (l:Idx):key k l y (i,j)=0:=Pi.single_eq_of_ne h.symm _
    change a k*key k k y (i,j)+b k*(key k _ y (i,j)-key k _ y (i,j))=0
    simp [vanish]
  · simp
theorem continuous_op {S:Set ℝ} {a b:ℝ→Vec} (A:∀i,ContinuousOn (fun x=>a x i) S)
    (B:∀i,ContinuousOn (fun x=>b x i) S):
    ContinuousOn (fun t=>op (a t) (b t)) S := by
  unfold op;apply continuousOn_finsetSum;intro i _
  exact ((A i).smul continuousOn_const).add ((B i).smul continuousOn_const)
theorem linear_zero {A:ℝ→Vec→L[ℝ]Vec} {q:ℝ→Vec} (cont:ContinuousOn A I)
    (solution:∀t,t∈I→HasDerivAt q (A t (q t)) t) {t₀:ℝ} (initial:t₀∈I) (z:q t₀=0):
    ∀t,t∈I→q t=0 := by
  intro t ht
  let a:=(min t t₀-1)/2
  let b:=(max t t₀+1)/2
  have p:=initial.1;have p':=initial.2;have r:=ht.1;have r':=ht.2
  change (-1:ℝ)<t₀ at p;change t₀<(1:ℝ) at p';change (-1:ℝ)<t at r;change t<(1:ℝ) at r'
  have posA:(-1:ℝ)<a:=by dsimp [a];rw [lt_div_iff₀ (by norm_num)];have v:=lt_min r p;linarith
  have negB:b<(1:ℝ):=by dsimp [b];rw [div_lt_iff₀ (by norm_num)];have v:=max_lt r' p';linarith
  have init:t₀∈Ioo a b:=by constructor <;>dsimp [a,b] <;>linarith [min_le_right t t₀,le_max_right t t₀]
  have fin:t∈Icc a b:=by constructor <;>dsimp [a,b] <;>linarith [min_le_left t t₀,le_max_left t t₀]
  have sub:Icc a b ⊆ I:=fun _ h=>⟨lt_of_lt_of_le posA h.1,lt_of_le_of_lt h.2 negB⟩
  obtain ⟨K,bound⟩:=isCompact_Icc.exists_bound_of_continuousOn (cont.mono sub)
  have k0:0≤K:=(norm_nonneg _).trans (bound _ fin)
  let K':NNReal:=⟨K,k0⟩
  have uq:=ODE_solution_unique_of_mem_Icc (v:=fun t x=>A t x) (s:=fun _=>Set.univ) (K:=K')
      (fun t h=>(ContinuousLinearMap.lipschitzWith_of_opNorm_le (bound t (Ioo_subset_Icc_self h))).lipschitzOnWith) init
      (fun x hx=>(solution x (sub hx)).continuousAt.continuousWithinAt)
      (fun x hx=>solution x (sub (Ioo_subset_Icc_self hx))) (fun _ _=>Set.mem_univ _)
      (g:=fun _:ℝ=>(0:Vec)) continuousOn_const (fun x _=>by simpa using hasDerivAt_const x (0:Vec))
      (fun _ _=>Set.mem_univ _) z
  exact uq fin
theorem full_sphere {g G h H:Profile} {ω m:Tile ℝ} {f:MatrixProfile}
    (E:Evolution g G h H ω m f I) {x:ℝ} (hx:x∈I)
    (initial:∀i j,weighted g G h H ω m f i j x=0):
    ∀t,t∈I→∀i j,f i j t*constrain g G h H ω m f i j t=0 := by
  let q:ℝ→Vec:=fun t p=>weighted g G h H ω m f p.1 p.2 t
  let A:ℝ→Vec:=fun t p=>rate g G ω f p.1 p.2 t
  let B:ℝ→Vec:=fun t p=>2*f p.1 p.2 t/w t
  have cf (i j:C):ContinuousOn (f i j) I:=fun x px=>(E.scalar i j x px).continuousAt.continuousWithinAt
  have cg (i:C):ContinuousOn (g i) I:=fun x px=>(E.gL i x px).continuousAt.continuousWithinAt
  have cG (j:C):ContinuousOn (G j) I:=fun x px=>(E.gR j x px).continuousAt.continuousWithinAt
  have nz:∀x∈I,1-x^2≠0:=fun x hx=>(pos hx).ne'
  have cA (p:Idx):ContinuousOn (fun t=>A t p) I:=by
    dsimp [A,rate,D4FluxFourColorBPSConstraint.energy,D4FluxFourColorGaussOccupations.temporal,
      D4FluxFourColorGaussOccupations.diff,D4FluxFourColorRadialPropagation.V,D4FluxFourColorBPSConstraint.imbalance,w]
    fun_prop (disch:=first | exact cf _ _ | exact cg _ | exact cG _ | exact nz)
  have cB (p:Idx):ContinuousOn (fun t=>B t p) I:=by
    dsimp [B,w];fun_prop (disch:=first | exact cf _ _ | exact nz)
  have ode (t:ℝ) (tI:t∈I):HasDerivAt q (op (A t) (B t) (q t)) t:=by
    apply hasDerivAt_pi.mpr;rintro ⟨i,j⟩;rw [act];exact weighted_propagation E i j tI tI
  have res:=linear_zero (continuous_op cA cB) ode hx (funext fun p=>initial p.1 p.2)
  intro t ht i j;exact congrFun (res t ht) (i,j)
end AdS4CFT3.D4FluxFourColorConstraintTransport
#print axioms AdS4CFT3.D4FluxFourColorConstraintTransport.full_sphere
