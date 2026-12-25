import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Nonuniform split GNO monopole: the actual reduced BPS–Gauss system

Use the U(1)×U(2) active ansatz embedded in finite U(2)×U(2),
x=cos θ, f_a=(2π/k)|φ_a|², and gauge differences g_a,h_a of
arXiv:1007.4560, §3.1, eqs. (3.14)–(3.16). Fields are not monopole
harmonics in a uniform connection. Combining algebraic SUSY and both
CS constraints gives a four-function first-order system with no 1/x
singularity at the equator. We prove equivalence for C¹ profiles; no
global existence claim for arbitrary prescribed integral fluxes. -/
noncomputable section
namespace AdS4CFT3.D4FluxNonuniformMonopoleBPS
open Filter Topology Set
abbrev Channels:=Fin 2→ℝ→ℝ
def I:=Set.Ioo (-1:ℝ) 1
def j (i:Fin 2):Fin 2:=i.rev
@[simp] theorem jj (i:Fin 2):j (j i)=i:=Fin.rev_rev i
def w (x:ℝ):ℝ:=1-x^2
theorem pos {x:ℝ} (hx:x∈I):0<w x:=by
  obtain ⟨a,b⟩:=hx;unfold w;nlinarith [mul_pos (sub_pos.mpr b) (sub_pos.mpr a)]
def electric (f h:Channels):Channels:=fun i x=> -(x*f (j i) x+h i x+1/2)
def rhsF (f h:Channels) (i:Fin 2) (x:ℝ):ℝ:=2*f (j i) x*f i x-2*x*h i x*f i x/w x
def rhsH (f h:Channels) (i:Fin 2) (x:ℝ):ℝ:=2*electric f h (j i) x*f (j i) x
structure Raw (f g h:Channels):Prop where
  smooth:∀i x,x∈I→DifferentiableAt ℝ (f i) x
  contD:∀i x,x∈I→ContinuousAt (deriv (f i)) x
  algebraic:∀i x,x∈I→x*f (j i) x= -(g i x+h i x+1/2)
  gaussH:∀i x,x∈I→HasDerivAt (h i) (2*g (j i) x*f (j i) x) x
  gaussG:∀i x,x∈I→HasDerivAt (g i) (2*h (j i) x*f (j i) x/w x) x
structure Reduced (f h:Channels):Prop where
  df:∀i x,x∈I→HasDerivAt (f i) (rhsF f h i x) x
  dh:∀i x,x∈I→HasDerivAt (h i) (rhsH f h i x) x
theorem identified {f g h:Channels} (R:Raw f g h) (i:Fin 2) {x:ℝ} (px:x∈I):
    g i x=electric f h i x:=by unfold electric;linarith [R.algebraic i x px]
theorem regular_away {f g h:Channels} (R:Raw f g h) (i:Fin 2) {x:ℝ} (px:x∈I) (nz:x≠0):
    deriv (f i) x=rhsF f h i x := by
  have L:HasDerivAt (fun y=>y*f i y) (f i x+x*deriv (f i) x) x:=by
    apply ((hasDerivAt_id' x).fun_mul (R.smooth i x px).hasDerivAt).congr_deriv;ring
  have H:=((R.gaussG (j i) x px).add (R.gaussH (j i) x px)).add_const (1/2:ℝ)
  have ev:(fun y=>y*f i y)=ᶠ[𝓝 x](fun y=> -(g (j i) y+h (j i) y+1/2)):=by
    filter_upwards [isOpen_Ioo.mem_nhds px] with y hy
    simpa only [jj] using R.algebraic (j i) y hy
  have eq:=L.unique (H.neg.congr_of_eventuallyEq ev)
  simp only [jj] at eq
  rw [identified R i px] at eq
  have W: w x≠0:=(pos px).ne'
  field_simp [W] at eq
  unfold rhsF;field_simp [W]
  apply mul_left_cancel₀ nz
  unfold electric w at *;linear_combination eq
theorem all_latitudes {f g h:Channels} (R:Raw f g h) (i:Fin 2) {x:ℝ} (px:x∈I):
    deriv (f i) x=rhsF f h i x := by
  by_cases z:x=0
  · subst x
    have C:ContinuousAt (rhsF f h i) 0:=by
      have A:ContinuousAt (f i) 0:=(R.smooth i 0 px).continuousAt
      have B:ContinuousAt (f (j i)) 0:=(R.smooth (j i) 0 px).continuousAt
      have H:ContinuousAt (h i) 0:=(R.gaussH i 0 px).continuousAt
      unfold rhsF w;fun_prop (disch:=norm_num)
    have ev:deriv (f i)=ᶠ[𝓝[>] (0:ℝ)]rhsF f h i:=by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds px)] with y hy py
      exact regular_away R i py (ne_of_gt hy)
    exact tendsto_nhds_unique ((R.contD i 0 px).tendsto.mono_left nhdsWithin_le_nhds)
      ((C.tendsto.mono_left nhdsWithin_le_nhds).congr' ev.symm)
  · exact regular_away R i px z
theorem reduce {f g h:Channels} (R:Raw f g h):Reduced f h := by
  refine ⟨fun i x px=>(all_latitudes R i px) ▸ (R.smooth i x px).hasDerivAt,?_⟩
  intro i x px;unfold rhsH;rw [←identified R (j i) px];exact R.gaussH i x px
theorem reconstruct {f h:Channels} (S:Reduced f h):
    Raw f (electric f h) h := by
  have contF (i:Fin 2) (x:ℝ) (hx:x∈I):ContinuousAt (f i) x:=(S.df i x hx).continuousAt
  have contH (i:Fin 2) (x:ℝ) (hx:x∈I):ContinuousAt (h i) x:=(S.dh i x hx).continuousAt
  refine ⟨fun i x px=>(S.df i x px).differentiableAt,?_,?_,S.dh,?_⟩
  · intro i x px
    have eq:deriv (f i)=ᶠ[𝓝 x]rhsF f h i:=by
      filter_upwards [isOpen_Ioo.mem_nhds px] with y p;exact (S.df i y p).deriv
    have C:ContinuousAt (rhsF f h i) x:=by
      unfold rhsF w;fun_prop (disch:=first | exact contF _ _ px | exact contH _ _ px | exact (pos px).ne')
    exact C.congr_of_eventuallyEq eq
  · intro i x _;unfold electric;ring
  · intro i x px
    have T:=((((hasDerivAt_id' x).fun_mul (S.df (j i) x px)).fun_add (S.dh i x px)).add_const (1/2:ℝ)).neg
    apply T.congr_deriv
    unfold rhsH rhsF electric;rw [jj];field_simp [(pos px).ne'];unfold w;ring
end AdS4CFT3.D4FluxNonuniformMonopoleBPS
#print axioms AdS4CFT3.D4FluxNonuniformMonopoleBPS.reduce
#print axioms AdS4CFT3.D4FluxNonuniformMonopoleBPS.reconstruct
