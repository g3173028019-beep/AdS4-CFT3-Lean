import AdS4CFT3.S3StereographicPull
/-! # Global scalar potential for smooth, tangent-closed one-forms on S³
The actual north/south stereographic primitives differ by a constant because
their overlap is a punctured real three-space. The resulting potential has a
local smooth ambient representative at every sphere point, including the poles.
Thus this statement concerns the global sphere, not a punctured chart. -/
noncomputable section
namespace AdS4CFT3.OneLoop.SphereGauge
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.RadialGauge
open Set Filter Metric Module
open scoped Quaternion InnerProductSpace ContDiff Topology
private theorem miss_pole {p:H}(hp:‖p‖=1)(x:Plane p):inv p x≠p := by
  intro h; apply stereoInvFun_ne_north_pole hp x;exact Subtype.ext h
private theorem at_zero (p:H):inv p 0= -p := by
  simp [inv,stereoInvFunAux,←smul_assoc]
private theorem inv_injective {p:H}(hp:‖p‖=1):Function.Injective (inv p) := by
  intro x y h
  have hx:stereoToFun p (inv p x)=x:=stereo_right_inv hp x
  have hy:stereoToFun p (inv p y)=y:=stereo_right_inv hp y
  rw [←hx,←hy,h]
private theorem north_plane_rank:1<Module.rank ℝ (Plane (1:H)):=by
  have h:Module.finrank ℝ (ℝ ∙ (1:H))+Module.finrank ℝ (Plane (1:H))=4:=
    (ℝ ∙ (1:H)).finrank_add_finrank_orthogonal.trans Quaternion.finrank_eq_four
  rw [finrank_span_singleton (one_ne_zero : (1:H)≠0)] at h
  rw [←Module.finrank_eq_rank]
  exact_mod_cast (show 1<Module.finrank ℝ (Plane (1:H)) by omega)
def transition (A:Form H ℝ)(x:Plane (1:H)):ℝ:=
  potential 1 A (inv 1 x)-potential (-1) A (inv 1 x)
theorem charts_compatible {A:Form H ℝ}(hA:ContDiff ℝ ∞ A)(hc:ClosedOnSphere A):
    ∃c:ℝ,∀q:H,‖q‖=1→q≠1→q≠-1→potential 1 A q=potential (-1) A q+c := by
  let S:Set (Plane (1:H)):={0}ᶜ
  have hn:‖(1:H)‖=1:=norm_one
  have hm:‖(-1:H)‖=1:=by simp
  have hpc:=isPathConnected_compl_singleton_of_one_lt_rank north_plane_rank (0:Plane (1:H))
  obtain ⟨x₀,hx₀⟩:=hpc.nonempty
  refine ⟨transition A x₀,?_⟩
  have hm' {x:Plane (1:H)}(hx:x∈S):inv 1 x≠-1:=by
    intro he;exact hx (inv_injective hn (he.trans (at_zero _).symm))
  have hd {x:Plane (1:H)} {p:H}(hp:‖p‖=1)(hne:inv 1 x≠p) :
      DifferentiableAt ℝ (potential p A ∘ inv 1) x:=
    ((potential_smooth hA hp (inv_unit hn x) hne).differentiableAt (by simp)).comp x ((inv_smooth 1).differentiable (by simp) _)
  have hz:S.EqOn (fderiv ℝ (transition A)) 0:=by
    intro x hx;change fderiv ℝ ((potential 1 A ∘ inv 1)-(potential (-1) A ∘ inv 1)) x=0
    rw [fderiv_sub (hd hn (miss_pole hn x)) (hd hm (hm' hx)),
      chart_on_family hA hc hn ((inv_smooth 1).differentiable (by simp) _) (inv_unit hn) (miss_pole hn x),
      chart_on_family hA hc hm ((inv_smooth 1).differentiable (by simp) _) (inv_unit hn) (hm' hx),sub_self]
  have hdiff:DifferentiableOn ℝ (transition A) S:=by intro x hx;exact ((hd hn (miss_pole hn x)).sub (hd hm (hm' hx))).differentiableWithinAt
  intro q hq hq1 hq2
  let x:=stereoToFun (1:H) q
  have hx:inv 1 x=q:=congrArg Subtype.val (stereo_left_inv hn (x:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩) hq1)
  have hx':x∈S:=by intro hx0;apply hq2;rw [←hx,show x=0 from hx0,at_zero]
  have htrans:=isOpen_compl_singleton.is_const_of_fderiv_eq_zero hpc.isConnected.isPreconnected hdiff hz hx' hx₀
  change potential 1 A (inv 1 x)-potential (-1) A (inv 1 x)=_ at htrans
  rw [hx] at htrans;linarith
/-- Piecewise global potential. Its ambient values off the sphere are immaterial.
At either pole a full spherical neighborhood uses the *other* smooth chart. -/
def glued (A:Form H ℝ)(c:ℝ)(q:H):ℝ:= by classical exact if q=1 then potential (-1) A q+c else potential 1 A q
theorem global_primitive {A:Form H ℝ}(hA:ContDiff ℝ ∞ A)(hc:ClosedOnSphere A):
    ∃P:H→ℝ,∀q:H,‖q‖=1→∃p:H→ℝ,ContDiffAt ℝ ∞ p q ∧
      (∀ᶠ y in 𝓝 q,‖y‖=1 → P y=p y) ∧
      ∀{X:Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (g:X→H)(x:X),
        DifferentiableAt ℝ g x→(∀w,‖g w‖=1)→g x=q→fderiv ℝ (p ∘ g) x=(A q).comp (fderiv ℝ g x) := by
  obtain ⟨c,he⟩:=charts_compatible hA hc;refine ⟨glued A c,?_⟩
  intro q hq
  by_cases h:q=1
  · have hn:q≠-1:=by
      intro he;have hh:=congrArg (fun z:H=>z.re) (h.symm.trans he);norm_num at hh
    have hm:‖(-1:H)‖=1:=by simp
    refine ⟨fun y=>potential (-1) A y+c,(potential_smooth hA hm hq hn).add contDiffAt_const,?_,?_⟩
    · filter_upwards [isOpen_compl_singleton.mem_nhds (show q∈({-1}ᶜ:Set H) from hn)] with y hy hu
      by_cases hy':y=1
      · simp [glued,hy']
      · simpa [glued,hy'] using he y hu hy' hy
    · intro X _ _ g x hg hu hx
      have hpg:=((potential_smooth hA hm (hu x) (hx ▸ hn)).differentiableAt (by simp)).comp x hg
      have hd:=hpg.hasFDerivAt.add_const c
      change HasFDerivAt ((fun y=>potential (-1) A y+c) ∘ g) _ x at hd
      rw [hd.fderiv,chart_on_family hA hc hm hg hu (hx ▸ hn),hx]
  · refine ⟨potential 1 A,potential_smooth hA norm_one hq h,?_,?_⟩
    · filter_upwards [isOpen_compl_singleton.mem_nhds (show q∈({1}ᶜ:Set H) from h)] with y hy _
      simp [glued,show y≠1 from hy]
    · intro X _ _ g x hg hu hx
      simpa only [hx] using chart_on_family hA hc norm_one hg hu (hx ▸ h)
#print axioms charts_compatible
#print axioms global_primitive
end AdS4CFT3.OneLoop.SphereGauge
