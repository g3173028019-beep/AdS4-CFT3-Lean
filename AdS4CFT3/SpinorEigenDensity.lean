import AdS4CFT3.HopfChargedHarmonics
import AdS4CFT3.MonogenicRestriction
/-! Every continuous equivariant positive-Weyl spinor on the actual lens
cover is a uniform limit of finite sums of the two genuine Dirac ladders.
All character sectors are treated, including twisted spin structures. -/
noncomputable section
namespace AdS4CFT3.SpinorEigenDensity
open ABJM Gravity MvPolynomial HopfClifford SphereSpinConnection SevenSpinPolynomials SpinorFischerSplit
open LensSpinorSections SevenDiracOrbifold SpinorWeightCoordinates MonogenicRestriction
open SpherePolynomialDensity HopfWeightedDensity
abbrev SpinState:=MonogenicMultiplicity.Weyl true
abbrev V:=SpinState→SFun
abbrev W:=SevenSpinPolynomials.Field
abbrev Modes:=SpinorChargedPrimitive.modes

def coords:W→ₗ[ℂ]V where
  toFun F w:=spherePoly (dict.symm (F w.val))
  map_add' F G:=by funext w;change spherePoly (dict.symm (F w.val+G w.val))=_;rw [map_add,map_add];rfl
  map_smul' z F:=by funext w;change spherePoly (dict.symm (z • F w.val))=_;rw [map_smul,map_smul];rfl

def eigen (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool) (F:Modes k t d b):V:=coords (representative b F.val.val)
def space (k:ℕ) (t:ℤ):Submodule ℂ V:=Submodule.span ℂ {v|∃(d:ℕ) (b:Bool) (F:Modes k t d b),v=eigen k t d b F}
theorem eigen_mem (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool) (F:Modes k t d b):eigen k t d b F∈space k t:=Submodule.subset_span ⟨d,b,F,rfl⟩

theorem shell_in_space (k:ℕ) (t:ℤ) (d:ℕ) (F:W) (h:Hom d F) (hz:lap F=0) (ch:Chiral true F) (dk:Deck k t F):coords F∈space k t:=by
  cases d with
  | zero=>
    have e:MonogenicMultiplicity.cut 0 true ⟨F,h,ch⟩∈LinearMap.range (MonogenicMultiplicity.cut 0 true):=LinearMap.mem_range_self _ _
    rw [MonogenicMultiplicity.bottom] at e
    exact eigen_mem k t 0 true ⟨⟨F,⟨h,ch⟩,dk⟩,e⟩
  | succ d=>
    obtain ⟨A,B,ha,hb,za,zb,ca,cb,da,dx,eq⟩:=physical_split d F h hz ch dk
    let c:ℂ:=8+2*(d:ℂ)
    have hc:c≠0:=by dsimp [c];exact_mod_cast (by omega:8+2*d≠0)
    have db':=deck_dirac dx
    rw [anticomm hb,zb,slash_zero,sub_zero] at db'
    have db:Deck k t B:=by simpa [c,smul_smul,hc] using deck_smul db' c⁻¹
    have a:coords A∈space k t:=eigen_mem k t (d+1) true ⟨⟨A,⟨ha,ca⟩,da⟩,za⟩
    have b:coords (slashX B)∈space k t:=eigen_mem k t d false ⟨⟨B,⟨hb,cb⟩,db⟩,zb⟩
    rw [eq,map_add,map_smul];exact (space k t).add_mem a ((space k t).smul_mem _ b)

def insert (w:SpinState):SFun→ₗ[ℂ]V where
  toFun f v:=if v=w then f else 0
  map_add' f g:=by funext v;by_cases e:v=w <;> simp [e]
  map_smul' z f:=by funext v;by_cases e:v=w <;> simp [e];ext u;change (0:ℂ)=z*0;ring

theorem insert_continuous (w:SpinState):Continuous (insert w):=by
  apply continuous_pi;intro v;by_cases h:v=w <;> simp only [insert,LinearMap.coe_mk,AddHom.coe_mk,h,if_true,if_false] <;> fun_prop

def packet (w:SpinState) (p:MixedPolynomial):W:=fun s=>if s=w.val then dict p else 0
theorem packet_coords (w:SpinState) (p:MixedPolynomial):coords (packet w p)=insert w (spherePoly p):=by
  funext v;by_cases e:v=w
  · subst v;simp [coords,packet,insert]
  · have n:v.val≠w.val:=fun q=>e (Subtype.ext q);simp [coords,packet,insert,n,e]

theorem harmonic_component (k:ℕ) (t:ℤ) (w:SpinState) {d:ℕ} {p:MixedPolynomial} (hp:p.IsHomogeneous d)
    (hz:mixedTrace p=0) (hc:Charged k (t+HopfClifford.weight w.val) p):
    insert w (spherePoly p)∈space k t:=by
  rw [←packet_coords];apply shell_in_space k t d
  · intro s;by_cases h:s=w.val <;> simp [packet,h,dict_hom hp,isHomogeneous_zero]
  · funext s;change (∑i:Axis,diff i (diff i (packet w p))) s=0
    simp only [Finset.sum_apply,diff];change AngularCasimir.flatLaplacian (packet w p s)=0
    by_cases e:s=w.val
    · simp only [packet,e,if_true,flat_dict,hz,map_zero,smul_zero]
    · simp [packet,e,AngularCasimir.flatLaplacian]
  · intro s hs;have ne:s≠w.val:=fun eq=>hs (eq ▸ w.property);simp [packet,ne]
  · apply (deck_iff k t _).mpr;intro s;by_cases e:s=w.val
    · subst s;simpa [packet] using hc
    · intro g;simp [packet,e]

theorem components_in_space (k:ℕ) (t:ℤ) (w:SpinState):
    HopfChargedHarmonics.tower k (t+HopfClifford.weight w.val)≤(space k t).comap (insert w):=by
  apply Submodule.span_le.mpr;rintro f ⟨d,p,hp,hz,hc,rfl⟩;exact harmonic_component k t w hp hz hc

theorem uniform (k:ℕ) [NeZero k] (t:ℤ) (f:V) (hf:∀w,f w∈sector k (t+HopfClifford.weight w.val)):
    f∈(space k t).topologicalClosure:=by
  have h (w:SpinState):insert w (f w)∈(space k t).topologicalClosure:=by
    have hh:=HopfChargedHarmonics.uniform k (t+HopfClifford.weight w.val) (hf w)
    have H:=mem_closure_image (insert_continuous w).continuousAt hh
    apply closure_mono _ H;rintro _ ⟨y,hy,rfl⟩;exact components_in_space _ _ _ hy
  have e:(∑w:SpinState,insert w (f w))=f:=by funext v;simp [insert,Finset.sum_apply]
  rw [←e];exact (space k t).topologicalClosure.sum_mem (fun i _=>h i)

end AdS4CFT3.SpinorEigenDensity
#print axioms AdS4CFT3.SpinorEigenDensity.uniform
