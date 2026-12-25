import AdS4CFT3.MonopoleFibration
import AdS4CFT3.MonopoleHorizontal
import AdS4CFT3.L2HopfProjection
/-! Strong L² charge under the *actual* continuous Hopf circle pullback.
Unequal charges are orthogonal. The area is the true round measure. -/
noncomputable section
namespace AdS4CFT3.MonopoleWeakCharge
open OneLoop.Frame OneLoop.MatrixModes MonopoleFibration MonopoleHopf MeasureTheory SphereInvariance
open scoped BigOperators ComplexConjugate
local instance : MeasurableSpace H:=borel H
local instance : BorelSpace H:=⟨rfl⟩
local instance : area.IsOpenPosMeasure:=by unfold area;infer_instance
abbrev Hilb:=Lp ℂ 2 area
def embed:CC→L[ℂ]Hilb:=ContinuousMap.toLp 2 area ℂ
theorem faithful:Function.Injective embed:=ContinuousMap.toLp_injective area

def rotation (g:Circle):H≃ₗᵢ[ℝ]H where
  toLinearEquiv:={toFun:=fun q=>q*fiber g,invFun:=fun q=>q*fiber g⁻¹
                  map_add':=fun _ _=>add_mul ..,map_smul':=fun _ _=>smul_mul_assoc ..
                  left_inv:=fun q=>by change q*fiber g*fiber g⁻¹=q;rw [mul_assoc,←fiber_mul,mul_inv_cancel,fiber_one,mul_one]
                  right_inv:=fun q=>by change q*fiber g⁻¹*fiber g=q;rw [mul_assoc,←fiber_mul,inv_mul_cancel,fiber_one,mul_one]}
  norm_map' q:=by change ‖q*fiber g‖=‖q‖;rw [norm_mul,norm_fiber,mul_one]
def rot (g:Circle):S3≃ₜS3:=onSphere (rotation g)
theorem measure_rot (g:Circle):MeasurePreserving (rot g) area area:=angular_preserving (rotation g)
def U (g:Circle):Hilb→ₗᵢ[ℂ]Hilb:=Lp.compMeasurePreservingₗᵢ ℂ (rot g) (measure_rot g)
def turn (g:Circle) (f:CC):CC:=f.comp (rot g).toContinuousMap
theorem Uembed (g:Circle) (f:CC):U g (embed f)=embed (turn g f):=by
  apply Lp.ext
  have a:=Lp.coeFn_compMeasurePreserving (embed f) (measure_rot g)
  have b:=(measure_rot g).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) area f)
  exact a.trans (b.trans (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) area (turn g f)).symm)
def phase (w:ℤ) (g:Circle):ℂ:=(g:ℂ)^(-w)
def sector (w:ℤ):Submodule ℂ Hilb where
  carrier:={f|∀g,U g f=phase w g • f}
  zero_mem':=by simp
  add_mem':=by intro x y h j g;rw [map_add,h g,j g,smul_add]
  smul_mem':=by intro c x h g;rw [map_smul,h g,smul_comm]
theorem actual_charge (z:ℂ) (r s:ℕ):embed (actual z r s)∈sector ((r:ℤ)-s):=by
  intro g;rw [Uembed,←map_smul];congr 1;ext q
  exact mode_char 1 z r s q.val g

theorem separate {w:ℤ} (hn:w≠0):∃g:Circle,(g:ℂ)^w≠1:=by
  let k:=w.natAbs+1
  haveI : NeZero k:=⟨by simp [k]⟩
  by_contra! h
  have d:((k:ℕ):ℤ)∣w:=(ABJM.residual_int_character_iff k w).mp (fun g=>h g.val)
  have n:k∣w.natAbs:=by simpa using Int.natAbs_dvd_natAbs.mpr d
  have eq:=Nat.le_of_dvd (Int.natAbs_pos.mpr hn) n;dsimp [k] at eq;omega
theorem orthogonal {r s:ℤ} (hn:r≠s) {v w:Hilb} (hv:v∈sector r) (hw:w∈sector s):
    inner ℂ v w=0:=by
  obtain ⟨g,ng⟩:=separate (sub_ne_zero.mpr hn)
  have h:=(U g).inner_map_map v w
  rw [hv g,hw g,inner_smul_left,inner_smul_right] at h
  have pa:conj (phase r g)*phase s g=(g:ℂ)^(r-s):=by
    unfold phase;rw [map_zpow₀,←Circle.coe_inv_eq_conj,Circle.coe_inv,inv_zpow,←zpow_neg,neg_neg]
    rw [sub_eq_add_neg,zpow_add₀ (Circle.coe_ne_zero _)]
  have e:((g:ℂ)^(r-s)-1)*inner ℂ v w=0:=by rw [←pa];linear_combination h
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ng)
end AdS4CFT3.MonopoleWeakCharge
#print axioms AdS4CFT3.MonopoleWeakCharge.orthogonal
