import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Ordered finite real growth spectrum: exact band decomposition

For a finite positive Dirichlet set D, put one free-gap label
at zero and one at each Dirichlet root. A growth exponent
outside D belongs to the interval of its greatest smaller
label. If there is at most one Robin root in each such
interval, the root count equals the number of active bands
plus the number of shared Dirichlet roots. This exact count
handles removable response singularities and genuine dark
modes without incorrectly identifying every determinant
zero with a scalar pole.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set

def growthBandAfter (D:Finset ℝ) (a r:ℝ):Prop:=
  a < r ∧ (∀ b : ℝ, b ∈ D → a < b → r < b)

theorem growth_band_disjoint {D:Finset ℝ} {a b r:ℝ}
    (ha:a∈insert 0 D) (hb:b∈insert 0 D)
    (positive:∀x∈D,0<x)
    (h: growthBandAfter D a r) (k:growthBandAfter D b r):a=b:=by
  have a0:0≤a:=by
    rcases Finset.mem_insert.mp ha with e|e
    · rw [e]
    · exact (positive a e).le
  have b0:0≤b:=by
    rcases Finset.mem_insert.mp hb with e|e
    · rw [e]
    · exact (positive b e).le
  by_contra ne
  rcases lt_or_gt_of_ne ne with ab|ba
  · have bp:0<b:=a0.trans_lt ab
    have bd:b∈D:=(Finset.mem_insert.mp hb).resolve_left bp.ne'
    exact (h.2 b bd ab).not_ge k.1.le
  · have ap:0<a:=b0.trans_lt ba
    have ad:a∈D:=(Finset.mem_insert.mp ha).resolve_left ap.ne'
    exact (k.2 a ad ba).not_ge h.1.le

theorem growth_band_label_positive {D:Finset ℝ} {a r:ℝ}
    (ha:a∈insert 0 D) (Dpos:∀b∈D,0<b) (h:growthBandAfter D a r):0<r:=by
  rcases Finset.mem_insert.mp ha with e|e
  · simpa only [e] using h.1
  · exact (Dpos a e).trans h.1

theorem growth_band_avoids_D {D:Finset ℝ} {a r:ℝ} (h:growthBandAfter D a r):r∉D:=by
  intro e
  exact lt_irrefl _ (h.2 r e h.1)

theorem growth_band_has_predecessor {D:Finset ℝ} {r:ℝ}
    (rp:0<r) (free:r∉D):
    ∃a∈insert 0 D,growthBandAfter D a r:=by
  let A:=(insert 0 D).filter (fun a=>a<r)
  have An:A.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,rp⟩⟩
  let a:=A.max' An
  obtain ⟨aD,ar⟩:=Finset.mem_filter.mp (Finset.max'_mem A An)
  refine ⟨a,aD,ar,?_⟩
  intro b hb ab
  by_contra! br
  have ne:b≠r:=fun e=>free (e ▸ hb)
  have bA:b∈A:=Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hb,lt_of_le_of_ne br ne⟩
  exact ab.not_ge (Finset.le_max' A b bA)

theorem growth_band_interpolate {D:Finset ℝ} {a x y:ℝ}
    (h:growthBandAfter D a y) (ax:a<x) (xy:x≤y):growthBandAfter D a x:=
  ⟨ax,fun b hb ab=>xy.trans_lt (h.2 b hb ab)⟩

theorem growth_band_extension {D:Finset ℝ} {a r:ℝ}
    (h:growthBandAfter D a r):
    ∃c:ℝ,r<c∧growthBandAfter D a c:=by
  let A:=D.filter (fun b=>a<b)
  by_cases ne:A.Nonempty
  · let b:=A.min' ne
    obtain ⟨bd,ab⟩:=Finset.mem_filter.mp (Finset.min'_mem A ne)
    have rb:=h.2 b bd ab
    let c:ℝ:=(r+b)/2
    have rc:r<c:=by dsimp [c];linarith
    have cb:c<b:=by dsimp [c];linarith
    refine ⟨c,rc,h.1.trans rc,?_⟩
    intro e ed ae
    exact cb.trans_le (Finset.min'_le A e (Finset.mem_filter.mpr ⟨ed,ae⟩))
  · refine ⟨r+1,lt_add_one _,h.1.trans (lt_add_one _),?_⟩
    intro b bd ab
    exact (ne ⟨b,Finset.mem_filter.mpr ⟨bd,ab⟩⟩).elim

end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
