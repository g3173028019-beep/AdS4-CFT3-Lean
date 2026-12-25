import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Finite.Basic

/-! Joint finite labeled frequency sets retain the smaller positive gap
and admit an upper frequency bound. This combines the exceptional and
nonexceptional physical spectral certificates without identifying their
mode classes or using a zero-angular limit. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex

def combinedScalarHarmonicGrowth {ι:Type*} (G0:Set ℂ) (Gplus:Set (ι × ℂ)):Set (Option ι × ℂ):=
  (fun z=>(none,z)) '' G0 ∪ (fun q=>(some q.1,q.2)) '' Gplus

theorem combinedScalarHarmonicGrowth_finite {ι:Type*} {G0:Set ℂ} {Gplus:Set (ι × ℂ)}
    (F0:G0.Finite) (Fp:Gplus.Finite):
    (combinedScalarHarmonicGrowth G0 Gplus).Finite:=
  (F0.image _).union (Fp.image _)

theorem combinedScalarHarmonicGrowth_gap {ι:Type*} {G0:Set ℂ} {Gplus:Set (ι × ℂ)}
    {e0 ep:ℝ} (H0:∀z∈G0,e0≤‖z‖) (Hp:∀q∈Gplus,ep≤‖q.2‖):
    ∀q∈combinedScalarHarmonicGrowth G0 Gplus,min e0 ep≤‖q.2‖:=by
  rintro q (⟨z,hz,rfl⟩|⟨p,hp,rfl⟩)
  · exact (min_le_left _ _).trans (H0 z hz)
  · exact (min_le_right _ _).trans (Hp p hp)

theorem combined_finite_frequency_bound {ι:Type*} {S:Set (Option ι × ℂ)}
    (F:S.Finite):
    ∃b:ℝ,0<b∧∀q∈S,‖q.2‖<b:=by
  obtain ⟨a,A⟩:=(F.image (fun q=>‖q.2‖)).bddAbove
  refine ⟨max 1 (a+1),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro q hq
  exact ((A ⟨q,hq,rfl⟩).trans_lt (lt_add_one a)).trans_le (le_max_right _ _)

#print axioms combinedScalarHarmonicGrowth_gap
#print axioms combined_finite_frequency_bound
end AdS4CFT3.Scalar.Thermal.Homogeneous
