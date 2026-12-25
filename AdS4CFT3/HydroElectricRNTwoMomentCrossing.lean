import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Two vanishing absorption moments force two sign-changing crossings

This criterion targets the fixed-K charge response. An eventually
positive UV tail and a vanishing total area alone force a loss band.
If the second weighted area also vanishes, there must additionally be a
gain band below a loss band. These are distinct positive frequencies,
not roots counted with algebraic multiplicity or at the origin.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Moment

def Alternation (F : ℝ → ℝ) : Prop :=
  ∃x a y b z:ℝ,0<x ∧ x<a ∧ a<y ∧ y<b ∧ b<z ∧
    0<F x ∧ F a=0 ∧ F y<0 ∧ F b=0 ∧ 0<F z

/-- A signed response with nonpositive total area and a true gain point
must lose absorption somewhere; this uses continuity to exclude a
measure-zero spike. -/
theorem loss_witness {F : ℝ → ℝ} (fc : Continuous F) (I : Integrable F)
    (area : (∫x:ℝ,F x)≤0) {x : ℝ} (p : 0<F x) : ∃y,F y<0 := by
  by_contra! h
  have z:(∫x:ℝ,F x)=0 := le_antisymm area (integral_nonneg h)
  have ae:F=ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ h) I).mp z
  have eq:F=0 := (fc.ae_eq_iff_eq volume continuous_const).mp ae
  exact p.ne' (congrFun eq x)

theorem strict_zero_between {F : ℝ → ℝ} (fc : Continuous F) {x y : ℝ} (xy : x<y)
    (op : (0<F x ∧ F y<0) ∨ (F x<0 ∧ 0<F y)) : ∃z∈Ioo x y,F z=0 := by
  have m:(0:ℝ)∈uIcc (F x) (F y) := by
    rcases op with ⟨p,n⟩|⟨n,p⟩
    · exact mem_uIcc.mpr (Or.inr ⟨n.le,p.le⟩)
    · exact mem_uIcc.mpr (Or.inl ⟨n.le,p.le⟩)
  obtain ⟨z,h,e⟩:=intermediate_value_uIcc fc.continuousOn m
  rw [uIcc_of_le xy.le] at h
  have nx:z≠x := by rintro rfl; rcases op with ⟨p,_⟩|⟨n,_⟩ <;> linarith
  have ny:z≠y := by rintro rfl; rcases op with ⟨_,n⟩|⟨_,p⟩ <;> linarith
  exact ⟨z,⟨lt_of_le_of_ne h.1 nx.symm,lt_of_le_of_ne h.2 ny⟩,e⟩

/-- No assumption on the number, location or simplicity of zeros. The
separator is the supremum of the measured loss set. -/
theorem two_moment_alternation {F : ℝ → ℝ} (fc : Continuous F) (even : ∀x,F (-x)=F x)
    (fz : F 0=0) (I : Integrable F) (J : Integrable (fun x:ℝ=>x^2*F x))
    (m₀ : (∫x:ℝ,F x)=0) (m₂ : (∫x:ℝ,x^2*F x)=0)
    {Ω : ℝ} (Ωp : 0<Ω) (uv : ∀x:ℝ,Ω≤x→0<F x) : Alternation F := by
  have early : ∃x y:ℝ,0<x ∧ x<y ∧ 0<F x ∧ F y<0 := by
    by_contra no
    let S: Set ℝ:={y | 0≤y ∧ F y<0}
    have ev (v:ℝ):F |v|=F v := by
      rcases le_total 0 v with p|n
      · rw [abs_of_nonneg p]
      · rw [abs_of_nonpos n,even]
    obtain ⟨w,hw⟩:=loss_witness fc I m₀.le (uv Ω le_rfl)
    have ne:S.Nonempty := ⟨|w|,abs_nonneg _,by simpa only [ev] using hw⟩
    have b:BddAbove S := ⟨Ω,fun v h=>le_of_not_gt fun p=>(not_lt.mpr (uv v p.le).le) h.2⟩
    let a:=sSup S
    have an:0≤a := by obtain ⟨y,hy⟩:=ne; exact hy.1.trans (le_csSup b hy)
    have lo (x:ℝ) (np:0≤x) (h:x<a) : F x≤0 := by
      by_contra! p
      have xp:0<x := lt_of_le_of_ne np (fun e=>by rw [←e,fz] at p; exact lt_irrefl _ p)
      obtain ⟨y,hy,lt⟩:=(lt_csSup_iff b ne).mp h
      exact no ⟨x,y,xp,lt,p,hy.2⟩
    have hi (x:ℝ) (h:a<x) : 0≤F x := by
      by_contra! n
      have mem:x∈S := ⟨an.trans h.le,n⟩
      exact h.not_ge (le_csSup b mem)
    let G:=fun x:ℝ=>(x^2-a^2)*F x
    have gn:∀x:ℝ,0≤G x := by
      intro x; unfold G; rw [←ev x,←sq_abs x]
      rcases lt_trichotomy |x| a with l|e|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (sq_le_sq' (by linarith [abs_nonneg x]) l.le))
          (lo _ (abs_nonneg _) l)
      · rw [e,sub_self,zero_mul]
      · exact mul_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith [abs_nonneg x]) h.le)) (hi _ h)
    have Gi:Integrable G := by
      convert J.sub (I.const_mul (a^2)) using 1; funext x; change (x^2-a^2)*F x=x^2*F x-a^2*F x; ring
    have Gzero:(∫x:ℝ,G x)=0 := by
      have eq:G=fun x:ℝ=>x^2*F x-a^2*F x := by funext x; unfold G; ring
      rw [eq,integral_sub J (I.const_mul _),integral_const_mul,m₀,m₂]; ring
    have gc:Continuous G := ((continuous_id.pow 2).sub continuous_const).mul fc
    have ga:G=ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ gn) Gi).mp Gzero
    have ge:G=0 := (gc.ae_eq_iff_eq volume continuous_const).mp ga
    let z:=max Ω a+1
    have za:a<z := lt_of_le_of_lt (le_max_right ..) (lt_add_one _)
    have gain:=uv z ((le_max_left ..).trans (lt_add_one _).le)
    have pos:0<G z := mul_pos (sub_pos.mpr (sq_lt_sq' (by linarith) za)) gain
    exact pos.ne' (congrFun ge z)
  obtain ⟨x,y,xp,xy,pg,nl⟩:=early
  let z:=max Ω y+1
  have yz:y<z := lt_of_le_of_lt (le_max_right ..) (lt_add_one _)
  have pz:=uv z ((le_max_left ..).trans (lt_add_one _).le)
  obtain ⟨a,⟨xa,ay⟩,ea⟩:=strict_zero_between fc xy (Or.inl ⟨pg,nl⟩)
  obtain ⟨b,⟨yb,bz⟩,eb⟩:=strict_zero_between fc yz (Or.inr ⟨nl,pz⟩)
  exact ⟨x,a,y,b,z,xp,xa,ay,yb,bz,pg,ea,nl,eb,pz⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Moment
