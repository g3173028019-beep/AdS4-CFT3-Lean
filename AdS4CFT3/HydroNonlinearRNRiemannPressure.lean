import AdS4CFT3.HydroNonlinearRNShockRapidity
import AdS4CFT3.HydroNonlinearRNCharacteristicMap

/-!
# Unique common pressure for general charged conformal Riemann data

In log pressure the sound-wave matching curve is linear on the
rarefaction branch and an inverse-hyperbolic-sine on the compressive
branch. This function is continuous, strictly increasing and onto.
Consequently every finite pair of incoming pressures and rapidities
has one and only one positive middle pressure: in particular no
finite-rapidity vacuum threshold occurs for this RN conformal EOS.
The charge tags are reconstructed separately at each wave.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def waveSlope : ℝ := Real.sqrt 2/3
def compressCurve (l : ℝ) := Real.arsinh (2*waveSlope*Real.sinh (l/2))
def waveCurve (l : ℝ) := waveSlope*min l 0+compressCurve (max l 0)

theorem waveSlope_pos : 0<waveSlope := by unfold waveSlope; positivity
@[simp] theorem compress_zero : compressCurve 0=0 := by simp [compressCurve]
theorem compress_strict : StrictMono compressCurve := by
  intro x y xy; apply Real.arsinh_strictMono
  exact mul_lt_mul_of_pos_left (Real.sinh_strictMono (by linarith : x/2<y/2)) (mul_pos (by norm_num) waveSlope_pos)

theorem expansion_side {l : ℝ} (p : l≤0) : waveCurve l=waveSlope*l := by simp [waveCurve,p]
theorem compression_side {l : ℝ} (p : 0≤l) : waveCurve l=compressCurve l := by simp [waveCurve,p]
@[simp] theorem wave_curve_zero : waveCurve 0=0 := by simp [waveCurve]

theorem wave_curve_strict : StrictMono waveCurve := by
  intro x y xy
  by_cases neg:y≤0
  · rw [expansion_side (xy.le.trans neg),expansion_side neg]; exact mul_lt_mul_of_pos_left xy waveSlope_pos
  by_cases pos:0≤x
  · rw [compression_side pos,compression_side (pos.trans xy.le)]; exact compress_strict xy
  have x0:=lt_of_not_ge pos; have y0:=lt_of_not_ge neg
  rw [expansion_side x0.le,compression_side y0.le]
  exact (mul_neg_of_pos_of_neg waveSlope_pos x0).trans (by simpa using compress_strict y0)

theorem wave_curve_continuous : Continuous waveCurve := by
  have D:Continuous (fun l:ℝ=>l/2) := continuous_id.div_const 2
  have S:Continuous (fun l:ℝ=>Real.sinh (l/2)) := Real.continuous_sinh.comp D
  have A:Continuous (fun l:ℝ=>2*waveSlope*Real.sinh (l/2)) := continuous_const.mul S
  have C:Continuous compressCurve := Real.continuous_arsinh.comp A
  exact (continuous_const.mul (continuous_id.min continuous_const)).add (C.comp (continuous_id.max continuous_const))

/-- Explicit inversion of each *incoming* pressure curve. This is
used only for finite bracketing, not for the implicit middle state. -/
theorem wave_curve_onto (u : ℝ) : ∃ l, waveCurve l=u := by
  by_cases u0:u≤0
  · refine ⟨u/waveSlope,?_⟩; rw [expansion_side (div_nonpos_of_nonpos_of_nonneg u0 waveSlope_pos.le)]
    field_simp [waveSlope_pos.ne']
  · have h:0<u := lt_of_not_ge u0
    let x:=Real.sinh u/(2*waveSlope)
    have xp:0<x := div_pos (Real.sinh_pos_iff.mpr h) (mul_pos (by norm_num) waveSlope_pos)
    have ax:0<Real.arsinh x := by simpa using Real.arsinh_strictMono xp
    refine ⟨2*Real.arsinh x,?_⟩
    rw [compression_side (by positivity)]; unfold compressCurve
    rw [show 2*Real.arsinh x/2=Real.arsinh x by ring,Real.sinh_arsinh]
    unfold x; rw [show 2*waveSlope*(Real.sinh u/(2*waveSlope))=Real.sinh u by field_simp [waveSlope_pos.ne'],Real.arsinh_sinh]

theorem compression_matches_front (l : ℝ) :
    jumpRapidity (Real.exp l)=compressCurve l := by
  let y:=Real.exp (l/2)
  have yp:0<y := Real.exp_pos _
  have yy:y^2=Real.exp l := by
    unfold y; rw [sq,←Real.exp_add]; ring_nf
  have s:Real.sqrt (Real.exp l)=y := by rw [←yy,Real.sqrt_sq yp.le]
  apply Real.sinh_injective
  rw [relative_hugoniot (Real.exp_pos l),s,←yy]
  unfold compressCurve waveSlope; rw [Real.sinh_arsinh,Real.sinh_eq,Real.exp_neg]
  change Real.sqrt 2*(y^2-1)/(3*y)=2*(Real.sqrt 2/3)*((y-y⁻¹)/2)
  field_simp [yp.ne']

def matchCurve (a b l : ℝ) := waveCurve (l-a)+waveCurve (l-b)

theorem match_strict (a b : ℝ) : StrictMono (matchCurve a b) := by
  intro x y xy; exact add_lt_add (wave_curve_strict (sub_lt_sub_right xy _)) (wave_curve_strict (sub_lt_sub_right xy _))

theorem match_continuous (a b : ℝ) : Continuous (matchCurve a b) :=
  (wave_curve_continuous.comp (continuous_id.sub (continuous_const (y:=a)))).add (wave_curve_continuous.comp (continuous_id.sub (continuous_const (y:=b))))

theorem middle_log_pressure (a b delta : ℝ) : ∃! l,matchCurve a b l=delta := by
  obtain ⟨u,e⟩:=wave_curve_onto (delta/2)
  let x:=min a b+u; let y:=max a b+u
  have xy:x≤y := by unfold x y; linarith only [min_le_max (a:=a) (b:=b)]
  have x1:x-a≤u := by unfold x; linarith only [min_le_left a b]
  have x2:x-b≤u := by unfold x; linarith only [min_le_right a b]
  have y1:u≤y-a := by unfold y; linarith only [le_max_left a b]
  have y2:u≤y-b := by unfold y; linarith only [le_max_right a b]
  have lo:matchCurve a b x≤delta := by unfold matchCurve; linarith only [wave_curve_strict.monotone x1,wave_curve_strict.monotone x2,e]
  have hi:delta≤matchCurve a b y := by unfold matchCurve; linarith only [wave_curve_strict.monotone y1,wave_curve_strict.monotone y2,e]
  obtain ⟨l,_,H⟩:=intermediate_value_Icc xy (match_continuous a b).continuousOn ⟨lo,hi⟩
  exact ⟨l,H,fun z eq=>(match_strict a b).injective (eq.trans H.symm)⟩

/-- The common velocity and positive pressure are both determined before
charge matching; root uniqueness rules out two hydrodynamic branches
with the same incoming data. -/
theorem middle_primitives {p P : ℝ} (a : 0<p) (b : 0<P) (v V : ℝ) :
    ∃! X:ℝ×ℝ,0<X.1 ∧ v-X.2=waveCurve (Real.log (X.1/p)) ∧ X.2-V=waveCurve (Real.log (X.1/P)) := by
  obtain ⟨l,root,uniq⟩:=middle_log_pressure (Real.log p) (Real.log P) (v-V)
  let y:=v-waveCurve (l-Real.log p)
  have ratio:∀t:ℝ,0<t → Real.log (Real.exp l/t)=l-Real.log t := fun t pos=>by rw [Real.log_div (Real.exp_ne_zero _) pos.ne',Real.log_exp]
  refine ⟨(Real.exp l,y),⟨Real.exp_pos l,?_,?_⟩,?_⟩
  · rw [ratio p a]; unfold y; ring
  · rw [ratio P b]; unfold y matchCurve at *; linarith only [root]
  · rintro ⟨pr,w⟩ ⟨pp,left,right⟩
    dsimp only at left right pp
    rw [Real.log_div pp.ne' a.ne'] at left; rw [Real.log_div pp.ne' b.ne'] at right
    have L:=uniq (Real.log pr) (by unfold matchCurve; linarith only [left,right])
    apply Prod.ext
    · change pr=Real.exp l; rw [←L,Real.exp_log pp]
    · change w=y; unfold y; rw [←L]; linarith

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
