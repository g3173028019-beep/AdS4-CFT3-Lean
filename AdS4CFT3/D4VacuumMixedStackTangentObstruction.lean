import AdS4CFT3.D4VacuumTangentCone
import AdS4CFT3.D4VacuumHorizontalSplit
import AdS4CFT3.D4VacuumColorBlocks

/-! # An unrestricted second-order obstruction on every coincident color block

A completely flat background is not needed for the secant argument.
Only the *chosen color entry of the linearized equations* has to vanish
identically. At every phase-aligned pair this holds even if all remaining
stacks are separated. An arbitrary differentiable vacuum path, with arbitrary
off-stack sources and no assumed second derivative, must obey the quadratic
bracket constraint on the entire coincident block. -/
noncomputable section
namespace AdS4CFT3.D4VacuumMixedStackTangentObstruction
open Filter Topology
open D4VacuumMatterVariation (Field raw tangent)
open D4VacuumTangentCone (IsVelocity secant)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumColorBlocks (diagonalField block)
theorem compressed {n : ℕ} {Y Z:Field n} (vac:ABJM.normalizedPotential Y=0)
    (curve:IsVelocity Y Z) (a b c:Fin 4) (i j:Fin n)
    (kills:∀W:Field n,tangent Y W a b c i j=0) : tangent Z Y a b c i j=0 := by
  obtain ⟨f,start,vel,v⟩:=curve
  let S:=secant f Y
  have s:Tendsto S (𝓝[≠] 0) (𝓝 Z):=D4VacuumTangentCone.secant_limit start vel
  have t:Tendsto (fun t:ℝ=>t) (𝓝[≠] 0) (𝓝 0):=nhdsWithin_le_nhds
  have ct:Continuous (fun W:Field n=>tangent W Y a b c i j):=by
    have h:=D4VacuumTangentCone.continuous_swap Y;fun_prop
  have cr:Continuous (fun W:Field n=>raw W a b c i j):=by
    have h:=D4VacuumTangentCone.continuous_raw (n:=n);fun_prop
  have l:Tendsto (fun t:ℝ=>tangent (S t) Y a b c i j+t • raw (S t) a b c i j) (𝓝[≠] 0) (𝓝 (tangent Z Y a b c i j)):=by
    simpa using (ct.continuousAt.tendsto.comp s).add (t.smul (cr.continuousAt.tendsto.comp s))
  have eq:∀ᶠt in 𝓝[≠] (0:ℝ),tangent (S t) Y a b c i j+t • raw (S t) a b c i j=0:=by
    filter_upwards [v,self_mem_nhdsWithin] with t ev nt
    have ne:t≠0:=nt
    have e:=D4VacuumMatterVariation.cubic Y (S t) t
    rw [show Y+t • S t=f t from D4VacuumTangentCone.secant_recovers f Y ne,
      (D4VacuumMatterVariation.raw_zero _).mp ev,(D4VacuumMatterVariation.raw_zero _).mp vac,zero_add] at e
    have z:=congrArg (fun T:D4VacuumMatterVariation.Tensor n=>T a b c i j) e
    change 0=t • tangent Y (S t) a b c i j+t^2 • tangent (S t) Y a b c i j+t^3 • raw (S t) a b c i j at z
    rw [kills,smul_zero,zero_add,show t^3=t^2*t by ring,←smul_smul,←smul_add] at z
    exact (smul_eq_zero.mp z.symm).resolve_left (pow_ne_zero _ ne)
  exact tendsto_nhds_unique l (tendsto_const_nhds.congr' (eq.mono fun _ h=>h.symm))

theorem every_collision {n : ℕ} (v:Fin n→V) {Z:Field n} (path:IsVelocity (diagonalField v) Z)
    (i j:Fin n) (collision:D4CollectiveHiggsGram.gap (v i) (v j)=0) (a b c:Fin 4) :
    tangent Z (diagonalField v) a b c i j=0 := by
  apply compressed (Y:=diagonalField v) (ABJM.diagonal_vacuum v) path
  intro W
  have e:=D4VacuumHorizontalSplit.enhanced_top ((D4CollectiveHiggsGram.signature ..).mp collision) (block W i j)
  exact (D4VacuumColorBlocks.upper v W i j a b c).trans (congrFun (congrFun (congrFun e a) b) c)

end AdS4CFT3.D4VacuumMixedStackTangentObstruction
#print axioms AdS4CFT3.D4VacuumMixedStackTangentObstruction.every_collision
