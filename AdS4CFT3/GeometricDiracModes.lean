import AdS4CFT3.RoundClifford
import AdS4CFT3.QuaternionModes
import AdS4CFT3.DiracAngular
/-! # Differential Dirac operator on genuine matrix-coefficient spinors of S³
The first-order operator uses ambient derivatives along the sphere frame;
its zero-order term is the Clifford contraction of the geometry's connection. -/
noncomputable section
namespace AdS4CFT3.OneLoop.Frame
open Matrix Complex
abbrev SpinField := Fin 2 → H → ℂ
def geometricDirac (ψ : SpinField) (q : H) : Fin 2 → ℂ :=
  (∑i : Fin 3, clif i *ᵥ (fun a => E i (ψ a) q))+
  spinConnection q *ᵥ (fun a => ψ a q)
def up (f : H → ℂ) : SpinField := ![f,0]
def down (f : H → ℂ) : SpinField := ![0,f]
theorem geometricDirac_up (f : H → ℂ) {q : H} (hq : ‖q‖=1) :
    geometricDirac (up f) q=
    ![I*E 2 f q+3/2*f q,I*E 0 f q-E 1 f q] := by
  have hz (i : Fin 3) : E i (0:H→ℂ) q=0 := by simp [E]
  ext a;fin_cases a <;> simp [geometricDirac,round_spin_connection hq,up,clif,
    Fin.sum_univ_three,Matrix.mulVec,Matrix.one_apply,dotProduct,Fin.sum_univ_two,hz] <;> ring
theorem geometricDirac_down (f : H → ℂ) {q : H} (hq : ‖q‖=1) :
    geometricDirac (down f) q=
    ![I*E 0 f q+E 1 f q,-I*E 2 f q+3/2*f q] := by
  have hz (i : Fin 3) : E i (0:H→ℂ) q=0 := by simp [E]
  ext a;fin_cases a <;> simp [geometricDirac,round_spin_connection hq,down,clif,
    Fin.sum_univ_three,Matrix.mulVec,Matrix.one_apply,dotProduct,Fin.sum_univ_two,hz] <;> ring
/-- Actual columns of the physical Dirac for every angular monomial of degree r+s.
Raising affects the ↓ spin; the spectator representation is held arbitrary. -/
theorem dirac_on_up_mode (x y : ℂ) (r s : ℕ) {q : H} (hq : ‖q‖=1) :
    geometricDirac (up (mode x y r s)) q=
    ![(((r:ℂ)-s)+3/2)*mode x y r s q,2*(s:ℂ)*mode x y (r+1) (s-1) q] := by
  obtain ⟨hx,hy,hz⟩:=mode_ladders x y r s q
  rw [geometricDirac_up _ hq,hx,hy,hz]
  ext a;fin_cases a <;> simp <;> ring_nf <;> simp [I_sq] <;> ring
theorem dirac_on_down_mode (x y : ℂ) (r s : ℕ) {q : H} (hq : ‖q‖=1) :
    geometricDirac (down (mode x y r s)) q=
    ![2*(r:ℂ)*mode x y (r-1) (s+1) q,(((s:ℂ)-r)+3/2)*mode x y r s q] := by
  obtain ⟨hx,hy,hz⟩:=mode_ladders x y r s q
  rw [geometricDirac_down _ hq,hx,hy,hz]
  ext a;fin_cases a <;> simp <;> ring_nf <;> simp [I_sq] <;> ring
#print axioms dirac_on_up_mode
#print axioms dirac_on_down_mode
end AdS4CFT3.OneLoop.Frame
