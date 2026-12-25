import AdS4CFT3.MellinOddKKConnectedMomentCircuit
import AdS4CFT3.MellinOddKKConnectedJetReadout
/-!
# Factorial growth of the connected radial hierarchy at large external charge
Although the qth raw normalized moment is of order p^q, all powers
p^q,…,p² drop out of the corresponding logarithmic derivative. What
survives in the finite charge chart is exactly (q−1)!·p plus a
spin-dependent constant. The order-six line refers to its separately
labelled rational candidate until the remaining diagonal is measured.
-/
namespace AdS4CFT3.MellinOddKKConnectedChargeLimit
open Filter
open scoped Topology
open MellinOddKKConnectedMomentCircuit (conn terms expression monomial digits flat jet)
def offset : ℕ → ℕ → ℚ
  | 1,0=>-1/6
  | 1,1=>-1/14
  | 1,2=>-1/22
  | 1,3=>-1/30
  | 1,4=>-1/38
  | 1,5=>-1/46
  | 2,0=>161/90
  | 2,1=>185/98
  | 2,2=>6049/3146
  | 2,3=>14849/7650
  | 2,4=>9867/5054
  | 3,0=>-443/945
  | 3,1=>-1051/3773
  | 3,2=>-3493/17303
  | 3,3=>-173027/1090125
  | 4,0=>49627/4725
  | 4,1=>3792885/343343
  | 4,2=>474621567/42063593
  | 5,0=>-194884/31185
  | 5,1=>-10028596/2403401
  | 6,0=>8843246428/42567525
  | _,_=>0
theorem finite_certificate : ∀q l:Fin 7,0<q.val → q.val+l.val≤6 →
    (digits q l).take (q.val+1) = List.replicate (q.val-1) 0 ++
      [((q.val-1).factorial:ℚ),offset q l] := by
  decide +kernel
theorem prefix_digits {q l:ℕ} (qp:0<q) (d:q+l≤6) :
    (digits q l).take (q+1) = List.replicate (q-1) 0 ++ [((q-1).factorial:ℚ),offset q l] :=
  finite_certificate ⟨q,by omega⟩ ⟨l,by omega⟩ qp d

theorem compensated {q l:ℕ} (qp:0<q) (d:q+l≤6) :
    Tendsto (fun p:ℝ=>p^q*flat q l p⁻¹-((q-1).factorial:ℝ)*p) atTop (𝓝 (offset q l:ℝ)) := by
  simpa only [Rat.cast_natCast] using
    (MellinOddKKConnectedJetReadout.infinity qp (by omega) (jet d) (prefix_digits qp d))
def rising (p:ℝ) : ℕ → ℝ
  | 0=>1
  | n+1=>(p+n)*rising p n
/-- Algebraic reference, not an assertion of a Gamma probability law
for the primary weights. -/
theorem gamma_reference {q:ℕ} (pos:0<q) (end_:q≤6) (p:ℝ) :
    conn q (rising p)=((q-1).factorial:ℝ)*p := by
  interval_cases q <;> norm_num [conn,terms,expression,monomial,rising,Nat.factorial] <;> ring
theorem relative_to_reference {q l:ℕ} (qp:0<q) (d:q+l≤6) :
    Tendsto (fun p:ℝ=>p^q*flat q l p⁻¹-conn q (rising p)) atTop (𝓝 (offset q l:ℝ)) := by
  simpa only [gamma_reference qp (show q≤6 by omega)] using compensated qp d
#print axioms finite_certificate
#print axioms relative_to_reference
end AdS4CFT3.MellinOddKKConnectedChargeLimit
