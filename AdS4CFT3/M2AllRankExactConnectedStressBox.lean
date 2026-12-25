import AdS4CFT3.M2FourMarkDihedralCycles
import AdS4CFT3.M2QuadraticMultisourcePolarization
import AdS4CFT3.M2AllRankQuadraticCycleWords
import AdS4CFT3.M2AllRankOrderedStressBox
/-! # True four-mark connected source = the three oriented color boxes
Start from the coefficient of z₀z₁z₂z₃ in the actual gauge-matrix
source trace power, not an a priori restriction on eight Wick slots.
For a quadratic Gaussian the connected logarithmic term of total
degree four is 2 tr((C Z)^4), since 2^(4−1)/4=2. All 24 distinct
trace words have been included. Reverse adjoint-matrix color transport
and the independent site-dihedral enumeration produce exactly the
three boxes with coefficient 16. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.M2AllRankOrdered
open Finset Matrix MvPolynomial Oscillatory M2QuadraticSources M2FourMarks M2FIRankTwo.Ordered
variable {n:ℕ}

noncomputable def validOrders (s:ℕ):{w:Fin s→Fin s//Function.Bijective w}≃Equiv.Perm (Fin s) where
  toFun:=fun w=>Equiv.ofBijective w.val w.property
  invFun:=fun w=>⟨w,w.bijective⟩
  left_inv:=fun _=>rfl
  right_inv:=fun w=>Equiv.ext (fun _=>rfl)

theorem coefficient_over_genuine_orders {s:ℕ}{V:Type*}[Fintype V][DecidableEq V](A:Fin s→Matrix V V ℂ):
    AddMonoidAlgebra.coeff (((master A)^s).trace) (squarefree (Fin s))=
      ∑σ:Equiv.Perm (Fin s),(opWord A σ).trace:=by
  rw [every_multilinear_insertion,←sum_filter]
  have e:=(validOrders s).sum_comp (fun σ=>(opWord A σ).trace)
  rw [←e]
  rw [←Finset.sum_subtype (p:=Function.Bijective) _ (by simp) (F:=inferInstance)]
  rfl

theorem genuine_four_mark_trace (x:Vec n)(y:Site→Spinor)(w:Site→Site):
    (opWord (markedQuadratic x y) w).trace=∑p:Block n,ringProduct (fun i j=>kernel x y i j p.1 p.2) w:=by
  have e:=full_gauge_polarized_cycle x y (w 0) [w 1,w 2,w 3]
  have seq:List.ofFn (fun t:Fin 4=>markedQuadratic x y (w t))=
      ([w 0,w 1,w 2,w 3].map (markedQuadratic x y)):=by simp [List.ofFn_succ]
  rw [opWord,seq,e];apply sum_congr rfl;intro p _
  simp only [ringProduct,Fin.prod_univ_four,lastSite,edgeWord,sitePropagation,Matrix.of_apply,mul_one]
  change _=kernel x y (w 0) (w 1) p.1 p.2*kernel x y (w 1) (w 2) p.1 p.2*
    kernel x y (w 2) (w 3) p.1 p.2*kernel x y (w 3) (w 0) p.1 p.2
  ring

theorem shape_box_rows (x:Vec n)(y:Site→Spinor)(p:Block n):
    (∑s:Fin 3,ringProduct (fun i j=>kernel x y i j p.1 p.2) (shape s))=
      boxEdges x y orderA p+boxEdges x y orderB p+boxEdges x y orderC p:=by
  rw [Fin.sum_univ_three]
  congr 1 <;>try congr 1
  all_goals simp [shape,ringProduct,Fin.prod_univ_four,boxEdges,orderA,orderB,orderC,
    Equiv.swap_apply_def] <;>rfl

theorem physical_connected_quartic_coefficient (x:Vec n)(y:Site→Spinor):
    2*AddMonoidAlgebra.coeff (((master (markedQuadratic x y))^4).trace) (squarefree Site)=connectedBoxes x y:=by
  rw [coefficient_over_genuine_orders]
  simp only [genuine_four_mark_trace]
  let K(p:Block n)(i j:Site):ℂ:=kernel x y i j p.1 p.2
  have h:=all_connected_three_boxes K (Equiv.prodComm (Fin n) (Fin n))
    (fun p i j=>ordered_covariance_reversal x y j i p.1 p.2)
  change 2*(∑σ:Equiv.Perm Site,∑p:Block n,ringProduct (K p) σ)=_
  rw [h,Finset.sum_comm,Finset.mul_sum]
  unfold connectedBoxes;apply sum_congr rfl;intro p _
  unfold K;rw [shape_box_rows];ring

#print axioms coefficient_over_genuine_orders
#print axioms physical_connected_quartic_coefficient
end AdS4CFT3.M2AllRankOrdered
