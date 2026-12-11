import Target


open Matrix

private theorem scalarBlockDeterminant {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hA : IsUnit A.det)
    (U : Matrix ι Unit K) (V : Matrix Unit ι K) (b l r : K) :
    (Matrix.fromBlocks A (r • U) (l • V) (Matrix.of fun _ _ : Unit => b)).det =
      A.det * (b - l * r * (V * A⁻¹ * U) () ()) := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hA
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_unique (_ : Matrix Unit Unit K)]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply]
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem rankOneDeterminant {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hA : IsUnit A.det)
    (U : Matrix ι Unit K) (V : Matrix Unit ι K) :
    (A + U * V).det = A.det * (1 + (V * A⁻¹ * U) () ()) := by
  rw [Matrix.det_add_mul U V hA, Matrix.det_unique (_ : Matrix Unit Unit K)]
  simp

private theorem rankOneInversePairing {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (U : Matrix ι Unit K) (V : Matrix Unit ι K)
    (hA : IsUnit A.det) (hB : IsUnit (A + U * V).det) :
    (1 + (V * A⁻¹ * U) () ()) * (V * (A + U * V)⁻¹ * U) () () =
      (V * A⁻¹ * U) () () := by
  let h := (V * A⁻¹ * U) () ()
  have happly : (U * V) * (A⁻¹ * U) = h • U := by
    rw [Matrix.mul_assoc U V (A⁻¹ * U), ← Matrix.mul_assoc V A⁻¹ U]
    ext i j
    cases j
    simp [Matrix.mul_apply, h, smul_eq_mul, mul_comm]
  have hcol : (A + U * V) * (A⁻¹ * U) = (1 + h) • U := by
    rw [Matrix.add_mul, Matrix.mul_nonsing_inv_cancel_left A U hA, happly, add_smul, one_smul]
  have hinv : (1 + h) • ((A + U * V)⁻¹ * U) = A⁻¹ * U := by
    rw [← Matrix.mul_smul, ← hcol, Matrix.nonsing_inv_mul_cancel_left _ _ hB]
  have hpair := congrArg (fun X : Matrix ι Unit K => (V * X) () ()) hinv
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← Matrix.mul_assoc] at hpair
  exact hpair

private theorem extendedPair {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (U : Matrix ι Unit K) (V : Matrix Unit ι K)
    (hA : IsUnit A.det) (hB : IsUnit (A + U * V).det)
    (b d a : K) (hd : d ^ 2 = 1) :
    let p := A.det
    let r := (A + U * V).det - p
    let B := Matrix.fromBlocks A ((d * a) • U) (d • V) (Matrix.of fun _ _ : Unit => b)
    let C := Matrix.fromBlocks (A + U * V) (((d + 1) * a) • U) ((d + 1) • V)
      (Matrix.of fun _ _ : Unit => b + a)
    B.det = b * p - a * r ∧ C.det - B.det = a * p + (b - 2 * d * a) * r := by
  dsimp only
  let g := (V * A⁻¹ * U) () ()
  let g' := (V * (A + U * V)⁻¹ * U) () ()
  have hsub : (A + U * V).det - A.det = A.det * g := by
    rw [rankOneDeterminant A hA U V]
    change A.det * (1 + g) - A.det = A.det * g
    ring
  have hscale : (1 + g) * g' = g := rankOneInversePairing A U V hA hB
  rw [scalarBlockDeterminant A hA, scalarBlockDeterminant (A + U * V) hB, hsub]
  constructor
  · change A.det * (b - d * (d * a) * g) = b * A.det - a * (A.det * g)
    have hprod : d * (d * a) = a := by
      calc
        d * (d * a) = d ^ 2 * a := by ring
        _ = a := by rw [hd, one_mul]
    rw [hprod]
    ring
  · rw [rankOneDeterminant A hA U V]
    change A.det * (1 + g) * (b + a - (d + 1) * ((d + 1) * a) * g') -
        A.det * (b - d * (d * a) * g) = a * A.det + (b - 2 * d * a) * (A.det * g)
    have hexpand : A.det * (1 + g) *
        (b + a - (d + 1) * ((d + 1) * a) * g') =
        A.det * (1 + g) * (b + a) - A.det * (d + 1) ^ 2 * a * ((1 + g) * g') := by ring
    rw [hexpand, hscale]
    ring

open Polynomial

universe u

private theorem extendedPolynomialPair {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ[X]) (U : Matrix ι Unit ℤ[X]) (V : Matrix Unit ι ℤ[X])
    (hA : A.det ≠ 0) (hB : (A + U * V).det ≠ 0)
    (b d a : ℤ[X]) (hd : d ^ 2 = 1) :
    let p := A.det
    let r := (A + U * V).det - p
    let B := Matrix.fromBlocks A ((d * a) • U) (d • V) (Matrix.of fun _ _ : Unit => b)
    let C := Matrix.fromBlocks (A + U * V) (((d + 1) * a) • U) ((d + 1) • V)
      (Matrix.of fun _ _ : Unit => b + a)
    B.det = b * p - a * r ∧ C.det - B.det = a * p + (b - 2 * d * a) * r := by
  dsimp only
  let f := algebraMap ℤ[X] (FractionRing ℤ[X])
  have hf : Function.Injective f := IsFractionRing.injective ℤ[X] _
  have hdet {ν : Type u} [Fintype ν] [DecidableEq ν] (M : Matrix ν ν ℤ[X]) :
      f M.det = (M.map f).det := by
    simpa only [RingHom.mapMatrix_apply] using RingHom.map_det f M
  have ha' : IsUnit (A.map f).det := by
    rw [isUnit_iff_ne_zero, ← hdet]
    exact fun h => hA (hf (h.trans (map_zero f).symm))
  have hsum : (A + U * V).map f = A.map f + U.map f * V.map f := by
    rw [Matrix.map_add f (map_add f), Matrix.map_mul]
  have hb' : IsUnit (A.map f + U.map f * V.map f).det := by
    rw [← hsum, isUnit_iff_ne_zero, ← hdet]
    exact fun h => hB (hf (h.trans (map_zero f).symm))
  have hd' : (f d) ^ 2 = 1 := by rw [← map_pow, hd, map_one]
  have hblock (M : Matrix ι ι ℤ[X]) (g l r : ℤ[X]) :
      (Matrix.fromBlocks M (r • U) (l • V) (Matrix.of fun _ _ : Unit => g)).map f =
        Matrix.fromBlocks (M.map f) (f r • U.map f) (f l • V.map f)
          (Matrix.of fun _ _ : Unit => f g) := by
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, smul_eq_mul]
  have h := extendedPair (A.map f) (U.map f) (V.map f) ha' hb' (f b) (f d) (f a) hd'
  dsimp only at h
  constructor
  · apply hf
    rw [hdet, hblock, map_mul, map_sub]
    simpa only [map_mul, map_sub, hdet, hsum] using h.1
  · apply hf
    rw [map_sub, hdet, hdet, hblock, hblock, hsum]
    simpa only [map_mul, map_sub, map_add, map_one, map_ofNat, hdet, hsum] using h.2

open Matrix CGraphSeidelIntegrality
open scoped Classical

private def BlockIndex : List ℕ → Type
  | [] => PEmpty
  | _ :: rest => BlockIndex rest ⊕ Unit

private instance blockIndexFintype : (rev : List ℕ) → Fintype (BlockIndex rev)
  | [] => inferInstanceAs (Fintype PEmpty)
  | _ :: rest => by
    change Fintype (BlockIndex rest ⊕ Unit)
    letI := blockIndexFintype rest
    infer_instance

private instance blockIndexDecidableEq : (rev : List ℕ) → DecidableEq (BlockIndex rev)
  | [] => inferInstanceAs (DecidableEq PEmpty)
  | _ :: rest => by
    change DecidableEq (BlockIndex rest ⊕ Unit)
    letI := blockIndexDecidableEq rest
    infer_instance

private def vertexBlock : (rev : List ℕ) → Vertices rev → BlockIndex rev
  | [], u => PEmpty.elim u
  | _ :: rest, Sum.inl u => Sum.inl (vertexBlock rest u)
  | _ :: _, Sum.inr _ => Sum.inr ()

private def blockSign : (rev : List ℕ) → BlockIndex rev → ℤ
  | [], i => PEmpty.elim i
  | _ :: rest, Sum.inl i => -blockSign rest i
  | _ :: _, Sum.inr _ => 1

private def entries : (rev : List ℕ) → Matrix (BlockIndex rev) (BlockIndex rev) ℤ
  | [] => 0
  | _ :: rest => Matrix.fromBlocks (-entries rest) (Matrix.of fun _ _ => -1)
      (Matrix.of fun _ _ => -1) (Matrix.of fun _ _ => 1)

private theorem signs_one_or_neg (rev : List ℕ) (i : BlockIndex rev) :
    blockSign rev i = 1 ∨ blockSign rev i = -1 := by
  induction rev with
  | nil => exact PEmpty.elim i
  | cons a rest ih =>
    change BlockIndex rest ⊕ Unit at i
    cases i with
    | inl i =>
      rcases ih i with h | h <;> simp [blockSign, h]
    | inr i => exact Or.inl rfl

private theorem verticesSurject (rev : List ℕ) (hrev : ∀ a ∈ rev, 0 < a) :
    Function.Surjective (vertexBlock rev) := by
  induction rev with
  | nil => exact fun i => PEmpty.elim i
  | cons a rest ih =>
    intro i
    change BlockIndex rest ⊕ Unit at i
    cases i with
    | inl i =>
      obtain ⟨u, hu⟩ := ih (fun i hi => hrev _ (List.mem_cons_of_mem _ hi)) i
      exact ⟨Sum.inl u, congrArg Sum.inl hu⟩
    | inr i =>
      cases i
      exact ⟨Sum.inr ⟨0, hrev a (by simp)⟩, rfl⟩

private theorem seidel_eq {V : Type} (G : SimpleGraph V) (u v : V) :
    seidelMatrix G u v = if u = v then 0 else if G.Adj u v then -1 else 1 := by
  classical
  by_cases he : u = v
  · subst v
    simp [seidelMatrix, SimpleGraph.adjMatrix_apply]
  · by_cases ha : G.Adj u v <;>
      norm_num [seidelMatrix, Matrix.one_apply, SimpleGraph.adjMatrix_apply, he, ha]

private theorem cographEntries (rev : List ℕ) (u v : Vertices rev) :
    seidelMatrix (reverseCGraph rev) u v =
      (entries rev (vertexBlock rev u) (vertexBlock rev v) : ℝ) -
        if u = v then (blockSign rev (vertexBlock rev u) : ℝ) else 0 := by
  classical
  induction rev with
  | nil => exact PEmpty.elim u
  | cons a rest ih =>
    rw [seidel_eq (reverseCGraph (a :: rest)) u v]
    change Vertices rest ⊕ Fin a at u v
    let G : SimpleGraph (Vertices rest ⊕ Fin a) :=
      ((reverseCGraph rest).sum (⊤ : SimpleGraph (Fin a)))ᶜ
    change @ite ℝ ((u : Vertices rest ⊕ Fin a) = v) (Classical.propDecidable _) 0
        (@ite ℝ (G.Adj u v) (Classical.propDecidable _) (-1) 1) =
      (entries (a :: rest) (vertexBlock (a :: rest) u) (vertexBlock (a :: rest) v) : ℝ) -
        @ite ℝ ((u : Vertices rest ⊕ Fin a) = v) (Classical.propDecidable _)
          (blockSign (a :: rest) (vertexBlock (a :: rest) u) : ℝ) 0
    dsimp only [G]
    cases u <;> cases v
    · rename_i u v
      simp only [SimpleGraph.compl_adj, SimpleGraph.sum_adj_inl, Sum.inl.injEq, vertexBlock,
        blockSign, entries, Matrix.fromBlocks_apply₁₁, Matrix.neg_apply, Int.cast_neg]
      have h := ih u v
      rw [seidel_eq] at h
      by_cases he : u = v <;> by_cases ha : (reverseCGraph rest).Adj u v <;>
        simp [he, ha] at h ⊢ <;> linarith
    · rename_i u v
      norm_num [SimpleGraph.compl_adj, vertexBlock, entries]
    · rename_i u v
      norm_num [SimpleGraph.compl_adj, vertexBlock, entries]
    · rename_i u v
      by_cases he : u = v <;>
        norm_num [SimpleGraph.compl_adj, SimpleGraph.sum_adj_inr, vertexBlock, blockSign, entries,
          he]

private def blockSize : (rev : List ℕ) → BlockIndex rev → ℕ
  | [], i => PEmpty.elim i
  | _ :: rest, Sum.inl i => blockSize rest i
  | a :: _, Sum.inr _ => a

private theorem leftFiberCount {A B I : Type} [Fintype A] [Fintype B] [DecidableEq I]
    (f : A → I) (i : I) :
    (Finset.univ.filter fun v : A ⊕ B =>
      Sum.elim (Sum.inl ∘ f) (fun _ => Sum.inr ()) v = Sum.inl i).card =
      (Finset.univ.filter fun v : A => f v = i).card := by
  let s : Finset A := Finset.univ.filter fun v => f v = i
  have hf : (Finset.univ.filter fun v : A ⊕ B =>
      Sum.elim (Sum.inl ∘ f) (fun _ => Sum.inr ()) v = Sum.inl i) =
        s.disjSum (∅ : Finset B) := by
    ext v
    cases v <;> simp [s]
  rw [hf, Finset.card_disjSum]
  simp [s]

private theorem rightFiberCount {A B I : Type} [Fintype A] [Fintype B] [DecidableEq I]
    (f : A → I) :
    (Finset.univ.filter fun v : A ⊕ B =>
      Sum.elim (Sum.inl ∘ f) (fun _ => Sum.inr ()) v = Sum.inr ()).card = Fintype.card B := by
  have hf : (Finset.univ.filter fun v : A ⊕ B =>
      Sum.elim (Sum.inl ∘ f) (fun _ => Sum.inr ()) v = Sum.inr ()) =
        (∅ : Finset A).disjSum (Finset.univ : Finset B) := by
    ext v
    cases v <;> simp
  rw [hf, Finset.card_disjSum]
  simp

private theorem blockFiberCard (rev : List ℕ) (i : BlockIndex rev) :
    (Finset.univ.filter fun v : Vertices rev => vertexBlock rev v = i).card = blockSize rev i := by
  induction rev with
  | nil => exact PEmpty.elim i
  | cons a rest ih =>
    let f : Vertices rest ⊕ Fin a → BlockIndex rest ⊕ Unit :=
      Sum.elim (Sum.inl ∘ vertexBlock rest) (fun _ => Sum.inr ())
    have hf (v : Vertices rest ⊕ Fin a) :
        (vertexBlock (a :: rest) v : BlockIndex rest ⊕ Unit) = f v := by
      cases v <;> rfl
    change BlockIndex rest ⊕ Unit at i
    cases i with
    | inl i =>
      let s : Finset (Vertices rest ⊕ Fin a) := Finset.univ.filter fun v => f v = Sum.inl i
      have hcard : s.card = blockSize rest i :=
        (leftFiberCount (B := Fin a) (vertexBlock rest) i).trans (ih i)
      change _ = blockSize rest i
      apply Eq.trans _ hcard
      apply congrArg Finset.card
      ext v
      have he : (show Vertices rest ⊕ Fin a from v) ∈ s ↔ f v = Sum.inl i :=
        (Finset.mem_filter (p := fun z : Vertices rest ⊕ Fin a => f z = Sum.inl i)).trans
          (and_iff_right (Finset.mem_univ _))
      have hold := @Finset.mem_filter (Vertices (a :: rest))
        (fun z => vertexBlock (a :: rest) z = Sum.inl i)
        (fun z => blockIndexDecidableEq (a :: rest) (vertexBlock (a :: rest) z) (Sum.inl i))
        Finset.univ v
      exact (hold.trans (and_iff_right (Finset.mem_univ _))).trans
        ((congrArg (fun z => z = Sum.inl i) (hf v)).to_iff.trans he.symm)
    | inr i =>
      cases i
      let s : Finset (Vertices rest ⊕ Fin a) := Finset.univ.filter fun v => f v = Sum.inr ()
      have hcard : s.card = a :=
        (rightFiberCount (B := Fin a) (vertexBlock rest)).trans (Fintype.card_fin a)
      change _ = a
      apply Eq.trans _ hcard
      apply congrArg Finset.card
      ext v
      have he : (show Vertices rest ⊕ Fin a from v) ∈ s ↔ f v = Sum.inr () :=
        (Finset.mem_filter (p := fun z : Vertices rest ⊕ Fin a => f z = Sum.inr ())).trans
          (and_iff_right (Finset.mem_univ _))
      have hold := @Finset.mem_filter (Vertices (a :: rest))
        (fun z => vertexBlock (a :: rest) z = Sum.inr ())
        (fun z => blockIndexDecidableEq (a :: rest) (vertexBlock (a :: rest) z) (Sum.inr ()))
        Finset.univ v
      exact (hold.trans (and_iff_right (Finset.mem_univ _))).trans
        ((congrArg (fun z => z = Sum.inr ()) (hf v)).to_iff.trans he.symm)

private def quotientInt (rev : List ℕ) : Matrix (BlockIndex rev) (BlockIndex rev) ℤ :=
  Matrix.of fun i j => entries rev i j * (blockSize rev j : ℤ) -
    if i = j then blockSign rev i else 0

private theorem quotientStep (a : ℕ) (rest : List ℕ) :
    quotientInt (a :: rest) = Matrix.fromBlocks (-quotientInt rest)
      (Matrix.of fun _ _ => -(a : ℤ))
      (Matrix.of fun (_ : Unit) j => -(blockSize rest j : ℤ))
      (Matrix.of fun (_ _ : Unit) => (a : ℤ) - 1) := by
  ext i j
  change BlockIndex rest ⊕ Unit at i j
  let q : Matrix (BlockIndex rest ⊕ Unit) (BlockIndex rest ⊕ Unit) ℤ :=
    Matrix.fromBlocks (-quotientInt rest)
      (Matrix.of fun _ _ => -(a : ℤ))
      (Matrix.of fun (_ : Unit) j => -(blockSize rest j : ℤ))
      (Matrix.of fun (_ _ : Unit) => (a : ℤ) - 1)
  change (entries (a :: rest) i j * (blockSize (a :: rest) j : ℤ) -
    @ite ℤ ((i : BlockIndex rest ⊕ Unit) = j) (blockIndexDecidableEq (a :: rest) i j)
      (blockSign (a :: rest) i) 0) = q i j
  cases i <;> cases j
  · rename_i i j
    by_cases h : i = j
    · simp [q, quotientInt, entries, blockSize, blockSign, h]
      ring
    · simp [q, quotientInt, entries, blockSize, h]
  · simp [q, entries, blockSize]
  · simp [q, entries, blockSize]
  · rename_i i j
    cases i
    cases j
    simp [q, entries, blockSize, blockSign]

private def signedQuotient (rev : List ℕ) (positive : Bool) :
    Matrix (BlockIndex rev) (BlockIndex rev) ℤ :=
  if positive then quotientInt rev else -quotientInt rev

private theorem signedQuotientStep (a : ℕ) (rest : List ℕ) (positive : Bool) :
    signedQuotient (a :: rest) positive = Matrix.fromBlocks (signedQuotient rest (!positive))
      (Matrix.of fun _ _ => -(if positive then 1 else (-1 : ℤ)) * (a : ℤ))
      (Matrix.of fun (_ : Unit) j => -(if positive then 1 else (-1 : ℤ)) * (blockSize rest j : ℤ))
      (Matrix.of fun (_ _ : Unit) => (if positive then 1 else (-1 : ℤ)) * ((a : ℤ) - 1)) := by
  cases positive
  · change -quotientInt (a :: rest) = _
    refine (congrArg (fun M : Matrix (BlockIndex rest ⊕ Unit) _ ℤ => -M)
      (quotientStep a rest)).trans ?_
    change -Matrix.fromBlocks (-quotientInt rest) (Matrix.of fun _ _ => -(a : ℤ))
      (Matrix.of fun (_ : Unit) j => -(blockSize rest j : ℤ))
      (Matrix.of fun (_ _ : Unit) => (a : ℤ) - 1) = _
    rw [Matrix.fromBlocks_neg]
    simp only [Bool.not_false, signedQuotient, ite_true, Bool.false_eq_true, ite_false, neg_neg,
      one_mul, neg_one_mul]
    congr 1 <;> ext i j <;> simp
  · change quotientInt (a :: rest) = _
    simpa [signedQuotient] using quotientStep a rest

private noncomputable def rankColumn (rev : List ℕ) : Matrix (BlockIndex rev) Unit ℤ[X] :=
  Matrix.of fun _ _ => 1

private noncomputable def rankRow (rev : List ℕ) : Matrix Unit (BlockIndex rev) ℤ[X] :=
  Matrix.of fun _ j => C (blockSize rev j : ℤ)

private def rankPerturbation (rev : List ℕ) : Matrix (BlockIndex rev) (BlockIndex rev) ℤ :=
  Matrix.of fun _ j => (blockSize rev j : ℤ)

private theorem perturbation_apply (rev : List ℕ) (i j : BlockIndex rev) :
    (rankColumn rev * rankRow rev) i j = C (rankPerturbation rev i j) := by
  simp [rankColumn, rankRow, rankPerturbation, Matrix.mul_apply]

private theorem charmatrix_rank (rev : List ℕ) (M : Matrix (BlockIndex rev) (BlockIndex rev) ℤ) :
    M.charmatrix + rankColumn rev * rankRow rev =
      (M - rankPerturbation rev).charmatrix := by
  ext i j
  simp [Matrix.charmatrix_apply, perturbation_apply]
  ring

private theorem charmatrixStep (a : ℕ) (rest : List ℕ) (positive : Bool) :
    let d : ℤ := if positive then 1 else -1
    let b := (X : ℤ[X]) - C (d * ((a : ℤ) - 1))
    (signedQuotient (a :: rest) positive).charmatrix =
      Matrix.fromBlocks (signedQuotient rest (!positive)).charmatrix
        ((C d * C (a : ℤ)) • rankColumn rest) (C d • rankRow rest)
        (Matrix.of fun (_ _ : Unit) => b) := by
  let d : ℤ := if positive then 1 else -1
  let B : Matrix (BlockIndex rest) Unit ℤ := Matrix.of fun _ _ => -d * (a : ℤ)
  let V : Matrix Unit (BlockIndex rest) ℤ := Matrix.of fun _ j => -d * (blockSize rest j : ℤ)
  let D : Matrix Unit Unit ℤ := Matrix.of fun _ _ => d * ((a : ℤ) - 1)
  refine (congrArg (Matrix.charmatrix (n := BlockIndex rest ⊕ Unit))
    (signedQuotientStep a rest positive)).trans ?_
  change (Matrix.fromBlocks (signedQuotient rest (!positive)) B V D).charmatrix = _
  rw [Matrix.charmatrix_fromBlocks]
  congr 1
  · apply Matrix.ext
    intro i j
    cases positive <;> simp [B, d, rankColumn, Matrix.smul_apply, smul_eq_mul]
  · apply Matrix.ext
    intro i j
    cases positive <;> simp [V, d, rankRow, Matrix.smul_apply, smul_eq_mul]

private theorem perturbedCharmatrixStep (a : ℕ) (rest : List ℕ) (positive : Bool) :
    let d : ℤ := if positive then 1 else -1
    let b := (X : ℤ[X]) - C (d * ((a : ℤ) - 1))
    (signedQuotient (a :: rest) positive).charmatrix +
        rankColumn (a :: rest) * rankRow (a :: rest) =
      Matrix.fromBlocks ((signedQuotient rest (!positive)).charmatrix +
          rankColumn rest * rankRow rest)
        (((C d + 1) * C (a : ℤ)) • rankColumn rest) ((C d + 1) • rankRow rest)
        (Matrix.of fun (_ _ : Unit) => b + C (a : ℤ)) := by
  dsimp only
  let P : Matrix (BlockIndex rest ⊕ Unit) (BlockIndex rest ⊕ Unit) ℤ[X] :=
    rankColumn (a :: rest) * rankRow (a :: rest)
  let E : Matrix (BlockIndex rest ⊕ Unit) (BlockIndex rest ⊕ Unit) ℤ[X] :=
    (signedQuotient (a :: rest) positive).charmatrix
  change E + P = _
  refine (congrArg (fun M => M + P) (charmatrixStep a rest positive)).trans ?_
  have hp (i j : BlockIndex rest ⊕ Unit) : P i j = C (blockSize (a :: rest) j : ℤ) :=
    perturbation_apply (a :: rest) i j
  have hr (i j : BlockIndex rest) :
      (rankColumn rest * rankRow rest) i j = C (blockSize rest j : ℤ) :=
    perturbation_apply rest i j
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, hp]
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, hr, blockSize]
  all_goals
    simp only [Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      blockSize, Matrix.of_apply, rankColumn, rankRow,
      Matrix.smul_apply, smul_eq_mul, mul_one]
  all_goals ring

private theorem prefixPolynomials_eq (rev : List ℕ) (positive : Bool) :
    signedPrefixPolynomials rev positive =
      ((signedQuotient rev positive).charpoly,
        ((signedQuotient rev positive).charmatrix + rankColumn rev * rankRow rev).det -
          (signedQuotient rev positive).charpoly) := by
  induction rev generalizing positive with
  | nil =>
    have : IsEmpty (BlockIndex []) := inferInstanceAs (IsEmpty PEmpty)
    simp [signedPrefixPolynomials, Matrix.charpoly, Matrix.det_isEmpty]
  | cons a rest ih =>
    let M := signedQuotient rest (!positive)
    let U := rankColumn rest
    let V := rankRow rest
    let d : ℤ := if positive then 1 else -1
    let b := (X : ℤ[X]) - C (d * ((a : ℤ) - 1))
    have hA : M.charmatrix.det ≠ 0 := M.charpoly_monic.ne_zero
    have hB : (M.charmatrix + U * V).det ≠ 0 := by
      change (M.charmatrix + rankColumn rest * rankRow rest).det ≠ 0
      rw [charmatrix_rank]
      exact (Matrix.charpoly_monic (M - rankPerturbation rest)).ne_zero
    have hd : (C d : ℤ[X]) ^ 2 = 1 := by cases positive <;> norm_num [d]
    have h := extendedPolynomialPair M.charmatrix U V hA hB b (C d) (C (a : ℤ)) hd
    have h₁ := congrArg (Matrix.det (n := BlockIndex rest ⊕ Unit))
      (charmatrixStep a rest positive)
    have h₂ := congrArg (Matrix.det (n := BlockIndex rest ⊕ Unit))
      (perturbedCharmatrixStep a rest positive)
    change (signedQuotient (a :: rest) positive).charpoly = _ at h₁
    rw [signedPrefixPolynomials, ih (!positive)]
    dsimp only
    apply Prod.ext
    · exact (h₁.trans h.1).symm
    · symm
      refine (congrArg₂ (fun x y : ℤ[X] => x - y) h₂ h₁).trans ?_
      have hC : (2 : ℤ[X]) * C d * C (a : ℤ) = C (2 * d * (a : ℤ)) := by
        simp only [map_mul, map_ofNat]
      have hdet := h.2
      rw [hC] at hdet
      exact hdet

private def fullBlockMatrix {V ι : Type*} [DecidableEq V] (block : V → ι)
    (entries : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix V V ℝ :=
  Matrix.of fun v w => entries (block v) (block w) - if v = w then d (block v) else 0

private theorem blockMulVec {V ι : Type*} [Fintype V] [DecidableEq V] (block : V → ι)
    (entries : Matrix ι ι ℝ) (d : ι → ℝ) (x : V → ℝ) (v : V) :
    (fullBlockMatrix block entries d *ᵥ x) v =
      ∑ w, entries (block v) (block w) * x w - d (block v) * x v := by
  simp only [Matrix.mulVec, dotProduct, fullBlockMatrix, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul]
  simp

private theorem eigenvectorConstantOnBlocks {V ι : Type*} [Fintype V] [DecidableEq V]
    (block : V → ι) (entries : Matrix ι ι ℝ) (d : ι → ℝ)
    (x : V → ℝ) (eigenvalue : ℝ) (hx : fullBlockMatrix block entries d *ᵥ x = eigenvalue • x)
    (v w : V) (hblock : block v = block w) (heigenvalue : eigenvalue + d (block v) ≠ 0) : x v = x w := by
  have hv := congrFun hx v
  have hw := congrFun hx w
  simp only [blockMulVec, Pi.smul_apply, smul_eq_mul] at hv hw
  rw [← hblock] at hw
  have hzero : (eigenvalue + d (block v)) * (x v - x w) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left heigenvalue)

private def blockCard {V ι : Type*} [Fintype V] [DecidableEq ι] (block : V → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun v => block v = i).card

private def quotientMatrix {V ι : Type*} [Fintype V] [DecidableEq ι] (block : V → ι)
    (entries : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => entries i j * (blockCard block j : ℝ) - if i = j then d i else 0

private theorem liftMulVec {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (block : V → ι)
    (entries : Matrix ι ι ℝ) (d : ι → ℝ) (x : ι → ℝ) (v : V) :
    (fullBlockMatrix block entries d *ᵥ (x ∘ block)) v =
      (quotientMatrix block entries d *ᵥ x) (block v) := by
  rw [blockMulVec]
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, quotientMatrix, Matrix.of_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  congr 1
  calc
    _ = ∑ i : ι, ∑ w ∈ (Finset.univ.filter fun w : V => block w = i),
        entries (block v) (block w) * x (block w) := by
      exact (Finset.sum_fiberwise Finset.univ block _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hterms : ∑ w ∈ (Finset.univ.filter fun w : V => block w = i),
          entries (block v) (block w) * x (block w) =
          ∑ _w ∈ (Finset.univ.filter fun w : V => block w = i),
            entries (block v) i * x i := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [(Finset.mem_filter.mp hw).2]
      rw [hterms, Finset.sum_const, blockCard, nsmul_eq_mul]
      ring

private theorem eigenvectorsThroughQuotient {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (block : V → ι) (hblock : Function.Surjective block)
    (entries : Matrix ι ι ℝ) (d : ι → ℝ) (eigenvalue : ℝ)
    (hout : ∀ i, eigenvalue + d i ≠ 0) :
    (∃ x : V → ℝ, x ≠ 0 ∧ fullBlockMatrix block entries d *ᵥ x = eigenvalue • x) ↔
      ∃ y : ι → ℝ, y ≠ 0 ∧ quotientMatrix block entries d *ᵥ y = eigenvalue • y := by
  constructor
  · rintro ⟨x, hnonzero, hx⟩
    obtain ⟨representative, hrep⟩ := hblock.hasRightInverse
    let y := x ∘ representative
    have hx_lift : x = y ∘ block := by
      funext v
      exact eigenvectorConstantOnBlocks block entries d x eigenvalue hx v (representative (block v))
        (hrep (block v)).symm (hout (block v))
    refine ⟨y, ?_, ?_⟩
    · intro h
      apply hnonzero
      rw [hx_lift, h]
      rfl
    · funext i
      obtain ⟨v, rfl⟩ := hblock i
      rw [← liftMulVec, ← hx_lift, hx, hx_lift]
      rfl
  · rintro ⟨y, hnonzero, hy⟩
    refine ⟨y ∘ block, ?_, ?_⟩
    · intro h
      apply hnonzero
      funext i
      obtain ⟨v, rfl⟩ := hblock i
      exact congrFun h v
    · funext v
      rw [liftMulVec, hy]
      rfl

private theorem matrixSpectrumAsEigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (eigenvalue : ℝ) :
    eigenvalue ∈ spectrum ℝ M ↔ ∃ x : V → ℝ, x ≠ 0 ∧ M *ᵥ x = eigenvalue • x := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hxmem, hxno⟩ := h.exists_hasEigenvector
    exact ⟨x, hxno, Module.End.mem_eigenspace_iff.mp hxmem⟩
  · rintro ⟨x, hxno, hxx⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hxx, hxno⟩

private theorem blockSpectrumAwayFromDiagonals {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (block : V → ι) (hblock : Function.Surjective block)
    (entries : Matrix ι ι ℝ) (d : ι → ℝ) (eigenvalue : ℝ)
    (hout : ∀ i, eigenvalue + d i ≠ 0) :
    eigenvalue ∈ spectrum ℝ (fullBlockMatrix block entries d) ↔
      eigenvalue ∈ spectrum ℝ (quotientMatrix block entries d) := by
  rw [matrixSpectrumAsEigenvector, matrixSpectrumAsEigenvector]
  exact eigenvectorsThroughQuotient block hblock entries d eigenvalue hout

open scoped BigOperators RealInnerProductSpace

private theorem dotSelfPositive {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) ?_
  exact Ne.symm (mt dotProduct_self_eq_zero.mp hx)

private theorem dot_fromBlocks {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (w : ι → ℝ) (δ : ℝ) (x : ι ⊕ Unit → ℝ) :
    x ⬝ᵥ (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => w i)
      (Matrix.of fun (_ : Unit) i => w i) (Matrix.of fun (_ _ : Unit) => δ) *ᵥ x) =
      (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
        2 * ((x ∘ Sum.inl) ⬝ᵥ w) * x (Sum.inr ()) + δ * x (Sum.inr ()) ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Function.comp_apply]
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc (x (Sum.inl _)) (w _)]
  rw [← Finset.sum_mul]
  have h : ∑ i : ι, w i * x (Sum.inl i) = ∑ i : ι, x (Sum.inl i) * w i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

private theorem entrywisePrefixBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (a : ι → ℝ) (x : ι → ℝ)
    (ha : ∀ i, 1 ≤ a i)
    (hdiag : ∀ i, |A i i| ≤ a i - 1)
    (hoff : ∀ i j, i ≠ j → |A i j| ≤ Real.sqrt (a i) * Real.sqrt (a j)) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ ((∑ i, a i) - 1) * (x ⬝ᵥ x) := by
  classical
  let B : ι → ι → ℝ := fun i j =>
    (a j * (x i)^2 + a i * (x j)^2) / 2 - if i = j then (x i)^2 else 0
  have hterm (i j : ι) : |x i * (A i j * x j)| ≤ B i j := by
    rw [abs_mul, abs_mul]
    by_cases hij : i = j
    · subst j
      simp only [B, ite_true]
      have h := mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg |x i|)
      rw [sq_abs] at h
      calc
        |x i| * (|A i i| * |x i|) = |A i i| * (x i)^2 := by
          rw [← sq_abs (x i)]
          ring
        _ ≤ _ := by linarith
    · simp only [B, hij, ite_false, sub_zero]
      have hx := Real.sq_sqrt (by linarith [ha i] : 0 ≤ a i)
      have hy := Real.sq_sqrt (by linarith [ha j] : 0 ≤ a j)
      calc
        |x i| * (|A i j| * |x j|) ≤
            |x i| * ((Real.sqrt (a i) * Real.sqrt (a j)) * |x j|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hoff i j hij) (abs_nonneg _))
            (abs_nonneg _)
        _ ≤ _ := by
          have h := sq_nonneg (Real.sqrt (a j) * |x i| - Real.sqrt (a i) * |x j|)
          rw [sub_sq, mul_pow, mul_pow, hx, hy, sq_abs, sq_abs] at h
          nlinarith only [h]
  have hsum : ∑ i, ∑ j, B i j = ((∑ i, a i) - 1) * (x ⬝ᵥ x) := by
    simp only [B, dotProduct, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← pow_two]
    ring
  rw [← hsum]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)

private theorem extensionLowerBound {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (w : ι → ℝ) (s b : ℝ) (hs : 1 ≤ s) (hw : w ⬝ᵥ w = b * s)
    (hA : ∀ x : ι → ℝ, |x ⬝ᵥ (A *ᵥ x)| ≤ (s - 1) * (x ⬝ᵥ x))
    (x : ι ⊕ Unit → ℝ) :
    -2 * s * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Matrix.fromBlocks A
      (Matrix.of fun i (_ : Unit) => w i) (Matrix.of fun (_ : Unit) i => w i)
      (Matrix.of fun (_ _ : Unit) => b - 1) *ᵥ x) := by
  let z := x ∘ Sum.inl
  let y := x (Sum.inr ())
  have hx : x ⬝ᵥ x = z ⬝ᵥ z + y ^ 2 := by
    simp [dotProduct, z, y, Fintype.sum_sum_type, pow_two]
  have hn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
  have hcross : 0 ≤ s * (z ⬝ᵥ z) + 2 * (z ⬝ᵥ w) * y + b * y ^ 2 := by
    have hsum : ∑ i, (s * z i + w i * y)^2 =
        s * (s * (z ⬝ᵥ z) + 2 * (z ⬝ᵥ w) * y) + (w ⬝ᵥ w) * y ^ 2 := by
      have hmid : (∑ i, 2 * (s * z i) * (w i * y)) =
          (2 * s * y) * (∑ i, z i * w i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hmid, dotProduct, ← pow_two]
      ring
    have h := Finset.sum_nonneg (s := Finset.univ) fun (i : ι) _ =>
      sq_nonneg (s * z i + w i * y)
    rw [hsum, hw] at h
    apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < s)
    linarith only [h]
  have hprefix := (abs_le.mp (hA z)).1
  rw [dot_fromBlocks, hx]
  change -2 * s * (z ⬝ᵥ z + y ^ 2) ≤
    z ⬝ᵥ (A *ᵥ z) + 2 * (z ⬝ᵥ w) * y + (b - 1) * y ^ 2
  nlinarith only [hcross, hprefix, hn, mul_nonneg (by linarith : 0 ≤ 2 * s - 1) (sq_nonneg y)]

private theorem atMostOneAbove {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ} (hA : A.IsHermitian) (c : ℝ)
    (hcut : ∀ x : ι ⊕ Unit → ℝ, x (Sum.inr ()) = 0 → x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x))
    {i j : ι ⊕ Unit} (hi : c < hA.eigenvalues i) (hj : c < hA.eigenvalues j) : i = j := by
  by_contra hne
  let u : ι ⊕ Unit → ℝ := ⇑(hA.eigenvectorBasis i)
  let v : ι ⊕ Unit → ℝ := ⇑(hA.eigenvectorBasis j)
  have hort (k l : ι ⊕ Unit) :
      (⇑(hA.eigenvectorBasis k)) ⬝ᵥ (⇑(hA.eigenvectorBasis l)) = if l = k then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) l k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa only [star_trivial] using h
  have hu : u ⬝ᵥ u = 1 := by
    simpa [u] using hort i i
  have hv : v ⬝ᵥ v = 1 := by
    simpa [v] using hort j j
  have huv : u ⬝ᵥ v = 0 := by
    simpa [u, v, Ne.symm hne] using hort i j
  have hvu := (dotProduct_comm v u).trans huv
  have ha : ∀ p q : ℝ, (p • u + q • v) ⬝ᵥ (A *ᵥ (p • u + q • v)) =
      hA.eigenvalues i * p ^ 2 + hA.eigenvalues j * q ^ 2 := by
    intro p q
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change ((p • u) + q • v) ⬝ᵥ (p • (A *ᵥ u) + q • (A *ᵥ v)) = _
    have hAu : A *ᵥ u = hA.eigenvalues i • u := hA.mulVec_eigenvectorBasis i
    have hAv : A *ᵥ v = hA.eigenvalues j • v := hA.mulVec_eigenvectorBasis j
    rw [hAu, hAv]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      hu, hv, huv, hvu, smul_eq_mul]
    ring
  have hz : ∀ p q : ℝ, (p • u + q • v) ⬝ᵥ (p • u + q • v) = p ^ 2 + q ^ 2 := by
    intro p q
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      hu, hv, huv, hvu, smul_eq_mul]
    ring
  have hvanish (p q : ℝ) (h : (p • u + q • v) (Sum.inr ()) = 0) : p = 0 ∧ q = 0 := by
    have hc := hcut (p • u + q • v) h
    rw [ha, hz] at hc
    have hp : 0 ≤ (hA.eigenvalues i - c) * p ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hi.le) (sq_nonneg p)
    have hq : 0 ≤ (hA.eigenvalues j - c) * q ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hj.le) (sq_nonneg q)
    have h₁ : (hA.eigenvalues i - c) * p ^ 2 = 0 := by linarith only [hc, hp, hq]
    have h₂ : (hA.eigenvalues j - c) * q ^ 2 = 0 := by linarith only [hc, hp, hq]
    exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hi.ne')),
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hj.ne'))⟩
  have he := hvanish (v (Sum.inr ())) (-u (Sum.inr ())) (by simp [mul_comm])
  have ht := hvanish 1 0 (by simpa using (neg_eq_zero.mp he.2))
  exact one_ne_zero ht.1

private theorem entriesProperties (rev : List ℕ) :
    (∀ i j, entries rev i j = entries rev j i) ∧
    (∀ i j, |entries rev i j| = 1) ∧
    (∀ i, entries rev i i = blockSign rev i) := by
  induction rev with
  | nil =>
    exact ⟨fun i => PEmpty.elim i, fun i => PEmpty.elim i, fun i => PEmpty.elim i⟩
  | cons a rest ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      change BlockIndex rest ⊕ Unit at i j
      cases i <;> cases j <;> simp [entries, ih.1]
    · intro i j
      change BlockIndex rest ⊕ Unit at i j
      cases i <;> cases j <;> simp [entries, ih.2.1]
    · intro i
      change BlockIndex rest ⊕ Unit at i
      cases i <;> simp [entries, blockSign, ih.2.2]

private theorem blockSize_mem (rev : List ℕ) (i : BlockIndex rev) : blockSize rev i ∈ rev := by
  induction rev with
  | nil => exact PEmpty.elim i
  | cons a rest ih =>
    change BlockIndex rest ⊕ Unit at i
    cases i with
    | inl i => exact List.mem_cons_of_mem _ (ih i)
    | inr i => exact List.mem_cons_self

private theorem sumBlockSize (rev : List ℕ) :
    ∑ i : BlockIndex rev, (blockSize rev i : ℝ) = (rev.sum : ℝ) := by
  induction rev with
  | nil =>
    have : IsEmpty (BlockIndex []) := inferInstanceAs (IsEmpty PEmpty)
    simp
  | cons a rest ih =>
    change (∑ i : BlockIndex rest ⊕ Unit, (blockSize (a :: rest) i : ℝ)) = _
    simp [Fintype.sum_sum_type, blockSize, ih, add_comm]

private theorem cardBlockIndex (rev : List ℕ) : Fintype.card (BlockIndex rev) = rev.length := by
  induction rev with
  | nil => exact Fintype.card_pempty
  | cons a rest ih =>
    change Fintype.card (BlockIndex rest ⊕ Unit) = _
    simp [ih]

private noncomputable def normalizedQuotient (rev : List ℕ) :
    Matrix (BlockIndex rev) (BlockIndex rev) ℝ :=
  Matrix.of fun i j => (entries rev i j : ℝ) * Real.sqrt (blockSize rev i : ℝ) *
    Real.sqrt (blockSize rev j : ℝ) - if i = j then (blockSign rev i : ℝ) else 0

private theorem normalizedHermitian (rev : List ℕ) : (normalizedQuotient rev).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [normalizedQuotient, Matrix.of_apply, star_trivial, (entriesProperties rev).1 j i]
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h]
    ring

private theorem normalizedCharpoly (rev : List ℕ) (hrev : ∀ a ∈ rev, 0 < a) :
    (normalizedQuotient rev).charpoly = (quotientInt rev).charpoly.map (Int.castRingHom ℝ) := by
  rw [← Matrix.charpoly_map]
  let D := Matrix.diagonal fun i : BlockIndex rev => Real.sqrt (blockSize rev i : ℝ)
  apply Matrix.charpoly_eq_of_mul_eq_mul (P := D)
  · rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt
      (Real.sqrt_pos_of_pos (by exact_mod_cast hrev _ (blockSize_mem rev i)))
  · apply Matrix.ext
    intro i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, normalizedQuotient, Matrix.of_apply,
      quotientInt, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast]
    rw [mul_sub, sub_mul]
    have hs : Real.sqrt (blockSize rev j : ℝ) ^ 2 = (blockSize rev j : ℝ) :=
      Real.sq_sqrt (by positivity)
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      linear_combination ((entries rev i i : ℝ) * Real.sqrt (blockSize rev i : ℝ)) * hs
    · simp only [h, ite_false, Int.cast_zero]
      linear_combination ((entries rev i j : ℝ) * Real.sqrt (blockSize rev i : ℝ)) * hs

private theorem normalizedPrefixBound (rev : List ℕ) (hrev : ∀ a ∈ rev, 0 < a)
    (x : BlockIndex rev → ℝ) :
    |x ⬝ᵥ ((-normalizedQuotient rev) *ᵥ x)| ≤ ((rev.sum : ℝ) - 1) * (x ⬝ᵥ x) := by
  rw [← sumBlockSize rev]
  have hp (i : BlockIndex rev) : 1 ≤ (blockSize rev i : ℝ) :=
    by exact_mod_cast hrev _ (blockSize_mem rev i)
  apply entrywisePrefixBound _ _ x hp
  · intro i
    simp only [Matrix.neg_apply, abs_neg, normalizedQuotient, Matrix.of_apply, ite_true,
      (entriesProperties rev).2.2]
    have hsq := Real.sq_sqrt (show 0 ≤ (blockSize rev i : ℝ) by positivity)
    rw [mul_assoc, ← pow_two, hsq, ← mul_sub_one, abs_mul]
    suffices |(blockSign rev i : ℝ)| = 1 by
      rw [this, one_mul, abs_of_nonneg (sub_nonneg.mpr (hp i))]
    rcases signs_one_or_neg rev i with h | h <;> simp [h]
  · intro i j hn
    have hentry : |(entries rev i j : ℝ)| = 1 := by
      exact_mod_cast (entriesProperties rev).2.1 i j
    simp [normalizedQuotient, hn, abs_mul, hentry, abs_of_nonneg (Real.sqrt_nonneg _)]

private theorem normalizedStep (a : ℕ) (rest : List ℕ) :
    normalizedQuotient (a :: rest) = Matrix.fromBlocks (-normalizedQuotient rest)
      (Matrix.of fun i (_ : Unit) => -Real.sqrt (a : ℝ) * Real.sqrt (blockSize rest i : ℝ))
      (Matrix.of fun (_ : Unit) i => -Real.sqrt (a : ℝ) * Real.sqrt (blockSize rest i : ℝ))
      (Matrix.of fun (_ _ : Unit) => (a : ℝ) - 1) := by
  apply Matrix.ext
  intro i j
  change BlockIndex rest ⊕ Unit at i j
  let q : Matrix (BlockIndex rest ⊕ Unit) (BlockIndex rest ⊕ Unit) ℝ :=
    Matrix.fromBlocks (-normalizedQuotient rest)
      (Matrix.of fun i (_ : Unit) => -Real.sqrt (a : ℝ) * Real.sqrt (blockSize rest i : ℝ))
      (Matrix.of fun (_ : Unit) i => -Real.sqrt (a : ℝ) * Real.sqrt (blockSize rest i : ℝ))
      (Matrix.of fun (_ _ : Unit) => (a : ℝ) - 1)
  change (entries (a :: rest) i j : ℝ) * Real.sqrt (blockSize (a :: rest) i : ℝ) *
    Real.sqrt (blockSize (a :: rest) j : ℝ) -
    @ite ℝ (i = j) (blockIndexDecidableEq (a :: rest) i j)
      (blockSign (a :: rest) i : ℝ) 0 = q i j
  rcases i with i | i <;> rcases j with j | j
  · by_cases h : i = j
    · simp [q, normalizedQuotient, entries, blockSize, blockSign, h]
      ring
    · simp [q, normalizedQuotient, entries, blockSize, h]
  · simp [q, entries, blockSize]
    ring
  · simp [q, entries, blockSize]
  · cases i
    cases j
    simp [q, entries, blockSize, blockSign, ← pow_two, Real.sq_sqrt]

private theorem quotientSpectrumIntegral (rev : List ℕ) (hrev : ∀ a ∈ rev, 0 < a) :
    (∀ x : ℝ, x ∈ spectrum ℝ (seidelMatrix (reverseCGraph rev)) →
      ∃ z : ℤ, x = (z : ℝ)) ↔
    (∀ x : ℝ, x ∈ spectrum ℝ ((quotientInt rev).map (Int.castRingHom ℝ)) →
      ∃ z : ℤ, x = (z : ℝ)) := by
  let e := (entries rev).map (Int.castRingHom ℝ)
  let d : BlockIndex rev → ℝ := fun i => (blockSign rev i : ℝ)
  have hf : seidelMatrix (reverseCGraph rev) = fullBlockMatrix (vertexBlock rev) e d := by
    apply Matrix.ext
    intro i j
    rw [cographEntries]
    simp only [fullBlockMatrix, Matrix.of_apply, e, d, Matrix.map_apply, Int.coe_castRingHom]
  have hq : (quotientInt rev).map (Int.castRingHom ℝ) =
      quotientMatrix (vertexBlock rev) e d := by
    apply Matrix.ext
    intro i j
    simp only [quotientInt, quotientMatrix, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom,
      e, d, blockCard, blockFiberCard]
    split <;> simp_all
  have hspec (x : ℝ) (hx : ¬ ∃ z : ℤ, x = (z : ℝ)) :
      x ∈ spectrum ℝ (seidelMatrix (reverseCGraph rev)) ↔
        x ∈ spectrum ℝ ((quotientInt rev).map (Int.castRingHom ℝ)) := by
    rw [hf, hq]
    apply blockSpectrumAwayFromDiagonals _ (verticesSurject rev hrev)
    intro i hi
    apply hx
    exact ⟨-blockSign rev i, by simpa [d] using eq_neg_of_add_eq_zero_left hi⟩
  constructor <;> intro h x hx
  · by_contra hn
    exact hn (h x ((hspec x hn).mpr hx))
  · by_contra hn
    exact hn (h x ((hspec x hn).mp hx))

private theorem completionPolynomial (lastSize : ℕ) (rest : List ℕ) :
    (quotientInt (lastSize :: rest)).charpoly =
      let (p, r) := signedPrefixPolynomials rest false
      (X + 1) * p - C (lastSize : ℤ) * (p + r) := by
  have h := congrArg Prod.fst (prefixPolynomials_eq (lastSize :: rest) true)
  change (signedPrefixPolynomials (lastSize :: rest) true).1 =
    (quotientInt (lastSize :: rest)).charpoly at h
  rw [← h, signedPrefixPolynomials]
  rcases hp : signedPrefixPolynomials rest false with ⟨p, r⟩
  simp [hp]
  ring

private theorem completionEigenvalueBounds (lastSize : ℕ) (rest : List ℕ)
    (hrest : ∀ a ∈ rest, 0 < a) (hne : rest ≠ []) :
    let hM := normalizedHermitian (lastSize :: rest)
    (∀ i, -2 * (rest.sum : ℝ) ≤ hM.eigenvalues i) ∧
      (∀ i j, 2 * (rest.sum : ℝ) < hM.eigenvalues i →
        2 * (rest.sum : ℝ) < hM.eigenvalues j → i = j) := by
  let M := normalizedQuotient (lastSize :: rest)
  let hM := normalizedHermitian (lastSize :: rest)
  let w : BlockIndex rest → ℝ :=
    fun i => -Real.sqrt (lastSize : ℝ) * Real.sqrt (blockSize rest i : ℝ)
  have hs' : 0 < rest.sum := by
    obtain ⟨a, tail, rfl⟩ := List.exists_cons_of_ne_nil hne
    simpa only [List.sum_cons] using Nat.add_pos_left (hrest a List.mem_cons_self) tail.sum
  have hs : 1 ≤ (rest.sum : ℝ) := by exact_mod_cast hs'
  have hw : w ⬝ᵥ w = (lastSize : ℝ) * (rest.sum : ℝ) := by
    simp only [dotProduct, w, ← pow_two, mul_pow, neg_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [← Finset.mul_sum, sumBlockSize]
  have hf : ∀ x : BlockIndex rest ⊕ Unit → ℝ,
      x ⬝ᵥ x = ((x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl)) + x (Sum.inr ()) ^ 2 := by
    intro x
    simp [dotProduct, Fintype.sum_sum_type, pow_two]
  have hstep : M = Matrix.fromBlocks (-normalizedQuotient rest)
      (Matrix.of fun i (_ : Unit) => w i) (Matrix.of fun (_ : Unit) i => w i)
      (Matrix.of fun (_ _ : Unit) => (lastSize : ℝ) - 1) := normalizedStep _ _
  have hlower (x : BlockIndex rest ⊕ Unit → ℝ) : -2 * (rest.sum : ℝ) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ ((M : Matrix (BlockIndex rest ⊕ Unit) _ ℝ) *ᵥ x) := by
    exact le_trans (extensionLowerBound _ w _ _ hs hw (normalizedPrefixBound rest hrest) x)
      (le_of_eq (congrArg (fun A => x ⬝ᵥ (A *ᵥ x)) hstep.symm))
  constructor
  · intro i
    let x := ⇑(hM.eigenvectorBasis i)
    have hx : x ≠ 0 := by
      intro h
      apply (hM.eigenvectorBasis.orthonormal.ne_zero i)
      exact PiLp.ext fun j => congrFun h j
    have he : M *ᵥ x = hM.eigenvalues i • x := hM.mulVec_eigenvectorBasis i
    have h := hlower x
    change -2 * (rest.sum : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) at h
    rw [he, dotProduct_smul, smul_eq_mul] at h
    exact (mul_le_mul_iff_of_pos_right (dotSelfPositive hx)).mp h
  · intro i j hi hj
    have hcut (x : BlockIndex rest ⊕ Unit → ℝ) (hx : x (Sum.inr ()) = 0) :
        x ⬝ᵥ ((M : Matrix (BlockIndex rest ⊕ Unit) _ ℝ) *ᵥ x) ≤
          2 * (rest.sum : ℝ) * (x ⬝ᵥ x) := by
      let F : Matrix (BlockIndex rest ⊕ Unit) (BlockIndex rest ⊕ Unit) ℝ :=
        Matrix.fromBlocks (-normalizedQuotient rest) (Matrix.of fun i _ => w i)
          (Matrix.of fun _ i => w i) (Matrix.of fun _ _ => (lastSize : ℝ) - 1)
      refine le_trans (le_of_eq (congrArg
        (fun A : Matrix (BlockIndex rest ⊕ Unit) _ ℝ => x ⬝ᵥ (A *ᵥ x))
        (show (M : Matrix (BlockIndex rest ⊕ Unit) _ ℝ) = F from hstep))) ?_
      dsimp only [F]
      rw [dot_fromBlocks, hf]
      simp only [hx, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
      let z := x ∘ Sum.inl
      have hp := (abs_le.mp (normalizedPrefixBound rest hrest z)).2
      have hz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
      exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) hz)
    exact atMostOneAbove hM _ hcut hi hj

private theorem monicLinearFactor (q : ℤ[X]) (hq : q.Monic) (hd : q.natDegree = 1) :
    ∃ z : ℤ, q = X - C z := by
  obtain ⟨a, _, b, he⟩ := Polynomial.natDegree_eq_one.mp hd
  have hc := hq.coeff_natDegree
  rw [hd, ← he] at hc
  have hb : (C b : ℤ[X]).coeff 1 = 0 := coeff_C_of_ne_zero (by decide)
  have ha : a = 1 := by
    simpa only [coeff_add, coeff_C_mul, coeff_X_one, hb, mul_one, add_zero] using hc
  refine ⟨-b, ?_⟩
  rw [← he, ha]
  simp [sub_eq_add_neg]

private theorem rootsOfCompletionAreIntegral {n : ℕ} (P : ℤ[X])
    (hP : P.Monic) (hd : P.natDegree = n + 1) (r : Fin n → ℤ)
    (hr : (∏ i, (X - C (r i))) ∣ P) {x : ℝ}
    (hx : IsRoot (P.map (Int.castRingHom ℝ)) x) : ∃ z : ℤ, x = (z : ℝ) := by
  let D : ℤ[X] := ∏ i, (X - C (r i))
  obtain ⟨q, hq⟩ := hr
  change P = D * q at hq
  have hD : D.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)
  have hdD : D.natDegree = n := by
    dsimp [D]
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  have hqm : q.Monic := hD.of_mul_monic_left (hq ▸ hP)
  rw [hq, natDegree_mul hD.ne_zero hqm.ne_zero, hdD] at hd
  obtain ⟨z, hz⟩ := monicLinearFactor q hqm (by omega)
  rw [hq, hz] at hx
  have h := hx.eq_zero
  simp only [D, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, eval_mul, eval_prod,
    eval_sub, eval_X, eval_C, mul_eq_zero] at h
  rcases h with h | h
  · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h
    exact ⟨r i, sub_eq_zero.mp hi⟩
  · exact ⟨z, sub_eq_zero.mp h⟩

private theorem completionFromIntegralSpectrum (lastSize : ℕ) (rest : List ℕ)
    (hrest : ∀ a ∈ rest, 0 < a) (hlast : 0 < lastSize)
    (hint : ∀ x : ℝ, x ∈ spectrum ℝ ((quotientInt (lastSize :: rest)).map
      (Int.castRingHom ℝ)) → ∃ z : ℤ, x = (z : ℝ)) :
    ∃ roots : Fin rest.length → ℤ,
      (∀ i, -(2 * (rest.sum : ℤ)) ≤ roots i ∧ roots i ≤ 2 * (rest.sum : ℤ)) ∧
        (∏ i, (X - C (roots i))) ∣ (quotientInt (lastSize :: rest)).charpoly := by
  by_cases hn : rest = []
  · subst rest
    exact ⟨fun _ => 0, fun i => i.elim0, by simp⟩
  have hrev : ∀ a ∈ lastSize :: rest, 0 < a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hlast
    · exact hrest a ha
  let M := normalizedQuotient (lastSize :: rest)
  let hM := normalizedHermitian (lastSize :: rest)
  let eigenvalues := hM.eigenvalues
  have hchars := normalizedCharpoly (lastSize :: rest) hrev
  have his (i : BlockIndex (lastSize :: rest)) : ∃ z : ℤ, eigenvalues i = (z : ℝ) := by
    apply hint
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, ← hchars]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp (hM.eigenvalues_mem_spectrum_real i)
  choose roots hroots using his
  have ⟨hlower, hupper⟩ := completionEigenvalueBounds lastSize rest hrest hn
  let bound := 2 * (rest.sum : ℝ)
  have exceptional : ∃ j : BlockIndex (lastSize :: rest),
      ∀ i, i ≠ j → eigenvalues i ≤ bound := by
    by_cases h : ∃ j, bound < eigenvalues j
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, fun i hi => le_of_not_gt fun hik => hi (hupper i j hik hj)⟩
    · let j : BlockIndex (lastSize :: rest) := (Sum.inr () : BlockIndex rest ⊕ Unit)
      exact ⟨j, fun i _ => le_of_not_gt fun hi => h ⟨i, hi⟩⟩
  obtain ⟨j, hj⟩ := exceptional
  let indices := (Finset.univ : Finset (BlockIndex (lastSize :: rest))).erase j
  have hc : indices.card = rest.length := by
    simp [indices, Finset.card_erase_of_mem, cardBlockIndex]
  let e : Fin rest.length ≃ indices := (indices.equivFinOfCardEq hc).symm
  refine ⟨fun i => roots (e i), ?_, ?_⟩
  · intro i
    have hin := (e i).property
    have hini : (e i).val ≠ j := (Finset.mem_erase.mp hin).1
    have hlo := hlower (e i).val
    have hhi := hj (e i).val hini
    change -2 * (rest.sum : ℝ) ≤ eigenvalues (e i) at hlo
    rw [hroots] at hlo hhi
    rw [neg_mul] at hlo
    change (roots (e i) : ℝ) ≤ 2 * (rest.sum : ℝ) at hhi
    refine ⟨by exact_mod_cast hlo, (Int.cast_le (R := ℝ)).mp ?_⟩
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hhi
  · have hprod : (quotientInt (lastSize :: rest)).charpoly =
        ∏ i, (X - C (roots i)) := by
      apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
      rw [← hchars, hM.charpoly_eq]
      simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Int.coe_castRingHom]
      apply Finset.prod_congr rfl
      intro i _
      rw [← hroots i]
      rfl
    refine ⟨X - C (roots j), ?_⟩
    rw [hprod, e.prod_comp (fun i => X - C (roots i.val))]
    rw [Finset.prod_coe_sort indices (fun i => X - C (roots i))]
    exact (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm

theorem wishpool_solution : wishpool_target_prop := by
  intro sizes lastSize hsizes hlast
  have hrest : ∀ a ∈ sizes.reverse, 0 < a := by simpa using hsizes
  have hrev : ∀ a ∈ lastSize :: sizes.reverse, 0 < a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hlast
    · exact hrest a ha
  rw [quotientSpectrumIntegral _ hrev]
  let Q := quotientInt (lastSize :: sizes.reverse)
  have hc : integralCompletion sizes lastSize ↔
      ∃ roots : Fin sizes.length → ℤ,
        (∀ i, -(2 * (sizes.sum : ℤ)) ≤ roots i ∧ roots i ≤ 2 * (sizes.sum : ℤ)) ∧
          (∏ i, (X - C (roots i))) ∣ Q.charpoly := by
    unfold integralCompletion
    have hpoly := completionPolynomial lastSize sizes.reverse
    rcases hpr : signedPrefixPolynomials sizes.reverse false with ⟨p, r⟩
    rw [hpr] at hpoly
    rw [hpoly]
  rw [hc]
  constructor
  · intro h
    obtain ⟨r, hr, hd⟩ := completionFromIntegralSpectrum lastSize sizes.reverse hrest hlast h
    let e : Fin sizes.length ≃ Fin sizes.reverse.length := finCongr (List.length_reverse ..).symm
    refine ⟨r ∘ e, ?_, ?_⟩
    · intro i
      simpa only [Function.comp_apply, List.sum_reverse] using hr (e i)
    · change (∏ i, (X - C (r (e i)))) ∣ Q.charpoly
      rw [e.prod_comp (fun i => X - C (r i))]
      exact hd
  · rintro ⟨roots, _, hdiv⟩ x hx
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hx
    have hdeg : Q.charpoly.natDegree = sizes.length + 1 := by
      simp [Q, cardBlockIndex]
    exact rootsOfCompletionAreIntegral Q.charpoly Q.charpoly_monic hdeg roots hdiv hx
