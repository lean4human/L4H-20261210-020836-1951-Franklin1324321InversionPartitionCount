import Mathlib

def Franklin1324321.isIndecomposable (p : List ℕ) : Prop :=
  ∀ cut : ℕ, 1 ≤ cut → cut < p.length →
    ¬ (p.take cut).Perm (List.range' 1 cut)

def Franklin1324321.occurs (pattern p : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ value : ℕ → ℕ,
    (∀ r : ℕ, 1 ≤ r → r < ranks → value r < value (r + 1)) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ ranks → value r ∈ p) ∧
    (pattern.map value).Sublist p

def Franklin1324321.inversions (p : List ℕ) : ℕ :=
  ((List.range p.length).map fun i =>
    ((List.range p.length).filter fun j =>
      decide (i < j ∧ p.getD j 0 < p.getD i 0)).length).sum

def Franklin1324321.avoiders (k : ℕ) : Set (List ℕ) :=
  {p | ∃ n : ℕ, 1 ≤ n ∧ p.Perm (List.range' 1 n) ∧
    Franklin1324321.isIndecomposable p ∧
    Franklin1324321.inversions p = k ∧
    ¬ Franklin1324321.occurs [1, 3, 2] p ∧
    ¬ Franklin1324321.occurs [4, 3, 2, 1] p}

def Franklin1324321.isPartition (n : ℕ) (p : List ℕ) : Prop :=
  p.Pairwise (fun a b => b ≤ a) ∧
    (∀ x ∈ p, 0 < x) ∧ p.sum = n

def Franklin1324321.noIntermediatePart (p : List ℕ) : Prop :=
  ∀ a ∈ p, ∀ b ∈ p, ∀ c ∈ p, a < b → b < c → False

def Franklin1324321.gapPartitions (n : ℕ) : Set (List ℕ) :=
  {p | Franklin1324321.isPartition n p ∧
    Franklin1324321.noIntermediatePart p}

def wishpool_target_prop : Prop :=
  ∀ k : ℕ,
    (Franklin1324321.avoiders k).ncard =
      (Franklin1324321.gapPartitions k).ncard
