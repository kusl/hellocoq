(* ============================================================================
   verified_foundations.v
   ----------------------------------------------------------------------------
   A self-contained, "advanced beginner" formal verification tour in Rocq/Coq.

   How to read this file (even if you have never used Coq/Rocq before):
     - Code inside (* ... *) is a comment.
     - `Inductive` defines a new data type (or mathematical property) by listing
       every way it can be constructed.
     - `Fixpoint` defines a recursive function.
     - `Definition` defines a non-recursive function or value.
     - `Lemma`, `Theorem`, and `Example` state mathematical claims.
       (Rocq treats all three identically; the names are just for humans.)
     - `Proof. ... Qed.` contains step-by-step instructions ("tactics") that
       transform the goal until nothing remains to prove. If Rocq accepts
       `Qed.`, the proof is 100% machine-checked with zero gaps.

   Zero imports are used here: every type, function, and helper lemma is
   either built into Rocq's core prelude or defined right in this file.

   Table of Contents:
     Part 1: Natural Numbers, Arithmetic Laws, and Gauss's Sum Formula
     Part 2: Polymorphic Lists and Proving Fast Reverse = Slow Reverse
     Part 3: Boolean Checkers vs. Mathematical Proofs (Even Numbers)
     Part 4: Connecting Everything Together
   ============================================================================ *)


(* ############################################################################
   PART 1: NATURAL NUMBERS, ARITHMETIC LAWS, AND GAUSS'S SUM FORMULA
   ############################################################################

   In Rocq, natural numbers (0, 1, 2, 3, ...) are defined using Peano axioms:

       Inductive nat : Set :=
         | O : nat
         | S : nat -> nat.

   So:
     - 0 is `O`
     - 1 is `S O`
     - 2 is `S (S O)`
     - 3 is `S (S (S O))`

   Addition (`+`) is defined by recursion on its FIRST (left) argument:
       0   + m  =  m
       S n + m  =  S (n + m)

   Multiplication (`*`) is also defined by recursion on its FIRST argument:
       0   * m  =  0
       S n * m  =  m + (n * m)

   Because these definitions inspect the LEFT side, Rocq simplifies `0 + n`
   to `n` automatically — but it does NOT automatically simplify `n + 0` to `n`
   when `n` is unknown! We have to PROVE that using induction.
   -------------------------------------------------------------------------- *)

(* Lemma 1.1: Adding 0 on the right does nothing.
   Goal: forall n : nat, n + 0 = n *)
Lemma add_zero_right : forall n : nat, n + 0 = n.
Proof.
  (* `intros n` moves the variable `n` into our list of assumptions. *)
  intros n.

  (* `induction n as [| n' IH]` splits the proof into two cases:
       Case 1 (base case):     n = 0
       Case 2 (inductive step): n = S n', assuming `IH : n' + 0 = n'`. *)
  induction n as [| n' IH].

  - (* Base case: 0 + 0 = 0 *)
    simpl.          (* Simplify using the definition of `+`: becomes `0 = 0`. *)
    reflexivity.    (* Anything equals itself. Case closed! *)

  - (* Inductive step: S n' + 0 = S n' *)
    simpl.          (* Pull `S` outside `+`: becomes `S (n' + 0) = S n'`. *)
    rewrite -> IH.  (* Replace `n' + 0` with `n'` using our assumption `IH`. *)
    reflexivity.    (* Now `S n' = S n'`. Case closed! *)
Qed.


(* Lemma 1.2: Moving a successor `S` out of the RIGHT side of addition.
   Goal: forall n m : nat, n + S m = S (n + m) *)
Lemma add_succ_right : forall n m : nat, n + S m = S (n + m).
Proof.
  intros n m.
  induction n as [| n' IH].

  - (* Base case: 0 + S m = S (0 + m) *)
    simpl.          (* Both sides simplify to `S m`. *)
    reflexivity.

  - (* Inductive step: S n' + S m = S (S n' + m) *)
    simpl.          (* Becomes `S (n' + S m) = S (S (n' + m))`. *)
    rewrite -> IH.  (* Replace `n' + S m` with `S (n' + m)`. *)
    reflexivity.    (* Both sides are `S (S (n' + m))`. *)
Qed.


(* Lemma 1.3: Adding 1 on the right is the same as taking the successor.
   Goal: forall x : nat, x + 1 = S x *)
Lemma add_one_right : forall x : nat, x + 1 = S x.
Proof.
  intros x.
  (* Note: `1` is simply shorthand for `S 0`. *)
  rewrite -> add_succ_right.   (* `x + S 0` becomes `S (x + 0)`. *)
  rewrite -> add_zero_right.   (* `S (x + 0)` becomes `S x`. *)
  reflexivity.
Qed.


(* Lemma 1.4: Addition is commutative (order does not matter).
   Goal: forall n m : nat, n + m = m + n *)
Lemma add_comm : forall n m : nat, n + m = m + n.
Proof.
  intros n m.
  induction n as [| n' IH].

  - (* Base case: 0 + m = m + 0 *)
    simpl.                     (* Becomes `m = m + 0`. *)
    rewrite -> add_zero_right. (* Becomes `m = m`. *)
    reflexivity.

  - (* Inductive step: S n' + m = m + S n' *)
    simpl.                     (* Becomes `S (n' + m) = m + S n'`. *)
    rewrite -> IH.             (* Becomes `S (m + n') = m + S n'`. *)
    rewrite -> add_succ_right. (* Becomes `S (m + n') = S (m + n')`. *)
    reflexivity.
Qed.


(* Lemma 1.5: Addition is associative (grouping/parentheses do not matter).
   Goal: forall n m p : nat, (n + m) + p = n + (m + p) *)
Lemma add_assoc : forall n m p : nat, (n + m) + p = n + (m + p).
Proof.
  intros n m p.
  induction n as [| n' IH].

  - (* Base case: (0 + m) + p = 0 + (m + p) *)
    simpl.
    reflexivity.

  - (* Inductive step: (S n' + m) + p = S n' + (m + p) *)
    simpl.          (* Becomes `S ((n' + m) + p) = S (n' + (m + p))`. *)
    rewrite -> IH.  (* Becomes `S (n' + (m + p)) = S (n' + (m + p))`. *)
    reflexivity.
Qed.


(* Lemma 1.6: Swapping the two middle terms of a 4-term sum.
   We pass explicit arguments to `add_assoc` and `add_comm` so readers can
   see exactly which sub-expression is being rewritten at every step. *)
Lemma add_swap_middle :
  forall a b c d : nat, (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  intros a b c d.
  (* Note: `->` rewrites left-to-right; `<-` rewrites right-to-left. *)
  rewrite -> (add_assoc a b (c + d)). (* a + (b + (c + d)) *)
  rewrite <- (add_assoc b c d).       (* a + ((b + c) + d) *)
  rewrite -> (add_comm b c).          (* a + ((c + b) + d) *)
  rewrite -> (add_assoc c b d).       (* a + (c + (b + d)) *)
  rewrite <- (add_assoc a c (b + d)). (* (a + c) + (b + d) *)
  reflexivity.
Qed.


(* Lemma 1.7: Multiplying by 0 on the right always yields 0. *)
Lemma mul_zero_right : forall n : nat, n * 0 = 0.
Proof.
  intros n.
  induction n as [| n' IH].
  - (* Base case: 0 * 0 = 0 *)
    simpl.
    reflexivity.
  - (* Inductive step: S n' * 0 = 0 *)
    simpl.      (* Becomes `n' * 0 = 0`, which is literally `IH`. *)
    exact IH.   (* `exact IH` closes the goal when it matches `IH` exactly. *)
Qed.


(* Lemma 1.8: Multiplying by 1 on the right leaves a number unchanged. *)
Lemma mul_one_right : forall n : nat, n * 1 = n.
Proof.
  intros n.
  induction n as [| n' IH].
  - simpl.
    reflexivity.
  - simpl.         (* `1 + n' * 1` simplifies to `S (n' * 1)`. *)
    rewrite -> IH. (* Becomes `S n' = S n'`. *)
    reflexivity.
Qed.


(* Lemma 1.9: Doubling is the same as adding a number to itself. *)
Lemma mul_two : forall x : nat, 2 * x = x + x.
Proof.
  intros x.
  simpl.                     (* `S (S 0) * x` becomes `x + (x + 0)`. *)
  rewrite -> add_zero_right. (* Becomes `x + x`. *)
  reflexivity.
Qed.


(* Lemma 1.10: Unfolding one step of multiplication on the LEFT. *)
Lemma mul_succ_left : forall n m : nat, S n * m = m + n * m.
Proof.
  intros n m.
  simpl.
  reflexivity.
Qed.


(* Lemma 1.11: Unfolding one step of multiplication on the RIGHT.
   Goal: forall n m : nat, n * S m = n + n * m *)
Lemma mul_succ_right : forall n m : nat, n * S m = n + n * m.
Proof.
  intros n m.
  induction n as [| n' IH].

  - (* Base case: 0 * S m = 0 + 0 * m *)
    simpl.
    reflexivity.

  - (* Inductive step: S n' * S m = S n' + S n' * m *)
    simpl.                              (* S (m + n' * S m) = S (n' + (m + n' * m)) *)
    rewrite -> IH.                      (* S (m + (n' + n' * m)) = ... *)
    rewrite <- (add_assoc m n' (n' * m)).
    rewrite -> (add_comm m n').
    rewrite -> (add_assoc n' m (n' * m)).
    reflexivity.
Qed.


(* Lemma 1.12: Multiplication is commutative. *)
Lemma mul_comm : forall n m : nat, n * m = m * n.
Proof.
  intros n m.
  induction n as [| n' IH].
  - simpl.
    rewrite -> mul_zero_right.
    reflexivity.
  - simpl.
    rewrite -> IH.
    rewrite -> mul_succ_right.
    reflexivity.
Qed.


(* Lemma 1.13: Left distributivity of multiplication over addition.
   Goal: forall n m p : nat, n * (m + p) = n * m + n * p *)
Lemma mul_add_distr_left : forall n m p : nat, n * (m + p) = n * m + n * p.
Proof.
  intros n m p.
  induction n as [| n' IH].

  - (* Base case: 0 * (m + p) = 0 * m + 0 * p *)
    simpl.
    reflexivity.

  - (* Inductive step: S n' * (m + p) = S n' * m + S n' * p *)
    simpl.                      (* (m + p) + n' * (m + p) = (m + n' * m) + (p + n' * p) *)
    rewrite -> IH.              (* (m + p) + (n' * m + n' * p) = ... *)
    rewrite -> add_swap_middle. (* (m + n' * m) + (p + n' * p) = ... *)
    reflexivity.
Qed.


(* Now we define the sum of the first n natural numbers:
     sum_to 0 = 0
     sum_to 1 = 1 + 0 = 1
     sum_to 2 = 2 + 1 + 0 = 3
     sum_to n = n + (n - 1) + ... + 1 + 0 *)
Fixpoint sum_to (n : nat) : nat :=
  match n with
  | 0    => 0
  | S n' => S n' + sum_to n'
  end.


(* Theorem 1.14: Gauss's Summation Formula.
   We state it as `2 * sum_to n = n * (n + 1)` to stay in natural numbers
   and avoid integer division. *)
Theorem gauss_sum : forall n : nat, 2 * sum_to n = n * (n + 1).
Proof.
  intros n.
  induction n as [| n' IH].

  - (* Base case: n = 0
       2 * sum_to 0 = 0 * (0 + 1), which simplifies to 0 = 0. *)
    simpl.
    reflexivity.

  - (* Inductive step: n = S n'
       Assumption: IH : 2 * sum_to n' = n' * (n' + 1)
       Goal:       2 * sum_to (S n') = S n' * (S n' + 1) *)

    (* Step 1: Expand ONLY `sum_to (S n')` into `S n' + sum_to n'`. *)
    simpl sum_to.

    (* Step 2: Distribute 2 over the addition on the left-hand side.
       LHS becomes: 2 * S n' + 2 * sum_to n' *)
    rewrite -> mul_add_distr_left.

    (* Step 3: Plug in the induction hypothesis `IH` for `2 * sum_to n'`.
       LHS becomes: 2 * S n' + n' * (n' + 1) *)
    rewrite -> IH.

    (* Step 4: Rewrite `2 * S n'` as `S n' + S n'`.
       LHS becomes: (S n' + S n') + n' * (n' + 1) *)
    rewrite -> mul_two.

    (* Step 5: Reshape the right-hand side to match the left-hand side. *)
    rewrite -> (add_one_right (S n')).         (* RHS: S n' * S (S n') *)
    rewrite -> (mul_succ_right (S n') (S n')). (* RHS: S n' + S n' * S n' *)
    rewrite -> (add_one_right n').             (* LHS: (S n' + S n') + n' * S n' *)
    rewrite -> (mul_succ_left n' (S n')).      (* RHS: S n' + (S n' + n' * S n') *)

    (* Step 6: The two sides now differ ONLY by parentheses! *)
    rewrite -> (add_assoc (S n') (S n') (n' * S n')).
    reflexivity.
Qed.


(* Concrete sanity checks: Rocq simply evaluates both sides and compares. *)
Example sum_to_5 : sum_to 5 = 15.
Proof. simpl. reflexivity. Qed.

Example gauss_sum_10 : 2 * sum_to 10 = 10 * (10 + 1).
Proof. simpl. reflexivity. Qed.


(* ############################################################################
   PART 2: POLYMORPHIC LISTS AND PROVING FAST REVERSE = SLOW REVERSE
   ############################################################################

   Here is a classic software verification problem:
     - `slow_rev` is obviously correct, because you can tell at a glance what
       it does — but it runs in O(n^2) time because it appends to the end of
       the list at every step.
     - `fast_rev` uses an accumulator so it runs in O(n) time — the version you
       actually want in production!

   We will prove mathematically that `fast_rev xs = slow_rev xs` for EVERY
   element type `A` (numbers, strings, booleans, trees, other lists...) and
   EVERY list `xs` of ANY finite length.
   -------------------------------------------------------------------------- *)

(* Define a generic (polymorphic) linked list type `MyList A`:
   A list of `A`s is either:
     - `Nil`        (the empty list), or
     - `Cons x xs'` (an element `x : A` stuck onto the front of a list `xs'`). *)
Inductive MyList (A : Type) : Type :=
  | Nil  : MyList A
  | Cons : A -> MyList A -> MyList A.

(* Tell Rocq to infer the type parameter `A` automatically from context, so we
   can write `Nil` and `Cons 1 xs` instead of `Nil nat` and `Cons nat 1 xs`. *)
Arguments Nil {A}.
Arguments Cons {A} _ _.


(* Concatenate two lists: append `ys` onto the end of `xs`. *)
Fixpoint my_append {A : Type} (xs ys : MyList A) : MyList A :=
  match xs with
  | Nil        => ys
  | Cons x xs' => Cons x (my_append xs' ys)
  end.


(* Count the number of elements in a list. *)
Fixpoint my_length {A : Type} (xs : MyList A) : nat :=
  match xs with
  | Nil        => 0
  | Cons _ xs' => S (my_length xs')
  end.


(* Naive O(n^2) list reversal:
   To reverse `Cons x xs'`, reverse the tail `xs'` and stick `x` at the end. *)
Fixpoint slow_rev {A : Type} (xs : MyList A) : MyList A :=
  match xs with
  | Nil        => Nil
  | Cons x xs' => my_append (slow_rev xs') (Cons x Nil)
  end.


(* Tail-recursive O(n) list reversal helper with an accumulator `acc`:
   Peel elements off the front of `xs` and push them onto the front of `acc`. *)
Fixpoint fast_rev_acc {A : Type} (xs acc : MyList A) : MyList A :=
  match xs with
  | Nil        => acc
  | Cons x xs' => fast_rev_acc xs' (Cons x acc)
  end.


(* The public O(n) reverse function starts with an empty accumulator `Nil`. *)
Definition fast_rev {A : Type} (xs : MyList A) : MyList A :=
  fast_rev_acc xs Nil.


(* Lemma 2.1: Appending an empty list on the right changes nothing. *)
Lemma append_nil_right : forall (A : Type) (xs : MyList A),
  my_append xs Nil = xs.
Proof.
  intros A xs.
  induction xs as [| x xs' IH].
  - simpl.
    reflexivity.
  - simpl.         (* Becomes `Cons x (my_append xs' Nil) = Cons x xs'`. *)
    rewrite -> IH. (* Becomes `Cons x xs' = Cons x xs'`. *)
    reflexivity.
Qed.


(* Lemma 2.2: List concatenation is associative. *)
Lemma append_assoc : forall (A : Type) (xs ys zs : MyList A),
  my_append (my_append xs ys) zs = my_append xs (my_append ys zs).
Proof.
  intros A xs ys zs.
  induction xs as [| x xs' IH].
  - simpl.
    reflexivity.
  - simpl.
    rewrite -> IH.
    reflexivity.
Qed.


(* Lemma 2.3: The length of two appended lists is the sum of their lengths. *)
Lemma length_append : forall (A : Type) (xs ys : MyList A),
  my_length (my_append xs ys) = my_length xs + my_length ys.
Proof.
  intros A xs ys.
  induction xs as [| x xs' IH].
  - simpl.
    reflexivity.
  - simpl.
    rewrite -> IH.
    reflexivity.
Qed.


(* Lemma 2.4: `slow_rev` preserves the length of the list. *)
Lemma slow_rev_length : forall (A : Type) (xs : MyList A),
  my_length (slow_rev xs) = my_length xs.
Proof.
  intros A xs.
  induction xs as [| x xs' IH].
  - simpl.
    reflexivity.
  - simpl.
    rewrite -> length_append.
    rewrite -> IH.
    simpl.
    rewrite -> add_one_right. (* Uses Part 1! `n + 1 = S n`. *)
    reflexivity.
Qed.


(* Lemma 2.5: Reversing a concatenation reverses each half AND swaps them:
     slow_rev (xs ++ ys) = (slow_rev ys) ++ (slow_rev xs) *)
Lemma slow_rev_append : forall (A : Type) (xs ys : MyList A),
  slow_rev (my_append xs ys) = my_append (slow_rev ys) (slow_rev xs).
Proof.
  intros A xs ys.
  induction xs as [| x xs' IH].
  - simpl.
    rewrite -> append_nil_right.
    reflexivity.
  - simpl.
    rewrite -> IH.
    rewrite -> append_assoc.
    reflexivity.
Qed.


(* Theorem 2.6: Reversing a list twice gives back the exact original list. *)
Theorem slow_rev_involutive : forall (A : Type) (xs : MyList A),
  slow_rev (slow_rev xs) = xs.
Proof.
  intros A xs.
  induction xs as [| x xs' IH].
  - simpl.
    reflexivity.
  - simpl.
    rewrite -> slow_rev_append.
    rewrite -> IH.
    simpl.
    reflexivity.
Qed.


(* Lemma 2.7: THE "AHA!" MOMENT OF INDUCTION (Generalizing the Accumulator)
   ------------------------------------------------------------------------
   If you try to prove `fast_rev_acc xs Nil = slow_rev xs` directly by
   induction on `xs`, you get STUCK in the inductive step! Why? Because the
   recursive call `fast_rev_acc xs' (Cons x Nil)` changes the accumulator
   from `Nil` to `Cons x Nil`, so your induction hypothesis (which only talked
   about `Nil`) does not apply.

   The fix is to prove a MORE GENERAL statement for ANY accumulator `acc`:
       fast_rev_acc xs acc = my_append (slow_rev xs) acc

   Using `generalize dependent acc` puts `forall acc,` INSIDE the induction
   hypothesis, so we can plug in `Cons x acc` during the inductive step! *)
Lemma fast_rev_acc_correct : forall (A : Type) (xs acc : MyList A),
  fast_rev_acc xs acc = my_append (slow_rev xs) acc.
Proof.
  intros A xs acc.
  generalize dependent acc.
  induction xs as [| x xs' IH].

  - (* Base case: xs = Nil
       Goal: forall acc, fast_rev_acc Nil acc = my_append (slow_rev Nil) acc *)
    intros acc.
    simpl.
    reflexivity.

  - (* Inductive step: xs = Cons x xs'
       Notice our supercharged induction hypothesis:
         IH : forall acc, fast_rev_acc xs' acc = my_append (slow_rev xs') acc *)
    intros acc.
    simpl.
    (* Apply IH specifically to the new accumulator `Cons x acc`. *)
    rewrite -> (IH (Cons x acc)).
    (* Regroup parentheses on the right-hand side so both sides match. *)
    rewrite -> append_assoc.
    simpl.
    reflexivity.
Qed.


(* Theorem 2.8: Our fast O(n) reverse is mathematically identical to the
   simple O(n^2) specification for ALL types `A` and ALL lists `xs`! *)
Theorem fast_rev_eq_slow_rev : forall (A : Type) (xs : MyList A),
  fast_rev xs = slow_rev xs.
Proof.
  intros A xs.
  unfold fast_rev.                 (* Expand `fast_rev xs` to `fast_rev_acc xs Nil`. *)
  rewrite -> fast_rev_acc_correct. (* Becomes `my_append (slow_rev xs) Nil`. *)
  rewrite -> append_nil_right.     (* Becomes `slow_rev xs = slow_rev xs`. *)
  reflexivity.
Qed.


(* Theorem 2.9 & 2.10: Because `fast_rev` equals `slow_rev`, it inherits every
   property we proved about `slow_rev` in just a few lines! *)
Theorem fast_rev_length : forall (A : Type) (xs : MyList A),
  my_length (fast_rev xs) = my_length xs.
Proof.
  intros A xs.
  rewrite -> fast_rev_eq_slow_rev.
  rewrite -> slow_rev_length.
  reflexivity.
Qed.

Theorem fast_rev_involutive : forall (A : Type) (xs : MyList A),
  fast_rev (fast_rev xs) = xs.
Proof.
  intros A xs.
  rewrite -> fast_rev_eq_slow_rev. (* Outer `fast_rev` becomes `slow_rev`. *)
  rewrite -> fast_rev_eq_slow_rev. (* Inner `fast_rev` becomes `slow_rev`. *)
  rewrite -> slow_rev_involutive.
  reflexivity.
Qed.


(* Concrete sanity checks for our list functions. *)
Example list_append_example :
  my_append (Cons 1 (Cons 2 Nil)) (Cons 3 (Cons 4 Nil)) =
  Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil))).
Proof. simpl. reflexivity. Qed.

Example list_rev_example :
  fast_rev (Cons 1 (Cons 2 (Cons 3 Nil))) = Cons 3 (Cons 2 (Cons 1 Nil)).
Proof. unfold fast_rev. simpl. reflexivity. Qed.

Example list_length_example :
  my_length (fast_rev (Cons 10 (Cons 20 (Cons 30 (Cons 40 Nil))))) = 4.
Proof. unfold fast_rev. simpl. reflexivity. Qed.


(* ############################################################################
   PART 3: BOOLEAN CHECKERS VS. MATHEMATICAL PROOFS (EVEN NUMBERS)
   ############################################################################

   In Rocq, there is a crucial distinction between:
     - `bool` (computable true/false values that a program can return)
     - `Prop` (logical statements that may have a proof, or may be unprovable)

   Here we define evenness BOTH ways:
     1. As a runnable program `is_even : nat -> bool`
     2. As a mathematical property `Even : nat -> Prop`
   Then we prove they agree completely on every natural number!
   -------------------------------------------------------------------------- *)

(* 1. Computable boolean checker: subtract 2 until we hit 0 or 1. *)
Fixpoint is_even (n : nat) : bool :=
  match n with
  | 0       => true
  | S 0     => false
  | S (S m) => is_even m
  end.


(* 2. Inductive mathematical property `Even`:
      - Rule `even_zero`: 0 is even.
      - Rule `even_ss`:   if `n` is even, then `n + 2` is even.
      - Nothing else is even. *)
Inductive Even : nat -> Prop :=
  | even_zero : Even 0
  | even_ss   : forall n : nat, Even n -> Even (S (S n)).


(* Lemma 3.1 (Soundness): Whenever a proof `Even n` exists, `is_even n` is `true`.
   Notice we do induction on the PROOF `H : Even n` itself, not just on `n`! *)
Lemma Even_sound : forall n : nat, Even n -> is_even n = true.
Proof.
  intros n H.
  induction H as [| n' Hn' IH].
  - (* Rule `even_zero`: is_even 0 = true *)
    simpl.
    reflexivity.
  - (* Rule `even_ss`: assuming `IH : is_even n' = true`, prove `is_even (S (S n')) = true`. *)
    simpl.
    exact IH.
Qed.


(* Lemma 3.2 (Paired-induction helper):
   Because `is_even` steps down by 2 instead of 1, ordinary induction on `n`
   (which only steps from `n'` to `S n'`) isn't quite strong enough on its own.
   The classic beginner-friendly trick is to prove the property for BOTH `n`
   and `S n` at the same time using conjunction (`/\`)! *)
Lemma is_even_complete_pair :
  forall n : nat,
    (is_even n = true -> Even n) /\
    (is_even (S n) = true -> Even (S n)).
Proof.
  intros n.
  induction n as [| n' IH].

  - (* Base case: n = 0 *)
    split. (* Split the `/\` goal into two subgoals. *)
    + (* Left half: is_even 0 = true -> Even 0 *)
      intros _.        (* `_` discards the unused assumption `true = true`. *)
      exact even_zero. (* Apply rule `even_zero` directly. *)
    + (* Right half: is_even 1 = true -> Even 1 *)
      simpl.           (* Becomes `false = true -> Even 1`. *)
      intros H.
      discriminate H.  (* `false = true` is impossible by definition of `bool`! *)

  - (* Inductive step: n = S n' *)
    destruct IH as [IH_n IH_Sn]. (* Unpack the two halves of `IH`. *)
    split.
    + (* Left half: is_even (S n') = true -> Even (S n') *)
      exact IH_Sn.
    + (* Right half: is_even (S (S n')) = true -> Even (S (S n')) *)
      simpl.           (* Becomes `is_even n' = true -> Even (S (S n'))`. *)
      intros H.
      apply even_ss.   (* To prove `Even (S (S n'))`, it suffices to prove `Even n'`. *)
      apply IH_n.      (* To prove `Even n'`, it suffices to prove `is_even n' = true`. *)
      exact H.
Qed.


(* Lemma 3.3 (Completeness): Whenever `is_even n` returns `true`, `Even n` holds. *)
Lemma is_even_complete : forall n : nat, is_even n = true -> Even n.
Proof.
  intros n H.
  destruct (is_even_complete_pair n) as [H_n _].
  apply H_n.
  exact H.
Qed.


(* Theorem 3.4: Exact logical equivalence (`<->` means "if and only if"). *)
Theorem is_even_iff_Even : forall n : nat, is_even n = true <-> Even n.
Proof.
  intros n.
  split.
  - apply is_even_complete. (* Forward direction:  `is_even n = true -> Even n` *)
  - apply Even_sound.       (* Backward direction: `Even n -> is_even n = true` *)
Qed.


(* Theorem 3.5: `Even n` holds if and only if there EXISTS some `k` with `n = 2 * k`.
   This introduces existential proofs (`exists`) and unpacking them (`destruct`). *)
Theorem Even_iff_double : forall n : nat, Even n <-> (exists k : nat, n = 2 * k).
Proof.
  intros n.
  split.

  - (* Forward direction: Even n -> exists k, n = 2 * k *)
    intros H.
    induction H as [| n' Hn' IH].
    + (* Rule `even_zero`: witness k = 0 *)
      exists 0.
      simpl.
      reflexivity.
    + (* Rule `even_ss`: IH gives some witness k with n' = 2 * k.
         Our new witness for S (S n') is `S k`. *)
      destruct IH as [k Hk].
      exists (S k).
      rewrite -> Hk.
      rewrite -> (mul_succ_right 2 k).
      (* `change` replaces an expression with an equivalent one by definition. *)
      change (2 + 2 * k) with (S (S (2 * k))).
      reflexivity.

  - (* Backward direction: (exists k, n = 2 * k) -> Even n *)
    intros H.
    destruct H as [k Hk].
    rewrite -> Hk.
    clear Hk n. (* Tidy up unused variables before doing induction on `k`. *)
    induction k as [| k' IH].
    + simpl.
      exact even_zero.
    + rewrite -> (mul_succ_right 2 k').
      change (2 + 2 * k') with (S (S (2 * k'))).
      apply even_ss.
      exact IH.
Qed.


(* ############################################################################
   PART 4: CONNECTING EVERYTHING TOGETHER
   ############################################################################ *)

(* Theorem 4.1: The product of any two consecutive natural numbers is even!
   Proof: By Gauss's formula (Part 1), n * (n + 1) = 2 * sum_to n.
   By Theorem 3.5 (Part 3), being twice another number means it is Even. *)
Theorem product_of_consecutive_is_even :
  forall n : nat, Even (n * (n + 1)).
Proof.
  intros n.
  rewrite -> Even_iff_double.
  exists (sum_to n).       (* Our witness k is literally `sum_to n`! *)
  symmetry.                (* Flip `a = b` into `b = a`. *)
  exact (gauss_sum n).
Qed.


(* Example 4.2: Proving a negative statement!
   In Rocq, `~ P` means `P -> False` ("assuming P leads to a contradiction"). *)
Example one_is_not_even : ~ Even 1.
Proof.
  intros H.
  (* `inversion H` checks which constructor of `Even` could possibly produce `1`.
     Neither `even_zero` (produces 0) nor `even_ss` (produces >= 2) matches! *)
  inversion H.
Qed.


(* Example 4.3: Concrete checks of `is_even`. *)
Example is_even_42 : is_even 42 = true.
Proof. simpl. reflexivity. Qed.

Example is_even_7 : is_even 7 = false.
Proof. simpl. reflexivity. Qed.


(* Example 4.4: "Proof by reflection"!
   Instead of writing `even_ss (even_ss ... even_zero)` 21 times by hand, we
   invoke our verified checker `is_even_complete` and let Rocq compute it. *)
Example forty_two_is_even : Even 42.
Proof.
  apply is_even_complete.
  simpl.
  reflexivity.
Qed.


(* Example 4.5: A concrete instance of Theorem 4.1. *)
Example consecutive_10_even : Even (10 * 11).
Proof.
  exact (product_of_consecutive_is_even 10).
Qed.
