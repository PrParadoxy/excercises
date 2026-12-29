/-
Copyright (c) 2025 David Gross, Davood Hajitaghitehrani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davood Hajitaghitehrani, Davood Gross
-/
import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Find
import LeanBrainFuck.Interpreter

/-!
  A collection of necessary theorems for showing that `BrainFuck` is undecidable.
-/

lemma step_execute {p d n} : execute p d (n + 1) =
    step (execute p d n) := by
  simp [execute, Function.iterate_succ_apply']

/-
  `prog` is immutable.
-/

lemma prog_immutable_step {b} : (step b).prog = b.prog := by
  simp only [step]
  repeat split <;> try simp_all

lemma prog_immutable_steps {b k} : (step^[k] b).prog = b.prog := by
  induction k
  case zero => simp
  case succ k ih => rw [Function.iterate_succ_apply', prog_immutable_step, ih]

@[simp]
lemma prog_immutable_execute (p a n) : (execute p a n).prog = p := by
  induction n
  case zero => simp [execute]
  case succ n ih =>
    rw [step_execute]
    set b := execute p a n
    simp [prog_immutable_step, ih]


/-
  Matching brackets lie within `prog`.
-/

lemma matchingOpen_lt (p : Data) (pos : Nat) (depth : Nat) (c : Nat) (h : pos < p.length) :
  matchingOpen p pos depth = some c → c < p.length := by
    fun_induction matchingOpen <;> (simp_all; try omega)

lemma matchingClose_lt (p : Data) (pos : Nat) (depth : Nat) (c : Nat) :
  matchingClose p pos depth = some c → c <  p.length := by
    fun_induction matchingClose <;> (simp_all; try omega)


/--
The instruction pointer moves at most one place beyond `prog`.
-/
lemma progPos_le (p a) (n) : (execute p a n).progPos ≤ p.length := by
  induction n
  case zero => simp [execute]
  case succ n ih =>
    simp only [step_execute, step, prog_immutable_execute, List.get_eq_getElem, Nat.mod_zero]
    have hmc := matchingClose_lt p ((execute p a n).progPos+1) 0
    have hmo := matchingOpen_lt p ((execute p a n).progPos-1) 0
    repeat split <;> (try simp_all; try omega)

/--
Before the program has halted, the instruction pointer stays within `prog`
-/
lemma progPos_lt_find {p d : Data} {n : ℕ} (h : halts p d) (hn : n < Nat.find h) :
    (execute p d n).progPos < p.length := by
  have hmin := Nat.find_min h hn
  have hlt  := progPos_le p d n
  omega

/-

  A program that has halted will remain halted.

-/

lemma halts_step {p a n} (h : halted_at p a n) : halted_at p a (n + 1) := by
  simp_all [halted_at, step_execute, step]

lemma halts_gt {p a n m} (hm : n < m) (h : halted_at p a n) : halted_at p a m := by
  induction m
  case zero => simp_all
  case succ m ih =>
    by_cases hn : n = m
    · simpa [←hn] using halts_step h
    · exact halts_step (ih (by omega))

/--
BF allows for a simple construction that turns a program `cond` into

  if (cond) then loop forever else halt

Just append "[]" to cond.
-/
abbrev ireh_extend (cond : Data) : Data := cond ++ ['[',']']

/-
We now need to prove that the extension doesn't interfere with the execution
of the original program.
-/

lemma extension_body_irrelevance (prog : Data) (pos : Nat) (hpos : pos < prog.length := by omega) :
  prog.get ⟨pos, hpos⟩ = (ireh_extend prog).get ⟨pos, by simp; omega⟩ := by simp_all

lemma extension_matching_open_irrelevance
    (prog : Data) (pos : Nat) (depth : Nat) (hpos : pos < prog.length) :
    matchingOpen prog pos depth hpos =
    matchingOpen (ireh_extend prog) pos depth (by simp; omega) := by
  have hebi := extension_body_irrelevance prog pos
  unfold matchingOpen
  by_cases hpz : pos = 0
  · simp_all
  · simp only [hpz, reduceIte] -- simp just so much that `split` sees the three cases.
    split
    · simp_all [extension_matching_open_irrelevance prog (pos-1) (depth+1) (by omega)]
    · simp_all [extension_matching_open_irrelevance prog (pos-1) (depth-1) (by omega)]
    · simp_all [extension_matching_open_irrelevance prog (pos-1) depth (by omega)]

-- simp_all [matchingClose] introduces Classica.choice. TBD. reduceIte, reduceDIte?
--
-- Interesting:
-- https://proofassistants.stackexchange.com/questions/1115/how-usable-is-lean-for-constructive-mathematics
lemma extension_matching_close_irrelevance
    (prog : Data) (pos : Nat) (depth : Nat) (hpos : pos ≤ prog.length) :
    matchingClose prog pos depth
    =
    matchingClose (ireh_extend prog) pos depth := by
  have hpos' : pos < prog.length + 2 := by omega
  unfold matchingClose
  by_cases pos  = prog.length
  · simp_all [matchingClose] -- This branch contains the difficult case: Unmatched ']' in `prog`.
  · have hpos'' : pos < prog.length := by omega
    simp only [hpos'', reduceDIte]
    split
    · simp_all [extension_matching_close_irrelevance prog (pos+1) (depth+1) (by omega)]
    · simp_all [extension_matching_close_irrelevance prog (pos+1) (depth-1) (by omega)]
    · simp_all [extension_matching_close_irrelevance prog (pos+1) depth (by omega)]

#print axioms extension_matching_close_irrelevance
#print axioms reduceDIte

/-
  Executing a program commutes with extending it.
-/

lemma step_extend_commute {b : BrainState}
    (hb : b.progPos < b.prog.length) :
    { (step b) with prog := ireh_extend b.prog } =
    step { b with prog := ireh_extend b.prog } := by
  have ho  := extension_matching_open_irrelevance b.prog (b.progPos-1) 0 (by omega)
  have hc  := extension_matching_close_irrelevance b.prog (b.progPos+1) 0 (by omega)
  simp only [step]
  repeat split <;> (try simp_all; try omega)

/-
TBD: Feels a bit too long, given that it's just inducting over `step_comm`.
-/
lemma execute_extend_commute {p d : Data} {n : ℕ}
     (h : halts p d) (hn : n ≤ Nat.find h) :
     {execute p d n with prog := ireh_extend p} = execute (ireh_extend p) d n := by
  induction n
  case zero => simp [execute]
  case succ n ih =>
    replace ih := ih (by omega)
    simp only [step_execute, <-ih]
    set b := execute p d n with hb
    have : b.progPos < b.prog.length := by
      simpa [b] using progPos_lt_find h (by omega)
    have hsc := step_extend_commute this
    simp_all

/--
State of `if cond(input) then loop_forever else halt` after executing `cond(input)`.
-/
lemma ireh_cond_state
    (cond : Data) (input : Data) (h : halts cond input) (b : BrainState)
    (hb : b = execute (ireh_extend cond) (input) (Nat.find h)) :
    (b.progPos = cond.length) ∧ ((b.mem[b.memPos]? != some 0) = eval h) :=
  by
    have hrec := execute_extend_commute h le_rfl
    constructor
    all_goals rw [hb, ←hrec]
    · exact Nat.find_spec h
    · simp only [eval]
      split <;> simp_all

/--
If `cond input` evaluates to `false`, then

  `if cond(input) then loop_forever else halt`

will halt.
-/
theorem ireh_halts_of_false
    (cond : Data) (input : Data) (h : halts cond input)
    (hret : eval h = false) : halts (ireh_extend cond) input := by
  set b := execute (ireh_extend cond) (input) (Nat.find h) with hb
  obtain ⟨hbpl, hbm⟩ := ireh_cond_state cond input h b hb
  have hm : matchingClose (ireh_extend cond) (cond.length + 1)
            = some (List.length cond + 1) := by simp [matchingClose]
  use 2 + Nat.find h
  simp_all [execute, prog_immutable_steps, halted_at, Function.iterate_add, step]


/--
If `cond input` evaluates to `true`, then

  `if cond(input) then run_forever else halt`

will not halt.
-/
theorem ireh_runs_of_true (cond : Data) (input : Data) (h : halts cond input)
    (hret : eval h = true) : ¬ halts (ireh_extend cond) input := by
  set b := execute (ireh_extend cond) (input) (Nat.find h) with hb
  obtain ⟨hbpl, hbm⟩ := ireh_cond_state cond input h b hb
  have hm : matchingOpen (ireh_extend cond) (cond.length) 0 (by simp) = some (cond.length) := by
    simp_all [matchingOpen]
  have hs1 : step b = {b with progPos := cond.length+1} := by simp_all [step]
  have hs2 : step (step b) = (step b) := by
    simp only [step]
    repeat split <;> simp_all
  have hsl : ∀ l, step^[l] (step b) = step b := by exact Function.iterate_fixed hs2
  intro ⟨n, hn⟩
  rw [halted_at] at hn
  by_cases hnf : n ≥ Nat.find h
  · set k := n - Nat.find h with hk
    have hpos: (execute (ireh_extend cond) input n).progPos = (step^[k] b).progPos := by
      simp [b, execute, ←Function.iterate_add_apply, k, Nat.sub_add_cancel hnf]
    match k with
      | 0   => simp only [Function.iterate_zero, id_eq] at hpos
               simpa using hbpl.symm.trans (hpos.symm.trans hn)
      | l+1 => simp only [Function.iterate_succ, Function.comp_apply, hsl] at hpos
               simpa [hs1] using hpos.symm.trans hn
  · simp_all [halts_gt (not_le.mp hnf) hn]


/-- BF is undecidable
  =================

  We now show that BF is an instance of `DiagModel`. We have proven before that
  a computational model that satisfies these properties cannot decide its own
  halting problem.

  Also, because it is known that BF is Turing complete, the Church-Turing thesis
  implies that *no* computational process that is physically realizable can
  decide the halting problem of BF. (We do not prove Turing completeness here).
-/
instance BrainFuck : DiagModel where
  Data := Data
  halts := halts
  eval := @eval
  if_run_else_halt := ireh_extend
  ireh_halts_of_false := ireh_halts_of_false
  ireh_runs_of_true := ireh_runs_of_true
