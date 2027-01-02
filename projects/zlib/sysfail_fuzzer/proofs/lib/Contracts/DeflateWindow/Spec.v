(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12. Factor the FillWin and Lmatch return interfaces. *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2Tac MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Footprint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBlock Require Spec.
Import ListNotations.
Local Open Scope Z_scope.

Definition stable (ds s : deflate_state) :=
  arr_len (ds_window s) = 2 * ds_w_size ds /\ arr_len (ds_prev s) = ds_w_size ds /\
  arr_len (ds_head s) = ds_hash_size ds /\
  cs_input (ds_strm s) = cs_input (ds_strm ds) /\ ds_wrap s = ds_wrap ds /\
  ds_w_size s = ds_w_size ds /\ ds_hash_size s = ds_hash_size ds.

Definition signed (s : deflate_state) :=
  ds_strstart s - 2 ^ 62 <= ds_block_start s < 2 ^ 62.

Section Common.
Variable steps : bvmap 5 word -> heap -> Prop.
Variable install : heap -> deflate_state -> Prop.
Variable regs : bvmap 5 word.
Variable sp : Z.
Variable clob : list reg.
Variable ds : deflate_state.
Variable m : heap.

Section Fill.
Variable check_start : bool.
Variable LF : franges.
Variable rom : heap -> Prop.
Local Abbreviation next := (fill_window ds).

Definition fill (keep : franges -> heap -> heap -> Prop) :=
  exists R n, steps R n /\ getr R 2 = zw sp /\
    (forall r : reg, reg_in r clob = false -> getr R r = getr regs r) /\
    install n next /\ fw_wf (ds_w_size ds) (ds_hash_size ds) next /\ stable ds next /\
    let tail := keep LF m n /\ Footprint.grows m n /\ rom n in
    if check_start then signed next /\ tail else tail.

Lemma invoke : fill agree_out -> fill DeflateBlock.Spec.framed.
Proof.
  intros (R & n & Run & SP & Saved & State & WF & Keep & Tail).
  exists R, n. split; [exact Run|]. split; [exact SP|]. split; [exact Saved|].
  split; [exact State|]. split; [exact WF|]. split; [exact Keep|].
  destruct check_start.
  - destruct Tail as (Bound & Same & Rest). exact (conj Bound (conj (Footprint.lift _ _ _ Same) Rest)).
  - destruct Tail as (Same & Rest). exact (conj (Footprint.lift _ _ _ Same) Rest).
Qed.
End Fill.

(* The two leaf layouts use a smaller clobber list. The other two
   layouts explicitly restore registers spilled across the search. *)
Inductive spills := Leaf | Through22 | Through27.

Section Match.
Variable saves : spills.
Variables S size cur : Z.
Local Abbreviation next := (longest_match ds cur).
Local Abbreviation writes := ([(sp - size, size); (S + 176, 4)]).

Definition search (keep : franges -> heap -> heap -> Prop) :=
  exists R n, steps R n /\ getr R 10 = zw (snd next) /\
    let tail := (forall r : reg, reg_in r clob = false -> getr R r = getr regs r) /\
        install n (fst next) /\ keep writes m n /\ Footprint.grows m n in
    let extra := fun rest : Prop => reg_get R 2 = zw sp /\
        reg_get R 8 = reg_get regs 8 /\ reg_get R 9 = reg_get regs 9 /\
        reg_get R 18 = reg_get regs 18 /\ reg_get R 19 = reg_get regs 19 /\
        reg_get R 20 = reg_get regs 20 /\ reg_get R 21 = reg_get regs 21 /\
        reg_get R 22 = reg_get regs 22 /\ rest in
    match saves with
    | Leaf => tail
    | Through22 => extra tail
    | Through27 => extra (reg_get R 23 = reg_get regs 23 /\ reg_get R 24 = reg_get regs 24 /\
        reg_get R 25 = reg_get regs 25 /\ reg_get R 26 = reg_get regs 26 /\ reg_get R 27 = reg_get regs 27 /\ tail)
    end.

Lemma find : search agree_out -> search DeflateBlock.Spec.framed.
Proof.
  intros (R & n & Run & Code & Rest).
  exists R, n. split; [exact Run|]. split; [exact Code|].
  destruct saves; cbv zeta iota beta in Rest |- *;
    repeat match type of Rest with
    | _ /\ _ => let H := fresh in destruct Rest as [H Rest]; split;
                 [first [exact H | exact (Footprint.lift _ _ _ H)] |]
    end; exact Rest.
Qed.
End Match.
End Common.
Arguments invoke {_ _ _ _ _ _ _ _ _ _} _.
Arguments find {_ _ _ _ _ _ _ _ _ _ _} _.
