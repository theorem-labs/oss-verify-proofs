(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12. Factor the return interfaces of DeflBlkApi6p, DeflBlkApi6u and DeflBlkApiF6a. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2Tac MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz DeflateBlk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Footprint.
Local Open Scope Z_scope.

Record shadow := {
  stack : heap -> Prop;
  fake : franges;
  allocator : heap -> Prop;
  retained : franges -> heap -> heap -> Prop
}.

Definition framed (F : franges) := Footprint.preserves (fun x => in_franges F (bv_unsigned x)).

Definition enter regs S flush sp ra (run : Prop) :=
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra -> run.

(* Only the produced prefix of the output buffer belongs to the write set. *)
Section Contract.
Variable check : option shadow.
Variable steps : bvmap 5 word -> heap -> Prop.
Variable install : heap -> deflate_state -> Prop.
Variable writes : Z -> franges.
Variables rod rom : heap -> Prop.
Variable ds : deflate_state.
Variable result : deflate_state * block_state.
Variable regs : bvmap 5 word.
Variable sp : Z.
Variable m : heap.

Local Abbreviation state := (fst result).
Local Abbreviation changed := (writes (Z.of_nat (length (cs_out_rev (ds_strm state))))).

Definition post (keep : franges -> heap -> heap -> Prop) :=
  exists R n,
    steps R n /\ install n state /\
    let tail := fun F (last : Prop) =>
      getr R 10 = zw (bs_code (snd result)) /\
      getr R 2 = zw sp /\
      (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r) /\
      keep F m n /\ rod n /\ rom n /\ Footprint.grows m n /\ last in
    match check with
    | None => tail changed (lzk ds state)
    | Some a => stack a n /\
        tail (changed ++ fake a) (lzk ds state /\ allocator a n /\ retained a changed m n)
    end.

Lemma invoke : post agree_out -> post framed.
Proof.
  intros (R & n & Run & Rep & Out).
  exists R, n. split; [exact Run|]. split; [exact Rep|].
  destruct check; cbv beta iota zeta in Out |- *.
  - destruct Out as (Shadow & Code & Stack & Saved & Same & Rest).
    exact (conj Shadow (conj Code (conj Stack (conj Saved (conj (Footprint.lift _ _ _ Same) Rest))))).
  - destruct Out as (Code & Stack & Saved & Same & Rest).
    exact (conj Code (conj Stack (conj Saved (conj (Footprint.lift _ _ _ Same) Rest)))).
Qed.
End Contract.
Arguments invoke {_ _ _ _ _ _ _ _ _ _ _} _.

Lemma outside {F m n} : framed F m n -> agree_out F m n.
Proof. apply Footprint.outside. Qed.

Lemma weaken {F G m n} : framed F m n ->
  (forall x, in_franges F x -> in_franges G x) -> agree_out G m n.
Proof. intro Ret. eapply agree_out_weaken. exact (outside Ret). Qed.
