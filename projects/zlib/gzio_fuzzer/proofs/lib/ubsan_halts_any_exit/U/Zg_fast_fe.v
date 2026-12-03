(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflFast6.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 39 of its 51 lines of code are new or changed and 292 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay RefDeflFast6 RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_fast_fe () := "C5ARocqVerifyHarness?AgentSubmission1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes3sndc5ARocqVerifyHarness?AgentSubmission1U:Zg_fast_fe8ftrip_feC5ARocqVerifyHarness?AgentSubmission1Z<RefDeflFast67st_bodyC47Corelib4Init9Datatypes3fstc5ARocqVerifyHarness?AgentSubmission1U:Zg_fast_fe8floop_feI47Corelib4Init5Logic3and00K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes3nat00I5ARocqVerifyHarness?AgentSubmission1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00I5ARocqVerifyHarness?AgentSubmission1Z:DeflateBlk8loop_out00I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes6option00C5ARocqVerifyHarness?AgentSubmission1Z:DeflateBlkAdeflate_fast_loopK47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes6option01c5ARocqVerifyHarness?AgentSubmission1U:Zg_fast_fe9ftail_fe1C5ARocqVerifyHarness?AgentSubmission1Z:DeflateBlkAdeflate_fast_bodyC5ARocqVerifyHarness?AgentSubmission1Z<RefDeflFast6Ddeflate_fast_body_eqK47Corelib4Init9Datatypes3nat02c5ARocqVerifyHarness?AgentSubmission1U:Zg_fast_fe8ftail_feI47Corelib4Init5Logic2eq00I5ARocqVerifyHarness?AgentSubmission1Z9DeflateLz;block_state00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z3oppC5ARocqVerifyHarness?AgentSubmission1Z<DeflateState>ds_block_startC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltc5ARocqVerifyHarness?AgentSubmission1U:Zg_fast_fe6fbs_okK47Corelib7Numbers7BinNums8positive03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition ftally_fe (s3 : deflate_state) : Prop :=
  snd (st_tally s3) = true -> fb_entry (fst (st_tally s3)) 0.

Definition ftrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (st_fill s flush) = None ->
  let s1 := fst (st_fill s flush) in ftally_fe (st_match (fst (st_hash s1)) (snd (st_hash s1))).

Fixpoint floop_fe (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => ftrip_fe s flush
           /\ match snd (st_body s flush) with
              | LCont => floop_fe f (fst (st_body s flush)) flush
              | _ => True
              end
  end.

Lemma floop_fe_S : forall f s flush,
  floop_fe (S f) s flush = (ftrip_fe s flush /\ match snd (st_body s flush) with LCont => floop_fe f (fst (st_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

Definition ftail_fe1 (s1 : deflate_state) (flush : Z) : Prop :=
  (flush = Z_FINISH -> fb_entry (tail_st s1) 1) /\ (flush <> Z_FINISH -> ds_sym_next s1 <> 0 -> fb_entry (tail_st s1) 0).

Definition ftail_fe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_fast_loop f X flush) with Some _ => True | None => ftail_fe1 (fst (deflate_fast_loop f X flush)) flush end.

Lemma ftail_fe_S : forall flush f X,
  ftail_fe flush (S f) X = match snd (st_body X flush) with
                           | LCont => ftail_fe flush f (fst (st_body X flush))
                           | LBreak => ftail_fe1 (fst (st_body X flush)) flush
                           | LRet bs => True
                           end.
Proof.
  intros flush f X. unfold ftail_fe. cbn [deflate_fast_loop]. rewrite deflate_fast_body_eq.
  destruct (st_body X flush) as [s' o]. cbn [fst snd]. destruct o; reflexivity.
Qed.

Definition fast_fe (d : deflate_state) (flush : Z) : Prop := floop_fe (lz_fuel d) d flush /\ ftail_fe flush (lz_fuel d) d.

Fixpoint fbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => (- 2 ^ 62 <= ds_block_start s < 2 ^ 62)
           /\ match snd (st_body s flush) with
              | LCont => fbs_ok f (fst (st_body s flush)) flush
              | _ => True
              end
  end.

Lemma fbs_ok_S : forall f s flush,
  fbs_ok (S f) s flush = ((- 2 ^ 62 <= ds_block_start s < 2 ^ 62) /\ match snd (st_body s flush) with LCont => fbs_ok f (fst (st_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.
