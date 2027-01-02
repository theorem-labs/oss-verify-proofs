(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import FmtFp SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_core_commonM2.
Import ListNotations.
Open Scope Z_scope.
Module Pure := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_core_commonM2.
Lemma no_float_calls : forall fuel s args cnt x,
  Printf_model2.printf_pieces_loop2 fuel s args cnt = Some x -> Pure.fp_calls2 fuel s args = [].
Proof.
  induction fuel as [|fuel IH]; intros s args cnt x H; [discriminate H|].
  rewrite Pure.fp_calls2_S.
  destruct s as [|c s0]; [discriminate H|].
  cbn [Printf_model2.printf_pieces_loop2 Pure.fp_calls2] in H |- *.
  destruct (c =? 0); [reflexivity|].
  cbv zeta in H |- *.
  destruct (skipn (Datatypes.length (lit_run (c :: s0))) (c :: s0)) as [|c1 s2]; [discriminate H|].
  cbn [Printf_model2.printf_pieces_loop2 Pure.fp_calls2] in H |- *.
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [discriminate H|].
  cbn [Printf_model2.printf_pieces_loop2 Pure.fp_calls2] in H |- *.
  destruct (0 <? zlength (lit_run (c :: s0))); cbn [Printf_model2.printf_pieces_loop2 Pure.fp_calls2] in H |- *.
  - destruct (INT_MAX - cnt <? zlength (lit_run (c :: s0))); [discriminate H|].
    destruct (Printf_model2.printf_pieces_loop2 fuel (c1 :: s2) args (cnt + zlength (lit_run (c :: s0)))) as [[ps r]|] eqn:LP;
      [|discriminate H].
    exact (IH _ _ _ _ LP).
  - destruct (parse_dir s2) as [[d s3]|]; cbn [Printf_model2.printf_pieces_loop2 Pure.fp_calls2] in H |- *.
    + destruct args as [|a args']; [discriminate H|].
      destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:CP; [|discriminate H].
      destruct (Printf_model2.printf_pieces_loop2 fuel s3 args' cnt') as [[ps r]|] eqn:LP; [|discriminate H].
      destruct a as [s'|i|u|dd|i|u]; try exact (IH _ _ _ _ LP).
      cbn in CP. discriminate CP.
    + destruct (parse_dir_new s2) as [[[d star] rest]|]; [|discriminate H].
      destruct star.
      * destruct args as [|pa more]; [discriminate H|]. destruct pa; try discriminate H.
        destruct more as [|a tail]; [discriminate H|].
        match type of H with context [conv_pieces2 ?c ?dd ?aa] =>
          destruct (conv_pieces2 c dd aa) as [[p cv]|] eqn:C end; [|discriminate H].
        destruct (printf_pieces_loop2 fuel rest tail cv) as [[pieces r]|] eqn:R; [|discriminate H].
        destruct a; try exact (IH _ _ _ _ R).
        unfold conv_pieces2 in C. repeat match type of C with context [if ?b then _ else _] => destruct b end; discriminate C.
      * destruct args as [|a tail]; [discriminate H|].
        destruct (conv_pieces2 cnt d a) as [[p cv]|] eqn:C; [|discriminate H].
        destruct (printf_pieces_loop2 fuel rest tail cv) as [[pieces r]|] eqn:R; [|discriminate H].
        destruct a; try exact (IH _ _ _ _ R).
        unfold conv_pieces2 in C. repeat match type of C with context [if ?b then _ else _] => destruct b end; discriminate C.
Qed.
