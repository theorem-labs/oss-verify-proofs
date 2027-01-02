(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate TFB6uSafeE to the zlib scripted driver library. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateSetters Trees TreeModel
  BuildTreeModel GenBitlenModel HuffTree HuffSpec HuffBuild HuffBuild2 HuffFlush HuffSend GenCodesBound
  ScanModel SendModel OverlayFBS OverlayFlush RefFlushBlk11 FB6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TrApi6u TFB6u_1 TFB6u_8 TFB6u_8E.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TFB6uSafe.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
 
 

 
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
 
 

 
End FXG.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Theorem tr_flush_block_run6u_FB6E : tr_flush_block_run6u FB6.
Proof.
  unfold tr_flush_block_run6u. intros F mem0 mem S p PBL ds ra regs sp buf bufp len last MS MC HL HFS Hret HB HBI HRC HS.
  exact (tr_flush_block_run6u_okE F mem0 mem S p PBL ds ra regs sp buf bufp len last MS MC HL HFS Hret HB HBI HRC (FB6_FBSAFE6u _ _ _ _ HS)).
Qed.
End FXG.
