(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflSlow6_4_free to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/DeflSlow6_4.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Segs6 DS6 Callee6 DeflBlkApi6_free FillWin6D_free DeflSlow6_1_free. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import RbWrap6u.
 
Import ListNotations.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

 

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section BRglue.
Variable segs : list Segment.
Variables AL AD AB : Z.
Lemma BR_self : forall F Fc mem0 S p PBL m s,
  BR segs AL AD AB F mem0 S p PBL m s -> BR segs AL AD AB Fc m S p PBL m s.
Proof.
  intros F Fc mem0 S p PBL m s (A & B & C & D & E & G & H & I & J). unfold BR.
  repeat (split; [assumption|]). split; [apply agree_out_refl|]. split; [exact H|]. split; [exact I|]. intros x Hx; exact Hx.
Qed.
Lemma BR_back : forall F Fc mem0 S p PBL m m' s0 s,
  BR segs AL AD AB F mem0 S p PBL m s0 -> BR segs AL AD AB Fc m S p PBL m' s -> (forall x, in_franges Fc x -> in_franges F x) ->
  BR segs AL AD AB F mem0 S p PBL m' s /\ agree_out Fc m m'.
Proof.
  intros F Fc mem0 S p PBL m m' s0 s HB HB' HFc.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & Hag & _).
  split; [| exact Hag].
  eapply BR_rebase; [exact HB|]. eapply BR_weaken; [exact HB' | exact HFc].
Qed.
End BRglue.
End FXG.
