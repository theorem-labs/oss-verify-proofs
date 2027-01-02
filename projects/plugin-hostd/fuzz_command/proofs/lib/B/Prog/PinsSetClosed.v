(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: the closing pattern of a Theorem Labs lane's working note, not in this delivery, section F for pins_set's
   ASan+UBSan walk (lib/B/Prog/pins_set.v, tpins_set_holds), with the per-binary record hypotheses it names
   discharged at the pinned image (lib/B/Prog/CmdImg.v's instance PB_cmd, whose segments are tfibsegs, and the sink
   head lib/B/YE2k.v tfib_sink_head), after A's SupRemoveAllRefitClosed.v (a working branch) and
   RecBClosed.v (a working branch): cmd_sig_prog_PB, cmd_val_objs_PB, cmd_img_facts_tfib and
   cmd_prw_tfib (PRW: the program's statics lie in tfibsegs' read-write window) are a Theorem Labs lane's lemmas
   (lib/B/Prog/CmdRecRest.v, CmdRecImg.v). What remains is the callees' contracts at every FP state, HB and MTL. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require Import YK11 YK0s YK15 YP09 YI00 YI04.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require Import YK04 YM05 YA0i YA0n.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require Import YG0v YG00 YG0a YG01 YG0f YG0n YG0s YG0d YCbq.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require YI16 YC5d YG0q.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.B Require Import YF0m YB1v.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.B Require YE2k.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib Require Import B.Prog.CmdSyms B.Prog.CmdList B.Prog.CmdPa B.Prog.CmdImg A.Prog.CmdBase B.Prog.CmdObj.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.B.Prog Require Import CmdPaLib.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.B.Prog Require CmdRecBase CmdRecImg CmdRecRest.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.B.Prog Require record_c arg_s_c mix_call_c answer_code_c pins_set_c.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.B.Prog Require pins_set.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Local Open Scope Z_scope.

Section closed. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
#[local] Existing Instance YE2k.tfib_sink_head | 0.
#[local] Existing Instance CmdImg.PB_cmd | 0.
#[local] Notation SEGS := (@pa_segs _ cmd_listing PB_cmd).
Variable B : asyms.
Variable MT : YC5d.ameter_ops.
(* the allocator record and the meter's laws (a Theorem Labs lane's working note, not in this delivery, section 1) *)
Hypothesis HB : CmdBSyms B.
Hypothesis MTL : YC5d.ameter_laws MT.
Theorem tpins_set_closed
  (TRECORD : forall fx0 : YK11.FPState, @record_c.trecord_spec fx0 rc YE2k.tfib_sink_head PB_cmd B MT)
  (TARG_S : forall fx0 : YK11.FPState, @arg_s_c.targ_s_spec fx0 rc YE2k.tfib_sink_head PB_cmd B MT)
  (TMIX_CALL : forall fx0 : YK11.FPState, @mix_call_c.tmix_call_spec fx0 rc YE2k.tfib_sink_head PB_cmd B MT)
  (TANSWER_CODE : forall fx0 : YK11.FPState, @answer_code_c.tanswer_code_spec fx0 rc YE2k.tfib_sink_head PB_cmd B MT) :
  pins_set_c.tpins_set_spec B MT.
Proof.
exact (pins_set.tpins_set_holds B MT TRECORD TARG_S TMIX_CALL TANSWER_CODE CmdRecRest.cmd_val_objs_PB HB MTL
  CmdRecRest.cmd_sig_prog_PB (CmdRecImg.cmd_img_facts_tfib) (CmdRecRest.cmd_prw_tfib B HB)).
Qed.
End closed.
Print Assumptions tpins_set_closed.
About tpins_set_closed.
