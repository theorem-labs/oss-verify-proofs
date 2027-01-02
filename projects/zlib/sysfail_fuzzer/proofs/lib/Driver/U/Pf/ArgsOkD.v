(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_printf_core F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_snfile F_sn_write F_fwritex_sn F_vfprintf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg Stdio_kit2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



Definition arg_okd (D DS : Z) (m : mem) (lo sp : Z) (slot : word) (a : parg) : Prop :=
  match a with
  | PA_s s => exists slack : list byte,
      bytes_at psegsUS m (bv_unsigned slot) (zb s ++ Z_to_bv 8 0 :: slack)
      /\ Forall (fun c => 0 < c < 256) s
      /\ ((- (bv_unsigned slot + zlength s + 1)) mod 8 <= zlength slack)
      /\ 0 < bv_unsigned slot
      /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= lo \/ sp <= bv_unsigned slot)
      /\ (bv_unsigned slot + zlength s + 1 <= 2^47)
      /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= D \/ D + DS <= bv_unsigned slot)
  | PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned slot mod 2^32 = i mod 2^32
  | PA_u u => 0 <= u < 2^32 /\ bv_unsigned slot mod 2^32 = u
  | PA_g d => bv_unsigned slot = d
  | PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned slot = i mod 2^64
  | PA_lu u => 0 <= u < 2^64 /\ bv_unsigned slot = u
  end.
Fixpoint args_okd (D DS : Z) (m : mem) (lo sp : Z) (slots : list word) (args : list parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => arg_okd D DS m lo sp w a /\ args_okd D DS m lo sp slots' args'
                  end
  end.

 
Lemma arg_okd_relayout : forall Fp' B' BS' D DS m lo sp ap' sp' w a,
  arg_okd D DS m lo sp w a -> lo <= Fp' -> Fp' + 232 <= sp -> lo <= B' -> B' + BS' <= sp -> lo <= ap' -> ap' + 8 <= sp -> sp' <= sp ->
  arg_ok3 Fp' B' BS' D DS m lo sp' ap' w a.
Proof.
  intros Fp' B' BS' D DS m lo sp ap' sp' w a H H1 H2 H3 H4 H5 H6 H7. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D5 & D6). exists slack.
  repeat (split; [first [assumption | lia]|]). exact D6.
Qed.
Lemma args_okd_relayout : forall Fp' B' BS' D DS m lo sp ap' sp' ws args,
  args_okd D DS m lo sp ws args -> lo <= Fp' -> Fp' + 232 <= sp -> lo <= B' -> B' + BS' <= sp -> lo <= ap' -> ap' + 8 <= sp -> sp' <= sp ->
  args_ok3 Fp' B' BS' D DS m lo sp' ap' ws args.
Proof.
  intros Fp' B' BS' D DS m lo sp ap' sp' ws args. revert ws. induction args as [|a args IH]; intros ws H H1 H2 H3 H4 H5 H6 H7; [destruct ws; exact I|].
  cbn [args_okd args_ok3] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [Ha Hr].
  split; [eapply arg_okd_relayout; eassumption | apply IH; assumption].
Qed.

 
Lemma arg_okd_frame : forall D DS m m' lo sp w a,
  arg_okd D DS m lo sp w a -> munch [(lo, sp); (D, D + DS)] m m' -> arg_okd D DS m' lo sp w a.
Proof.
  intros D DS m m' lo sp w a H MU. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D5 & D6). exists slack.
  split; [|repeat (split; [first [assumption | lia]|]); exact D6].
  eapply bytes_at_transport; [exact BY | exact MU |].
  cbn [disjoint_from]. rewrite length_app, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length. cbn [length]. unfold zlength in *. lia.
Qed.
Lemma args_okd_frame : forall D DS m m' lo sp ws args,
  args_okd D DS m lo sp ws args -> munch [(lo, sp); (D, D + DS)] m m' -> args_okd D DS m' lo sp ws args.
Proof.
  intros D DS m m' lo sp ws args. revert ws. induction args as [|a args IH]; intros ws H MU; [destruct ws; exact I|].
  cbn [args_okd] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2].
  split; [eapply arg_okd_frame; eassumption | apply IH; assumption].
Qed.

 
Lemma arg_okd_lower : forall D DS m lo sp sp' w a,
  arg_okd D DS m lo sp w a -> sp' <= sp -> arg_okd D DS m lo sp' w a.
Proof.
  intros D DS m lo sp sp' w a H Hsp. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D5 & D6). exists slack.
  repeat (split; [first [assumption | lia]|]). exact D6.
Qed.
Lemma args_okd_lower : forall D DS m lo sp sp' ws args,
  args_okd D DS m lo sp ws args -> sp' <= sp -> args_okd D DS m lo sp' ws args.
Proof.
  intros D DS m lo sp sp' ws args. revert ws. induction args as [|a args IH]; intros ws H Hsp; [destruct ws; exact I|].
  cbn [args_okd] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2].
  split; [eapply arg_okd_lower; eassumption | apply IH; assumption].
Qed.
