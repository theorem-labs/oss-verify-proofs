(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_memset F_memcpy Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import snprintf_c_proof_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import SnprintfDynSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import ArgsOkD.
Import ListNotations.
Open Scope Z_scope.

 
Lemma arg_dyn_okd : forall (m : mem) (D n lo q : Z) (w : word) (a : parg),
  0 < n -> lo < q -> arg_dyn m D n lo q w a -> arg_okd D n m lo q w a.
Proof.
  intros m D n lo q w a Hn Hq H.
  destruct a as [s|i|u|d|i|u]; cbn [arg_dyn arg_okd arg_static] in H |- *; try exact H; try contradiction.
  destruct H as ((A0 & AB & HF & SL) & SEP).
  destruct SL as (slack & BY & PAD).
  set (a := bv_unsigned w) in *.
  assert (PB : 0 <= str_pad a s < 8) by (unfold str_pad; apply Z.mod_pos_bound; lia).
  assert (PAD' : str_pad a s <= Z.of_nat (length slack)).
  { unfold str_pad, zlength. rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length s). exact PAD. }
  assert (ZL : 0 <= zlength s) by (unfold zlength; lia).
   
  pose proof (firstn_skipn (Z.to_nat (str_pad a s)) slack) as FS.
  rewrite <- FS, app_comm_cons, app_assoc in BY.
  pose proof (proj1 (bytes_at_app psegsUS _ _ _ _) BY) as [BY1 _].
  assert (ZS : zlength (firstn (Z.to_nat (str_pad a s)) slack) = str_pad a s).
  { unfold zlength. rewrite firstn_length_le by lia. lia. }
  exists (firstn (Z.to_nat (str_pad a s)) slack).
  rewrite ZS.
  split; [exact BY1|]. split; [exact HF|].
  split; [unfold str_pad; lia|]. split; [exact A0|].
  split.
  {  
    destruct (Z_le_gt_dec (a + zlength s + 1 + str_pad a s) lo) as [X|X]; [left; exact X|].
    destruct (Z_le_gt_dec q a) as [Y|Y]; [right; exact Y|].
    exfalso. destruct (SEP (Z.max a lo)) as [_ K]; [unfold str_dyn_fp; lia|]. apply K. lia. }
  split; [lia|].
   
  destruct (Z_le_gt_dec (a + zlength s + 1 + str_pad a s) D) as [X|X]; [left; exact X|].
  destruct (Z_le_gt_dec (D + n) a) as [Y|Y]; [right; exact Y|].
  exfalso. destruct (SEP (Z.max a D)) as [K _]; [unfold str_dyn_fp; lia|]. apply K. lia.
Qed.

 
Lemma args_dyn_okd : forall (m : mem) (D n lo q : Z) (slots : list word) (args : list parg),
  0 < n -> lo < q -> args_dyn m D n lo q slots args -> args_okd D n m lo q slots args.
Proof.
  intros m D n lo q slots args Hn Hq. revert slots.
  induction args as [|a args IH]; intros slots H; [destruct slots; exact I|].
  cbn [args_dyn args_okd] in H |- *. destruct slots as [|w slots]; [exact H|]. destruct H as [H1 H2].
  split; [apply arg_dyn_okd; assumption | apply IH; exact H2].
Qed.
