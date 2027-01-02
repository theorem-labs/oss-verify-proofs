(*                   (api r2          UBSAN pin         , lps         ):                           , the UBSan (DU) twin (   )
   of       's D17b/DP/Tr2/Sp/PA_report.v (md5         ). Changes: names only, D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg,
   DP's Sp/PSpPres -> DU's Sp/USpPres (built in w2; the same 10 names); the plain P_mut_lib import (its report names; this file's
   lemmas are pure) ->       's DU Tr2/Sp/H_report_tr, which carries those names for the r2 UBSan dsl_report. *)
(*                   (api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/PA_report.v = w2 D17b/DP/Sp/PA_report.v (md5         )
   retargeted to the r2 vocabulary (    path, same names). Changes: imports only. Frame-free lemmas (report line, strings). *)
(*                    (G2 ORIG_S, ORIGINAL PLAIN edition r0, bound helper): the frame-free lemmas of the union twin         
   (report_line_length / _bytes, str_static_bytes / _range, mod64_mod32 and the hex helpers; lines 1-77 unchanged). Its
   frame-bound site report_siteP (dsl_report called from dsl_step's own frame, sp = SPF - 304; post PA_note.noteA_post) is
   DROPPED: in the original plain image dsl_step is inlined in target_run, so an arm's report is A_reportGO.report_siteG at
   sp = SPF with frame = []. *)
(* mmap-port            (DRAFT r1): the report site of the plain arms, the P twin of A_sites.report_siteA (with H_report's
   line facts). dsl_report on plain is the base walk P_mut_lib.tr_report (the FNV loop, then the tail call into the dsl_note
   shim; it holds on b021314), and dsl_note is P_vnote.P_dsl_note_spec, so the site is PA_note.note_siteP with
   tr_report in front. Arm frame: sp = SPF - 304, V = SPF + 496. NEW (no issued twin). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag P_vnote PA_fr_lib PA_lib PA_minv PA_model PA_note H_report_tr.                  
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ------------------------------------------------------------------ *)
(** ** the report line (H_report's facts, image-free) *)
(* ------------------------------------------------------------------ *)
Lemma hex_aux_length' : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length' : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length'. reflexivity. Qed.

Lemma report_line_length : forall what rc p, (length what <= 64)%nat ->
  1 <= zlength (report_line what rc p) < 2^31.
Proof.
  intros what rc p H. unfold report_line, zlength. rewrite !length_app. cbn [length s String.length Ascii.N_of_ascii].
  pose proof (sdecZ_length rc). pose proof (udecZ_length (Z.of_N (lengthN p))). unfold udecN. rewrite hex16_length'. lia.
Qed.

Lemma report_line_bytes : forall what rc p, Forall (fun c => 0 <= c < 256) what ->
  Forall (fun c => 0 <= c < 256) (report_line what rc p).
Proof.
  intros what rc p H. unfold report_line.
  repeat (apply Forall_app; split); first [exact H | apply bytes_ok_s | apply bytes_ok_sdecZ | apply bytes_ok_udecN | apply bytes_ok_hex16
    | constructor; [lia| constructor]].
Qed.

Lemma str_static_bytes : forall a s0, str_static a s0 = true -> Forall (fun c => 0 <= c < 256) s0.
Proof.
  intros a s0 H. unfold str_static in H. destruct (image_bytes _ _ _); [| discriminate].
  apply andb_prop in H. destruct H as [H _]. apply andb_prop in H. destruct H as [H _]. apply andb_prop in H. destruct H as [_ H].
  rewrite forallb_forall in H. apply Forall_forall. intros c Hc. specialize (H c Hc). apply andb_prop in H. destruct H as [H1 H2].
  apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma str_static_range : forall a s0, str_static a s0 = true -> 65536 <= a /\ a + zlength s0 + 1 <= STATIC_SPLIT.
Proof.
  intros a s0 H. unfold str_static in H. destruct (image_bytes _ _ _); [| discriminate].
  apply andb_prop in H. destruct H as [H H4]. apply andb_prop in H. destruct H as [H H3].
  apply Z.leb_le in H3. apply Z.leb_le in H4. pose proof (zlength_nonneg' s0). unfold str_pad in H4.
  pose proof (Z.mod_pos_bound (- (a + zlength s0 + 1)) 8 ltac:(lia)). lia.
Qed.

Lemma mod64_mod32 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof.
  intros x. rewrite (Z.mod_eq x (2^64)) by lia.
  replace (x - 2^64 * (x / 2^64)) with (x + (- (x / 2^64) * 2^32) * 2^32) by lia. apply Z.mod_add. lia.
Qed.
