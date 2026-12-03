(*                      (row AU_A22,               owner2; successor of          ): the pure facts of the AU arm-22 note,
   as          's D17b/DUAU/Tr2/Pf/AU_A21_lib.v gives them for arm 21 (its digit-length lemmas are used from there): the r2
   note of op 22 (D17b/DP/Tr2/Sites/Ops/Op22_r2.op_inf_sync_r2; dsl.c fa6ddf48 l.1413-1415)
     "inf_sync in=%lu rc=%d left=%lu tin=%lu\n"
   its format at AddrAU.d___str__66 (         's walk AU22_FMT: auipc + 0x2090, addi -716), the rendered line (the model's
   string), its length and byte range, the format's parse (no %n). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DState VmRepA ArmSpecA DslMonad DslPrimD DslRunD DslZlibD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_lib.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition FMT_inf_syncA : list Z := str "inf_sync in=%lu rc=%d left=%lu tin=%lu" ++ [10; 0].
(** the model's line (Op22_r2 l.58-59) *)
Definition sync_line_r2A (n rc left tin : Z) : list Z :=
  s"inf_sync in=" ++ udecZ n ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ s" tin=" ++ udecZ tin ++ nl.

Lemma line_inf_syncA : forall n rc left tin, 0 <= n < 2^64 -> -2^31 <= rc < 2^31 -> 0 <= left < 2^64 -> 0 <= tin < 2^64 ->
  renders FMT_inf_syncA [PA_lu n; PA_i rc; PA_lu left; PA_lu tin] (sync_line_r2A n rc left tin).
Proof. intros n rc left tin Rn Rr Rl Rt. unfold FMT_inf_syncA, sync_line_r2A, nl. pp_line. Qed.

Lemma sync_line_r2A_len : forall n rc left tin, 1 <= zlength (sync_line_r2A n rc left tin) <= 239.
Proof.
  intros n rc left tin. unfold sync_line_r2A, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.udecZ_lengthA n) as L1.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.sdecZ_lengthA rc) as L2.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.udecZ_lengthA left) as L3.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.udecZ_lengthA tin) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ n). generalize dependent (sdecZ rc). generalize dependent (udecZ left).
  generalize dependent (udecZ tin). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma sync_line_r2A_bytes : forall n rc left tin, Forall (fun ch => 0 <= ch < 256) (sync_line_r2A n rc left tin).
Proof.
  intros. unfold sync_line_r2A, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** the format is the pin's 39 bytes + NUL at AddrAU.d___str__66 *)
Lemma fmt_static_inf_syncA :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.fmt_staticA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__66 FMT_inf_syncA = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp_calls_inf_syncA : forall n rc left tin,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.fp_calls (List.length FMT_inf_syncA) FMT_inf_syncA
    [PA_lu n; PA_i rc; PA_lu left; PA_lu tin] = [].
Proof. intros. vm_compute. reflexivity. Qed.
