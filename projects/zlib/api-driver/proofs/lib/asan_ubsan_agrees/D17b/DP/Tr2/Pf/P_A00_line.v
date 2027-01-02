(*                      the r2 info line of arm 0 as the printf model renders it (image-free). The r2 twin of                 
   zline_info (dsl.c 11-15 l.801) for dsl.c fa6ddf48 l.783-784 "info flags=%08lx cbound=%lu\n" (no crctab field), proved in
   U_zlines' own environment (its exact import list: pp_zline's rewrites need that reduction behaviour). *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** the r2 format string at target_run's note call (AddrP.a_target_run_29), Printf_zfmts style: the text, the newline, the NUL *)
Definition ZF_info_r2 : list Z := str "info flags=%08lx cbound=%lu" ++ [10] ++ [0].

(** dsl.c fa6ddf48 l.783-784  "info flags=%08lx cbound=%lu\n" *)
Lemma zline_info_r2 : forall flags cb, 0 <= flags < 2^32 -> 0 <= cb < 2^64 ->
  renders ZF_info_r2 [PA_lu flags; PA_lu cb] (s"info flags=" ++ DslZlib.hex8 flags ++ s" cbound=" ++ udecZ cb ++ [10]).
Proof. intros. pp_zline. Qed.
