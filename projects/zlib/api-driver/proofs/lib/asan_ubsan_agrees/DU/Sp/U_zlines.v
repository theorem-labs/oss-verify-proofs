(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7): NOT a port output — image-independent (no literals); the marker only keeps                    from re-porting it. *)
(* [comment removed for export]


 *)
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

(** dsl.c:801  "info flags=%08lx cbound=%lu crctab=%016llx\n" *)
Lemma zline_info : forall flags cb dg,
  0 <= flags < 2^32 -> 0 <= cb < 2^64 -> 0 <= dg < 2^64 ->
  renders ZF_info_flags [PA_lu flags; PA_lu cb; PA_lu dg]
          (s"info flags=" ++ DslZlib.hex8 flags ++ s" cbound=" ++ udecZ cb ++ s" crctab=" ++ hex16 dg ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:1536  "end kind=%s dropped=%d\n" *)
Lemma zline_end : forall (kind : list Z) (dropped : Z),
  zlength kind <= 16 -> -2^31 <= dropped < 2^31 ->
  renders ZF_end_kind [PA_s kind; PA_i dropped] (s"end kind=" ++ kind ++ s" dropped=" ++ sdecZ dropped ++ [10]).
Proof. intros. pose proof (zlength_nonneg' kind). pp_zline. Qed.

(** dsl.c:698  "want_inf wb=%d rc=%d\n" *)
Lemma zline_want_inf : forall wb rc, -2^31 <= wb < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_want_inf_wb [PA_i wb; PA_i rc] (s"want_inf wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:1360  "inf_prime bits=%d val=%d rc=%d\n" *)
Lemma zline_inf_prime : forall bits value rc, -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_inf_prime_bits [PA_i bits; PA_i value; PA_i rc] (s"inf_prime bits=" ++ sdecZ bits ++ s" val=" ++ sdecZ value ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:1298  "inf_getdict rc=%d n=%u\n" *)
Lemma zline_inf_getdict : forall rc n, -2^31 <= rc < 2^31 -> 0 <= n < 2^32 ->
  renders ZF_inf_getdict_rc [PA_i rc; PA_u n] (s"inf_getdict rc=" ++ sdecZ rc ++ s" n=" ++ udecZ n ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:1433  "inf_query mark=%ld codes=%lu syncpt=%d val=%d(%d) und=%d(%d)\n" *)
Lemma zline_inf_query : forall mark codes syncpt val check und subvert,
  -2^63 <= mark < 2^63 -> 0 <= codes < 2^64 -> -2^31 <= syncpt < 2^31 -> -2^31 <= val < 2^31 -> -2^31 <= check < 2^31 ->
  -2^31 <= und < 2^31 -> -2^31 <= subvert < 2^31 ->
  renders ZF_inf_query_mark [PA_li mark; PA_lu codes; PA_i syncpt; PA_i val; PA_i check; PA_i und; PA_i subvert]
          (s"inf_query mark=" ++ sdecZ mark ++ s" codes=" ++ udecZ codes ++ s" syncpt=" ++ sdecZ syncpt ++ s" val=" ++ sdecZ val
           ++ s"(" ++ sdecZ check ++ s") und=" ++ sdecZ und ++ s"(" ++ sdecZ subvert ++ s")" ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:1268  "inf_reset which=%u wb=%d rc=%d\n" *)
Lemma zline_inf_reset : forall which wb rc, 0 <= which < 2^32 -> -2^31 <= wb < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_inf_reset_which [PA_u which; PA_i wb; PA_i rc] (s"inf_reset which=" ++ udecZ which ++ s" wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.

(** dsl.c:1239  "inf_new wb=%d plain=%d rc=%d\n" *)
Lemma zline_inf_new : forall wb plain rc, -2^31 <= wb < 2^31 -> -2^31 <= plain < 2^31 -> -2^31 <= rc < 2^31 ->
  renders ZF_inf_new_wb [PA_i wb; PA_i plain; PA_i rc] (s"inf_new wb=" ++ sdecZ wb ++ s" plain=" ++ sdecZ plain ++ s" rc=" ++ sdecZ rc ++ [10]).
Proof. intros. pp_zline. Qed.
