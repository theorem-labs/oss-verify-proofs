(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require UHarnessCase11.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUC3 Require GzPf80.
Open Scope Z_scope.

Section Pfs.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
(** the instance's vsnprintf is U6's printf model *)
Hypothesis HVS : forall fmt args, vsnprintf fmt args = gvs_of F_fpglue.FPP_gz fmt args.
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.

Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).

Lemma ua_pfs : UHarnessCase11.pf_some gops.
Proof.
  destruct GzPf80.pfsome_gvs as (D & F & C & S & T).
  destruct GzPf80.pf80_gvs as (D8 & F8 & C8 & S8 & T8).
  unfold UHarnessCase11.pf_some. change (gvsnprintf gops) with vsnprintf. unfold SN_TEXT_MAX.
  split; [intros v Hv; destruct (D v Hv) as (out & E); exists out; rewrite HVS;
          split; [exact E | exact (D8 v out Hv E)]|].
  split; [intros b Hb; destruct (F b Hb) as (out & E); exists out; rewrite HVS;
          split; [exact E | exact (F8 b out Hb E)]|].
  split; [intros c Hc; destruct (C c Hc) as (out & E); exists out; rewrite HVS;
          split; [exact E | exact (C8 c out Hc E)]|].
  split; [intros s Hs _; destruct (S s Hs) as (out & E); exists out; rewrite HVS;
          split; [exact E | exact (S8 s out Hs E)]|].
  intros s Hs _; destruct (T s Hs) as (out & E); exists out; rewrite HVS.
  split; [exact E | exact (T8 s out Hs E)].
Qed.

End Pfs.
