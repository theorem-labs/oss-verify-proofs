(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    (          s1): gzio's GzA/StartupGzCert at the round trip's RtImageA (W5A world): the four hole states of W5A/AS/StartupHSAsan checked by evaluation. Ported by                             *)
(** * GzA.StartupGzCert — the boolean facts of gzio_fuzzer's ASan start-up certificate that STARTUP reads
    (              ,           ; compress tier 1's A/TopA.hs_all_ok and A/TopA_cert, at gzio's patched image).

    - [hs_all_ok]: a hole state is at main's entry and passes the three handoff checks (A/HandoffA's
      [hs_start_ok], A/RT_init_mem's [hs_rt_ok], A/HandoffLIB's [hs_lib_ok]);
    - [HS_asan_ok]: every hole state of AS/StartupHSAsan passes it, by evaluation, one state a lemma;
    - [startup_shape_holes]: the certificate's shape ends only in holes (A/TopA_start's [holes_only]). *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.SpinAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3Sound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.AS.AsanPlanCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.AS.AsanPlan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.AS.AsanPlanSound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.AS.AsanTablesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.AS.AsanStartup.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.AS.StartupHSAsanRz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.AS.AsanStartupCertRz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.HandoffKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.HandoffImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.HandoffCLX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.HandoffA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_init_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.HandoffLIB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.TopA_start.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

(*                      (lps         , A certificate Dba2c-cert): the hole states of BOTH CONFIG_RSEQ values
   (W5A/AS/StartupHSAsanRz, AsanStartupCertRz.HS_asan_r r) checked by evaluation, one state a lemma; HS_asan_ok and
   startup_shape_holes now take the flag r (were: the old single StartupHSAsan / AsanStartupCert). *)

Definition hs_all_ok (ch : acs) : bool :=
  (Z.eqb (pc ch) a_main && hs_start_ok ch && hs_rt_ok ASAN_A ch && hs_lib_ok ch)%bool.

Lemma hs_ok_t_3000 : hs_all_ok StartupHSAsanRz.HS_asan_t_3000 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_t_2000 : hs_all_ok StartupHSAsanRz.HS_asan_t_2000 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_t_1000 : hs_all_ok StartupHSAsanRz.HS_asan_t_1000 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_t_0 : hs_all_ok StartupHSAsanRz.HS_asan_t_0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_f_3000 : hs_all_ok StartupHSAsanRz.HS_asan_f_3000 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_f_2000 : hs_all_ok StartupHSAsanRz.HS_asan_f_2000 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_f_1000 : hs_all_ok StartupHSAsanRz.HS_asan_f_1000 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma hs_ok_f_0 : hs_all_ok StartupHSAsanRz.HS_asan_f_0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma hs_if_some_ok : forall (P : acs -> Prop) (b : bool) (s : acs) (r : option acs) (ch : acs),
  P s -> (r = Some ch -> P ch) -> (if b then Some s else r) = Some ch -> P ch.
Proof. intros P b s r ch Ps Pr H. destruct b; [injection H as <-; exact Ps | exact (Pr H)]. Qed.

Lemma HS_asan_ok : forall (r : bool) h ch, HS_asan_r r h = Some ch -> hs_all_ok ch = true.
Proof.
  intros [|] h ch; unfold HS_asan_r, StartupHSAsanRz.HS_asan_t, StartupHSAsanRz.HS_asan_f.
  - apply (hs_if_some_ok (fun c => hs_all_ok c = true)); [exact hs_ok_t_3000|].
    apply (hs_if_some_ok (fun c => hs_all_ok c = true)); [exact hs_ok_t_2000|].
    apply (hs_if_some_ok (fun c => hs_all_ok c = true)); [exact hs_ok_t_1000|].
    apply (hs_if_some_ok (fun c => hs_all_ok c = true)); [exact hs_ok_t_0| discriminate].
  - apply (hs_if_some_ok (fun c => hs_all_ok c = true)); [exact hs_ok_f_3000|].
    apply (hs_if_some_ok (fun c => hs_all_ok c = true)); [exact hs_ok_f_2000|].
    apply (hs_if_some_ok (fun c => hs_all_ok c = true)); [exact hs_ok_f_1000|].
    apply (hs_if_some_ok (fun c => hs_all_ok c = true)); [exact hs_ok_f_0| discriminate].
Qed.

Lemma startup_shape_holes : forall r : bool, holes_only (startup_shape_r r) = true.
Proof. intros [|]; vm_cast_no_check (eq_refl true). Qed.
