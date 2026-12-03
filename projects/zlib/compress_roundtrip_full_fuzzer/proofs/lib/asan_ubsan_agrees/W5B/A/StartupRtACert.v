(* w5b-carry (          ): A/StartupRtACert.v, from W5A md5                                  *)
(*                    (          s1): gzio's GzA/StartupGzCert at the round trip's RtImageB (W5A world): the four hole states of W5A/AS/StartupHSAsan checked by evaluation. Ported by                             *)
(** * GzA.StartupGzCert — the boolean facts of gzio_fuzzer's ASan start-up certificate that STARTUP reads
    (              ,           ; compress tier 1's A/TopA.hs_all_ok and A/TopA_cert, at gzio's patched image).

    - [hs_all_ok]: a hole state is at main's entry and passes the three handoff checks (A/HandoffA's
      [hs_start_ok], A/RT_init_mem's [hs_rt_ok], A/HandoffLIB's [hs_lib_ok]);
    - [startup_shape_holes]: the certificate's shape ends only in holes (A/TopA_start's [holes_only]). *)
(*                     (lps         ,          's Db3c certificate): the certificate is now the CONFIG_RSEQ family
   W5B/AS/AsanStartupCertRz (startup_shape_r r, HS_asan_r r).  [startup_shape_holes] is stated for both flags.  The
   per-state lemmas hs_ok_0 / 1000 / 2000 / 3000 and [HS_asan_ok] are REMOVED: every hole state of the Db3c
   certificate (both flags) is at RtSymsB.s_memset + 0, not at main (s_main + 0), so hs_all_ok is false on each
   (checked by vm_compute; RESULT          r1).  Until a certificate with its holes at main exists, the launch files
   take [forall r h ch, HS_asan r h = Some ch -> hs_all_ok ch = true] as a Section hypothesis (StartupRtA5). *)
From Stdlib Require Import ZArith NArith List Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.PropExec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.SpinAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymExec3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymExec3Sound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanCore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlan.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanTablesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanStartup.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanStartupCertRz.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.StartupHSAsanRz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffImage.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffCLX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_init_mem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffLIB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.TopA_start.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Definition hs_all_ok (ch : acs) : bool :=
  (Z.eqb (pc ch) a_main && hs_start_ok ch && hs_rt_ok ASAN_A ch && hs_lib_ok ch)%bool.

Lemma hs_if_some_ok : forall (P : acs -> Prop) (b : bool) (s : acs) (r : option acs) (ch : acs),
  P s -> (r = Some ch -> P ch) -> (if b then Some s else r) = Some ch -> P ch.
Proof. intros P b s r ch Ps Pr H. destruct b; [injection H as <-; exact Ps | exact (Pr H)]. Qed.

(*                     (lps         , Cert2 B certificate, holes at RtSymsB.s_main + 0):         's closing text
   pending/cert-close-ACert.v b19949cb, the 8 hole states of BOTH CONFIG_RSEQ values checked by evaluation. *)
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
