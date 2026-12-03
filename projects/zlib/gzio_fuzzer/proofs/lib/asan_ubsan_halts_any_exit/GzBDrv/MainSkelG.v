(* SPDX-License-Identifier: MIT *)
(** * GzBDrv.MainSkelG — A/MainSkel's skeleton for gzio's run

    The driver's walk from main's entry, by its branches, realizes [T_gz]'s one run: A/MainSkel's [main_realizes]
    with two changes. The exit's file system is the one the run leaves ([EXIT] takes it), and the open of an
    existing input has no refused branch (forced_only), so [H_open] is a [cps] to OPENED alone. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import MainSkel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvT.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section SkelG.
Variable segs : list Segment.
Variable rc_of : list Z -> Fs -> Z.
Variable fs_of : Fs -> Fs.
Variable argv : list (list Z).
Variable fs : Fs.
Variables START OPEN FAILED OPENED : config -> Prop.
Variable EXIT : Fs -> Z -> config -> Prop.

Local Notation gft data := (gz_file_trace rc_of fs_of data fs).

Hypothesis H_exit : forall fs' code c, EXIT fs' code c ->
  rz segs c (t_exit (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)) fs').
Hypothesis H_usage : Z.of_nat (length argv) <> 2 -> cpsE segs START (evw 2 (msg_usage (nth 0 argv []))) (EXIT fs 2).
Hypothesis H_to_open : Z.of_nat (length argv) = 2 -> cps segs START OPEN.
Hypothesis H_open_fail : Z.of_nat (length argv) = 2 -> open_class (nth 1 argv []) fs = OCFail -> cps segs OPEN FAILED.
Hypothesis H_open : Z.of_nat (length argv) = 2 -> open_class (nth 1 argv []) fs <> OCFail -> cps segs OPEN OPENED.
Hypothesis H_failed : Z.of_nat (length argv) = 2 -> cpsE segs FAILED (evw 2 (msg_cannot_open (nth 1 argv []))) (EXIT fs 2).
Hypothesis H_dir : Z.of_nat (length argv) = 2 -> open_class (nth 1 argv []) fs = OCDir ->
  cpsE segs OPENED (evw 2 (msg_read_error (nth 1 argv []))) (EXIT fs 2).
Hypothesis H_file : Z.of_nat (length argv) = 2 -> forall data, open_class (nth 1 argv []) fs = OCFile data ->
  cpsE segs OPENED (evws (ct_chunks (fst (gft (map bv_unsigned data)))))
                   (EXIT (snd (gft (map bv_unsigned data))) (ct_code (fst (gft (map bv_unsigned data))))).

Lemma cpsE_exit_shape_g : forall P ct fs' c, ct_code ct = 0 \/ ct_code ct = 2 ->
  cpsE segs P (evws (ct_chunks ct)) (EXIT fs' (ct_code ct)) -> P c -> rz segs c (ct_shape fs' ct).
Proof.
  intros P ct fs' c Hcode H HP. apply (H _ c HP). intros c' HE.
  replace (Z_to_bv 64 (ct_code ct)) with (bv_and (Z_to_bv 64 (ct_code ct)) (Z_to_bv 64 255)); [apply H_exit; exact HE|].
  destruct Hcode as [-> | ->]; apply bv_eq; vm_compute; reflexivity.
Qed.

Theorem main_realizes_g : forall c, START c ->
  rz segs c (ct_shape (snd (gz_ctrace_of rc_of fs_of argv fs)) (fst (gz_ctrace_of rc_of fs_of argv fs))).
Proof.
  intros c Hc. unfold gz_ctrace_of.
  destruct (Z.eq_dec (Z.of_nat (length argv)) 2) as [E2|NE2].
  - rewrite E2. cbv zeta. change (negb (2 =? 2)) with false. cbv iota.
    apply (H_to_open E2 _ c Hc). intros c1 Hopen.
    destruct (open_class (nth 1 argv []) fs) as [| |data] eqn:Hcl.
    + apply (H_open_fail E2 eq_refl _ c1 Hopen). intros c2 Hf.
      exact (cpsE_exit_shape_g FAILED (mkCT 2 (msg_cannot_open (nth 1 argv [])) 2) fs c2 (or_intror eq_refl)
               (H_failed E2) Hf).
    + apply (H_open E2 ltac:(discriminate) _ c1 Hopen). intros c2 Ho.
      exact (cpsE_exit_shape_g OPENED (mkCT 2 (msg_read_error (nth 1 argv [])) 2) fs c2 (or_intror eq_refl)
               (H_dir E2 eq_refl) Ho).
    + apply (H_open E2 ltac:(discriminate) _ c1 Hopen). intros c2 Ho.
      exact (cpsE_exit_shape_g OPENED _ _ c2 (gz_file_trace_code rc_of fs_of _ _) (H_file E2 data eq_refl) Ho).
  - rewrite (proj2 (Z.eqb_neq _ _) NE2). cbv iota.
    exact (cpsE_exit_shape_g START (mkCT 2 (msg_usage (nth 0 argv [])) 2) fs c (or_intror eq_refl) (H_usage NE2) Hc).
Qed.

End SkelG.

(** [T_gz] is the prefix closure of the run [main_realizes_g] realizes. *)
Lemma T_gz_shape : forall rc_of fs_of argvb fs,
  t_eq (T_gz rc_of fs_of argvb fs)
       (ct_shape (snd (gz_ctrace_of rc_of fs_of (argv_Z argvb) fs)) (fst (gz_ctrace_of rc_of fs_of (argv_Z argvb) fs))).
Proof.
  intros rc_of fs_of argvb fs tr. unfold T_gz, gz_events. rewrite ct_shape_iff. reflexivity.
Qed.
