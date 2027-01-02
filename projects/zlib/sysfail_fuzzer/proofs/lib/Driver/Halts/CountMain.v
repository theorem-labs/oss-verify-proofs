(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Specs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Nodes Decode OpenSafeR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import
  Prelim Monad MSafe MSafeP Stdio Malloc PState Driver Prog KEv ModelInv FreshIface ModelInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DriverDFacts SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import CountRun RunStatus.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
Import ListNotations.
Open Scope Z_scope.

Lemma main_count_range rs argv :
  Forall (fun a => zlength a <= ARG_MAX_LEN) argv ->
  argok (map (Z_to_bv 8) (nth 1 argv [])) ->
  mspecP (fun s mo => GI [] s mo /\ lowest_fd_none (m_fds mo) = false)
    (main_modelD Prog.io raw_malloc raw_free rs RUNP argv)
    (fun code _ _ => 0 <= code <= 251).
Proof.
  intros Hargv Hok. unfold main_modelD.
  assert (Hnth : forall i, zlength (nth i argv []) <= ARG_MAX_LEN).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->].
    - exact (proj1 (Forall_forall _ _) Hargv _ Hin).
    - unfold zlength, ARG_MAX_LEN. cbn. lia. }
  apply mspecP_if; intros _.
  { eapply mspecP_pre; [| intros s mo [Ho _]; exact Ho].
    eapply mspecP_seq; [apply (ownG_diag [] 0); cbn; apply Hnth|].
    intros _. apply mspecP_ret. intros. lia. }
  eapply mspecP_bind; [apply (read_allD_specP rs []); [apply Hnth|unfold RDX, C31, C40, C44, cntr; cbn; lia|exact Hok]|].
  intros [|buf content]; cbn beta iota.
  { apply mspecP_ret. intros. lia. }
  apply mspecP_exI. intros j. apply mspecP_pure_l. intros Hj.
  apply mspecP_pointwise. intros s0 mo0 (HG & Hlen & HB).
  eapply mspecP_pre with (P := GI [buf]); [| intros s mo [-> ->]; exact HG].
  apply mspecP_if; intros _.
  2: apply mspecP_if; intros _.
  1,2: eapply mspecP_seq; [apply mspec_mspecP; apply s_diag_GI; exact I|];
       intros _; eapply mspecP_seq; [apply mspec_mspecP; apply raw_free_spec; apply frame_ok_Gso|];
       intros _; apply mspecP_ret; intros; lia.
  set (cl := Z.land (le16 content) 0x7fff).
  pose proof (land_7fff_range (le16 content)) as Hcl. fold cl in Hcl.
  destruct (hdr_config_ok cl content HB Hcl) as [C1 C2].
  destruct (hdr_payload_ok cl content HB Hlen) as [P1 P2].
  eapply mspecP_bind.
  - eapply mspecP_tall.
    + apply run_count_nonnegative; [constructor; try assumption; lia|apply hdr_bitmap_ok; exact HB].
    + intros s. apply runD_zlibSP_status.
  - intros [status n]. apply mspecP_pointwise.
    intros s0' mo0' [[[J HJ] Hn] Hstatus].
    change (0 <= n) in Hn.
    change (status = 0 \/ status = 3) in Hstatus.
    eapply mspecP_seq.
    + eapply mspecP_pre; [apply mspec_mspecP; apply (raw_free_spec J Gso buf frame_ok_Gso)|].
      intros s mo [-> ->]. eapply GI_perm; [| exact HJ].
      symmetry. rewrite <- (app_nil_r J) at 1. apply Permutation_middle.
    + intros _. apply mspecP_ret. intros.
      destruct (Z.testbit _ 15); [unfold count_status, COUNT_MAX; destruct (Z.ltb_spec n 251)|]; lia.
Qed.
