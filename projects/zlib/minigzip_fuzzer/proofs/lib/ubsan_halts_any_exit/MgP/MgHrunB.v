(** * MgP.MgHrunB — MgP/MgHrun over        's [nstep_fo_b] (            , 2026-11-03; HMODELB).
    Generated from MgHrun (c3879e9a) by                         [mspec_fo] -> [mspec_fob] (MgP/MSafeFOB),
    lemma names with a [b]; [hinvM] and [md0_nodup] are MgHrun's own. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOpenMg GzOpsMg GzModelsRS.
(*        m20 (team-lead 08:22Z ruling 1, D1): [h_malloc_k] from GzM/MMallocK (agreement edition p7k1), not from
   gzio's harness text GzM/MHarness, which leaves the minigzip cone. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MDriver MSafeFO MMallocK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MSafeFOB MgHrun.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section MgHrunB.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Variable out : list Z -> Monad.M GSt unit.
Local Notation gops := (gr_opsMg vsnprintf).
Variable fsinv : Fs.Fs -> Prop.

(** Between calls. *)

Hypothesis HCALL : forall Y d, Forall (fun b => 0 <= b < 256) d ->
  mspec_fob (hinvM fsinv Y) (mg_fuzz_one gops gfuel strerror d) (fun rc s mo => hinvM fsinv Y s mo /\ (rc = 0 \/ rc = -1)).

Hypothesis OUT : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec_fob (own_k X F FS) (out l) (fun _ => own_k X F FS).

Lemma h_out_mgb : forall Y rc, rc = 0 \/ rc = -1 -> mspec_fob (hinvM fsinv Y) (out (dec_line rc)) (fun _ => hinvM fsinv Y).
Proof.
  intros Y rc Hrc. apply mspec_fob_pointwise. intros s mo (Ho & Hf & Hnd & Hfs).
  eapply mspec_fob_conseq;
    [apply (OUT Y (gs_fds s) (gs_fs s) (dec_line rc)); destruct Hrc as [->| ->]; [left| right]; reflexivity| |].
  - intros s' mo' [-> ->]. split; [exact Ho| split; reflexivity].
  - intros _ s' mo' [Ho' [E1 E2]]. split; [exact Ho'|]. rewrite E1, E2. split; [| split]; assumption.
Qed.

Lemma h_run_calls_mgb : forall Y d n bad, Forall (fun b => 0 <= b < 256) d ->
  mspec_fob (hinvM fsinv Y) (run_calls_mg gops gfuel strerror out d n bad) (fun _ => hinvM fsinv Y).
Proof.
  intros Y d n. induction n as [|n IH]; intros bad Hd; cbn [run_calls_mg].
  - apply mspec_fob_ret. auto.
  - eapply mspec_fob_bind; [apply HCALL; exact Hd|]. intros rc.
    apply mspec_fob_pure. intros Hrc.
    eapply mspec_fob_bind; [apply h_out_mgb; exact Hrc|]. intros u. apply IH. exact Hd.
Qed.

Lemma h_target_run_mgb : forall X d cfg FS, fsinv FS -> Forall (fun b => 0 <= b < 256) d ->
  mspec_fob (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (target_run_mg gops gfuel strerror out d cfg)
           (fun _ => lownA own_w X).
Proof.
  intros X d cfg FS Hfs Hd. unfold target_run_mg. cbv zeta.
  apply mspec_fob_pointwise. intros s0 mo0 [(Y & Ho) [Ef Efs]].
  eapply mspec_fob_bind with (Q1 := fun a s mo => match a with
                                            | None => own_g (Y ++ X) s mo
                                            | Some None => hinvM fsinv (Y ++ X) s mo
                                            | Some (Some q) => hinvM fsinv (fst q :: Y ++ X) s mo
                                            end).
  - destruct (zlen d =? 0); cbv iota.
    + apply mspec_fob_ret. intros s mo [-> ->]. split; [exact Ho|].
      split; [intros k; rewrite Ef; reflexivity| split; [rewrite Ef; exact md0_nodup| rewrite Efs; exact Hfs]].
    + eapply mspec_fob_bind.
      { eapply mspec_fob_pre; [apply mspec_fob_of; apply (h_malloc_k (Y ++ X) (zlen d) md_fds0 FS);
                              unfold zlen; lia|].
        intros s mo [-> ->]. split; [exact Ho| split; assumption]. }
      intros [q|]; cbv beta iota; apply mspec_fob_ret; intros s mo [H [E1 E2]].
      * split; [exact H|].
        split; [intros k; rewrite E1; reflexivity| split; [rewrite E1; exact md0_nodup| rewrite E2; exact Hfs]].
      * exact H.
  - intros [[q|]|]; cbv beta iota.
    + eapply mspec_fob_bind; [apply h_run_calls_mgb; exact Hd|]. intros bad.
      eapply mspec_fob_bind; [eapply mspec_fob_pre; [apply mspec_fob_of, (g_free_spec (Y ++ X) q)| intros s mo [H _]; exact H]|].
      intros u. apply mspec_fob_ret. intros s mo H. exists Y. apply own_g_w. exact H.
    + eapply mspec_fob_bind; [apply h_run_calls_mgb; exact Hd|]. intros bad.
      eapply mspec_fob_bind; [apply mspec_fob_of, g_free_none_spec|]. intros u.
      apply mspec_fob_ret. intros s mo (H & _). exists Y. apply own_g_w. exact H.
    + apply mspec_fob_ret. intros s mo H. exists Y. apply own_g_w. exact H.
Qed.

(** MgDriver's [Hrun] at [run_mg]. *)
Theorem mg_hrunb : forall X cfg payload FS, fsinv FS -> Forall (fun b => 0 <= b < 256) payload ->
  mspec_fob (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (run_mg gops gfuel strerror out cfg payload)
           (fun _ => lownA own_w X).
Proof. intros X cfg payload FS Hfs Hd. unfold run_mg. exact (h_target_run_mgb X payload [cfg] FS Hfs Hd). Qed.

End MgHrunB.
