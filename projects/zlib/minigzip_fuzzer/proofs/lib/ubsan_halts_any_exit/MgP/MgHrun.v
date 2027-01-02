(** * MgP.MgHrun — minigzip's HRUN: MgDriver's [Hrun] at MgProg's [run_mg] (            , 2026-11-03; TL 18:14Z item 3)

    GzM/MHarness's adapter part ([h_out], [h_run_calls], [h_target_run], [gz_hrun], pc-inflate) for minigzip: the
    adapter's malloc of the payload, (cfg & 3) + 1 calls of [mg_fuzz_one], each with its "%d\n" line, the free.
    Between calls [hinvM Y]: the allocator owns [Y], the fd table's lookups are lps's starting table's
    ([md_fds0]), one entry per fd, and the file system meets [fsinv].  Section hypotheses:
    - [HCALL]: one call of mg_fuzz_one keeps [hinvM] and returns 0 or -1, at forced_only.  MgP/MgHcall discharges
      it (from MgP/MgS3K's walk at TDOF, with the one premise HFILE, note 18:50Z);
    - [OUT]: the adapter's line keeps the ghost (MHarness's OUT, word for word).
    Revised 19:3xZ: [hinvM]'s fd clause is the lookups (it was the list itself), which is what one call keeps. *)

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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Lemma md0_nodup : List.NoDup (map fst md_fds0).
Proof.
  unfold md_fds0. cbn [map fst]. repeat constructor; cbn [In]; intros H;
    repeat (destruct H as [H|H]; [apply (f_equal (@bv_unsigned 64)) in H; rewrite !unsigned_lit in H by lia; lia|]);
    exact H.
Qed.

Section MgHrun.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Variable out : list Z -> Monad.M GSt unit.
Local Notation gops := (gr_opsMg vsnprintf).
Variable fsinv : Fs.Fs -> Prop.

(** Between calls. *)
Definition hinvM (Y : list bptr) : @assn GSt := fun s mo =>
  own_g Y s mo /\ (forall k, fd_lookup (gs_fds s) k = fd_lookup md_fds0 k) /\ List.NoDup (map fst (gs_fds s))
  /\ fsinv (gs_fs s).

Hypothesis HCALL : forall Y d, Forall (fun b => 0 <= b < 256) d ->
  mspec_fo (hinvM Y) (mg_fuzz_one gops gfuel strerror d) (fun rc s mo => hinvM Y s mo /\ (rc = 0 \/ rc = -1)).

Hypothesis OUT : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec_fo (own_k X F FS) (out l) (fun _ => own_k X F FS).

Lemma h_out_mg : forall Y rc, rc = 0 \/ rc = -1 -> mspec_fo (hinvM Y) (out (dec_line rc)) (fun _ => hinvM Y).
Proof.
  intros Y rc Hrc. apply mspec_fo_pointwise. intros s mo (Ho & Hf & Hnd & Hfs).
  eapply mspec_fo_conseq;
    [apply (OUT Y (gs_fds s) (gs_fs s) (dec_line rc)); destruct Hrc as [->| ->]; [left| right]; reflexivity| |].
  - intros s' mo' [-> ->]. split; [exact Ho| split; reflexivity].
  - intros _ s' mo' [Ho' [E1 E2]]. split; [exact Ho'|]. rewrite E1, E2. split; [| split]; assumption.
Qed.

Lemma h_run_calls_mg : forall Y d n bad, Forall (fun b => 0 <= b < 256) d ->
  mspec_fo (hinvM Y) (run_calls_mg gops gfuel strerror out d n bad) (fun _ => hinvM Y).
Proof.
  intros Y d n. induction n as [|n IH]; intros bad Hd; cbn [run_calls_mg].
  - apply mspec_fo_ret. auto.
  - eapply mspec_fo_bind; [apply HCALL; exact Hd|]. intros rc.
    apply mspec_fo_pure. intros Hrc.
    eapply mspec_fo_bind; [apply h_out_mg; exact Hrc|]. intros u. apply IH. exact Hd.
Qed.

Lemma h_target_run_mg : forall X d cfg FS, fsinv FS -> Forall (fun b => 0 <= b < 256) d ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (target_run_mg gops gfuel strerror out d cfg)
           (fun _ => lownA own_w X).
Proof.
  intros X d cfg FS Hfs Hd. unfold target_run_mg. cbv zeta.
  apply mspec_fo_pointwise. intros s0 mo0 [(Y & Ho) [Ef Efs]].
  eapply mspec_fo_bind with (Q1 := fun a s mo => match a with
                                            | None => own_g (Y ++ X) s mo
                                            | Some None => hinvM (Y ++ X) s mo
                                            | Some (Some q) => hinvM (fst q :: Y ++ X) s mo
                                            end).
  - destruct (zlen d =? 0); cbv iota.
    + apply mspec_fo_ret. intros s mo [-> ->]. split; [exact Ho|].
      split; [intros k; rewrite Ef; reflexivity| split; [rewrite Ef; exact md0_nodup| rewrite Efs; exact Hfs]].
    + eapply mspec_fo_bind.
      { eapply mspec_fo_pre; [apply mspec_fo_of; apply (h_malloc_k (Y ++ X) (zlen d) md_fds0 FS);
                              unfold zlen; lia|].
        intros s mo [-> ->]. split; [exact Ho| split; assumption]. }
      intros [q|]; cbv beta iota; apply mspec_fo_ret; intros s mo [H [E1 E2]].
      * split; [exact H|].
        split; [intros k; rewrite E1; reflexivity| split; [rewrite E1; exact md0_nodup| rewrite E2; exact Hfs]].
      * exact H.
  - intros [[q|]|]; cbv beta iota.
    + eapply mspec_fo_bind; [apply h_run_calls_mg; exact Hd|]. intros bad.
      eapply mspec_fo_bind; [eapply mspec_fo_pre; [apply mspec_fo_of, (g_free_spec (Y ++ X) q)| intros s mo [H _]; exact H]|].
      intros u. apply mspec_fo_ret. intros s mo H. exists Y. apply own_g_w. exact H.
    + eapply mspec_fo_bind; [apply h_run_calls_mg; exact Hd|]. intros bad.
      eapply mspec_fo_bind; [apply mspec_fo_of, g_free_none_spec|]. intros u.
      apply mspec_fo_ret. intros s mo (H & _). exists Y. apply own_g_w. exact H.
    + apply mspec_fo_ret. intros s mo H. exists Y. apply own_g_w. exact H.
Qed.

(** MgDriver's [Hrun] at [run_mg]. *)
Theorem mg_hrun : forall X cfg payload FS, fsinv FS -> Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (run_mg gops gfuel strerror out cfg payload)
           (fun _ => lownA own_w X).
Proof. intros X cfg payload FS Hfs Hd. unfold run_mg. exact (h_target_run_mg X payload [cfg] FS Hfs Hd). Qed.

End MgHrun.
