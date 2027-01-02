(** * MgPW.MgHrunW — MgP/MgHrun over lps's FULL relation [mspec] (mgz-ag1, 2026-11-25)

    Made from the halts tree's MgP/MgHrun (over [mspec]) by                          [mspec_of, X] -> [X],
    [mspec_*] -> [mspec_*]; names with a W.  [mg_hrunW]: minigzip's adapter [run_mg] at [mspec], from HCALL (one
    LLVMFuzzerTestOneInput at [mspec], from the start fd table and a file system with [fsinv], back to them) and the
    adapter's line writer OUT at [mspec].  No Axiom, no Admitted. NEW. *)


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

Lemma md0_nodupW : List.NoDup (map fst md_fds0).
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
Definition hinvMW (Y : list bptr) : @assn GSt := fun s mo =>
  own_g Y s mo /\ (forall k, fd_lookup (gs_fds s) k = fd_lookup md_fds0 k) /\ List.NoDup (map fst (gs_fds s))
  /\ fsinv (gs_fs s).

Hypothesis HCALL : forall Y d, Forall (fun b => 0 <= b < 256) d ->
  mspec (hinvMW Y) (mg_fuzz_one gops gfuel strerror d) (fun rc s mo => hinvMW Y s mo /\ (rc = 0 \/ rc = -1)).

Hypothesis OUT : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec (own_k X F FS) (out l) (fun _ => own_k X F FS).

Lemma h_out_mgW : forall Y rc, rc = 0 \/ rc = -1 -> mspec (hinvMW Y) (out (dec_line rc)) (fun _ => hinvMW Y).
Proof.
  intros Y rc Hrc. apply mspec_pointwise. intros s mo (Ho & Hf & Hnd & Hfs).
  eapply mspec_conseq;
    [apply (OUT Y (gs_fds s) (gs_fs s) (dec_line rc)); destruct Hrc as [->| ->]; [left| right]; reflexivity| |].
  - intros s' mo' [-> ->]. split; [exact Ho| split; reflexivity].
  - intros _ s' mo' [Ho' [E1 E2]]. split; [exact Ho'|]. rewrite E1, E2. split; [| split]; assumption.
Qed.

Lemma h_run_calls_mgW : forall Y d n bad, Forall (fun b => 0 <= b < 256) d ->
  mspec (hinvMW Y) (run_calls_mg gops gfuel strerror out d n bad) (fun _ => hinvMW Y).
Proof.
  intros Y d n. induction n as [|n IH]; intros bad Hd; cbn [run_calls_mg].
  - apply mspec_ret. auto.
  - eapply mspec_bind; [apply HCALL; exact Hd|]. intros rc.
    apply mspec_pure. intros Hrc.
    eapply mspec_bind; [apply h_out_mgW; exact Hrc|]. intros u. apply IH. exact Hd.
Qed.

Lemma h_target_run_mgW : forall X d cfg FS, fsinv FS -> Forall (fun b => 0 <= b < 256) d ->
  mspec (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (target_run_mg gops gfuel strerror out d cfg)
           (fun _ => lownA own_w X).
Proof.
  intros X d cfg FS Hfs Hd. unfold target_run_mg. cbv zeta.
  apply mspec_pointwise. intros s0 mo0 [(Y & Ho) [Ef Efs]].
  eapply mspec_bind with (Q1 := fun a s mo => match a with
                                            | None => own_g (Y ++ X) s mo
                                            | Some None => hinvMW (Y ++ X) s mo
                                            | Some (Some q) => hinvMW (fst q :: Y ++ X) s mo
                                            end).
  - destruct (zlen d =? 0); cbv iota.
    + apply mspec_ret. intros s mo [-> ->]. split; [exact Ho|].
      split; [intros k; rewrite Ef; reflexivity| split; [rewrite Ef; exact md0_nodupW| rewrite Efs; exact Hfs]].
    + eapply mspec_bind.
      { eapply mspec_pre; [apply (h_malloc_k (Y ++ X) (zlen d) md_fds0 FS);
                              unfold zlen; lia|].
        intros s mo [-> ->]. split; [exact Ho| split; assumption]. }
      intros [q|]; cbv beta iota; apply mspec_ret; intros s mo [H [E1 E2]].
      * split; [exact H|].
        split; [intros k; rewrite E1; reflexivity| split; [rewrite E1; exact md0_nodupW| rewrite E2; exact Hfs]].
      * exact H.
  - intros [[q|]|]; cbv beta iota.
    + eapply mspec_bind; [apply h_run_calls_mgW; exact Hd|]. intros bad.
      eapply mspec_bind; [eapply mspec_pre; [apply (g_free_spec (Y ++ X) q)| intros s mo [H _]; exact H]|].
      intros u. apply mspec_ret. intros s mo H. exists Y. apply own_g_w. exact H.
    + eapply mspec_bind; [apply h_run_calls_mgW; exact Hd|]. intros bad.
      eapply mspec_bind; [apply g_free_none_spec|]. intros u.
      apply mspec_ret. intros s mo (H & _). exists Y. apply own_g_w. exact H.
    + apply mspec_ret. intros s mo H. exists Y. apply own_g_w. exact H.
Qed.

(** MgDriver's [Hrun] at [run_mg]. *)
Theorem mg_hrunW : forall X cfg payload FS, fsinv FS -> Forall (fun b => 0 <= b < 256) payload ->
  mspec (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (run_mg gops gfuel strerror out cfg payload)
           (fun _ => lownA own_w X).
Proof. intros X cfg payload FS Hfs Hd. unfold run_mg. exact (h_target_run_mgW X payload [cfg] FS Hfs Hd). Qed.

End MgHrun.
