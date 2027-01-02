(** * MgLB.LBRunMg — minigzip's adapter at the live budget, and LBDrv's [run_LS_stmt] for it (       , 2026-11-03;
      H_NOMEM P4; gzio's GzLB/LBEmit and LBHarness' [run_calls_p_LS] / [target_run_p_LS] / [run_p_LS])

    - [emit_out_mg_LS]: the adapter's line (printf "%d\n" on stdout) keeps every [QIp X] (LBEmit's proof at
      [emit_model_mg], which is DrvGzDefs' [emit_model] word for word);
    - [run_calls_mg_LS] / [target_run_mg_LS]: the calls over the payload copy, from MgLB/LBHarnessMg's
      [mg_fuzz_one_LS];
    - [run_mg_LS]: LBDrv's [run_LS_stmt] for [run_mg] at the plain record and [emit_out_mg].
    Over LBHarnessMg's handle interface ([HV] and its seven facts), as Section hypotheses until        's P2 lands.
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Inv LB_Raw LB_PDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg GzProg GzOpenMg GzOblMg GzStrerrorW GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzD Require Import EmitM1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBLiftS LBDrv LBPrim LBInst LBBase LBBaseW LBStdio LBHarnessMg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma emit_out_mg_LS : forall X l, mspecLS LBUDGET (QIp X) (emit_out_mg l) (fun _ => QIp X).
Proof.
  intros X l. unfold emit_out_mg, QIp, QIg.
  apply (mspecLS_lift LBUDGET (emit_model_mg l) (QI (map gpz X) Pstat_g) (fun _ => QI (map gpz X) Pstat_g)).
  unfold emit_model_mg.
  destruct (list_eq_dec _ _ _); [| destruct (list_eq_dec _ _ _); [| apply mspecLS_munr]].
  all: apply mspecL_LS; apply (stdout_vprintf_L ps_so set_so_ps LBUDGET (QI (map gpz X) Pstat_g));
    [ intros s mo v H; exact (QI_set_so _ _ _ _ v H)
    | apply (writev_L LBUDGET _ (QI_live _ _))
    | apply (ioctl_L LBUDGET _ (QI_live _ _)) ].
Qed.

(** gzio's GzLB/LBHandle [g_free_none_LS], word for word (MgLB has no LBHandle). *)
Lemma g_free_none_LS : forall X, mspecLS LBUDGET (QIp X) (g_free None) (fun _ => QIp X).
Proof. intros X. unfold g_free. apply mspecLS_ret. auto. Qed.

Section Run.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).

Variable HV : list (gptr * Z) -> option G -> assn GSt.
Hypothesis HGZOPEN : forall Y p m, yok Y -> zlen p <= 4096 ->
  mspecLS LBUDGET (QIp Y) (gzopen gops p m) (fun r => match r with None => QIp Y | Some g => HV Y (Some g) end).
Hypothesis HGZWRITE : forall Y f buf len,
  mspecLS LBUDGET (HV Y f) (gzwrite gops gfuel f buf len) (fun r => HV Y (fst r)).
Hypothesis HGZREAD : forall Y f len,
  mspecLS LBUDGET (HV Y f) (gzread gops gfuel f len) (fun r => HV Y (fst (fst r))).
Hypothesis HGZCLOSE : forall Y f, mspecLS LBUDGET (HV Y f) (gzclose gops gfuel f) (fun _ => QIp Y).
Hypothesis HV_frame : forall {A} (m : Monad.M GSt A) (P : A -> Prop) Y f,
  (forall X, mspecLS LBUDGET (QIp X) m (fun r s mo => QIp X s mo /\ P r)) ->
  mspecLS LBUDGET (HV Y f) m (fun r s mo => HV Y f s mo /\ P r).
Hypothesis HV_fopen : forall Y f p wr, yokf Y ->
  mspecLS LBUDGET (HV Y f) (mg_fopen_at p wr)
    (fun r => match r with inl fl => HV (fbl fl ++ Y) f | inr _ => HV Y f end).
Hypothesis HV_fclose : forall Y f fl, mspecLS LBUDGET (HV (fbl fl ++ Y) f) (mg_fclose fl) (fun _ => HV Y f).

Local Notation fuzz_LS :=
  (mg_fuzz_one_LS vsnprintf gfuel HV HGZOPEN HGZWRITE HGZREAD HGZCLOSE (@HV_frame) HV_fopen HV_fclose).

Lemma run_calls_mg_LS : forall n Y d bad, yok0 Y ->
  mspecLS LBUDGET (QIp Y) (run_calls_mg gops gfuel gm_strerrorW emit_out_mg d n bad) (fun _ => QIp Y).
Proof.
  induction n as [|n IH]; intros Y d bad HY; cbn [run_calls_mg].
  - apply mspecLS_ret. intros s mo H. exact H.
  - eapply mspecLS_bind; [apply (fuzz_LS Y d HY)|]. intros rc.
    eapply mspecLS_seq; [apply emit_out_mg_LS|]. intros ?u. apply IH. exact HY.
Qed.

Lemma target_run_mg_LS : forall Y d cfg, (length Y <= 1)%nat -> Forall (fun yb => 0 <= snd yb) Y ->
  szsumG (map gpz Y) <= MAX_INPUT + 1 -> zlen d <= MAX_INPUT ->
  mspecLS LBUDGET (QIp Y) (target_run_mg gops gfuel gm_strerrorW emit_out_mg d cfg) (fun _ => QIp Y).
Proof.
  intros Y d cfg YL YN YS DL. assert (D0 : 0 <= zlen d) by (unfold zlen; lia).
  unfold target_run_mg. cbv zeta. cbn [gmalloc gfree gr_opsMg gzopsMg].
  eapply mspecLS_bind with (Q1 := fun a s mo => match a with
                                                | None => QIp Y s mo
                                                | Some o => QIp (optz o (zlen d) ++ Y) s mo
                                                end).
  { destruct (zlen d =? 0).
    - apply mspecLS_ret. intros s mo H. exact H.
    - eapply mspecLS_bind.
      { eapply mspecLS_pre; [apply g_malloc_LS; lia|]. intros s mo H. split; [exact H|].
        apply mal_okP_of; [lia| exact YN| unfold SUMMAX_G; change (2 ^ 24) with 16777216; unfold MAX_INPUT in *; lia|
          unfold MAX_INPUT in *; lia]. }
      intros p. apply mspecLS_ret. intros s mo H. destruct p as [q|]; exact H. }
  intros [o|]; cbv beta iota; [| apply mspecLS_ret; intros s mo H; exact H].
  assert (YB : yok0 (optz o (zlen d) ++ Y)).
  { destruct o as [q|]; cbn [optz app].
    - split; [cbn [length]; lia|]. split; [constructor; [cbn [snd]; lia| exact YN]|].
      change (szsumG (map gpz ((q, zlen d) :: Y))) with (zlen d + szsumG (map gpz Y)). unfold MAX_INPUT in *. lia.
    - split; [lia|]. split; [exact YN| unfold MAX_INPUT in *; lia]. }
  eapply mspecLS_bind; [apply (run_calls_mg_LS _ (optz o (zlen d) ++ Y) d false YB)|]. intros bad.
  eapply mspecLS_seq.
  { destruct o as [q|]; cbn [optz app]; [apply g_free_LS| apply g_free_none_LS]. }
  intros ?u. apply mspecLS_ret. intros s mo H. exact H.
Qed.

(** LBDrv's [run_LS_stmt] for minigzip's harness as the driver calls it. *)
Theorem run_mg_LS : run_LS_stmt (run_mg gops gfuel gm_strerrorW emit_out_mg).
Proof.
  intros b cap cfg payload Hcap Hlen Hby. unfold run_mg.
  apply (mspecLS_conseq LBUDGET _ (QIp [((b, 0), cap)]) _ _ _ (target_run_mg_LS [((b, 0), cap)] payload [cfg]
           ltac:(cbn; lia) ltac:(repeat constructor; cbn [snd]; lia) ltac:(unfold szsumG; cbn; unfold MAX_INPUT in *; lia)
           ltac:(exact Hlen))).
  - intros s mo H. exact H.
  - intros a s mo H. exists []. exact H.
Qed.

End Run.

(** ** The handle interface P2 owes, bundled (the seam with          P2 delivers an [HV] and this record) *)
Record HV_iface (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat)
    (HV : list (gptr * Z) -> option (gzst gptr GDS GISR) -> assn GSt) : Prop := {
  hv_gzopen : forall Y p m, yok Y -> zlen p <= 4096 ->
    mspecLS LBUDGET (QIp Y) (gzopen (gr_opsMg vsnprintf) p m)
      (fun r => match r with None => QIp Y | Some g => HV Y (Some g) end);
  hv_gzwrite : forall Y f buf len,
    mspecLS LBUDGET (HV Y f) (gzwrite (gr_opsMg vsnprintf) gfuel f buf len) (fun r => HV Y (fst r));
  hv_gzread : forall Y f len,
    mspecLS LBUDGET (HV Y f) (gzread (gr_opsMg vsnprintf) gfuel f len) (fun r => HV Y (fst (fst r)));
  hv_gzclose : forall Y f, mspecLS LBUDGET (HV Y f) (gzclose (gr_opsMg vsnprintf) gfuel f) (fun _ => QIp Y);
  hv_frame : forall A (m : Monad.M GSt A) (P : A -> Prop) Y f,
    (forall X, mspecLS LBUDGET (QIp X) m (fun r s mo => QIp X s mo /\ P r)) ->
    mspecLS LBUDGET (HV Y f) m (fun r s mo => HV Y f s mo /\ P r);
  hv_fopen : forall Y f p wr, yokf Y ->
    mspecLS LBUDGET (HV Y f) (mg_fopen_at p wr)
      (fun r => match r with inl fl => HV (fbl fl ++ Y) f | inr _ => HV Y f end);
  hv_fclose : forall Y f fl, mspecLS LBUDGET (HV (fbl fl ++ Y) f) (mg_fclose fl) (fun _ => HV Y f)
}.

Theorem run_mg_LS_iface : forall vsnprintf gfuel HV, HV_iface vsnprintf gfuel HV ->
  run_LS_stmt (run_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg).
Proof.
  intros vsnprintf gfuel HV [H1 H2 H3 H4 H5 H6 H7].
  exact (run_mg_LS vsnprintf gfuel HV H1 H2 H3 H4 H5 H6 H7).
Qed.

End WithCeiling.
