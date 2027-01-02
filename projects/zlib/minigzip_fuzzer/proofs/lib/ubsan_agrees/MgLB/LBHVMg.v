(** * MgLB.LBHVMg — the handle interface's frame / FILE facts for any handle invariant of gzio's [hinv] shape
      (       , 2026-11-03; H_NOMEM P4/P2 seam with        )

    For a handle's block list [hbo f] and a pure shape fact [Pf f] whose blocks are bounded ([HB_BND]), the invariant
    [HVg Y f := QIp (hbo f ++ Y) /\ yok Y /\ Pf f] (gzio's GzLB/LBHandle [hinv] with LBHarnessMg's [yok] for [ybound])
    meets three of MgLB/LBRunMg's [HV_iface] facts outright:
    - [HVg_frame]: anything that keeps every [QIp X] keeps [HVg Y f];
    - [HVg_fopen] / [HVg_fclose]: a FILE block enters / leaves the list beside the handle (MgLB/LBStdio).
    [HV_iface_of_HVg]: so P2 owes only the four gz calls at [HVg].  No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Inv LB_Raw LB_PDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg GzProg GzOpenMg GzOblMg GzStrerrorW GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBPrim LBInst LBBase LBBaseW LBStdio LBHarnessMg LBRunMg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section HVKit.
Context {CE__ : Ceiling}.
Local Notation G := (gzst gptr GDS GISR).

(** a handle's blocks and its pure shape (gzio: [hbo] and [forall g, f = Some g -> hshape md g]) *)
Variable hbo : option G -> list (gptr * Z).
Variable Pf : option G -> Prop.
(** gzio's [hb_facts] (11 blocks, 1 MiB), with room *)
Hypothesis HB_BND : forall f, Pf f ->
  (length (hbo f) <= 24)%nat /\ Forall (fun xb => 0 <= snd xb) (hbo f) /\ szsumG (map gpz (hbo f)) <= 8388608.

Definition HVg (Y : list (gptr * Z)) (f : option G) : assn GSt :=
  fun s mo => QIp (hbo f ++ Y) s mo /\ (yok Y /\ Pf f).

Lemma HVg_frame : forall A (m : Monad.M GSt A) (P : A -> Prop) Y f,
  (forall X, mspecLS LBUDGET (QIp X) m (fun r s mo => QIp X s mo /\ P r)) ->
  mspecLS LBUDGET (HVg Y f) m (fun r s mo => HVg Y f s mo /\ P r).
Proof.
  intros A m P Y f H. unfold HVg.
  apply (@mspecLS_pure GSt LBUDGET A (QIp (hbo f ++ Y)) (yok Y /\ Pf f)). intros Hp.
  eapply mspecLS_post; [apply (H (hbo f ++ Y))|]. intros r s mo [HQ HP]. split; [split; [exact HQ| exact Hp]| exact HP].
Qed.

Lemma HVg_fopen : forall Y f p wr, yokf Y ->
  mspecLS LBUDGET (HVg Y f) (mg_fopen_at p wr)
    (fun r => match r with inl fl => HVg (fbl fl ++ Y) f | inr _ => HVg Y f end).
Proof.
  intros Y f p wr HY. unfold HVg.
  apply (@mspecLS_pure GSt LBUDGET _ (QIp (hbo f ++ Y)) (yok Y /\ Pf f)). intros [HY0 Hp].
  destruct (HB_BND f Hp) as (BL & BN & BS). destruct HY as (YL & YN & YS).
  eapply mspecLS_conseq; [apply (mg_fopen_at_LS (hbo f ++ Y) p wr)| |].
  - intros s mo H. split; [exact H|]. apply mal_okP_of.
    + rewrite length_app. lia.
    + apply Forall_app. split; assumption.
    + rewrite map_app, szsumG_app. unfold SUMMAX_G, FILE_BLOCK, MAX_INPUT in *.
      change (2 ^ 24) with 16777216. lia.
    + unfold FILE_BLOCK, MAX_INPUT. lia.
  - intros [fl|e] s mo H; cbn [app] in H.
    + split; [| split; [| exact Hp]].
      * eapply QIp_perm; [| exact H]. unfold fbl. cbn [app]. apply Permutation_middle.
      * unfold fbl. cbn [app]. split; [cbn [length]; lia|]. split; [constructor; [cbn [snd]; unfold FILE_BLOCK; lia| exact YN]|].
        change (szsumG (map gpz ((mf_ptr fl, FILE_BLOCK) :: Y))) with (FILE_BLOCK + szsumG (map gpz Y)). lia.
    + split; [exact H| split; assumption].
Qed.

Lemma HVg_fclose : forall Y f fl, mspecLS LBUDGET (HVg (fbl fl ++ Y) f) (mg_fclose fl) (fun _ => HVg Y f).
Proof.
  intros Y f fl. unfold HVg.
  apply (@mspecLS_pure GSt LBUDGET _ (QIp (hbo f ++ fbl fl ++ Y)) (yok (fbl fl ++ Y) /\ Pf f)). intros [HY Hp].
  eapply mspecLS_conseq; [apply (mg_fclose_LS (hbo f ++ Y) fl)| |].
  - intros s mo H. eapply QIp_perm; [| exact H]. unfold fbl. cbn [app]. apply Permutation_sym, Permutation_middle.
  - intros u s mo H. split; [exact H|]. split; [| exact Hp].
    destruct HY as (YL & YN & YS). unfold fbl in YL, YN, YS. cbn [app length] in YL, YN, YS.
    apply Forall_inv_tail in YN.
    change (szsumG (map gpz ((mf_ptr fl, FILE_BLOCK) :: Y))) with (FILE_BLOCK + szsumG (map gpz Y)) in YS.
    split; [lia|]. split; [exact YN| unfold FILE_BLOCK in YS; lia].
Qed.

(** P2's part of the seam: the four gz calls at [HVg]. *)
Theorem HV_iface_of_HVg : forall vsnprintf gfuel,
  (forall Y p m, yok Y -> zlen p <= 4096 ->
     mspecLS LBUDGET (QIp Y) (gzopen (gr_opsMg vsnprintf) p m)
       (fun r => match r with None => QIp Y | Some g => HVg Y (Some g) end)) ->
  (forall Y f buf len, mspecLS LBUDGET (HVg Y f) (gzwrite (gr_opsMg vsnprintf) gfuel f buf len) (fun r => HVg Y (fst r))) ->
  (forall Y f len, mspecLS LBUDGET (HVg Y f) (gzread (gr_opsMg vsnprintf) gfuel f len) (fun r => HVg Y (fst (fst r)))) ->
  (forall Y f, mspecLS LBUDGET (HVg Y f) (gzclose (gr_opsMg vsnprintf) gfuel f) (fun _ => QIp Y)) ->
  HV_iface vsnprintf gfuel HVg.
Proof.
  intros vsnprintf gfuel HO HW HR HC. constructor.
  - exact HO.
  - exact HW.
  - exact HR.
  - exact HC.
  - exact HVg_frame.
  - exact HVg_fopen.
  - exact HVg_fclose.
Qed.

End HVKit.
