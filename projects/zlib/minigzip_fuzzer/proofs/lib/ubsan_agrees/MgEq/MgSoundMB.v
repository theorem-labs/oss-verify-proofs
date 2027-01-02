(** * MgEq.MgSoundMB — the message bound on the plain handles: gzopen (       , 2026-11-03; S5 P5)

    MgRelH's [MBo] (a short message and a short path) is a fact of the plain run alone, so it is shown in MgPDW's
    word logic and read off at the end of a [Pn ne] path ([twfW_wpathP]):
    - [twfW_true] / [mspecW_true]: any action meets the trivial spec;
    - [gz_error_none_W]: gz_error(g, err, NULL) leaves no message and the path;
    - [gz_reset_W]: so does gz_reset;
    - [gz_open_W]: gz_open's handle has no message and the path it was given;
    - [MB_OPEN_U]: on a [Pn ne] path, gzopen(OUT_NAME, mode)'s handle meets [MBo]. *)

From Stdlib Require Import ZArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgRelH.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Lemma twfW_true : forall ne {R} (t : itree node (exc R)) mo w tr,
  twfW ne (fun _ => True) t mo w tr (fun _ _ _ _ => True).
Proof.
  intros ne R t. induction t as [r|n k IH|k IH]; intros mo w tr; cbn.
  - destruct r; exact I.
  - split; [intros; exact I| intros; apply IH].
  - intros bs. apply IH.
Qed.

Lemma mspecW_true : forall ne {St A} (P : assnW (St:=St)) (m : M St A),
  mspecW ne (fun _ => True) P m (fun _ _ _ _ _ => True).
Proof. intros ne St A P m s mo w tr _. exact (twfW_true ne (m s) mo w tr). Qed.

Section MB.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable ne : node -> Model -> Prop.
Local Notation ops1 := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Local Notation mspecT := (mspecW ne (fun _ => True)).

Lemma gz_error_none_W : forall (g : G) err,
  mspecT (fun _ _ _ _ => True) (gz_error ops1 g err None)
         (fun g' _ _ _ _ => g_msg g' = None /\ g_path g' = g_path g).
Proof.
  intros g err. unfold gz_error.
  eapply mspecW_bind with (Q1 := fun g1 _ _ _ _ => g_msg g1 = None /\ g_path g1 = g_path g).
  - destruct (g_msg g) as [[p m]|] eqn:E.
    + eapply mspecW_bind; [apply mspecW_true|]. intros u. apply mspecW_ret. intros. split; reflexivity.
    + apply mspecW_ret. intros. split; [exact E| reflexivity].
  - intros g1. apply mspecW_ret. intros s mo w tr [E1 E2].
    destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR)); cbn; split; assumption.
Qed.

Lemma gz_reset_W : forall (g : G),
  mspecT (fun _ _ _ _ => True) (gz_reset ops1 g) (fun g' _ _ _ _ => g_msg g' = None /\ g_path g' = g_path g).
Proof.
  intros g. unfold gz_reset. cbv zeta.
  eapply mspecW_bind; [apply gz_error_none_W|]. intros g4. apply mspecW_ret. intros s mo w tr [E1 E2].
  (* zlib 1.4 (      , 2026-11-12): gz_reset's handle is under set_past / set_again / set_skip14 now; the test is
     found by its shape, not by its 1.3.1 text *)
  cbn. split; [exact E1|]. rewrite E2.
  match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma gz_open_W : forall path fd mode,
  mspecT (fun _ _ _ _ => True) (gz_open ops1 path fd mode)
         (fun r _ _ _ _ => match r with Some g => g_msg g = None /\ snd (g_path g) = path | None => True end).
Proof.
  intros path fd mode. unfold gz_open.
  eapply mspecW_bind; [apply mspecW_true|]. intros [p|]; cbv beta iota; [|apply mspecW_ret; intros; exact I].
  destruct (parse_mode mode mode0) as [pm|]; cbv beta iota;
    [| eapply mspecW_bind; [apply mspecW_true|]; intros ?; apply mspecW_ret; intros; exact I].
  destruct (pm_mode pm =? GZ_NONE); [eapply mspecW_bind; [apply mspecW_true|]; intros ?; apply mspecW_ret; intros; exact I|].
  (* zlib 1.4 (      , 2026-11-12): gz_open's two mode refusals (reading with 'T'; 'G' when writing); the handle
     g0 has junk / again fields and its direct is under a test, so it is no longer named here *)
  destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1));
    [eapply mspecW_bind; [apply mspecW_true|]; intros ?; apply mspecW_ret; intros; exact I|].
  destruct (negb (pm_mode pm =? GZ_READ) && (pm_direct pm =? -1));
    [eapply mspecW_bind; [apply mspecW_true|]; intros ?; apply mspecW_ret; intros; exact I|].
  cbv zeta. eapply mspecW_bind; [apply mspecW_true|]. intros [q|]; cbv beta iota;
    [| eapply mspecW_bind; [apply mspecW_true|]; intros ?; apply mspecW_ret; intros; exact I].
  eapply mspecW_bind; [apply mspecW_true|]. intros [fd'|e]; cbv beta iota;
    [| eapply mspecW_bind; [apply mspecW_true|]; intros ?; eapply mspecW_bind; [apply mspecW_true|]; intros ?;
       apply mspecW_ret; intros; exact I].
  eapply mspecW_bind with (Q1 := fun g1 _ _ _ _ => snd (g_path g1) = path).
  { destruct (pm_mode pm =? GZ_APPEND).
    - eapply mspecW_bind; [apply mspecW_true|]. intros u. apply mspecW_ret. intros. reflexivity.
    - apply mspecW_ret. intros. reflexivity. }
  intros g1. apply mspecW_pointwise. intros s1 mo1 w1 tr1 E1.
  eapply mspecW_bind with (Q1 := fun g2 _ _ _ _ => snd (g_path g2) = path).
  { destruct (g_mode g1 =? GZ_READ).
    - eapply mspecW_bind; [apply mspecW_true|].
      intros r. apply mspecW_ret. intros s mo w tr _. cbn. exact E1.
    - apply mspecW_ret. intros s mo w tr _. exact E1. }
  intros g2. apply mspecW_pointwise. intros s0 mo0 w0 tr0 E2.
  eapply mspecW_bind; [eapply mspecW_pre; [apply gz_reset_W| intros; exact I]|].
  intros g3. apply mspecW_ret. intros s mo w tr [E3 E4]. split; [exact E3|]. rewrite E4. exact E2.
Qed.

(** On a [Pn ne] path, gzopen(OUT_NAME, mode)'s handle meets [MBo]. *)
Lemma MB_OPEN_U : forall mode s mo w tr f1 s' mo' w',
  wpathP (Pn ne) (gzopen ops1 OUT_NAME mode s) mo w tr (Ok (f1, s')) mo' w' -> MBo f1.
Proof.
  intros mode s mo w tr f1 s' mo' w' Hp.
  pose proof (gz_open_W OUT_NAME (-1) mode s mo w [] I) as Htw.
  pose proof (twfW_wpathP ne (fun _ => True) _ mo w [] _ tr (f1, s') mo' w' Htw Hp) as H. cbn in H.
  destruct f1 as [g|]; [|exact I]. destruct H as [E1 E2]. cbn. rewrite E1, E2. split; [exact I| vm_compute; reflexivity].
Qed.

End MB.
