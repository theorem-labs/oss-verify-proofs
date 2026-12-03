(* SPDX-License-Identifier: MIT *)
(** * GzADrv.NoBitsI — GzSt's effects issue no refusable node; nobitsA at GzSt's records


    GzInst/GzSt's allocator (the source's [raw_malloc] / [raw_free] through [lift]), cell, fresh-byte and file
    actions other than open and unlinkat are [nouM] (GzADrv/NoBitsG), by the same walk as GzM/MNoExit's [NE].  So at
    GzSt's [gzops] (any deflate / inflate models whose init and end are [nouM]) and [hzops out], the five actions of
    the walk follow any refusal word and leave it whole: c_close, h_vla_open, run_ops_p, gzclose,
    h_vla_close ([nobitsI_*], in GzA/WPathA's form). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad STree Malloc Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioNodes GzioNodesMF GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import WPathA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzADrv Require Import NoBitsG NoBitsH.
Import ListNotations.
Import ITree.Exc.

Lemma nouM_lift : forall {A} (c : @Monad.M PState A), nouM c -> nouM (lift c).
Proof.
  intros A c Hc s. unfold lift, ebind. apply nouT_bind; [apply Hc|]. intros [|a]; exact I.
Qed.

Create HintDb nou.

Local Ltac nou_node :=
  let mo := fresh "mo" in intros mo; try unfold open_node;
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.

Local Ltac nou_step :=
  match goal with
  | |- nouM (mbind _ _) => apply nouM_bind; [| intro]
  | |- nouM (mret _) => apply nouM_ret
  | |- nouM munr => apply nouM_unr
  | |- nouM mget => apply nouM_get
  | |- nouM (mput _) => apply nouM_put
  | |- nouM (mupd _) => apply nouM_upd
  | |- nouM (msys _ _) => apply nouM_sys; nou_node
  | |- nouM (mpick _) => apply nouM_pick
  | |- nouM (lift _) => apply nouM_lift
  | |- nouM (if ?b then _ else _) => destruct b
  | |- nouM (match ?x with _ => _ end) => destruct x
  | |- nouM (let _ := _ in _) => cbv zeta
  | |- _ => solve [eauto with nou]
  end.
Local Ltac nou := repeat nou_step.

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma nouM_ev_step : forall e, nouM (ev_step e).
Proof. intros e. unfold ev_step. nou. Qed.
#[local] Hint Resolve nouM_ev_step : nou.

Lemma nouM_membed : forall {R} (t : stree ev Z R), nouM (membed t).
Proof. intros R t. induction t; cbn [membed]; nou. Qed.
#[local] Hint Resolve nouM_membed : nou.

Lemma nouM_raw_malloc : forall n, nouM (raw_malloc n).
Proof. intros n. unfold raw_malloc. nou. Qed.
#[local] Hint Resolve nouM_raw_malloc : nou.

Lemma nouM_raw_free : forall p, nouM (raw_free p).
Proof. intros p. unfold raw_free. nou. Qed.
#[local] Hint Resolve nouM_raw_free : nou.

End WithCeiling.
#[local] Hint Resolve nouM_raw_malloc nouM_raw_free : nou.

Lemma nouM_pick_z : nouM pick_z.
Proof. unfold pick_z. nou. Qed.
#[local] Hint Resolve nouM_pick_z : nou.

Section Eff.
Context {CE__ : Ceiling}.

Lemma nouM_g_malloc : forall n, nouM (g_malloc n).
Proof. intros n. unfold g_malloc. nou. Qed.

Lemma nouM_g_free : forall o, nouM (g_free o).
Proof. intros o. unfold g_free. nou. Qed.

Lemma nouM_g_fresh : forall p n, nouM (g_fresh p n).
Proof. intros p n. unfold g_fresh. nou. Qed.

Lemma nouM_g_sys_write : forall fd bs, nouM (g_sys_write fd bs).
Proof. intros fd bs. unfold g_sys_write. nou. Qed.

Lemma nouM_g_sys_read : forall fd n, nouM (g_sys_read fd n).
Proof. intros fd n. unfold g_sys_read. nou. Qed.

Lemma nouM_g_sys_lseek : forall fd off w, nouM (g_sys_lseek fd off w).
Proof. intros fd off w. unfold g_sys_lseek. nou. Qed.

Lemma nouM_g_sys_close : forall fd, nouM (g_sys_close fd).
Proof. intros fd. unfold g_sys_close. nou. Qed.

Lemma nouM_g_vla_open : forall i, nouM (g_vla_open i).
Proof. intros i. unfold g_vla_open. nou. Qed.

Lemma nouM_g_vla_close : nouM g_vla_close.
Proof. unfold g_vla_close. nou. Qed.

End Eff.

#[global] Hint Resolve nouM_g_malloc nouM_g_free nouM_g_fresh nouM_g_sys_write nouM_g_sys_read nouM_g_sys_lseek
  nouM_g_sys_close nouM_g_vla_open nouM_g_vla_close nouM_ret nouM_unr : nou.

(* ------------------------------------------------------------------------- *)
(* The five actions at GzSt's records                                        *)
(* ------------------------------------------------------------------------- *)

Section Inst.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable out : list Z -> Monad.M GSt unit.
Variable gfuel : nat.

(** The zlib models' init and end issue no refusable node (GzModels' deflate: the source's allocator; the inflate
    model's: an inflate hypothesis). *)
Hypothesis Nd_init2 : forall lv sg, nouM (d_init2 lv sg).
Hypothesis Nd_end : forall d, nouM (d_end d).
Hypothesis Ni_init2 : nouM i_init2.
Hypothesis Ni_end : forall i, nouM (i_end i).
(* the inflate model is monadic here (M GSt), and NoBitsH's nou_run_ops_p now needs it
   (Ni_inflate, as GzM/MPres's Pi_inflate). *)
Hypothesis Ni_inflate : forall i inb ao, nouM (i_inflate i inb ao).

Local Notation ops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation hops := (hzops out).

Local Ltac dis := intros; cbn [gret gbind gunr gmalloc gfree gfresh gsys_write gsys_read gsys_lseek gsys_close
                               gd_init2 gd_end gi_init2 gi_inflate gi_end h_vla_open h_vla_close gzops hzops];
                  first [ apply nouM_bind; assumption | eauto with nou ].

Lemma nouI_c_close : forall fd, nouM (c_close ops fd).
Proof. intros fd. apply nou_c_close; dis. Qed.

Lemma nouI_run_ops_p : forall os f, nouM (run_ops_p ops hops gfuel f os).
Proof. intros os f. apply nou_run_ops_p; dis. Qed.

Lemma nouI_gzclose : forall f, nouM (gzclose ops gfuel f).
Proof. intros f. apply nou_gzclose; dis. Qed.

(** form, for each of the five actions. *)
Lemma nobitsI_c_close : forall gnstep fd s mo tr r mo', tpath gnstep (c_close ops fd s) mo tr r mo' ->
  forall w, wpathA gnstep (c_close ops fd s) mo w tr r mo' w.
Proof. intros gnstep fd. apply nobits_of_nou. apply nouI_c_close. Qed.

Lemma nobitsI_vla_open : forall gnstep v s mo tr r mo', tpath gnstep (h_vla_open hops v s) mo tr r mo' ->
  forall w, wpathA gnstep (h_vla_open hops v s) mo w tr r mo' w.
Proof. intros gnstep v. apply nobits_of_nou. apply nouM_g_vla_open. Qed.

Lemma nobitsI_run_ops_p : forall gnstep f os s mo tr r mo',
  tpath gnstep (run_ops_p ops hops gfuel f os s) mo tr r mo' ->
  forall w, wpathA gnstep (run_ops_p ops hops gfuel f os s) mo w tr r mo' w.
Proof. intros gnstep f os. apply nobits_of_nou. apply nouI_run_ops_p. Qed.

Lemma nobitsI_gzclose : forall gnstep f s mo tr r mo', tpath gnstep (gzclose ops gfuel f s) mo tr r mo' ->
  forall w, wpathA gnstep (gzclose ops gfuel f s) mo w tr r mo' w.
Proof. intros gnstep f. apply nobits_of_nou. apply nouI_gzclose. Qed.

Lemma nobitsI_vla_close : forall gnstep s mo tr r mo', tpath gnstep (h_vla_close hops s) mo tr r mo' ->
  forall w, wpathA gnstep (h_vla_close hops s) mo w tr r mo' w.
Proof. intros gnstep. apply nobits_of_nou. apply nouM_g_vla_close. Qed.

End Inst.
