(* SPDX-License-Identifier: MIT *)
(** * GzADrv.NoOUI — GzSt's effects issue no open and no unlinkat outside g_sys_open / g_unlinkat; the segments
    between the traps at GzSt's records

    GzInst/GzSt's allocator (the source's [raw_malloc] / [raw_free] through [lift]), cell, fresh-byte and file
    actions other than open and unlinkat are [noOUM] (GzADrv/NoOUG), by the same walk as GzM/MNoExit's [NE].  So at
    GzSt's [gzops] (any deflate / inflate models whose init and end are [noOUM]) and [hzops out]: c_close, h_vla_open,
    run_ops_p, gzclose and h_vla_close are [noOUM] ([noOUI_*]), and NoOUH's [fo_of_noOU] makes their may-fail paths
    forced-only paths. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Spec.Monad Spec.STree Spec.Malloc Spec.Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps Gz.GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioNodes GzH.GzioNodesMF GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzADrv.NoOUG GzADrv.NoOUH.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Lemma noOUM_lift : forall {A} (c : @Monad.M PState A), noOUM c -> noOUM (lift c).
Proof.
  intros A c Hc s. unfold lift, ebind. apply noOUT_bind; [apply Hc|]. intros [|a]; exact I.
Qed.

Create HintDb nou.

(* a write node is a nou_node by its own lemma, any other node by having no
   injected errno *)
Local Ltac noOU_node :=
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  first [ apply nou_node_writef | apply nou_node_writer | (apply nou_node_plain; reflexivity) ].

Local Ltac noOU_step :=
  match goal with
  | |- noOUM (mbind _ _) => apply noOUM_bind; [| intro]
  | |- noOUM (mret _) => apply noOUM_ret
  | |- noOUM munr => apply noOUM_unr
  | |- noOUM mget => apply noOUM_get
  | |- noOUM (mput _) => apply noOUM_put
  | |- noOUM (mupd _) => apply noOUM_upd
  | |- noOUM (msys _ _) => apply noOUM_sys; noOU_node
  | |- noOUM (mpick _) => apply noOUM_pick
  | |- noOUM (lift _) => apply noOUM_lift
  | |- noOUM (if ?b then _ else _) => destruct b
  | |- noOUM (match ?x with _ => _ end) => destruct x
  | |- noOUM (let _ := _ in _) => cbv zeta
  | |- _ => solve [eauto with nou]
  end.
Local Ltac nou := repeat noOU_step.

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma noOUM_ev_step : forall e, noOUM (ev_step e).
Proof. intros e. unfold ev_step. nou. Qed.
#[local] Hint Resolve noOUM_ev_step : nou.

Lemma noOUM_membed : forall {R} (t : stree ev Z R), noOUM (membed t).
Proof. intros R t. induction t; cbn [membed]; nou. Qed.
#[local] Hint Resolve noOUM_membed : nou.

Lemma noOUM_raw_malloc : forall n, noOUM (raw_malloc n).
Proof. intros n. unfold raw_malloc. nou. Qed.
#[local] Hint Resolve noOUM_raw_malloc : nou.

Lemma noOUM_raw_free : forall p, noOUM (raw_free p).
Proof. intros p. unfold raw_free. nou. Qed.
#[local] Hint Resolve noOUM_raw_free : nou.

End WithCeiling.
#[local] Hint Resolve noOUM_raw_malloc noOUM_raw_free : nou.

Lemma noOUM_pick_z : noOUM pick_z.
Proof. unfold pick_z. nou. Qed.
#[local] Hint Resolve noOUM_pick_z : nou.

Section Eff.
Context {CE__ : Ceiling}.

Lemma noOUM_g_malloc : forall n, noOUM (g_malloc n).
Proof. intros n. unfold g_malloc. nou. Qed.

Lemma noOUM_g_free : forall o, noOUM (g_free o).
Proof. intros o. unfold g_free. nou. Qed.

Lemma noOUM_g_fresh : forall p n, noOUM (g_fresh p n).
Proof. intros p n. unfold g_fresh. nou. Qed.

Lemma noOUM_g_sys_write : forall fd bs, noOUM (g_sys_write fd bs).
Proof. intros fd bs. unfold g_sys_write. nou. Qed.

Lemma noOUM_g_sys_read : forall fd n, noOUM (g_sys_read fd n).
Proof. intros fd n. unfold g_sys_read. nou. Qed.

Lemma noOUM_g_sys_lseek : forall fd off w, noOUM (g_sys_lseek fd off w).
Proof. intros fd off w. unfold g_sys_lseek. nou. Qed.

Lemma noOUM_g_sys_close : forall fd, noOUM (g_sys_close fd).
Proof. intros fd. unfold g_sys_close. nou. Qed.

Lemma noOUM_g_vla_open : forall i, noOUM (g_vla_open i).
Proof. intros i. unfold g_vla_open. nou. Qed.

Lemma noOUM_g_vla_close : noOUM g_vla_close.
Proof. unfold g_vla_close. nou. Qed.

End Eff.

#[global] Hint Resolve noOUM_g_malloc noOUM_g_free noOUM_g_fresh noOUM_g_sys_write noOUM_g_sys_read noOUM_g_sys_lseek
  noOUM_g_sys_close noOUM_g_vla_open noOUM_g_vla_close noOUM_ret noOUM_unr : nou.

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
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).  (* 1.4: monadic, as GzM/MLib *)
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable out : list Z -> Monad.M GSt unit.
Variable gfuel : nat.

(** The zlib models' init and end issue no refusable node (GzModels' deflate: the source's allocator; the inflate
    model's: an inflate hypothesis). *)
Hypothesis Nd_init2 : forall lv sg, noOUM (d_init2 lv sg).
Hypothesis Nd_end : forall d, noOUM (d_end d).
Hypothesis Ni_init2 : noOUM i_init2.
Hypothesis Ni_end : forall i, noOUM (i_end i).
(* inflate is monadic (GzM/MLib), so NoOUH's run_ops_p asks it too *)
Hypothesis Ni_inflate : forall i inb ao, noOUM (i_inflate i inb ao).

Local Notation ops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation hops := (hzops out).

Local Ltac dis := intros; cbn [gret gbind gunr gmalloc gfree gfresh gsys_write gsys_read gsys_lseek gsys_close
                               gd_init2 gd_end gi_init2 gi_end gi_inflate h_vla_open h_vla_close gzops hzops];
                  first [ apply noOUM_bind; assumption | eauto with nou ].

Lemma noOUI_c_close : forall fd, noOUM (c_close ops fd).
Proof. intros fd. apply noOU_c_close; dis. Qed.

Lemma noOUI_run_ops_p : forall os f, noOUM (run_ops_p ops hops gfuel f os).
Proof. intros os f. apply noOU_run_ops_p; dis. Qed.

Lemma noOUI_gzclose : forall f, noOUM (gzclose ops gfuel f).
Proof. intros f. apply noOU_gzclose; dis. Qed.

End Inst.
