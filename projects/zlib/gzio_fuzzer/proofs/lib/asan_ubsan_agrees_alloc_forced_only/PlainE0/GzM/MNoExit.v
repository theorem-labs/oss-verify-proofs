(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad STree Malloc Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MPres.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Trees with no exit node, actions that make only such trees                *)
(* ------------------------------------------------------------------------- *)

Definition not_exit (n : node) : Prop := match n with NExit _ => False | _ => True end.

Fixpoint noexit {R} (t : itree node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => not_exit n /\ forall rsp, noexit (k rsp)
  | Pick k => forall bs, noexit (k bs)
  end.

Lemma noexit_bind : forall {A B} (t : itree node A) (f : A -> itree node B),
  noexit t -> (forall a, noexit (f a)) -> noexit (ITree.bind node t f).
Proof.
  intros A B t. induction t as [r|n k IH|k IH]; intros f Ht Hf; cbn in *.
  - apply Hf.
  - destruct Ht as [Hn Hk]. split; [exact Hn|]. intros rsp. apply IH; [apply Hk| exact Hf].
  - intros bs. apply IH; [apply Ht| exact Hf].
Qed.

Lemma noexit_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)),
  noexit t -> (forall a, noexit (f a)) -> noexit (ebind t f).
Proof.
  intros A B t f Ht Hf. unfold ebind. apply noexit_bind; [exact Ht|]. intros [|a]; [exact I| apply Hf].
Qed.

Section NE.
Context {St : Type}.

(** Every tree the action makes, from every state, has no exit node. *)
Definition NE {A} (m : @Monad.M St A) : Prop := forall s, noexit (m s).

Lemma NE_ret : forall {A} (a : A), NE (mret a).
Proof. intros A a s. exact I. Qed.

Lemma NE_bind : forall {A B} (m : @Monad.M St A) (f : A -> @Monad.M St B), NE m -> (forall a, NE (f a)) -> NE (mbind m f).
Proof.
  intros A B m f Hm Hf s. unfold mbind. apply noexit_ebind; [apply Hm|]. intros [a s']. apply Hf.
Qed.

Lemma NE_unr : forall {A}, NE (@munr St A).
Proof. intros A s. exact I. Qed.

Lemma NE_get : NE (@mget St).
Proof. intros s. exact I. Qed.

Lemma NE_put : forall s0, NE (@mput St s0).
Proof. intros s0 s. exact I. Qed.

Lemma NE_upd : forall f, NE (@mupd St f).
Proof. intros f s. exact I. Qed.

Lemma NE_sys : forall {A} n (dec : resp -> option A), not_exit n -> NE (@msys St A n dec).
Proof.
  intros A n dec Hn s. unfold msys, enode. cbn. split; [exact Hn|]. intros rsp. destruct (dec rsp); exact I.
Qed.

Lemma NE_pick : forall n, NE (@mpick St n).
Proof. intros n s. cbn. intros bs. exact I. Qed.

End NE.

Create HintDb ne.

Lemma NE_lift : forall {A} (c : @Monad.M PState A), NE c -> NE (lift c).
Proof.
  intros A c Hc s. unfold lift. apply noexit_ebind; [apply Hc|]. intros a. exact I.
Qed.

Local Ltac ne_node :=
  try unfold open_node; repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  exact I.

Local Ltac ne_step :=
  match goal with
  | |- NE (mbind _ _) => apply NE_bind; [| intro]
  | |- NE (mret _) => apply NE_ret
  | |- NE munr => apply NE_unr
  | |- NE mget => apply NE_get
  | |- NE (mput _) => apply NE_put
  | |- NE (mupd _) => apply NE_upd
  | |- NE (msys _ _) => apply NE_sys; ne_node
  | |- NE (mpick _) => apply NE_pick
  | |- NE (lift _) => apply NE_lift
  | |- NE (if ?b then _ else _) => destruct b
  | |- NE (match ?x with _ => _ end) => destruct x
  | |- NE (let _ := _ in _) => cbv zeta
  | |- _ => solve [eauto with ne]
  end.
Local Ltac ne := repeat ne_step.

(* ------------------------------------------------------------------------- *)
(* The source's allocator on PState                                        *)
(* ------------------------------------------------------------------------- *)

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma NE_ev_step : forall e, NE (ev_step e).
Proof. intros e. unfold ev_step. ne. Qed.
#[local] Hint Resolve NE_ev_step : ne.

Lemma NE_membed : forall {R} (t : stree ev Z R), NE (membed t).
Proof. intros R t. induction t; cbn [membed]; ne. Qed.
#[local] Hint Resolve NE_membed : ne.

Lemma NE_raw_malloc : forall n, NE (raw_malloc n).
Proof. intros n. unfold raw_malloc. ne. Qed.
#[local] Hint Resolve NE_raw_malloc : ne.

Lemma NE_raw_free : forall p, NE (raw_free p).
Proof. intros p. unfold raw_free. ne. Qed.
#[local] Hint Resolve NE_raw_free : ne.

(* ------------------------------------------------------------------------- *)
(* GzSt's effects                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma NE_pick_z : NE pick_z.
Proof. unfold pick_z. ne. Qed.
#[local] Hint Resolve NE_pick_z : ne.

Lemma NE_g_malloc : forall n, NE (g_malloc n).
Proof. intros n. unfold g_malloc. ne. Qed.
#[local] Hint Resolve NE_g_malloc : ne.

Lemma NE_g_free : forall o, NE (g_free o).
Proof. intros o. unfold g_free. ne. Qed.
#[local] Hint Resolve NE_g_free : ne.

Lemma NE_g_fresh : forall p n, NE (g_fresh p n).
Proof. intros p n. unfold g_fresh. ne. Qed.
#[local] Hint Resolve NE_g_fresh : ne.

Lemma NE_g_sys_write : forall fd bs, NE (g_sys_write fd bs).
Proof. intros. unfold g_sys_write. ne. Qed.
Lemma NE_g_sys_read : forall fd n, NE (g_sys_read fd n).
Proof. intros. unfold g_sys_read. ne. Qed.
Lemma NE_g_sys_lseek : forall fd off w, NE (g_sys_lseek fd off w).
Proof. intros. unfold g_sys_lseek. ne. Qed.
Lemma NE_g_sys_close : forall fd, NE (g_sys_close fd).
Proof. intros. unfold g_sys_close. ne. Qed.
Lemma NE_g_sys_open : forall path fl md, NE (g_sys_open path fl md).
Proof. intros. unfold g_sys_open. ne. Qed.
Lemma NE_g_sys_fcntl : forall fd c a, NE (g_sys_fcntl fd c a).
Proof. intros. unfold g_sys_fcntl. ne. Qed.
Lemma NE_g_unlinkat : forall path fl, NE (g_unlinkat path fl).
Proof. intros. unfold g_unlinkat. ne. Qed.
Lemma NE_g_vla_open : forall i, NE (g_vla_open i).
Proof. intros. unfold g_vla_open. ne. Qed.
Lemma NE_g_vla_close : NE g_vla_close.
Proof. unfold g_vla_close. ne. Qed.

(* ------------------------------------------------------------------------- *)
(* GzModels' zlib calls that allocate                                         *)
(* ------------------------------------------------------------------------- *)

Lemma NE_gm_d_init2 : forall lv sg, NE (gm_d_init2 lv sg).
Proof. intros. unfold gm_d_init2, DInstance.gd_init2_of, DInstance.ofresh, DInstance.ofree. ne. Qed.
Lemma NE_gm_d_end : forall d, NE (gm_d_end d).
Proof. intros. unfold gm_d_end, DInstance.gd_end_of. ne. Qed.
Lemma NE_gm_i_init2 : NE gm_i_init2.
Proof. unfold gm_i_init2, IInstance.gi_init2_of. ne. Qed.
Lemma NE_gm_i_inflate : forall i inb ao, NE (gm_i_inflate i inb ao).
Proof. intros. unfold gm_i_inflate. apply NE_ret. Qed.
Lemma NE_gm_i_end : forall i, NE (gm_i_end i).
Proof. intros. unfold gm_i_end, IInstance.gi_end_of. ne. Qed.

(* ------------------------------------------------------------------------- *)
(* One patched call, the calls, the adapter                                  *)
(* ------------------------------------------------------------------------- *)

Section Call.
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
Variable gfuel : nat.
Variable out : list Z -> Monad.M GSt unit.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).

Hypothesis Hd_init2 : forall lv sg, NE (d_init2 lv sg).
Hypothesis Hd_end : forall d, NE (d_end d).
Hypothesis Hi_init2 : NE i_init2.
Hypothesis Hi_inflate : forall i inb ao, NE (i_inflate i inb ao).
Hypothesis Hi_end : forall i, NE (i_end i).

Local Ltac ne_field :=
  cbv beta; intros;
  cbn [gret gbind gunr gmalloc gfree gfresh gsys_write gsys_read gsys_lseek gsys_close gsys_open gsys_fcntl
       gd_init2 gd_end gi_init2 gi_inflate gi_end gzops h_stdout h_unlinkat h_vla_open h_vla_close hzops];
  first [ apply NE_ret | apply NE_bind; assumption | apply NE_unr
        | apply NE_g_malloc | apply NE_g_free | apply NE_g_fresh
        | apply NE_g_sys_write | apply NE_g_sys_read | apply NE_g_sys_lseek | apply NE_g_sys_close
        | apply NE_g_sys_open | apply NE_g_sys_fcntl
        | apply NE_g_unlinkat | apply NE_g_vla_open | apply NE_g_vla_close
        | apply Hd_init2 | apply Hd_end | apply Hi_init2 | apply Hi_inflate | apply Hi_end ].

(** ONE PATCHED CALL ISSUES NO EXIT: no tree [fuzz_one_p] makes, from any state, has an [NExit] node ([out] is
    any action: one call never prints). *)
Theorem fuzz_one_p_noexit : forall d s, noexit (fuzz_one_p gops (hzops out) gfuel d s).
Proof.
  intros d. change (NE (fuzz_one_p gops (hzops out) gfuel d)).
  apply (P_fuzz_one_p gops (hzops out) gfuel (fun A m => @NE GSt A m)); ne_field.
Qed.

End Call.
End WithCeiling.
