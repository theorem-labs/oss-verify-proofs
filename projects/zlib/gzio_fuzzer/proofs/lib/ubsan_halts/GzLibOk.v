(* SPDX-License-Identifier: MIT *)
(** * GzLibOk — the gz library and the patched harness make no exit node of their own (gzio_fuzzer)

    The gz library ([Gz.GzOps], [GzLib], [GzWrite], [GzRead], [GzClose]), the harness ([GzH.GzioHarness]) and its
    patched model ([GzM.MHarnessP]) are written over any record of effects [gz_ops] / [h_ops].  Over the
    specification monad, with a record whose monad operations are [mret] / [mbind] / [munr] and whose every
    effect has the exit fact [ExitsIn.mok] (any value), each of their computations has it too.  The patched
    adapter's [target_run_p] returns 0 or 2 ([target_run_p_ok]): each call of the patched harness returns 0 or
    -1 ([fuzz_one_p_ok]), so no call is judged bad. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts Require Import ExitsIn.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Create HintDb gzmokdb.

Section GzLibOk.
Context {St ptr DS IS : Type}.
Variable P : Z -> Prop.
Variable ops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.

Local Notation MOK m := (mok P (fun _ => True) m).

(** The record's monad operations are the specification monad's. *)
Hypothesis Hbind : forall A B (m : M St A) (f : A -> M St B), gbind ops m f = mbind m f.
Hypothesis Hret : forall A (a : A), gret ops a = mret a.
Hypothesis Hunr : forall A, gunr ops (A := A) = munr.

(** Every effect of the records has the exit fact. *)
Hypothesis Hmalloc : forall n, MOK (gmalloc ops n).
Hypothesis Hfree : forall p, MOK (gfree ops p).
Hypothesis Hfresh : forall p n, MOK (gfresh ops p n).
Hypothesis Hwrite : forall fd bs, MOK (gsys_write ops fd bs).
Hypothesis Hread : forall fd n, MOK (gsys_read ops fd n).
Hypothesis Hlseek : forall fd off wh, MOK (gsys_lseek ops fd off wh).
Hypothesis Hclose : forall fd, MOK (gsys_close ops fd).
Hypothesis Hopen : forall path fl md, MOK (gsys_open ops path fl md).
Hypothesis Hfcntl : forall fd cmd arg, MOK (gsys_fcntl ops fd cmd arg).
Hypothesis Hdinit2 : forall l s, MOK (gd_init2 ops l s).
Hypothesis Hdend : forall d, MOK (gd_end ops d).
Hypothesis Hiinit2 : MOK (gi_init2 ops).
Hypothesis Hiinflate : forall i inb ao, MOK (gi_inflate ops i inb ao).
Hypothesis Hiend : forall i, MOK (gi_end ops i).
Hypothesis Hstdout : forall l, MOK (h_stdout hops l).
Hypothesis Hunlinkat : forall p fl, MOK (h_unlinkat hops p fl).
Hypothesis Hvlaopen : forall i, MOK (h_vla_open hops i).
Hypothesis Hvlaclose : MOK (h_vla_close hops).

#[local] Hint Resolve Hmalloc Hfree Hfresh Hwrite Hread Hlseek Hclose Hopen Hfcntl Hdinit2 Hdend Hiinit2
  Hiinflate Hiend Hstdout Hunlinkat Hvlaopen Hvlaclose : gzmokdb.

Lemma ok_gbind : forall {A B} (Q1 : A -> Prop) (Q : B -> Prop) (m : M St A) (f : A -> M St B),
  mok P Q1 m -> (forall a, Q1 a -> mok P Q (f a)) -> mok P Q (gbind ops m f).
Proof. intros A B Q1 Q m f Hm Hf. rewrite Hbind. exact (mok_bind P Q1 Q m f Hm Hf). Qed.

Lemma ok_gbind_t : forall {A B} (Q : B -> Prop) (m : M St A) (f : A -> M St B),
  MOK m -> (forall a, mok P Q (f a)) -> mok P Q (gbind ops m f).
Proof. intros A B Q m f Hm Hf. rewrite Hbind. exact (mok_bind_t P Q m f Hm Hf). Qed.

Lemma ok_gret : forall {A} (Q : A -> Prop) (a : A), Q a -> mok P Q (gret ops a).
Proof. intros A Q a H. rewrite Hret. exact (mok_ret P Q a H). Qed.

Lemma ok_gunr : forall {A} (Q : A -> Prop), mok P Q (gunr ops (A := A)).
Proof. intros A Q. rewrite Hunr. exact (mok_unr P Q). Qed.

Lemma in_read_ok : forall {A} (Q : A -> Prop) (g : gzst ptr DS IS) (k : list Z -> M St A),
  (forall l, mok P Q (k l)) -> mok P Q (in_read ops g k).
Proof.
  intros A Q g k Hk. unfold in_read. destruct (in_short g).
  - apply ok_gbind_t; [apply Hfresh | intros bs; apply Hk].
  - apply Hk.
Qed.

Ltac gz_hint :=
  first [ solve [ eauto 2 with gzmokdb ]
        | (apply mok_mono_t; [ solve [ eauto 2 with gzmokdb ] | mok_true ]) ].

Ltac gz_step :=
  first [
    lazymatch goal with
    | |- mok _ _ ((fun _ => _) _) => cbv beta
    | |- mok _ _ (@gbind _ _ _ _ _ _ _ _ _) => apply ok_gbind_t; [ | intros ?; cbv beta ]
    | |- mok _ _ (@gret _ _ _ _ _ _ _) => apply ok_gret; mok_leaf
    | |- mok _ _ (@gunr _ _ _ _ _ _) => apply ok_gunr
    | |- mok _ _ (@in_read _ _ _ _ _ _ _ _) => apply in_read_ok; intros ?
    | |- mok _ _ (match ?x with _ => _ end) => first [ progress (cbn beta iota) | destruct x ]
    end
  | progress (cbv zeta)
  | gz_hint ].

Ltac gz_auto := repeat gz_step.

(** ** Gz.GzOps *)
Lemma c_write_ok : forall fd bs, MOK (c_write ops fd bs).
Proof. intros. unfold c_write. gz_auto. Qed.
#[local] Hint Resolve c_write_ok : gzmokdb.
Lemma c_read_ok : forall fd n, MOK (c_read ops fd n).
Proof. intros. unfold c_read. gz_auto. Qed.
#[local] Hint Resolve c_read_ok : gzmokdb.
Lemma c_close_ok : forall fd, MOK (c_close ops fd).
Proof. intros. unfold c_close. gz_auto. Qed.
#[local] Hint Resolve c_close_ok : gzmokdb.
Lemma c_open_ok : forall path fl md, MOK (c_open ops path fl md).
Proof. intros. unfold c_open. gz_auto. Qed.
#[local] Hint Resolve c_open_ok : gzmokdb.
Lemma c_lseek_ok : forall fd off wh, MOK (c_lseek ops fd off wh).
Proof. intros. unfold c_lseek. gz_auto. Qed.
#[local] Hint Resolve c_lseek_ok : gzmokdb.
Lemma gz_error_ok : forall g err msg, MOK (gz_error ops g err msg).
Proof. intros. unfold gz_error. gz_auto. Qed.
#[local] Hint Resolve gz_error_ok : gzmokdb.
Lemma gz_reset_ok : forall g, MOK (gz_reset ops g).
Proof. intros. unfold gz_reset. gz_auto. Qed.
#[local] Hint Resolve gz_reset_ok : gzmokdb.

(** ** Gz.GzLib *)
Lemma gz_open_ok : forall path fd mode, MOK (gz_open ops path fd mode).
Proof. intros. unfold gz_open. gz_auto. Qed.
#[local] Hint Resolve gz_open_ok : gzmokdb.
Lemma gzopen_ok : forall path mode, MOK (gzopen ops path mode).
Proof. intros. unfold gzopen. apply gz_open_ok. Qed.
#[local] Hint Resolve gzopen_ok : gzmokdb.
Lemma gzbuffer_ok : forall f sz, MOK (gzbuffer ops f sz).
Proof. intros. unfold gzbuffer. gz_auto. Qed.
#[local] Hint Resolve gzbuffer_ok : gzmokdb.
Lemma gzrewind_st_ok : forall g, MOK (gzrewind_st ops g).
Proof. intros. unfold gzrewind_st. gz_auto. Qed.
#[local] Hint Resolve gzrewind_st_ok : gzmokdb.
Lemma gzrewind_ok : forall f, MOK (gzrewind ops f).
Proof. intros. unfold gzrewind. gz_auto. Qed.
#[local] Hint Resolve gzrewind_ok : gzmokdb.
Lemma gzseek64_ok : forall f off wh, MOK (gzseek64 ops f off wh).
Proof. intros. unfold gzseek64. gz_auto. Qed.
#[local] Hint Resolve gzseek64_ok : gzmokdb.
Lemma gzseek_ok : forall f off wh, MOK (gzseek ops f off wh).
Proof. intros. exact (gzseek64_ok f off wh). Qed.
#[local] Hint Resolve gzseek_ok : gzmokdb.
Lemma gzoffset64_ok : forall f, MOK (gzoffset64 ops f).
Proof. intros. unfold gzoffset64. gz_auto. Qed.
#[local] Hint Resolve gzoffset64_ok : gzmokdb.
Lemma gzoffset_ok : forall f, MOK (gzoffset ops f).
Proof. intros. exact (gzoffset64_ok f). Qed.
#[local] Hint Resolve gzoffset_ok : gzmokdb.
Lemma gzclearerr_ok : forall f, MOK (gzclearerr ops f).
Proof. intros. unfold gzclearerr. gz_auto. Qed.
#[local] Hint Resolve gzclearerr_ok : gzmokdb.

(** ** Gz.GzWrite *)
Lemma gz_init_ok : forall g, MOK (gz_init ops g).
Proof. intros. unfold gz_init. gz_auto. Qed.
#[local] Hint Resolve gz_init_ok : gzmokdb.
Lemma gz_wloop_ok : forall n g, MOK (gz_wloop ops n g).
Proof. induction n as [|n IH]; intros g; cbn [gz_wloop]; gz_auto. Qed.
#[local] Hint Resolve gz_wloop_ok : gzmokdb.
Lemma gz_direct_loop_ok : forall n g, MOK (gz_direct_loop ops n g).
Proof. induction n as [|n IH]; intros g; cbn [gz_direct_loop]; gz_auto. Qed.
#[local] Hint Resolve gz_direct_loop_ok : gzmokdb.
Lemma gz_dloop_ok : forall n g fl pv, MOK (gz_dloop ops gfuel n g fl pv).
Proof. induction n as [|n IH]; intros g fl pv; cbn [gz_dloop]; gz_auto. Qed.
#[local] Hint Resolve gz_dloop_ok : gzmokdb.
Lemma gz_comp_ok : forall g fl, MOK (gz_comp ops gfuel g fl).
Proof. intros. unfold gz_comp. gz_auto. Qed.
#[local] Hint Resolve gz_comp_ok : gzmokdb.
Lemma gz_zero_loop_ok : forall n g first, MOK (gz_zero_loop ops gfuel n g first).
Proof. induction n as [|n IH]; intros g first; cbn [gz_zero_loop]; gz_auto. Qed.
#[local] Hint Resolve gz_zero_loop_ok : gzmokdb.
Lemma gz_zero_ok : forall g, MOK (gz_zero ops gfuel g).
Proof. intros. unfold gz_zero. gz_auto. Qed.
#[local] Hint Resolve gz_zero_ok : gzmokdb.
Lemma gz_seek_pending_ok : forall g, MOK (gz_seek_pending ops gfuel g).
Proof. intros. unfold gz_seek_pending. gz_auto. Qed.
#[local] Hint Resolve gz_seek_pending_ok : gzmokdb.
Lemma gz_wbuf_loop_ok : forall n g buf len, MOK (gz_wbuf_loop ops gfuel n g buf len).
Proof. induction n as [|n IH]; intros g buf len; cbn [gz_wbuf_loop]; gz_auto. Qed.
#[local] Hint Resolve gz_wbuf_loop_ok : gzmokdb.
Lemma gz_wdir_loop_ok : forall n g len, MOK (gz_wdir_loop ops gfuel n g len).
Proof. induction n as [|n IH]; intros g len; cbn [gz_wdir_loop]; gz_auto. Qed.
#[local] Hint Resolve gz_wdir_loop_ok : gzmokdb.
Lemma gz_write_ok : forall g buf len, MOK (gz_write ops gfuel g buf len).
Proof. intros. unfold gz_write. gz_auto. Qed.
#[local] Hint Resolve gz_write_ok : gzmokdb.
Lemma gzwrite_ok : forall f buf len, MOK (gzwrite ops gfuel f buf len).
Proof. intros. unfold gzwrite. gz_auto. Qed.
#[local] Hint Resolve gzwrite_ok : gzmokdb.
Lemma gzfwrite_ok : forall buf sz n f, MOK (gzfwrite ops gfuel buf sz n f).
Proof. intros. unfold gzfwrite. gz_auto. Qed.
#[local] Hint Resolve gzfwrite_ok : gzmokdb.
Lemma gzputc_ok : forall f c, MOK (gzputc ops gfuel f c).
Proof. intros. unfold gzputc. gz_auto. Qed.
#[local] Hint Resolve gzputc_ok : gzmokdb.
Lemma gzputs_ok : forall f s, MOK (gzputs ops gfuel f s).
Proof. intros. unfold gzputs. gz_auto. Qed.
#[local] Hint Resolve gzputs_ok : gzmokdb.
Lemma gz_vacate_ok : forall g, MOK (gz_vacate ops gfuel g).
Proof. intros. unfold gz_vacate. gz_auto. Qed.
#[local] Hint Resolve gz_vacate_ok : gzmokdb.
Lemma gzvprintf_ok : forall f fmt args, MOK (gzvprintf ops gfuel f fmt args).
Proof. intros. unfold gzvprintf. gz_auto. Qed.
#[local] Hint Resolve gzvprintf_ok : gzmokdb.
Lemma gzprintf_ok : forall f fmt args, MOK (gzprintf ops gfuel f fmt args).
Proof. intros. exact (gzvprintf_ok f fmt args). Qed.
#[local] Hint Resolve gzprintf_ok : gzmokdb.
Lemma gzflush_ok : forall f fl, MOK (gzflush ops gfuel f fl).
Proof. intros. unfold gzflush. gz_auto. Qed.
#[local] Hint Resolve gzflush_ok : gzmokdb.
Lemma gzsetparams_ok : forall f l s, MOK (gzsetparams ops gfuel f l s).
Proof. intros. unfold gzsetparams. gz_auto. Qed.
#[local] Hint Resolve gzsetparams_ok : gzmokdb.
Lemma gzclose_w_ok : forall f, MOK (gzclose_w ops gfuel f).
Proof. intros. unfold gzclose_w. gz_auto. Qed.
#[local] Hint Resolve gzclose_w_ok : gzmokdb.

(** ** Gz.GzRead *)
Lemma read_unstall_ok : forall g, MOK (read_unstall ops g).
Proof. intros. unfold read_unstall. gz_auto. Qed.
#[local] Hint Resolve read_unstall_ok : gzmokdb.
Lemma gz_load_loop_ok : forall n g len acc, MOK (gz_load_loop ops n g len acc).
Proof. induction n as [|n IH]; intros g len acc; cbn [gz_load_loop]; gz_auto. Qed.
#[local] Hint Resolve gz_load_loop_ok : gzmokdb.
Lemma gz_load_ok : forall g len, MOK (gz_load ops gfuel g len).
Proof. intros. unfold gz_load. apply gz_load_loop_ok. Qed.
#[local] Hint Resolve gz_load_ok : gzmokdb.
Lemma gz_avail_ok : forall g, MOK (gz_avail ops gfuel g).
Proof. intros. unfold gz_avail. gz_auto. Qed.
#[local] Hint Resolve gz_avail_ok : gzmokdb.
Lemma gz_look_ok : forall g, MOK (gz_look ops gfuel g).
Proof. intros. unfold gz_look. gz_auto. Qed.
#[local] Hint Resolve gz_look_ok : gzmokdb.
Lemma gz_decomp_loop_ok : forall n g user acc had rprev, MOK (gz_decomp_loop ops gfuel n g user acc had rprev).
Proof. induction n as [|n IH]; intros g user acc had rprev; cbn [gz_decomp_loop]; gz_auto. Qed.
#[local] Hint Resolve gz_decomp_loop_ok : gzmokdb.
Lemma gz_decomp_ok : forall g user, MOK (gz_decomp ops gfuel g user).
Proof. intros. unfold gz_decomp. gz_auto. Qed.
#[local] Hint Resolve gz_decomp_ok : gzmokdb.
Lemma gz_fetch_loop_ok : forall n g, MOK (gz_fetch_loop ops gfuel n g).
Proof. induction n as [|n IH]; intros g; cbn [gz_fetch_loop]; gz_auto. Qed.
#[local] Hint Resolve gz_fetch_loop_ok : gzmokdb.
Lemma gz_fetch_ok : forall g, MOK (gz_fetch ops gfuel g).
Proof. intros. unfold gz_fetch. gz_auto. Qed.
#[local] Hint Resolve gz_fetch_ok : gzmokdb.
Lemma gz_skip_loop_ok : forall n g, MOK (gz_skip_loop ops gfuel n g).
Proof. induction n as [|n IH]; intros g; cbn [gz_skip_loop]; gz_auto. Qed.
#[local] Hint Resolve gz_skip_loop_ok : gzmokdb.
Lemma gz_skip_ok : forall g, MOK (gz_skip ops gfuel g).
Proof. intros. unfold gz_skip. apply gz_skip_loop_ok. Qed.
#[local] Hint Resolve gz_skip_ok : gzmokdb.
Lemma gz_skip_pending_ok : forall g, MOK (gz_skip_pending ops gfuel g).
Proof. intros. unfold gz_skip_pending. gz_auto. Qed.
#[local] Hint Resolve gz_skip_pending_ok : gzmokdb.
Lemma gz_read_loop_ok : forall n g len acc, MOK (gz_read_loop ops gfuel n g len acc).
Proof. induction n as [|n IH]; intros g len acc; cbn [gz_read_loop]; gz_auto. Qed.
#[local] Hint Resolve gz_read_loop_ok : gzmokdb.
Lemma gz_read_ok : forall g len, MOK (gz_read ops gfuel g len).
Proof. intros. unfold gz_read. gz_auto. Qed.
#[local] Hint Resolve gz_read_ok : gzmokdb.
Lemma gzread_ok : forall f len, MOK (gzread ops gfuel f len).
Proof. intros. unfold gzread. gz_auto. Qed.
#[local] Hint Resolve gzread_ok : gzmokdb.
Lemma gzfread_ok : forall sz n f, MOK (gzfread ops gfuel sz n f).
Proof. intros. unfold gzfread. gz_auto. Qed.
#[local] Hint Resolve gzfread_ok : gzmokdb.
Lemma gzgetc_ok : forall f, MOK (gzgetc ops gfuel f).
Proof. intros. unfold gzgetc. gz_auto. Qed.
#[local] Hint Resolve gzgetc_ok : gzmokdb.
Lemma gzungetc_ok : forall c f, MOK (gzungetc ops gfuel c f).
Proof. intros. unfold gzungetc. gz_auto. Qed.
#[local] Hint Resolve gzungetc_ok : gzmokdb.
Lemma gzgets_loop_ok : forall n g left acc, MOK (gzgets_loop ops gfuel n g left acc).
Proof. induction n as [|n IH]; intros g left acc; cbn [gzgets_loop]; gz_auto. Qed.
#[local] Hint Resolve gzgets_loop_ok : gzmokdb.
Lemma gzgets_ok : forall f len, MOK (gzgets ops gfuel f len).
Proof. intros. unfold gzgets. gz_auto. Qed.
#[local] Hint Resolve gzgets_ok : gzmokdb.
Lemma gzdirect_ok : forall f, MOK (gzdirect ops gfuel f).
Proof. intros. unfold gzdirect. gz_auto. Qed.
#[local] Hint Resolve gzdirect_ok : gzmokdb.
Lemma gzclose_r_ok : forall f, MOK (gzclose_r ops f).
Proof. intros. unfold gzclose_r. gz_auto. Qed.
#[local] Hint Resolve gzclose_r_ok : gzmokdb.

(** ** Gz.GzClose *)
Lemma gzclose_ok : forall f, MOK (gzclose ops gfuel f).
Proof. intros. unfold gzclose. gz_auto. Qed.
#[local] Hint Resolve gzclose_ok : gzmokdb.

(** ** The harness (GzH.GzioHarness), unpatched cases *)
Lemma run_op_ok : forall file o, MOK (run_op ops hops gfuel file o).
Proof. intros file o. unfold run_op. cbv zeta. destruct o; gz_auto. Qed.
#[local] Hint Resolve run_op_ok : gzmokdb.
Lemma remove_path_ok : forall path, MOK (remove_path ops hops path).
Proof. intros. unfold remove_path. gz_auto. Qed.
#[local] Hint Resolve remove_path_ok : gzmokdb.

(** ** The patched harness (GzM.MHarnessP) *)
Lemma run_op_p_ok : forall file o, MOK (run_op_p ops hops gfuel file o).
Proof. intros file o. unfold run_op_p. cbv zeta. destruct o; gz_auto. Qed.
#[local] Hint Resolve run_op_p_ok : gzmokdb.
Lemma run_ops_p_ok : forall os file, MOK (run_ops_p ops hops gfuel file os).
Proof. induction os as [|o os IH]; intros file; cbn [run_ops_p]; gz_auto. Qed.
#[local] Hint Resolve run_ops_p_ok : gzmokdb.

Lemma fuzz_rest_p_ok : forall d, mok P (fun r => r = 0 \/ r = -1) (fuzz_rest_p ops hops gfuel d).
Proof. intros d. unfold fuzz_rest_p. cbv zeta. gz_auto. Qed.
#[local] Hint Resolve fuzz_rest_p_ok : gzmokdb.

Lemma fuzz_one_p_ok : forall d, mok P (fun r => r = 0 \/ r = -1) (fuzz_one_p ops hops gfuel d).
Proof. intros d. unfold fuzz_one_p. gz_auto. Qed.

Lemma run_calls_p_ok : forall d n, mok P (fun b => b = false) (run_calls_p ops hops gfuel d n false).
Proof.
  intros d n. induction n as [|n IH]; cbn [run_calls_p].
  - apply ok_gret. reflexivity.
  - apply (ok_gbind (fun r => r = 0 \/ r = -1)); [apply fuzz_one_p_ok | intros rc Hrc].
    apply ok_gbind_t; [apply Hstdout | intros _].
    destruct Hrc as [-> | ->]; exact IH.
Qed.

(** The patched adapter's [target_run]: 0, or 2 when the payload's copy cannot be allocated. *)
Theorem target_run_p_ok : forall d cfg, mok P (fun r => r = 0 \/ r = 2) (target_run_p ops hops gfuel d cfg).
Proof.
  intros d cfg. unfold target_run_p. cbv zeta.
  apply ok_gbind_t; [ gz_auto | intros a; cbv beta ].
  destruct a as [owned|]; cbn beta iota.
  - apply (ok_gbind (fun b => b = false)); [apply run_calls_p_ok | intros b Hb; subst b].
    apply ok_gbind_t; [apply Hfree | intros _]. apply ok_gret. left. reflexivity.
  - apply ok_gret. right. reflexivity.
Qed.

End GzLibOk.
