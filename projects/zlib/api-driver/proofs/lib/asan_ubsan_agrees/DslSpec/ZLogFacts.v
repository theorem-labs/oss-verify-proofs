(* [comment removed for export]



 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** ** Log shapes *)
(** a log of frees only *)
Definition frees_only (l : list zev) : Prop := Forall (fun e => match e with ZF _ => True | _ => False end) l.

Section Hooks.
  Variables (req garb : Z -> Z -> Z).
  #[local] Abbreviation HK := (hooksD req garb).

  (** the computation rules of [SM zghost] under the logging hooks *)
  Lemma sret_run {A} (a : A) (g : zghost) : sret a g = Prog.MRet (a, g).
  Proof. reflexivity. Qed.
  Lemma sbind_run {A B} (m : SM zghost A) (f : A -> SM zghost B) (g : zghost) a g1 :
    m g = Prog.MRet (a, g1) -> sbind m f g = f a g1.
  Proof. intros Hm. unfold sbind. rewrite Hm. reflexivity. Qed.
  Lemma zfree_run b (g : zghost) :
    zfree HK b g = Prog.MRet (tt, mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (ZF b :: zg_log g)).
  Proof. reflexivity. Qed.
  Lemma zalloc_run items size (g : zghost) :
    zalloc HK items size g =
      (let i := zg_tick g in
       if aef_bit (zg_sched32 g) (sched_ext (zg_cfg g)) i
       then Prog.MRet (None, mkG (m32 (i + 1)) (zg_sched32 g) (zg_cfg g) (ZD i :: zg_log g))
       else Prog.MRet (Some (Z.to_N i, garb i), mkG (m32 (i + 1)) (zg_sched32 g) (zg_cfg g) (ZA (Z.to_N i) (req items size) :: zg_log g))).
  Proof. reflexivity. Qed.

  (** the frees of a destructor, newest first *)
  Definition ofree (b : option N) : list zev := match b with Some b => [ZF b] | None => [] end.
  Definition dend_frees (ds : deflate_state) : list zev :=
    ZF (ds_self_blk ds) :: ofree (ds_window_blk ds) ++ ofree (ds_prev_blk ds) ++ ofree (ds_head_blk ds) ++ ofree (ds_pending_buf_blk ds).
  Definition iend_frees (st : inflate_state) : list zev := ZF (is_self_blk st) :: ofree (is_window_blk st).

  (** *** deflateEnd: the state check, then the frees; tick untouched *)
  Theorem deflateEnd_log : forall (ds : deflate_state) (zc : ZCall) (g : zghost),
    exists r, deflateEnd_m HK ds zc g =
      Prog.MRet (r, if deflateStateCheck ds then g else mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (dend_frees ds ++ zg_log g)).
  Proof.
    intros ds zc g. unfold deflateEnd_m. destruct (deflateStateCheck ds); [eexists; reflexivity|].
    unfold deflateEnd_core, try_free, dend_frees.
    destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); cbn; eexists; reflexivity.
  Qed.

  (** *** inflateEnd: the state check, then the frees; tick untouched *)
  Theorem inflateEnd_log : forall (st : inflate_state) (zc : ZCall) (g : zghost),
    exists r, inflateEnd_m HK st zc g =
      Prog.MRet (r, if inflateStateCheck st then g else mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (iend_frees st ++ zg_log g)).
  Proof.
    intros st zc g. unfold inflateEnd_m. destruct (inflateStateCheck st); [eexists; reflexivity|].
    unfold iend_frees. destruct (is_window_blk st); cbn; eexists; reflexivity.
  Qed.

  Lemma dend_frees_only ds : frees_only (dend_frees ds).
  Proof. unfold dend_frees, frees_only, ofree. destruct (ds_window_blk ds), (ds_prev_blk ds), (ds_head_blk ds), (ds_pending_buf_blk ds); cbn; repeat constructor. Qed.
  Lemma iend_frees_only st : frees_only (iend_frees st).
  Proof. unfold iend_frees, frees_only, ofree. destruct (is_window_blk st); cbn; repeat constructor. Qed.
End Hooks.

(** frees carry no request *)
Lemma frees_only_req_ok l : frees_only l -> Forall (fun e => match e with ZA _ r => 0 <= r <= 536805376 | _ => True end) l.
Proof. intros H. eapply Forall_impl; [| exact H]. intros [b r| t| b]; cbn; tauto. Qed.
