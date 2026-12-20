(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Request Total Allocate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZWantI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateInit Require Import Spec.
Import ListNotations.
Open Scope Z_scope.

Lemma denial i e : denied e = true ->
  evaluates (model i) e (None, zret0 (zs_set_msg MSG_NULL zstrm0) Z_MEM_ERROR)
    (consumed e (ZD (tick e))).
Proof.
  unfold denied. intro H. unfold evaluates, model, initial, Inflate.inflateInit2_m.
  unfold sbind. cbn [hooksD zalloc zg_tick zg_sched32 zg_cfg]. rewrite H. reflexivity.
Qed.

Definition head e :=
  let fresh := is_of_oracle (iv_lay ivar_16) (fun _ => 0) (Z.to_N (tick e)) in
  iset_mode (iset_window (iset_window_blk fresh None) (arr_make 0 0)) HEAD.
#[local] Abbreviation configured e :=
  (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap (head e) 5) 5) 15) 15).
#[local] Abbreviation reset e := (Inflate.inflateReset ivar_16 (configured e) (zs_set_msg MSG_NULL zstrm0)).
Definition reset_state e := fst (fst (reset e)).

Lemma reset_result e : reset e = (reset_state e, mkZS 0 0 1 0 MSG_NULL, Z_OK).
Proof.
  unfold reset_state, head, Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp.
  cbn. reflexivity.
Qed.

Lemma configure hooks s z (g : zghost) :
  Inflate.inflateStateCheck s = false -> is_window_blk s = None ->
  Inflate.inflateReset2 ivar_16 hooks s z (width Default) g =
    Prog.MRet (Inflate.inflateReset ivar_16
      (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s 5) 5) 15) 15) z, g).
Proof.
  intros Valid Empty. unfold Inflate.inflateReset2. rewrite Valid, Empty. reflexivity.
Qed.

Lemma configured_result e hooks (g : zghost) :
  Inflate.inflateReset2 ivar_16 hooks (head e) (zs_set_msg MSG_NULL zstrm0) (width Default) g =
    Prog.MRet ((reset_state e, mkZS 0 0 1 0 MSG_NULL, Z_OK), g).
Proof.
  rewrite configure by reflexivity. rewrite reset_result. reflexivity.
Qed.

Lemma grant e : denied e = false ->
  evaluates (model Default) e (Some (reset_state e), zret0 (mkZS 0 0 1 0 MSG_NULL) Z_OK)
    (consumed e (ZA (Z.to_N (tick e)) (req_fa 1 SIZEOF_inflate_state))).
Proof.
  unfold denied. intro H. unfold evaluates, model, initial, Inflate.inflateInit2_m.
  unfold sbind. cbn [hooksD zalloc zg_tick zg_sched32 zg_cfg]. rewrite H.
  cbn [Prog.mbind fst snd zc_strm zg_log].
  fold (head e). rewrite configured_result. reflexivity.
Qed.

Lemma inflate_init i : completes (InflateInit.Spec.model i).
Proof. unfold InflateInit.Spec.model. eapply allocating. apply ZWantI.inflateInit2_runN. Qed.

Definition implementation := Total.implementation InflateInit.Spec.model.
Definition common {I} (providers : I -> implementation) i :=
  Total.linked providers i (inflate_init i).
