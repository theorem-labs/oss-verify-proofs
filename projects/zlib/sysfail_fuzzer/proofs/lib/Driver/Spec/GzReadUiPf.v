(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateSync InflateHead GzHeader
  InflateInv InflateCarDef InflateCarReq InflateCarrier14 InflateInvCall InflateUiInflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCarS.
Import ListNotations.
Open Scope Z_scope.

 
Lemma gz_init2_ui : GzReadCarS.gz_init2_ui_stmt.
Proof.
  intros St hooks z g st zr g' E.
  exact (InflateUiInflate.ui_init2 InflateState.ivar_16 hooks _ 31 g st zr g' eq_refl E).
Qed.

 
Lemma car_statecheck : forall st, InflateCarDef.CAR st -> Inflate.inflateStateCheck st = false.
Proof.
  intros st C. destruct C as (((SR & _) & _) & _). destruct SR as (Mr & _).
  assert (Em : InflateState.is_mode (InflateState.iset_head st 0) = InflateState.is_mode st) by (destruct st; reflexivity).
  rewrite Em in Mr. unfold Inflate.inflateStateCheck.
  destruct (InflateState.is_mode st <? InflateState.HEAD) eqn:A; [apply Z.ltb_lt in A; lia|].
  destruct (InflateState.SYNC <? InflateState.is_mode st) eqn:B; [apply Z.ltb_lt in B; lia| reflexivity].
Qed.

Lemma iset_head_eta0 : forall s, InflateState.is_head s = 0 -> InflateState.iset_head s 0 = s.
Proof. intros [] H; cbn in H; subst; reflexivity. Qed.

 
Lemma reset_head_bits0 : forall iv t z a b c, Inflate.inflateReset iv t z = (a, b, c) ->
  Inflate.inflateStateCheck t = false -> InflateState.is_head a = 0 /\ InflateState.is_bits a = 0.
Proof.
  intros iv t z a b c E SC. unfold Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp in E. cbv zeta in E.
  change (Inflate.inflateStateCheck (InflateState.iset_wnext (InflateState.iset_whave (InflateState.iset_wsize t 0) 0) 0))
    with (Inflate.inflateStateCheck t) in E.
  rewrite SC in E. destruct (InflateState.iv_aux iv); injection E as <- _ _; split; reflexivity.
Qed.

 
Lemma gz_resetH_ui : GzReadCarS.gz_resetH_ui_stmt.
Proof.
  intros St hooks st z g st' z' rc g' C4 E. unfold GzReadCarS.car4 in C4. destruct C4 as (C & Q & W & _).
  pose proof (InflateCarrier14.car_resetH St hooks st z g st' z' rc g' E C Q W) as C'.
  unfold InflateSync.inflateResetH_m in E.
  destruct (InflateCarrier14.resetH_shape InflateState.ivar_ref St hooks st z g st' z' rc g' E)
    as [(SC & _)|(SC & s1 & Hs1 & _ & ER)].
  - rewrite (car_statecheck st C) in SC. discriminate SC.
  - assert (SC1 : Inflate.inflateStateCheck
                    (InflateState.iset_wrap (InflateState.iset_wbits s1 (InflateState.is_reqbits st))
                       (InflateState.is_reqwrap st)) = false)
      by (destruct Hs1 as [->| ->]; exact SC).
    destruct (reset_head_bits0 _ _ _ _ _ _ ER SC1) as (Hh & Hb).
    destruct C' as (CU & _). rewrite (iset_head_eta0 st' Hh) in CU. destruct CU as (CR & SI & _ & CK).
    unfold InflateInvCall.UI. refine (conj CR (conj SI (conj _ CK))).
    unfold InflateInv.binv_saved. left. rewrite Hb. lia.
Qed.

 
Lemma gz_inflate_hm_ui : GzReadCarS.gz_inflate_hm_ui_stmt.
Proof.
  intros St hooks st inp left z g st' zr hd' g' C4 U LEN ZC E. unfold GzReadCarS.car4 in C4. destruct C4 as (C & _ & _ & _).
  assert (N4 : ZIface.zlength (ZIface.zc_input (ZIface.mkZCall inp left z)) + 4 < 2 ^ 32).
  { change (Z.of_nat (length inp) + 4 < 2 ^ 32). lia. }
  exact (InflateUiInflate.ui_inflate InflateState.ivar_16 hooks st _ ZIface.Z_NO_FLUSH GzHeader.gz_header_zero g
           (st', zr, hd') g' ZC N4 E C U).
Qed.
