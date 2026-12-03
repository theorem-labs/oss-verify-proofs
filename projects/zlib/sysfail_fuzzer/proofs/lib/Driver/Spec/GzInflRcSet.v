(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InflateHead InflateInvCall InflateCall
  InflateHmBridge InflateCarrier HarnessFacts GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadCarS.
Import ListNotations.
Open Scope Z_scope.

Definition infl_rcset_stmt : Prop :=
  forall (garb : Z -> Z -> Z) (st : InflateState.inflate_state) (zc : ZIface.ZCall) (hd : GzHeader.gz_header)
         (gh : ZHooksS.zgS) (x : InflateState.inflate_state * ZIface.ZRet * GzHeader.gz_header) (gh' : ZHooksS.zgS),
    GzReadCarS.car4 st -> InflateInvCall.UI st -> InflateInvCall.zcall_ok zc ->
    ZIface.zlength (ZIface.zc_input zc) + 4 < 2 ^ 32 ->
    InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st zc ZIface.Z_NO_FLUSH hd gh
      = MRet (x, gh') ->
    In (ZIface.zr_rc (snd (fst x))) [0; 1; 2; -2; -3; -4; -5].

Theorem infl_rcset : infl_rcset_stmt.
Proof.
  intros garb st zc hd gh x gh' C4 U ZC LEN E.
  destruct C4 as (C & _).
  destruct (proj1 (InflateCarrier.CAR_UIc st) C) as (UC & W & _).
  destruct (InflateHmBridge.inflate_hm_bridge InflateState.ivar_16 _ st zc ZIface.Z_NO_FLUSH hd gh x gh' UC ZC LEN W E)
    as (ans & [B | (wh & wp & L & S & D)]).
  - pose proof (InflateCall.inflate_p_post InflateState.ivar_16 ans st zc ZIface.Z_NO_FLUSH U ZC W) as P.
    destruct (HarnessFacts.inflate_p InflateState.ivar_16 ans st zc ZIface.Z_NO_FLUSH) as [p q] eqn:EP.
    destruct P as (_ & IP).
    destruct B as (_ & _ & _ & BS). cbn [fst] in BS.
    unfold InflateCall.IPOST in IP. destruct IP as (_ & _ & _ & IR & _).
    rewrite BS. exact IR.
  - destruct D as (_ & DX & _). rewrite DX. cbn. right; right; right; right; right; left. reflexivity.
Qed.
