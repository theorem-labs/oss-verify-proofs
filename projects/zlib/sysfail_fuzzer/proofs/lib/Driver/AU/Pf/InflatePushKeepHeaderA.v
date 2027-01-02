(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushKeepA InflatePushKeepFrameA InflatePushKeepCarryA
  InflatePushHeaderDoneA InflatePushHeaderBuffersA SAU_A16_sites InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverDispatchA DriverRuntimeKitA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations. Local Open Scope Z_scope.
Local Lemma handles_after xs v : mv_h (fold_left InflatePushHeaderBuffersA.after_c xs v)=mv_h v.
Proof. revert v;induction xs as [|x xs ih];intro v;[reflexivity|cbn [fold_left];rewrite ih;reflexivity]. Qed.

Local Lemma stream {rc:runConstT} F R d s m c slot z ist pv :
  MemInvAc LR HP AI F R d s m c -> (slot<16)%N -> nthN slot (pws c) 0=pv ->
  h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist) -> InflatePushKeepA.selected d c pv.
Proof.
  intros (la & lbl & err & _ & _ & _ & _ & _ & _ & (ha & library) & _) small pointer object.
  destruct library as (_ & [_ slots] & _).
  specialize (slots (N.to_nat slot) ltac:(lia));rewrite <-!nthN_nth in slots.
  destruct slots as (kind & _). rewrite object in kind.
  set (old:=nthN slot (d_h d) h_empty) in *.
  exists slot,(h_n old),z,ist. split;[exact small|]. split;[|exact pointer].
  fold old. destruct old as [k p n]. cbn in object,kind|-*. subst. reflexivity.
Qed.

Section Prepare.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word) (R:footprint) (ma m:mem)
  (c:vmc) (slot:N) (hn:Z) (pv:Z) (input:list Z) (cap fl:N) (s0 s2 s3 s4_other:word).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Theorem prepare st' zr dm Rm mm dh sh Rh mh :
  InflateCopyBodyA.ctx23 resv F FB sv -> (slot<16)%N -> nthN slot (pws c) 0=pv ->
  h_p (nthN slot (d_h dh) h_empty)=Some (ZO_inf (zr_strm zr) st') ->
  dfkA FB ma -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit ma -> presFA AI G (winVA G) ma m -> InflatePushKeepCarryA.state F FB sv pv R m Rh (ms_mem mh) ->
  InflatePushHeaderDoneA.post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dm Rm mm (tt,dh) sh Rh mh ->
  (exists ch,MemInvAc LR HP AI G Rh dh sh (ms_mem mh) ch /\ InflatePushKeepA.selected dh ch pv) /\
  (exists lo mid,dframeA F FB lo mid sv (ms_mem mh)) /\ dfkA FB (ms_mem mh) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit (ms_mem mh).
Proof.
  intros ctx small pointer obj fake kit before (_ & between & saved & _) (equal & fp & opened & _).
  cbn [snd] in equal. rewrite <-equal in opened. pose proof ctx as (context & top & block & len & _).
  pose proof context as (_ & floor & depth & height & ceiling & _). pose proof (@ATOP_lo rc) as base.
  assert (all:presFA AI G (winVA G) ma (ms_mem mh)) by (eapply InflateCopyBodyA.presFA_trans23;eassumption).
  split.
  - eexists;split;[exact opened|]. eapply stream;[exact opened|exact small| |exact obj].
    unfold pws. rewrite handles_after. exact pointer.
  - pose proof opened as (la & lbl & err & inv).
    pose proof inv as (_ & _ & _ & _ & _ & heap & _).
    pose proof inv as (vat & rel & wf & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & memok & stack & _).
    change (stk psegsAUS (ms_mem mh) (ac_lo F) (ac_sp F)) in stack.
    destruct (stk_split psegsAUS (ms_mem mh) (ac_lo F) sp (ac_sp F) stack ltac:(unfold sp,ARM_STACK_A,SAU_DS_FRAME in *;lia)) as [_ upper].
    split.
    + eapply InflatePushKeepFrameA.join_frame;[exact upper|unfold SAU_DS_FRAME in top;lia|exact saved].
    + split.
      * eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A16_sites.dfk_pres16 AI F FB);
          [exact context|exact heap|exact all|exact fake].
      * eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;[exact kit|exact all|eapply InflateCopyBodyA.minvc_glob23;exact opened].
Qed.
End Prepare.
