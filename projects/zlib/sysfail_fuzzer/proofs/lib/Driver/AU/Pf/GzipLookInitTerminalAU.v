(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzStateBlkA LibBlkMapA GzipDecompGrowth.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipLookAvailEntryAU
  GzipLookAvailInvokeAU GzipLookAvailReturnAU GzipLookInitRefillAU GzLookWalkPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitFoldAU GzipLookReturnedAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation table d lib:=(LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation frame_size:=GzipLookAvailInvokeAU.frame_size.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre:=(GzipAvailFrameAU.pre resv).
Local Notation post:=GzipAvailFrameAU.post.

Theorem return_to_caller {Context:Type} (resource:(word->option byte)->Context->Prop) (ghost:Context)
    D L R R1 m m1 st st1 d d1 lb lib lib1 fk ra sp gp tp fc fc1 lo B p g initialized pad
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 current9 current10 current11 code h dx sx Rx ms :
  frame_size<=D -> pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk ra sp tp fc lo B ->
  GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib) ->
  post D sp tp L R lb lib fk (fun a=>p<=a<p+248) lo m st1 d1 m1 lib1 fc1 B R1 ->
  GzipDecompGrowth.grew d d1 g initialized -> incl (gz_blks g) (gz_blks initialized) ->
  (forall id obj,table d lib id=Some obj -> table d1 lib1 id=Some obj) ->
  (frame_size=96 -> current11=s11) ->
  (code= -1 \/ (code=0 /\ (gz_avail_in h=0 \/ (gz_junk initialized<>0 /\ gz_again h<>0 /\ gz_avail_in h<4)))) ->
  GzipLookInitRefillAU.resumed resource ghost D L R1 m1 d1 lb lib1 fk sp gp tp lo B p initialized
     (GzipLookAvailEntryAU.restore pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
     current9 current10 current11 (code,h) dx sx Rx ms ->
  evtF image Rx (GzipLookAvailReturnAU.returned resource ghost D L R m d lb lib fk ra sp gp tp lo B p g
     s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 code h dx sx Rx) ms.
Proof.
  intros width pre0 owner init grown includes mapped kept11 stop
    (v4 & v7 & v8 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & libx &
     -> & cache & _ & saved & after & lists & live & repr & keys & res).
  set (top:=bv_unsigned sp) in *.
  destruct (GzipLookInitFoldAU.joined resv D GzReadP.GZLOOK_TICKS_S L R R1 Rx m m1 mx st st1 sx d d1 dx lb lib lib1 libx fk
    lo B ra sp tp fc fc1 fc' p g initialized h ltac:(unfold frame_size in width;lia)
    pre0 owner init grown includes mapped after lists keys) as (parent & kept & map).
  destruct (GzipLookAvailReturnAU.return_frame resv D L R m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx fc' Rx _
     width pre0 parent saved) as [foot mid].
  Ltac close_exit mid top kept11 parent kept live repr map res :=
    intros exit ->;eapply evtF_mono;[eapply GzLookWalkPfAU.gz_look_exit_walkAU;exact mid|];
    intros last (-> & _);unfold top;rewrite Z_to_bv_bv_unsigned;try rewrite (kept11 eq_refl);
    do 18 eexists;split;[reflexivity|exact (conj parent (conj kept (conj live (conj repr (conj map res)))))].
  destruct stop as [->|[-> terminal]].
  - set (pending:=gz_junk initialized=?0) in *. eapply evtF_cut.
    + eapply (GzLookWalkPfAU.gz_look_avail_ret_fail_walkAU (GzipLookAvailInvokeAU.site pending) (wz (p+64)) (wz (p+68))
        v4 (wz (shadow_of p+8)) v7 v8 current9 current10 current11 (GzipLookAvailInvokeAU.link pending) gp tp
        u0 u1 u2 (wz (-1)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx p Rx top).
      * destruct pending;[right|left];reflexivity.
      * exact foot.
    + close_exit mid top kept11 parent kept live repr map res.
  - pose proof repr as [[physical rh] _].
    pose proof (proj1 parent) as (_ & _ & _ & _ & heap1 & _).
    destruct (GzipLookReturnedAU.fields L Rx mx (ModelA.psa_m sx) (DState.d_blocks dx) lb libx fk p h heap1 physical rh)
       as (block & handlefp & _ & mode & ain & again).
    assert (ready:GzLookWalkPfAU.glk_rd_preAU p mx Rx top) by (exact (conj block (conj foot handlefp))).
    change (GzReadM.gz_rhinv h) in rh. pose proof rh as (_ & _ & _ & _ & _ & arange & _ & _ & retry & _).
    destruct (Z.eq_dec (gz_avail_in h) 0) as [zero|nonempty].
    1:rewrite zero in ain;destruct (Z.eqb_spec (gz_junk initialized) 0) as [yes|jnz].
    1:destruct (cache eq_refl) as [-> ->];eapply evtF_cut;
        [eapply GzLookWalkPfAU.gz_look_avail2_ret_none_walkAU with (a0:=wz 0)(s4:=wz (p+144))(s8:=wz (shadow_of p+18));[exact ready|exact ain]|].
    2:eapply evtF_cut;[eapply GzLookWalkPfAU.gz_look_avail_ret_none_walkAU with (a0:=wz 0);[exact ready|exact ain]|].
    3:destruct terminal as [zero|[junk [retrying few]]];[contradiction|];rewrite (proj2 (Z.eqb_neq _ _) junk);
      eapply evtF_cut;[eapply GzLookWalkPfAU.gz_look_avail_ret_short_walkAU with (a0:=wz 0);[exact ready|exact ain|exact again|lia|lia]|].
    all:close_exit mid top kept11 parent kept live repr map res.
Qed.
End Caller.
