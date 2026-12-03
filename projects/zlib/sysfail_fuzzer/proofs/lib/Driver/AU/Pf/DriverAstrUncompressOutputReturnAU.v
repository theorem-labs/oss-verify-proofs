(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressCalleeAU DriverAstrUncompressNativePostAU DriverAstrUncompressStagingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells MState Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA ArmLocalKitSA ArmFrameKitSA ASpPresSAU AFpZoneSAU A_hinsPfA ArmNoteRetSA A_nsiteS DriverDispatchA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryRegionA BufferSourceAU DriverAstrUncompressStagingAU DriverAstrUncompressCalleeAU DriverAstrUncompressNativePostAU UncompressArmAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module D := DriverAstrUncompressNativePostAU.
Module Callee := DriverAstrUncompressCalleeAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Source := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.
Module N := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation ok := (Z_to_bv 8 0).
Section Returns.
Context {rc:runConstT}.
Lemma room k d0 d : 0<=k<=34 -> Arm.room02 d0 k d -> d_pc d<=d_fe d /\ d_out_bytes d+239<2^63.
Proof.
  intros range (((pc & ticks & out) & prog) & gz & before & di).
  pose proof (mf_pcA _ _ _ before). pose proof (mf_feA _ _ _ before). pose proof (mf_out_bytesA _ _ _ before).
  unfold ARM_OUT_MAX,ARM_NOTES_MAX in out;lia.
Qed.

Lemma after resv F fb R d0 d s m c sv cl src dst wd ws rcv out written k ret s6 s7 s8 s9 s10 s11 line r sx Rx ms :
  Arm.ctx02 resv F fb sv -> D.output F fb R d s m sv rcv out written -> cells_size cl=40%nat ->
  LK.arm_slotA LR HP AI F fb R d s m c sv 352 44 cl (DriverAstrUncompressStagingAU.shadows ok) ->
  Arm.cells02 F fb R m src dst wd ws ok ok -> Arm.room02 d0 k d -> 0<=k<=33 ->
  0<=zlength line<=239 -> ret_pc (wz ret)=wz ret ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx ->
  N.note_postA LR HP AI (arm_ctxA F fb) d c line m (ac_s1 F) (wz ret) (wz (ac_sp F)) (wz (ac_s1 F)) (wz fb)
    (wz (shadow_of fb)) (wz fb) (wz (fb+352)) s6 s7 s8 s9 s10 s11 r sx Rx ms ->
  Arm.live_post02 AI F fb d0 R m (k+1) ret (wz (fb+352)) s6 s7 s8 s9 s10 s11 src dst
    (fun R' dx st mx => D.output F fb R' dx st mx sv rcv out written)
    (fun _ first last => first=wd) (snd r) sx Rx ms.
Proof.
  intros context ((kit & free & _) & p & pok & cp & payload & typed & bound & result) size slot
    (_ & sr & dr & cin & cout & _ & _ & _ & _ & _ & c1 & c2 & _) oldroom range bl even grow
    (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & frx & fx & mx &
      -> & f0x & eq & invx & prx & writes & wm & above).
  pose proof context as (ctx & top & fake & _). pose proof slot as (fp & inv & (lo & mid & frame) & _).
  pose proof (actx_site_pushA F fb ctx fake) as site.
  assert (stack : ac_s1 F<=ac_sp (arm_ctxA F fb)) by (change (ac_s1 F<=ac_sp F);unfold SAU_DS_FRAME in top;lia).
  pose proof (room k d0 d ltac:(lia) oldroom) as (pc & space).
  pose proof oldroom as (arena & gz & mf & di).
  assert (static : forall a v,In a [AddrAUS.d_sc_in; AddrAUS.d_sc_out; AddrAUS.d_sc_dict] ->
    rw_cells segs m a [C8 v] -> rw_cells segs mx a [C8 v]).
  { intros a v inside old. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD;[exact old|exact writes|].
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DictionaryRegionA.static_scratch (arm_ctxA F fb) (ac_s1 F) site stack a inside). }
  assert (payload' : bytes_at segs mx p (to_bytes out)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.bytes_at_munchD;[exact payload|exact writes|]. unfold to_bytes;rewrite length_map.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DictionaryRegionA.heap_area (arm_ctxA F fb) (ac_s1 F) site stack Source.ScratchOutput R d s m c p);
      [exact (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) inv))|exact (conj pok cp)|change (Z.of_nat (length out)<=16384) in bound;change (0<=Z.of_nat (length out)<=16384);lia]. }
  assert (frame' : dframeA F fb lo mid sv mx).
  { unfold dframeA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact frame|].
    pose proof (rw_cells_bound _ _ _ _ frame). intros a bounds;apply above;lia. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc AI LR HP (arm_ctxA F fb) R Rx R d s m c site inv grow fp) as fp'.
  pose proof (Callee.vm_frame resv F fb R Rx d (snd r) s sx m mx c _ sv cl ok context size slot fp' invx
    (ex_intro _ lo (ex_intro _ mid frame')) prx) as slot'.
  pose proof inv as (la & lbl & er & opened).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F fb R d s m c la lbl er ctx opened) as (_ & vm).
  assert (word : forall a v,fb<=a -> a+8<=fb+1024 -> rw_cells segs m a [C8 v] -> rw_cells segs mx a [C8 v]).
  { intros a v low high cell. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_presFA;[exact prx|exact cell|].
    intros x bounds. cbn [cells_size csize] in bounds. right;right;left;exists (ds_fkblkA fb). split;[left;reflexivity|].
    split;[change (fb<=x<fb+1024);lia|change (~(V_A F<=x<V_A F+SAU_V_SIZE));lia]. }
  assert (kept : presFA AI (arm_ctxA F fb) (winArmSAU F fb) m mx).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact prx]. intros a hit;now right. }
  assert (kit' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx).
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F fb) (winArmSAU F fb));[exact kit|exact kept|].
    destruct invx as (l & lb & e & open'). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in open';tauto. }
  split;[exact grow|]. exists (bv_unsigned y10),fx,mx,wd,ws. split.
  { unfold Arm.ret02. rewrite Z_to_bv_bv_unsigned,even. do 16 eexists;reflexivity. }
  split;[exact f0x|]. split;[apply bv_unsigned_in_range|]. split.
  - split;[split;[exact kit'|split;[exact free|eexists;exists cl;exact (conj size slot')]]|]. exists p.
    split;[exact pok|]. split;[apply static;[cbn;tauto|exact cp]|]. exact (conj payload' (conj typed (conj bound result))).
  - split.
    + eapply (Callee.cells resv F fb Rx (snd r) sx mx _ sv cl ok src dst wd ws context slot' sr dr);
        first [apply static;[cbn;tauto|assumption]|apply word;[lia|lia|assumption]].
    + split;[exact kept|]. split;[|reflexivity]. split;[exact arena|]. split;[exact gz|]. rewrite eq. split.
      * eapply (mf_transA k 1 d0 d);[exact mf|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.mf_vnoteA;lia|lia|lia].
      * exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.dinv_vnoteA line d bl space di).
Qed.
End Returns.
