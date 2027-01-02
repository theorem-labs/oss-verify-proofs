(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Cells Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharSlotAU CharDriverAU DriverAstrRepAU
  DriverAstrSlotAU DriverAstrErrorMessageAU PutsDriverAU PutsDriverWalkAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation LR := DriverAstrRepAU.rep.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation wz x := (Z_to_bv 64 x).
Local Notation error_slot := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_okA 144 4 (144/8) 1).

Lemma slot_ok : error_slot.
Proof. vm_compute;repeat split;congruence. Qed.

Section Report.
Context {rc:runConstT}.

Definition filed F FB R d s m sv i hn g p (_:Z) (_:list Z) :=
  CharSlotAU.PS46c LR HP AI F FB R d s m sv i hn g p.

Definition opened F FB R d s m sv i (_:Z) g p : Prop :=
  (i<16)%N /\ 0<p<2^64 /\ exists c,
    DriverAstrSlotAU.at_slot F FB R d s c sv 144 m (Z_to_bv 8 4) (wz 0)
    /\ h_p (nthN i (d_h d) h_empty)=Some (ZO_gz g) /\ nthN i (pws c) 0=p.

Theorem prepare resv kC kP : PutsDriverAU.RF47_stmt resv AI filed opened kC kP.
Proof.
  intros F FB R d0 d s m sv i hn g p a cs (ok & sp & block & align & len & _) filed0
    (room & gzip & budget & inv & cap & bits).
  destruct filed0 as (din & bound & addr & handle & c & fp & mem & frame & fake & ptr).
  set (dx:=sd_h d (set_nthN i (d_h d) {|h_kind:=K_GZ;h_p:=Some (ZO_gz g);h_n:=hn|})) in *.
  pose proof (ArmKitPA.mf_pcA _ _ _ budget) as pc.
  pose proof (ArmKitPA.mf_feA _ _ _ budget) as fe.
  pose proof (ArmKitPA.mf_alloc_nA _ _ _ budget) as count.
  exists dx. split;[reflexivity|]. split.
  { exact (conj room (conj gzip (conj (CharSlotAU.mf_plus0_46rf _ _ _ _ budget
      (CharSlotAU.mf_sdh46 d _ ltac:(lia)) ltac:(lia)) (conj din (conj cap bits))))). }
  destruct (DriverAstrSlotAU.open_slot F FB R dx s c sv 144 slot_ok m fp mem frame fake) as (sb & w & first).
  destruct (DriverAstrSlotAU.cells F FB R dx s c sv 144 slot_ok m sb w first) as (mi & sh & _ & rs & rw).
  split;[exact mi|]. split;[exact rs|]. split;[exact rw|]. exists sb. split;[exact sh|].
  intros m1 moved wm mi1 wrote.
  replace (shadow_of FB+19) with (shadow_of FB+18+1) in moved by ring.
  destruct (DriverAstrSlotAU.shadow F FB R dx s c sv 144 ok sp block align len slot_ok m m1 sb
    (Z_to_bv 8 4) w first moved wm mi1 wrote) as (second & pr1).
  destruct (DriverAstrSlotAU.cells F FB R dx s c sv 144 slot_ok m1 _ w second) as (_ & _ & word & _).
  exists w. split;[exact word|]. intros m2 moved2 wm2 mi2 zero.
  replace (FB+148) with (FB+144+4) in moved2 by ring.
  destruct (DriverAstrSlotAU.store_preserves_frame F FB R dx s c sv 144 ok sp block align len slot_ok m1 m2 _ w
    (wz 0) second moved2 wm2 mi2 zero) as (third & pr2).
  split;[exact (conj bound (conj addr (ex_intro _ c (conj third (conj handle ptr)))))|].
  eapply ASpPresSAU.presFA_trans;eassumption.
Qed.

Theorem query resv kC kP : PutsDriverAU.GZERR47_stmt resv LR HP AI opened kC kP.
Proof.
  intros Q F FB R d0 d s m sv i hn g p t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc
    (ok & sp & block & align & len & _) (bound & addr & c & ready & handle & ptr)
    (_ & _ & _ & inv & _) frm next.
  unfold arm_regsSAU. eapply (DriverAstrErrorMessageAU.gzerror_value_call F FB R d s m c sv i g p 144);
    try solve [eassumption|exact slot_ok|reflexivity|lia].
  intros mx ret y1 y2 y3 y4 y5 y6 _ width stored kept _.
  replace (ret_pc _) with (wz PutsDriverWalkAU.SA47_RET_ERR) by (apply bv_eq;vm_compute;reflexivity).
  apply next. exists ret,fc,mx,(Z_to_bv 8 4). split.
  { exists (wz PutsDriverWalkAU.SA47_RET_ERR),t0,t1,t2,y1,y2,y3,y4,y5,y6,a7,t3,t4,t5,t6,fr. reflexivity. }
  destruct (DriverAstrSlotAU.cells F FB R d s c sv 144 slot_ok mx _ _ stored) as (mi & sh & word & rs & rw).
  split;[exact frm|]. split;[exact width|]. split;[exact mi|]. split;[exact word|]. split;[exact sh|].
  split;[exact rw|]. split;[exact rs|]. split;[exact kept|]. intros my moved wm miy poison.
  replace (shadow_of FB+19) with (shadow_of FB+18+1) in moved by ring.
  destruct (DriverAstrSlotAU.shadow F FB R d s c sv 144 ok sp block align len slot_ok mx my _ (Z_to_bv 8 (-8))
    _ stored moved wm miy poison) as (closed & preserve).
  destruct (DriverAstrSlotAU.close_slot F FB R d s c sv 144 slot_ok my _ eq_refl closed) as (fp & mem & frame & fake).
  split;[exists c|exact preserve]. exact (conj fp (conj mem (conj frame (conj fake
    (CharDriverAU.memory_facts LR HP AI _ _ _ _ _ _ mem))))).
Qed.
End Report.
