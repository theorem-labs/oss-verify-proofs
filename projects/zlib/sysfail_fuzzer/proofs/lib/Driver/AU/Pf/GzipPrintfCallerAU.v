(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Cells Frame Mem Step MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame LayoutA RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_zallocA LibRepA ArmFrameKitSA AFpZoneSAU KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateS GzPrintf_m GzipPrintfFormats GzipPrintfRegisters GzipPrintfStrings.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A48_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerS ZSerDI SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require CurrentStringSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPrefixAU GzipPrintfOperandsAU GzipPrintfWidthAU GzipPrintfModelAU GzipPrintfLookupAU GzipPrintfBodyAU GzipPrintfSelectedAU SAU_A44_io GzipPrintfCallAU GzipPrintfReturnAU GzipPrintfNoteAU GzipPrintfStringAU GzipPrintfDispatchAU GzipPrintfPrepareAU SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation invariant := KeepDefsSAU.astr_okSAU.
Local Notation state := GzipPrintfNoteAU.state.

Module State := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A53_state.
Module Call := GzipPrintfCallAU.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Prefix := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.
Module O:=GzipPrintfOperandsAU.
Module W:=GzipPrintfWidthAU.
Module Reads:=GzipPrintfModelAU.
Module S:=GzipPrintfStringAU.
Module Selected:=GzipPrintfSelectedAU.
Module Body:=GzipPrintfBodyAU.

Definition operation {rc:runConstT} resv :=
  arm_stmtSAUx resv (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS
    lr hp AI (fun m=>DriverRuntimeKitA.kit m /\ invariant m) 48%N.

Section Caller.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  Definition after_width w fmt n v width :=
    match GzPrintfArmS.gz_of w,v with
    | Some (slot,hn,g),Some raw =>
      let wc:=if GzPrintfArmS.ASTR_MAX <? width then GzPrintfArmS.ASTR_MAX else width in
      bindD (Call.model resv g fmt n raw wc)
        (fun rg=>let '(r,g'):=rg in bindD (modifyD (Call.stored slot hn g')) (fun _=>
          bindD (znote psa_so set_so_psa (SU_A48_note.ps48_line (Z.of_N fmt) wc r (GzStateS.gz_err g')))
                (fun _=>retD (if r <=? 0 then 1 else 0))))
    | _,_=>retD 2 end.
  Definition after_number w fmt n :=
    bindD (CurrentStringSiteA.cstrSA resv 255) (fun v=>bindD DslPrimD.dsl_u16 (after_width w fmt n v)).
  Lemma tail w k n v width : 0<=k ->
    after_width w (Z.to_N k) n v width=Body.branch resv w v k n (Z.min width 40000).
  Proof.
    intros pos. unfold after_width,Body.branch,Selected.tail_model,GzPrintfArmS.ASTR_MAX.
    destruct (GzPrintfArmS.gz_of w) as [[[slot hn] g]|], v as [raw|];try reflexivity.
    rewrite Z2N.id by lia. destruct (Z.ltb_spec 40000 width); [rewrite Z.min_r by lia|rewrite Z.min_l by lia];reflexivity.
  Qed.
  Local Definition result F FB R0 d0 m0 sv (r:Z*DS) sx Rx msx :=
    Zone.fpk (ac_L F) R0 Rx /\ arm_postSAU lr hp AI F FB 48%N d0 m0 sv
      (wz (ac_gp F)) (wz RATP_A) r sx Rx msx.

  Definition reads :=
    bindD (DslPrimD.dsl_hget Lz K_GZ) (fun w =>
      bindD (DslPrimD.dsl_choice 9) (fun fmt => bindD DslPrimD.dsl_u32 (after_number w fmt))).

  Lemma reads_model : ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 48%N = reads.
  Proof.
    cbv beta iota zeta delta [ZArmsModelSA.ZSTEPSA ZArmsModelSA.z_stepSA_all
      GzPrintfArmS.op_gz_printf GzPrintfArmS.gz_hstore GzPrintfArmS.gz_errS
      DslPrimD.bind DslPrimD.modify DslPrimD.ret reads after_number after_width
      Call.model Call.stored CurrentStringSiteA.cstrSA SU_A48_note.ps48_line
      DSL_LIBERR DSL_OK DSL_SKIP].
    reflexivity.
  Qed.

  Local Lemma at_state {X:Type} R (before after:Monad.M PStateA X) s post ms :
    before s = after s -> Impl.implMDA R after s post ms -> Impl.implMDA R before s post ms.
  Proof. unfold Impl.implMDA. intros -> done; exact done. Qed.

  

  Theorem operation_keep : Call.native resv ->
    forall F FB R0 d0 s0 lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
           s6 s7 s8 s9 t3 t4 t5 t6 fr fc m0,
    State.ctx53 resv F FB sv -> fpA F R0 -> MemInvA lr hp AI (arm_ctxA F FB) R0 d0 s0 m0 ->
    dframeA F FB lo mid sv m0 -> dfkA FB m0 -> dinv d0 -> arm_roomA d0 ->
    gp=wz (ac_gp F) -> tp=wz RATP_A -> frm0 fc -> gz_roomSAU d0 ->
    DriverRuntimeKitA.kit m0 -> invariant m0 ->
    Impl.implMDA R0 (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 48%N d0) s0
      (fun r sx Rx ms => result F FB R0 d0 m0 sv r sx Rx ms /\ invariant (ms_mem ms))
      (MS (arm_regsSAU F FB (wz 2) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
         s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
         fr (wz (SAU_ARM_ENTRY 48)) fc None m0 (seg_rom psegsAUS)).
  Proof.
    intros callee F FB R0 d0 s0 lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 t3 t4 t5 t6 fr fc m0 CTX FP (c0 & MC0) DF DK DI0 ROOM -> -> FC GR KIT BUF.
    pose proof CTX as (OK & SP & BK & LS & RSV).
    rewrite reads_model. unfold reads.
    unfold bindD at 1. eapply Laws.implMDA_bind.
    { eapply (GzipPrintfLookupAU.lookup resv F FB R0 d0 s0 m0 sv a0 s6 s7 s8 s9 (wz SHB) fc).
      - exact CTX.
      - exists c0. exact (conj FP (conj MC0 (conj (ex_intro _ lo (ex_intro _ mid DF)) DK))).
      - split; [exact ROOM|]. split; [exact GR|]. split; [apply mf_reflA; [lia|exact (proj1 (proj1 ROOM))]|exact DI0].
      - exact FC.
      - repeat eexists;reflexivity. }
    intros [w d1] s1 R1 ms1 (pv & fc1 & m1 & c1 & regs1 & FRM1 & BUF1 & F01 & STATE1 & P01 & ROOM1 & DH1 & HIT1).
    cbn [fst snd] in *. destruct regs1 as (ra1 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr1 & ->).
    destruct ROOM1 as (_ & _ & MF01 & DI1). destruct STATE1 as (FP1 & MC1 & (lo1 & mid1 & DF1) & DK1).
    pose proof MC1 as (la1 & lb1 & er1 & _ & REL1 & WF1 & _).
    assert (ST1:state F FB R1 d1 s1 m1 c1 lo1 mid1 sv) by exact (conj FP1 (conj MC1 (conj DF1 DK1))).
    assert (pl:0<zlength (d_prog d1)) by (rewrite (mf_progA _ _ _ MF01); exact (proj2 ROOM)).
    eapply at_state; [exact (Reads.first_reads (after_number w) d1 c1 s1 _ _ REL1 WF1)|].
    apply Prefix.implMDA_prefix. eapply evtF_cut.
    { eapply (O.read F FB R1 d1 s1 m1 c1 lo1 mid1 sv);eassumption. }
    intros ms2 (b2' & b3' & b4' & b5' & b6' & b7' & m2 & -> & ST2 & class & num & ND & P12 & BUF2).
    pose proof (Reads.first_frame d1 c1 _ _ REL1 DI1) as (DH2 & DI2 & MF12).
    set (dd:=O.next_word d1 c1) in *. set (cc:=O.after_word d1 c1) in *.
    assert (pl2:0<zlength (d_prog dd)) by (rewrite (mf_progA _ _ _ MF12);exact pl).
    set (class0:=O.raw d1 c1) in *. set (num0:=O.number d1 c1) in *.
    rewrite ND. apply evtF_done. unfold after_number,bindD at 1. eapply Laws.implMDA_bind.
    { eapply (S.run resv F FB R1 dd s1 m2 cc lo1 mid1 sv);eassumption. }
    intros [v dv] sx Rx msx (F1X & ptr & p0 & p1 & p2 & a1' & a2' & a3' & a4' & a5' & a6' & a7' &
       p3 & p4 & p5 & p6 & fx & fcx & mx & cx & -> & frmx & stx & dix & mf2x & hx & hcx & data & apart & p2x & bufx).
    pose proof stx as (fpx & mcx & _). pose proof mcx as (lax & lbx & ex & _ & relx & wfx & _).
    pose proof (mf_transA 0 0 _ _ _ MF01 MF12 ltac:(lia) ltac:(lia)) as mf02.
    pose proof (mf_transA 0 0 _ _ _ mf02 mf2x ltac:(lia) ltac:(lia)) as mf0x.
    assert (plx:0<zlength (d_prog dv)) by (rewrite (mf_progA _ _ _ mf2x);exact pl2).
    eapply at_state; [exact (Reads.width_read (after_width w (Z.to_N (class0 mod 9)) num0 v) dv cx sx _ _ relx wfx)|].
    rewrite (tail w (class0 mod 9) num0 v (W.width dv cx)) by (apply Z.mod_pos_bound;lia).
    apply Prefix.implMDA_prefix. eapply evtF_cut.
    { eapply (W.read F FB Rx dv sx mx cx lo1 mid1 sv v ptr);eassumption. }
    intros msy (ry & y1 & y2 & y3 & y4 & y5 & y6 & y7 & my & -> & sty & diy & mfxy & width & datay & pxy & bufy).
    set (dy:=sd_pc dv (W.pc dv cx)) in *. set (cy:=set_pc cx (W.pc dv cx)) in *.
    pose proof (mf_transA 0 0 _ _ _ mf0x mfxy ltac:(lia) ltac:(lia)) as mf0y.
    assert (hy:d_h dy=d_h d1) by (change (d_h dv=d_h d1);rewrite hx;exact DH2).
    assert (hit:SAU_A44_io.handle44 w dy cy pv).
    { eapply (SAU_A44_io.keep_handle44 w d1 c1);[exact HIT1|exact hy|change (mv_h cx=mv_h c1);rewrite hcx;reflexivity]. }
    pose proof (mf_stepsA _ _ _ mf0y) as steps.
    assert (gz:gz_roomSAU dy).
    { destruct GR as (limit & handles). split;[now rewrite steps|]. intros i g b obj. rewrite steps.
      eapply handles;[exact b|]. rewrite <-DH1,<-hy;exact obj. }
    assert (alloc:d_alloc_n dy+42<2^31).
    { pose proof (mf_alloc_nA _ _ _ mf0y) as used. destruct (proj1 ROOM) as (_ & budget & _). unfold ARM_TICKS_MAX in budget;lia. }
    assert (pr:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 my).
    { eapply ASpPresSAU.presFA_trans;[exact P01|]. eapply ASpPresSAU.presFA_trans;[exact P12|]. eapply ASpPresSAU.presFA_trans;eassumption. }
    assert (kit:DriverRuntimeKitA.kit my).
    { apply (DriverDispatchA.exit_kit_keep _ _ m0 my KIT pr).
      pose proof sty as (_ & (ly & by' & ey & moy) & _). unfold I.MemInvAo in moy;tauto. }
    apply evtF_done. eapply Laws.implMDA_mono.
    { eapply (Body.run resv F FB Rx d0 dy sx my cy lo1 mid1 sv w pv v ptr class0 num0 (W.width dv cx));eassumption || auto. }
    intros [out dr] sr Rr ms (fxr & out0 & out6 & out7 & out8 & out9 & out10 & out11 & fcr & mr & cr & lor & midr & ret & frm & str & pyr & mfy & status & buffer).
    destruct ret as (rar & q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & frr & ->).
    destruct str as (fpr & mcr & dfr & dkr).
    split; [|exact buffer]. split;[eapply Zone.fpk_trans;[exact F01|];eapply Zone.fpk_trans;eassumption|].
    unfold arm_postSAU. exists rar,q0,q1,q2,out0,r1,r2,r3,r4,r5,r6,r7,out6,out7,out8,out9,out10,(wz (V_A F)),q3,q4,q5,q6,frr,fcr,mr,lor,midr.
    split;[reflexivity|]. split;[exact frm|]. split;[exact status|]. split;[exists cr;exact mcr|].
    split;[exact dfr|]. split;[exact dkr|]. split;[eapply ASpPresSAU.presFA_trans;eassumption|].
    pose proof (mf_transA 0 17 _ _ _ mf0y mfy ltac:(lia) ltac:(lia)) as total.
    destruct total;constructor;try assumption;unfold ARM_OUT_MAX,ARM_NOTES_MAX,ARM_TICKS_MAX;lia.
  Qed.
  Theorem operation_fixed : Call.native resv -> operation resv.
  Proof.
    intros native F FB R0 d0 s0 lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 t3 t4 t5 t6 fr fc m0 OK SP BK FP MC LS DF DK DI ROOM NB RSV -> -> FC CAP GR [KIT BUF].
    pose proof (operation_keep native F FB R0 d0 s0 lo mid sv ra _ _ t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 t3 t4 t5 t6 fr fc m0 (conj OK (conj SP (conj BK (conj LS RSV)))) FP MC DF DK DI ROOM
      eq_refl eq_refl FC GR KIT BUF) as driver.
    eapply at_state; [exact (GzipModel.capped_step resv AddrAUS.d_sc_io 48 d0 s0 ltac:(lia) (CAP ltac:(lia)))|].
    eapply Laws.implMDA_mono; [exact driver|intros r sx Rx ms [post _];exact post].
  Qed.
End Caller.
