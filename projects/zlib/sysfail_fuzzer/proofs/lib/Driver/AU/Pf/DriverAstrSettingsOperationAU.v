(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrOperationsAU DriverAstrRepAU DriverAstrSettingsOperandsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzipSettingsEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSettingsChoicesAU
  DriverAstrSettingsLookupAU DriverAstrSettingsSiteAU DriverAstrSettingsReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA DriverDispatchA
  ASpPresSAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A38_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module C := DriverAstrSettingsChoicesAU.
Module O := DriverAstrSettingsOperandsAU.
Module G := DriverAstrSettingsLookupAU.
Module S := DriverAstrSettingsSiteAU.
Module T := DriverAstrSettingsReturnAU.
Module St := GzipSettingsEntryAU.State.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Pres := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := GzipSettingsEntryAU.LR.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Section Driver.
  Context {rc:runConstT}.
  Variable resv:list (Z * Z).

  Definition continuation (w:option (N * handle zobj)) (level strategy:Z) : MD PStateA AsanCtrl.aptr zt zobj Z :=
    match w with
    | Some (slot,e) =>
      match h_p e with
      | Some (ZO_gz g) =>
        bindD (S.Native.gzsetparams_zA resv StrError.strerror_m g level strategy)
          (fun rg => let '(r,g') := rg in
            bindD (modifyD (fun d:ds44 => sd_h d (set_nthN slot (d_h d)
              {| h_kind:=K_GZ; h_p:=Some (ZO_gz g'); h_n:=h_n e |})))
              (fun _ => bindD (znote psa_so set_so_psa (SU_A38_note.sp38_line level strategy r (GzStateS.gz_err g')))
                (fun _ => retD (if r =? 0 then 0 else 1))))
      | _ => retD 2
      end
    | None => retD 2
    end.

  Local Definition result F FB R0 d0 m0 sv (r:Z*ds44) sx Rx msx :=
    Zone.fpk (ac_L F) R0 Rx /\ arm_postSAU lr hp AI F FB 38%N d0 m0 sv
      (wz (ac_gp F)) (wz RATP_A) r sx Rx msx.

  Local Lemma done F FB R0 Rx d0 d sx m0 m c sv r a0 s6 s7 s8 s9 s10 s11 fc ms ticks :
    St.ret53 F FB (wz r) SAU_DEPI a0 s6 s7 s8 s9 s10 s11 fc m ms ->
    Zone.fpk (ac_L F) R0 Rx -> St.st53c lr hp AI F FB Rx d sx m c sv -> frm0 fc ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m ->
    mfSA ticks d0 d -> 0<=ticks<=64 -> 0<=r<=2 -> result F FB R0 d0 m0 sv (r,d) sx Rx ms.
  Proof.
    intros (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->)
      fk (fp & mc & (lo & mid & df) & dk) frm pr mf bound status.
    split; [exact fk|]. unfold arm_postSAU.
    exists ra,t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,s6,s7,s8,s9,s10,(wz (V_A F)),t3,t4,t5,t6,fr,fc,m,lo,mid.
    split; [reflexivity|]. split; [exact frm|]. split; [exact status|]. split; [exists c; exact mc|].
    split; [exact df|]. split; [exact dk|]. split; [exact pr|].
    destruct mf; constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
  Qed.

  Theorem operation : S.service resv -> DriverAstrOperationsAU.operation resv 38%N.
  Proof.
    intros callee F FB R0 d0 s0 lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 t3 t4 t5 t6 fr fc m0 OK SP BK FP (c0 & MC0) LS DF DK DI0 ROOM NB RSV -> -> FC CAP GR KIT.
    assert (CTX : St.ctx53 resv F FB sv) by exact (conj OK (conj SP (conj BK (conj LS RSV)))).
    assert (cap:SysState.sysm_file_size (zt_sys (d_t d0)) <= SysState.FILE_MAX)
      by (specialize (CAP ltac:(lia)); tauto).
    match goal with |- S.Impl.implMDA _ _ _ _ ?ms =>
      unfold S.Impl.implMDA; rewrite (GzipModel.capped_step resv AddrAUS.d_sc_io 38 d0 s0 ltac:(lia) cap);
      change (S.Impl.implMDA R0 (bindD (DslPrimD.dsl_hget Lz K_GZ)
      (fun w => C.choices (continuation w)) d0) s0 (result F FB R0 d0 m0 sv) ms) end.
    unfold bindD at 1. eapply Laws.implMDA_bind.
    { eapply (G.lookup resv F FB R0 d0 s0 m0 sv a0 s6 s7 s8 s9 (wz SHB) fc).
      - exact CTX.
      - exists c0. exact (conj FP (conj MC0 (conj (ex_intro _ lo (ex_intro _ mid DF)) DK))).
      - split; [exact ROOM|]. split; [exact GR|]. split; [apply mf_reflA; [lia|exact (proj1 (proj1 ROOM))]|exact DI0].
      - exact FC.
      - repeat eexists; reflexivity. }
    intros [w d1] s1 R1 ms1 (pv & fc1 & m1 & c1 & regs1 & FRM1 & F01 & STATE1 & P01 & ROOM1 & DH & HIT).
    cbn [fst snd] in *.
    destruct regs1 as (ra1 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr1 & ->).
    destruct ROOM1 as (_ & _ & MF01 & DI1).
    destruct STATE1 as (FP1 & MC1 & (lo1 & mid1 & DF1) & DK1).
    pose proof MC1 as (la1 & lb1 & er1 & _ & REL1 & WF1 & _).
    rewrite (C.decode (continuation w) d1 c1 _ _ _ REL1 WF1).
    set (lv:=O.arg c1 (to_bytes (d_prog d1)) 14).
    set (st:=O.arg (O.next c1) (to_bytes (d_prog d1)) 9).
    set (c2:=O.next (O.next c1)). set (x:=U_u8.u8_pc (O.next c1)).
    set (d2:=sd_pc d1 x).
    assert (PV : 0<=pv<2^64).
    { destruct w as [[slot e]|]; [destruct HIT as (g & _ & _ & _ & P & _)|cbn in HIT]; lia. }
    assert (pl:0<zlength (d_prog d1)) by (rewrite (mf_progA _ _ _ MF01); exact (proj2 ROOM)).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut.
    { eapply (O.read F FB R1 s1 lo1 mid1 sv OK SP BK LS d1 c1 m1 pv);
        [exact (conj FP1 (conj MC1 (conj DF1 DK1)))|exact pl|exact PV|exact FRM1]. }
    intros ms2 (m2 & fr2 & fc2 & STATE2 & P12 & range & FRM2 & regs2).
    fold c2 lv st in regs2. change (O.N.state F FB R1 d2 s1 m2 c2 lo1 mid1 sv) in STATE2.
    change (d_pc d1 <= x <= d_fe d1) in range.
    pose proof STATE2 as (FP2 & MC2 & DF2 & DK2).
    assert (ST2:St.st53c lr hp AI F FB R1 d2 s1 m2 c2 sv)
      by exact (conj FP2 (conj MC2 (conj (ex_intro _ lo1 (ex_intro _ mid1 DF2)) DK2))).
    assert (P02:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m2)
      by (eapply Pres.presFA_trans; [exact P01|exact P12]).
    assert (MF12:mfSA 0 d1 d2).
    { unfold d2. constructor; try reflexivity; try (exists []; reflexivity); cbn -[Z.max Z.add]; lia. }
    pose proof (mf_transA 0 0 _ _ _ MF01 MF12 ltac:(lia) ltac:(lia)) as MF02.
    assert (DI2:dinv d2).
    { pose proof (vw_cur _ (di_wf _ DI1)); eapply C.Kit.dinv_sd_pcA; [exact DI1|lia]. }
    apply ExecF.evtF_done. destruct w as [[slot e]|].
    - destruct HIT as (g & HP & EE & HK & pos & sl & hg & pw).
      rewrite (proj2 (Z.eqb_neq pv 0) ltac:(lia)) in regs2.
      destruct regs2 as (u0' & u1' & u2' & v3 & v4 & v5 & v6 & v7 & z9 &  u3' & u4' & u5' & u6' & ->).
      unfold continuation. rewrite HP. unfold bindD at 1. eapply Laws.implMDA_bind.
      { eapply (S.invoke resv callee F FB R1 d2 s1 m2 c2 sv slot e pv g lv st);
          [exact CTX|exact ST2|exact DI2| | |exact FRM2| | |exact EE|exact HK| | |].
        - rewrite (mf_stepsA _ _ _ MF02). exact (proj1 GR).
        - pose proof (mf_alloc_nA _ _ _ MF02). pose proof (proj1 ROOM) as (_ & budget & _).
          unfold ARM_TICKS_MAX in budget; lia.
        - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep _ _ m0 m2 KIT P02).
          destruct MC2 as (la2 & lb2 & er2 & inv); unfold GzipSettingsEntryAU.Inv.MemInvAo in inv; tauto.
        - exact (conj pos (conj sl (conj hg pw))).
        - rewrite (mf_stepsA _ _ _ MF02). eapply (proj2 GR slot g sl). now rewrite <-DH.
        - unfold lv,O.arg. pose proof (Z.mod_pos_bound (U_u8.u8_val c1 (to_bytes (d_prog d1))) 14 ltac:(lia)); lia.
        - unfold st,O.arg. pose proof (Z.mod_pos_bound (U_u8.u8_val (O.next c1) (to_bytes (d_prog d1))) 9 ltac:(lia)); lia. }
      intros [[r g'] dx] sx Rx msx (F1X & fcx & mx & cx & REG & FRMX & SIGN & STX & DIX & STORED & PVX & P2X & MF2X).
      set (dx':=sd_h dx (set_nthN slot (d_h dx) {|h_kind:=K_GZ;h_p:=Some (ZO_gz g');h_n:=h_n e|})) in *.
      destruct REG as (rx & q0 & q1 & q2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & q3 & q4 & q5 & q6 & fx & ->).
      destruct STX as (FPX & MCX & (lox & midx & DFX) & DKX).
      pose proof (mf_transA 0 9 _ _ _ MF02 MF2X ltac:(lia) ltac:(lia)) as MF0X.
      match goal with |- S.Impl.implMDA _ _ _ _ ?ms => change (S.Impl.implMDA Rx (bindD (znote psa_so set_so_psa (SU_A38_note.sp38_line lv st r (GzStateS.gz_err g')))
        (fun _ => retD (if r =? 0 then 0 else 1)) dx') sx (result F FB R0 d0 m0 sv) ms) end.
      eapply Laws.implMDA_mono.
      + eapply (T.finish F FB Rx dx' mx sv d0 (d_pc d0) sx cx lox midx slot (h_n e) pv r g' lv st);
          [exact OK|exact SP|exact BK|exact LS|exact (conj FPX (conj MCX (conj DFX DKX)))|exact DIX|
           exact FRMX|exact ROOM| |exact sl|exact STORED|exact PVX|lia| | |exact SIGN].
        * replace (sd_pc d0 (d_pc d0)) with d0 by (destruct d0;reflexivity). eapply mf_monoA; [exact MF0X|lia].
        * unfold lv,O.arg. pose proof (Z.mod_pos_bound (U_u8.u8_val c1 (to_bytes (d_prog d1))) 14 ltac:(lia)); lia.
        * unfold st,O.arg. pose proof (Z.mod_pos_bound (U_u8.u8_val (O.next c1) (to_bytes (d_prog d1))) 9 ltac:(lia)); lia.
      + intros [rc' d3] s3 R3 ms3 (FX3 & out0 & out6 & out7 & out8 & out9 & out10 & out11 & fc3 & m3 & c3 & lo3 & mid3 & RET &
          FRM3 & (FP3 & MC3 & DF3 & DK3) & PX3 & MFX3 & status).
        eapply (done F FB R0 R3 d0 d3 s3 m0 m3 c3 sv rc' _ _ _ _ _ _ _ fc3 ms3 10);
          [exact RET| |exact (conj FP3 (conj MC3 (conj (ex_intro _ lo3 (ex_intro _ mid3 DF3)) DK3)))|exact FRM3| | |lia|exact status].
        * eapply Zone.fpk_trans; [exact F01|]. eapply Zone.fpk_trans; eassumption.
        * eapply Pres.presFA_trans; [exact P02|]. eapply Pres.presFA_trans; eassumption.
        * exact (mf_transA 9 1 _ _ _ MF0X MFX3 ltac:(lia) ltac:(lia)).
    - change (pv=0) in HIT. subst pv. cbn [Z.eqb] in regs2. destruct regs2 as
        (link & y0 & y1 & y2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & z7 & z8 & z9 &  y3 & y4 & y5 & y6 & ->).
      apply Laws.implMDA_ret. apply ExecF.evtF_done.
      eapply (done F FB R0 R1 d0 d2 s1 m0 m2 c2 sv 2 v0 (wz 0) z7 z8 z9 (wz SHB) (wz (V_A F)) fc2 _ 0);
        [repeat eexists; reflexivity|exact F01|exact ST2|exact FRM2|exact P02|exact MF02|lia|lia].
  Qed.
End Driver.
