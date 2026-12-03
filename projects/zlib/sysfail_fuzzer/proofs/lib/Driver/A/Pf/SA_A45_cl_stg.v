(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DsFrameSA ASpPresSA AFpZoneSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ItemFlagFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A45_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A45_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation SC_IO_CAP_A := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.stage_siteSA_stmt.SC_IO_CAP_A.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbg45g" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

Lemma mf_stage45 : forall k (d0 d : DS) p r, mfSA k d0 d -> d_pc d <= p <= d_fe d -> mfSA k d0 (sd_rng (sd_pc d p) r).
Proof.
  intros k d0 d p r M P. destruct M. destruct d. cbn in *.
  constructor; cbn; first [assumption | lia].
Qed.

Section Arm45ClStg.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Variable IO45 : actxA -> footprint -> mem -> list Z -> Prop.

  Hypothesis IOSTG45 : forall (F : actxA) (RNG : footprint) (m : mem) (bs : list Z),
    bytes_at psegsAS m AddrAS.d_sc_io (to_bytes bs) -> Forall (fun b => 0 <= b < 256) bs ->
    Z.of_nat (length bs) <= Z.of_N SC_IO_CAP_A -> IO45 F RNG m bs.

  Lemma STG45_of :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.stage_siteSA_stmt.stage_siteSA_io_stmt librep hp AI ->
    forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (zw : word)
      (t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    SA_A45_proof.ctx45 RESV F FB sv -> SA_A45_proof.st45c librep hp AI F FB RNG d s m c sv zw ->
    SA_A45_proof.room45 d0 0 d -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (SA_A45_proof.mSTG45 d) s
      (fun r s' RNG' ms' => SA_A45_proof.stg_post45 librep hp AI IO45 F FB RNG d0 d m c sv zw s6 s7 s8 s9 s10
                              (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA45_RET_STAGE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA45_SCIO)
             (wz (Z.of_N SC_IO_CAP_A)) (wz 1) a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_stage_bytes) fc None m (seg_rom psegsAS)).
  Proof using IOSTG45.
    intros SITE F FB RNG d0 d s m c sv zw t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 FR fc CTX ST RM FRM.
    destruct CTX as (AOK & ESP & BK & LSV & RSV).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45c,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.frame45 in ST.
    destruct ST as (FPA & MC & ((lo & mid & DF) & ZC) & DK & MI0 & GLB).
    pose proof MC as MO0. apply MemInvAc_iff in MO0. destruct MO0 as (LA & LBL & errv & MO).
    pose proof MC as (LA0 & LBL0 & errv0 & V0 & REL0 & WF0 & CH0 & SCR0 & HP & REST0).
    pose proof (actx_site_pushA F FB AOK BK) as ASITE.
    pose proof (actx_okA_site F AOK) as AS0.
    pose proof AS0 as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB & _).
    assert (VLO : V_A F + SA_V_SIZE <= ac_lo F)
      by first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadKitSA.v_belowA F AS0)
               | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadKitSA.v_belowA; exact AS0) ].
    destruct RM as (AR & GZR & MF & DI & CAP45).
    assert (PLP : 0 < zlength (d_prog d)).
    { pose proof AR as (_ & P0).
      first [ (rewrite (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_progA _ _ _ MF); exact P0)
            | (rewrite <- (mf_progA 0 d0 d MF) in P0; exact P0) ]. }

    assert (IOC : exists junk : list byte,
              rw_cells psegsAS m AddrAS.d_sc_io [CB (Z.to_nat (Z.of_N SC_IO_CAP_A + 1)) junk]).
    { pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                        & _ & _ & _ & _ & _ & _ & _ & _ & _ & SBUF & _).
      first [ (destruct SBUF as ((io & IOCELL) & _); exists io;
               lazymatch type of IOCELL with
               | rw_cells _ _ _ [CB ?n _] =>
                   assert (EN : Z.to_nat (Z.of_N SC_IO_CAP_A + 1) = n)
                     by (apply Nat2Z.inj; rewrite Z2Nat.id by (vm_compute; discriminate); vm_compute; reflexivity);
                   rewrite EN; exact IOCELL
               end) ]. }
    destruct IOC as (junk & IOC).
    assert (SCI : AddrAS.d_sc_io + Z.of_N SC_IO_CAP_A <= AddrAS.img_hi)
      by first [ (apply Z.leb_le; vm_compute; reflexivity) ].
    assert (SCI0 : 0 <= AddrAS.d_sc_io) by first [ (apply Z.leb_le; vm_compute; reflexivity) ].
    assert (STK1 : ac_sp (arm_ctxA F FB) - ARM_STACK_A + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.stage_siteSA_stmt.STAGE_DEPTH_A
                   <= ac_s1 F).
    { change (ac_sp (arm_ctxA F FB)) with (ac_sp F).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.stage_siteSA_stmt.STAGE_DEPTH_A, ARM_STACK_A, SA_DS_FRAME in *. lia. }
    assert (STK2 : ac_s1 F <= ac_sp (arm_ctxA F FB) - SA_DS_FRAME) by (change (ac_sp (arm_ctxA F FB)) with (ac_sp F); lia).
    assert (STK3 : ac_s1 F mod 16 = 0).
    { clear - A32 ESP. unfold SA_DS_FRAME in ESP. rewrite ESP in A32. Z.div_mod_to_equations. lia. }
    assert (SLO : ac_lo F + 8192 <= ac_s1 F) by (unfold ARM_STACK_A, SA_DS_FRAME in *; lia).
    assert (RPE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc (wz SA45_RET_STAGE) = wz SA45_RET_STAGE).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even; unfold SA45_RET_STAGE;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    pose proof (SITE (arm_ctxA F FB) RNG d s m c LA LBL errv (ac_s1 F) junk FR fc
                  (wz SA45_RET_STAGE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
                  a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) s6 s7 s8 s9 s10 (wz SHB)
                  t3 t4 t5 t6
                  ASITE FPA MO DI PLP IOC STK1 STK2 STK3) as CALL.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { first [ exact CALL
            | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.mSTG45, arm_regsSA; exact CALL) ]. }
    intros [inb d'] s' RNG' ms' POST.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.stage_siteSA_stmt.stageA_post in POST. cbv beta iota zeta in POST.
    destruct POST as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & c'
                      & EMS & ES & FPLE & MO' & EMH & EMA & ED' & PCR & DI' & LEN & FB8 & BY & MU & WM & PR).
    subst ms' s'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.stage_siteSA_stmt.stageWA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.stage_siteSA_stmt.STAGE_DEPTH_A in MU.
    change (V_A (arm_ctxA F FB)) with (V_A F) in MU.
    assert (ZL : zlength inb = Z.of_nat (length inb))
      by first [ reflexivity | (unfold zlength; reflexivity) | (rewrite zlength_correct; reflexivity) ].
    assert (FPK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG')
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_of_le _ _ _ FPLE).
    assert (FPA' : fpA (arm_ctxA F FB) RNG').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AFpZoneSA.fpA_fpk_minvc; [exact ASITE| exact MC| exact FPK| exact FPA]. }
    assert (MC' : MemInvAc librep hp AI (arm_ctxA F FB) RNG' d' s m' c')
      by (apply MemInvAc_iff; exists LA, LBL, errv; exact MO').
    pose proof MC' as MC3.
    destruct MC3 as (LA' & LBL' & errv' & V0' & REL0' & WF0' & CH0' & SCR' & HP' & LR' & AEF' & SO' & PAY' & CFG' & IB1' & IB2'
                     & IB3' & ERR' & SPC' & MI0' & STK0' & AUX' & RTC' & SZ0' & SW' & SHZV' & GLOB' & REST').
    cbn [fst snd]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.stg_post45.
    split; [exact FPK|].
    exists fc, m', c'.
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.ret45.
      exists (wz SA45_RET_STAGE), y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR.
      unfold arm_regsSA. rewrite RPE.
      first [ reflexivity | (rewrite ZL; reflexivity) | (rewrite <- ZL; reflexivity) ]. }
    split; [exact FRM|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45c,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.frame45.
      split; [exact FPA'|]. split; [exact MC'|].
      split.
      { split.
        - exists lo, mid.
          first [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.dframeA_keepSA;
                    [exact LSV| exact DF| exact MU| exact WM|] ].
          unfold SA_V_SIZE in VLO. cbn [disjoint_from].
          first [ (repeat split; first [ exact I | (left; lia) | (right; lia) ]) ].
        - eapply rw_cells_transport; [exact ZC| exact MU| exact WM|].
          lazymatch goal with |- disjoint_from _ _ ?n => let v := eval vm_compute in n in change n with v end.
          unfold SA_V_SIZE in VLO. cbn [disjoint_from].
          first [ (repeat split; first [ exact I | (left; lia) | (right; lia) ]) ]. }
      split.
      { first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadKitSA.dfk_presA; [exact AOK| exact HP| exact PR| exact DK]) ]. }
      split; [exact MI0'| first [ exact GLOB' ]]. }
    split.
    { first [ exact (IOSTG45 F RNG' m' inb BY FB8 ltac:(rewrite <- ZL; exact LEN))
            | exact (IOSTG45 F RNG' m' inb BY FB8 LEN) ]. }
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_weaken; [exact PR|].
      intros a Ha. right. exact Ha. }
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.room45.
      split; [exact AR|]. split; [exact GZR|].
      split; [rewrite ED'; apply mf_stage45; [exact MF| exact PCR]|].
      split; [exact DI'| exact CAP45]. }
    split.
    { first [ exact LEN | (rewrite <- ZL; exact LEN) ]. }
    split.
    { rewrite ED'. first [ reflexivity | (destruct d; reflexivity) ]. }
    unfold pws. rewrite EMH. reflexivity.
  Qed.
End Arm45ClStg.
