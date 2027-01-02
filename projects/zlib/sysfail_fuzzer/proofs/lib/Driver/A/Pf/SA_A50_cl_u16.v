(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA ArmKit25SA A_u16f.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_lib SA_A50_rdmodel SA_A50_frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A50_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation u8DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA.
#[local] Abbreviation u16DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.u16DA.
#[local] Abbreviation dkeepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.dkeepA.
#[local] Abbreviation prstep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep.
#[local] Abbreviation u16_val := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_val.
#[local] Abbreviation u16_pc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc.
#[local] Abbreviation ctx50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.ctx50.
#[local] Abbreviation st50c := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.st50c.
#[local] Abbreviation room50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.room50.
#[local] Abbreviation mU16_50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.mU16_50.
#[local] Abbreviation u16_post50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.u16_post50.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgU" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

 
Lemma stk_sub50 : forall m lo hi hi', stk psegsAS m lo hi -> lo <= hi' <= hi -> stk psegsAS m lo hi'.
Proof. intros m lo hi hi' (S0 & S1 & S2) H. split; [exact S0|]. split; [lia|]. intros a Ha. apply S2. lia. Qed.

 
Lemma u16_range50 : forall (hp : option zobj -> Z -> Prop) PAY CFG (d : DS) c,
  vm_rel hp PAY CFG d c -> vm_wf d -> 0 <= fst (u16DA d) < 65536.
Proof.
  intros hp PAY CFG d c R WF.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.u8_simA hp PAY CFG d c R WF) as (U1 & R1 & W1 & K1).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.u16DA.
  destruct (u8DA d) as [a d1] eqn:E1. cbn [fst snd] in U1, R1, W1, K1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.u8_simA hp PAY CFG d1 _ R1 W1) as (U2 & R2 & W2 & K2).
  destruct (u8DA d1) as [b d2] eqn:E2. cbn [fst snd] in U2 |- *.
  pose proof (u8_val_range c (to_bytes (d_prog d))) as B1.
  pose proof (u8_val_range (set_pc c (u8_pc c)) (to_bytes (d_prog d1))) as B2.
  change (a=u8_val c (to_bytes (d_prog d))) in U1.
  change (b=u8_val (set_pc c (u8_pc c)) (to_bytes (d_prog d1))) in U2. lia.
Qed.

Section U16cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Hypothesis ADVS50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d d' : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (pc' : Z) (lo mid : list byte) (sv : list word),
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    length sv = 13%nat -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
    munch [(V_A F + 16, V_A F + 24); (ac_s1 F - 16, ac_s1 F)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    VAT psegsAS m' (V_A F) (set_pc c pc') -> stk psegsAS m' (ac_lo F) (ac_s1 F) ->
    vm_rel hp (ac_pay F) (ac_cfg F) d' (set_pc c pc') -> vm_wf d' ->
    dkeepA d d' -> prstep d d' ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d' s m' (set_pc c pc') /\ dframeA F FB lo mid sv m' /\ dfkA FB m'
    /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.

   
  Lemma v_below_s1_50 : forall (F : actxA), actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    V_A F + VSIZE <= ac_s1 F - 16.
  Proof.
    intros F AOK ESP.
    destruct AOK as (A32 & ALO & ARS & SPAB & AB47 & FR32 & INB & ATP & FAKE & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as BLKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in BLKF.
    assert (KA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS <= ATOP).
    { pose proof ATOP_range as (R & _).
      first [ (assert (M0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS <= ATOP_MIN)
                 by (vm_compute; discriminate); lia)
            | dbgU "VBELOW50_KLS"; fail 1 ]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk in BLKF.
    unfold V_A, VSIZE, SA_V_OFF, SA_V_SIZE, ARM_STACK_A, SA_DS_FRAME in *.
    first [ lia | dbgU "VBELOW50"; fail 1 ].
  Qed.

   
  Theorem U16_50_cl : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word)
      (pvw t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx50 RESV F FB sv -> st50c librep hp AI F FB RNG d s m c sv hw -> room50 d0 0 d -> frm0 fc ->
    implMDA RNG (mU16_50 d) s
      (fun r s' RNG' ms' => u16_post50 librep hp AI F FB RNG d0 d m c sv hw pvw s6 s7 s8 s9 s10 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB pvw (wz SA50_RET_U16) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
             s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until fc. intros CTX S RM FRM.
    pose proof CTX as (AOK & ESP & BK & LSV & RSV).
    destruct S as (FPA & MC & ((lo & mid & DF) & CN) & DK & MI & GL).
    destruct RM as (AR & GZ & MF & DI & CAP).
    assert (PRG : d_prog d = d_prog d0) by (first [ destruct MF; assumption | dbgU "U16_PRG"; fail 1 ]).
    assert (LE : d_pc d <= d_fe d) by (first [ destruct MF; lia | dbgU "U16_LE"; fail 1 ]).
    assert (LP : 0 < Z.of_nat (length (d_prog d))) by (rewrite PRG; exact (proj2 AR)).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A15_lib.arm_vop_ctx_ofSA librep hp AI F FB RNG d s m c AOK BK FPA
                MC LP) as (VC & REL & WF).
    destruct VC as (VIM & VB64 & V8 & VA & WFC & MEMI & RNV & PB & PLEN & PCFE & FEPL & SZP & ARP & RNP & RNPS & APV
                    & SZV & RNVS & VR & SHB0 & P0 & PLO & PRE).
    assert (PLP : 0 < mv_prog_len c).
    { first [ (rewrite <- PLEN; unfold to_bytes; first [rewrite length_map | rewrite map_length]; exact LP)
            | dbgU "U16_PLP"; fail 1 ]. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.u16_simA hp (ac_pay F) (ac_cfg F) d c REL WF)
      as (UV & REL' & WF' & KEEP & PRS).
    pose proof (u16_range50 hp (ac_pay F) (ac_cfg F) d c REL WF) as MGR.
    set (P := to_bytes (d_prog d)) in *.
    pose proof (v_below_s1_50 F AOK ESP) as VB.
    pose proof MC as MC2.
    destruct MC2 as (LA & LBL & errv & V0 & REL0 & WF0 & CH0 & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                     & SPC & MI0 & STK & REST).
    pose proof AOK as (A32 & ALO & ARS & SPAB & AB47 & FR32 & INB & ATP & _).
    pose proof FPA as (FP1 & FP2 & FP3 & _).
    first [ change (stk psegsAS m (ac_lo F) (ac_sp F)) in STK | dbgU "U16_STKCH"; fail 1 ].
    assert (STK1 : stk psegsAS m (ac_lo F) (ac_s1 F)).
    { first [ (eapply stk_sub50; [exact STK| unfold ARM_STACK_A, SA_DS_FRAME in *; lia]) | dbgU "U16_STK"; fail 1 ]. }
    assert (RSTK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_lo F) (ac_s1 F - ac_lo F)).
    { first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP1| lia|
               unfold ARM_STACK_A, SA_DS_FRAME in *; lia]) | dbgU "U16_RSTK"; fail 1 ]. }
     
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.implMDA_run50 RNG mU16_50 u16DA d s);
      [intros s0; first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.dsl_u16_runA | dbgU "U16_RUN"; fail 1 ]|].
    unfold arm_regsSA.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { first [ (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u16f.dsl_u16_specA RNG (ac_s1 F) (V_A F) c P (ac_lo F) m FR fc);
               [exact VA| exact PB| exact MEMI| exact PRE| exact STK1
               | unfold ARM_STACK_A, SA_DS_FRAME in *; lia| lia| right; exact VB| exact PLO| exact PLP| exact SHB0| exact SZV
               | exact SZP| exact VR| exact ARP| exact VIM| exact RSTK| exact FP3| exact RNV| exact RNVS| exact RNP
               | exact RNPS])
            | dbgU "U16_SPEC"; fail 1 ]. }
    intros ms' PO. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u16f.dsl_u16_postA in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & EMS & MU & WM & MI' & VA' & PB' & STK' & SHB' & SZV'
                    & SZP').
    destruct (ADVS50 F FB RNG d (snd (u16DA d)) s m m' c (u16_pc c P) lo mid sv AOK ESP BK LSV FPA MC DF DK MU WM MI' VA' STK'
                REL' WF' KEEP PRS) as (MC' & DF' & DK' & PR').
    assert (RPC : ret_pc (wz SA50_RET_U16) = wz SA50_RET_U16).
    { first [ (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
               [vm_compute; split; [discriminate| reflexivity]| vm_compute; reflexivity])
            | dbgU "U16_RPC"; fail 1 ]. }
    rewrite RPC in EMS.
    cbv beta.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.u16_post50. cbn [fst snd].
    split; [first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl | dbgU "U16_FPK"; fail 1 ]|].
    exists fc, m', (set_pc c (u16_pc c P)).
    split.
    { first [ (rewrite EMS, <- UV; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.ret50, arm_regsSA;
               do 16 eexists; reflexivity)
            | dbgU "U16_RET"; fail 1 ]. }
    split; [exact FRM|].
    split.
    {  
      split; [exact FPA|]. split; [exact MC'|]. split; [| split; [exact DK'| split; [exact MI'|]]].
      + split; [exists lo, mid; exact DF'|].
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_frame.out_cell50 F FB lo mid sv m DF) as C0.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.rw_cells_C8_eqHA m _ _ _ CN C0) as EHW.
        rewrite EHW.
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_frame.out_cell50 F FB lo mid sv m' DF').
      + first [ (destruct MC' as (LA' & LBL' & errv' & V0' & REL0' & WF0' & CH0' & SCR' & HP' & LR' & AEF' & SO' & PAY'
                                  & CFG' & IB1' & IB2' & IB3' & ERR' & SPC' & MI0' & STK0' & AUX' & RTC' & SZ0' & SW' & SHZV'
                                  & GLOB' & REST'); exact GLOB')
              | dbgU "U16_GLOB"; fail 1 ]. }
    split; [exact PR'|].
    split.
    { first [ exact (conj AR (conj GZ (conj
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.mf_plus0A 0 d0 d _ MF
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.prstep_mfA d _ PRS LE) ltac:(lia))
                (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv d _ PRS LE DI) CAP))))
            | dbgU "U16_ROOM"; fail 1 ]. }
    split; [exact MGR|].
    split; [first [ exact (proj1 (proj2 (proj2 (proj2 KEEP)))) | dbgU "U16_DH"; fail 1 ]|].
    first [ (unfold pws; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_rdmodel.rd_mvh50; reflexivity)
          | dbgU "U16_PWS"; fail 1 ].
  Qed.
End U16cl.
