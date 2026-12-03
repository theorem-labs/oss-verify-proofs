(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqLeaf SysState SysStateBody.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzqStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzqLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA ArmGzLeafRetStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_frame.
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
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation gz_mode := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode.
#[local] Abbreviation gz_past := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_past.
#[local] Abbreviation gz_pos := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_pos.
#[local] Abbreviation gz_skip := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_skip.
#[local] Abbreviation gztell_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gztell_m.
#[local] Abbreviation gztell_val := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gztell_val.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgT" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

 
Lemma tell_range50 : forall g : gzst, -2^63 <= gztell_m g < 2^63.
Proof.
  intros g.
  first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gztell_m;
           destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gz_valid g);
           [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysStateBody.s64_range| lia])
        | dbgT "T_RANGE"; fail 1 ].
Qed.

Lemma tell_val50 : forall (g : gzst) (pv : Z), 0 < pv ->
  wz (gztell_val pv (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g)) = wz (gztell_m g).
Proof.
  intros g pv P0.
  first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gztell_val,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gztell_m,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqS.gz_valid,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gz_mode_ok;
           rewrite (proj2 (Z.eqb_neq pv 0)) by lia;
           destruct ((gz_mode g =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ)
                     || (gz_mode g =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_WRITE)); cbn [negb];
           [|reflexivity];
           rewrite <- (Z_to_bv_mod64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.s64 _)),
                   <- (Z_to_bv_mod64 (gz_pos g + _));
           rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A52_H.s64_mod64U; reflexivity)
        | dbgT "T_VAL"; fail 1 ].
Qed.

Section TELL50cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
  Variable PS50 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.
  Variable E50 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.
  Variables kS kN : Z.

   
  Hypothesis GZLEAF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmGzLeafRetStmtSA.arm_gz_leaf_ret_stmtSA librep hp AI.

   
  Lemma TELL50_cl :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.SA_A50_proof rc RESV zstepS
                              zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA
                              PS50 E50 kS kN) in
          lazymatch T with
          | _ -> _ -> _ -> _ -> _ -> _ -> _ -> ?NT -> _ => exact NT
          end).
  Proof using GZLEAF.
    intros Q F FB RNG d0 d s m c sv hw slot e g pv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 FR fc
           CTX ST RM SRC FRM K.
    pose proof CTX as (AOK & ESP & BK & LSV & RSV).
    first [ destruct ST as (FPA & MC & ((lo & mid & DF) & CN) & DK & MI & GL) | dbgT "T_ST"; fail 1 ].
    first [ destruct RM as (AR & GZ & MF & DI & CAP) | dbgT "T_RM"; fail 1 ].
    first [ destruct SRC as (PV & EHW & SL & HNR & HK & HPG & EE & EPV) | dbgT "T_SRC"; fail 1 ].
    assert (HPG' : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite EE; exact HPG).
    pose proof GZLEAF as GLF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmGzLeafRetStmtSA.arm_gz_leaf_ret_stmtSA in GLF.
    first [ destruct (GLF F FB RNG d s m c lo mid sv slot g pv AOK ESP BK LSV FPA MC DF DK DI SL HPG' EPV (proj1 PV))
              as (CALL & RET)
          | dbgT "T_GLF"; fail 1 ].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmGzLeafRetStmtSA.GZLEAF_DEPTH_A in CALL, RET.
    destruct CALL as (MI0 & S1R & STK1 & LO16 & ATL & RSTK & RIMG & GE & GT & GER & SHB & GB & GFP & BEL).
    assert (BU : bv_unsigned (wz (ac_s1 F)) = ac_s1 F).
    { first [ (rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply Z.mod_small; exact S1R)
            | dbgT "T_BU"; fail 1 ]. }
    assert (RPC : ret_pc (wz SA50_RET_TELL) = wz SA50_RET_TELL).
    { first [ (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
               [vm_compute; split; [discriminate| reflexivity]| vm_compute; reflexivity])
            | dbgT "T_RPC"; fail 1 ]. }
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzqLeafPfA.gztell_stmtSA_proof as GTP.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzqStmtSA.gztell_stmtSA in GTP.
    unfold arm_regsSA.
    first [ eapply (GTP RNG Q pv (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g) (ac_lo F) m FR fc)
          | dbgT "T_LEAF"; fail 1 ].
    - exact MI0.
    - first [ (rewrite BU; exact STK1) | dbgT "T_P2"; fail 1 ].
    - first [ (rewrite BU; exact LO16) | dbgT "T_P3"; fail 1 ].
    - exact ATL.
    - first [ (rewrite BU; exact RSTK) | dbgT "T_P5"; fail 1 ].
    - first [ exact RIMG | dbgT "T_P6"; fail 1 ].
    - right.
      first [ (rewrite BU; exact (conj GT (conj SHB (conj GB (conj GFP (or_introl BEL)))))) | dbgT "T_P7"; fail 1 ].
    -  
      intros m' y11 y12 y13 y14 MU WM MI' STK'.
      rewrite BU in MU, STK'.
      first [ destruct (RET m' MU WM MI' STK') as (MC' & DF' & DK' & PR') | dbgT "T_RET"; fail 1 ].
      first [ rewrite (tell_val50 g pv (proj1 PV)) | dbgT "T_VALRW"; fail 1 ].
      rewrite RPC.
      apply K.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.tell_post50.
      exists fc, m'.
      split.
      { first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.ret50, arm_regsSA;
                 do 16 eexists; reflexivity)
              | dbgT "T_RET50"; fail 1 ]. }
      split; [exact FRM|].
      split; [exact (tell_range50 g)|].
      split; [| exact PR'].
      pose proof MC' as MC3.
      destruct MC3 as (LA' & LBL' & errv' & V0' & REL0' & WF0' & CH0' & SCR' & HP' & LR' & AEF' & SO' & PAY' & CFG' & IB1' & IB2'
                       & IB3' & ERR' & SPC' & MI0' & STK0' & AUX' & RTC' & SZ0' & SW' & SHZV' & GLOB' & REST').
      assert (CN' : rw_cells psegsAS m' (ac_s1 F + 112) [C8 hw]).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_frame.out_cell50 F FB lo mid sv m DF) as C0.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.rw_cells_C8_eqHA m _ _ _ CN C0) as EHW'.
        rewrite EHW'.
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_frame.out_cell50 F FB lo mid sv m' DF'). }
      first [ exact (conj FPA (conj MC' (conj (conj (ex_intro _ lo (ex_intro _ mid DF')) CN') (conj DK' (conj MI' GLOB')))))
            | dbgT "T_ST2"; fail 1 ].
  Qed.
End TELL50cl.
