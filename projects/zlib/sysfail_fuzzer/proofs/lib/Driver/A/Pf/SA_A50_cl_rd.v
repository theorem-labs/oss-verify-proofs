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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_Vkit SA_A15_lib.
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
#[local] Abbreviation choiceDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA.
#[local] Abbreviation dkeepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.dkeepA.
#[local] Abbreviation prstep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep.
#[local] Abbreviation vop_ctxSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_Vkit.vop_ctxSA.
#[local] Abbreviation ctx50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.ctx50.
#[local] Abbreviation st50c := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.st50c.
#[local] Abbreviation room50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.room50.
#[local] Abbreviation rd_ok50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.rd_ok50.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgC" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Section RD50cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma VOP50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc),
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> 0 < zlength (d_prog d) ->
    rd_ok50 F RNG m c (to_bytes (d_prog d)) /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d.
  Proof.
    intros F FB RNG d s m c AOK BK FPA MC LP.
    assert (LP' : 0 < Z.of_nat (length (d_prog d))) by (first [ exact LP | dbgC "VOP50_LP"; fail 1 ]).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A15_lib.arm_vop_ctx_ofSA librep hp AI F FB RNG d s m c AOK BK FPA
                MC LP') as (VC & REL & WF).
    destruct VC as (VIM & VB64 & V8 & VA & WFC & MEMI & RNV & PB & PLEN & PCFE & FEPL & SZP & ARP & RNP & RNPS & APV
                    & SZV & RNVS & VR & SHB0 & P0 & PLO & PRE).
    split; [| split; [exact REL| exact WF]].
    assert (PLP : 0 < mv_prog_len c).
    { first [ (rewrite <- PLEN; unfold to_bytes; first [rewrite length_map | rewrite map_length]; exact LP')
            | dbgC "VOP50_PLP"; fail 1 ]. }
    first [ exact (conj VA (conj PB (conj MEMI (conj PRE (conj PLP (conj SZV (conj SZP (conj VR (conj ARP (conj RNV
                     (conj RNVS (conj RNP RNPS))))))))))))
          | dbgC "VOP50_OK"; fail 1 ].
  Qed.

   
  Hypothesis ADV50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d d' : DS) (s : PStateA) (m m' : mem) (c : vmc)
      (pc' : Z) (lo mid : list byte) (sv : list word),
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    length sv = 13%nat -> fpA F RNG ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
    munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    VAT psegsAS m' (V_A F) (set_pc c pc') -> vm_rel hp (ac_pay F) (ac_cfg F) d' (set_pc c pc') -> vm_wf d' ->
    dkeepA d d' -> prstep d d' ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d' s m' (set_pc c pc') /\ dframeA F FB lo mid sv m' /\ dfkA FB m'
    /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.

   
  Theorem RD50_cl : forall (n : N) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word),
    (n = 4 \/ n = 6)%N ->
    ctx50 RESV F FB sv -> st50c librep hp AI F FB RNG d s m c sv hw -> room50 d0 0 d ->
    exists P : list byte,
      rd_ok50 F RNG m c P
      /\ 0 <= u8_val c P < 256
      /\ fst (choiceDA n d) = (Z.to_N (u8_val c P) mod n)%N
      /\ d_h (snd (choiceDA n d)) = d_h d
      /\ pws (set_pc c (u8_pc c)) = pws c
      /\ mv_frame_end (set_pc c (u8_pc c)) = mv_frame_end c
      /\ forall m' : mem,
           VAT psegsAS m' (V_A F) (set_pc c (u8_pc c)) -> u8ro psegsAS m' (mv_prog c) P -> mem_inv psegsAS m' ->
           shz0 psegsAS m' (V_A F) VSIZE -> shz psegsAS m' (mv_prog c) (mv_prog_len c) ->
           munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
           st50c librep hp AI F FB RNG (snd (choiceDA n d)) s m' (set_pc c (u8_pc c)) sv hw
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
           /\ room50 d0 0 (snd (choiceDA n d)).
  Proof.
    intros n F FB RNG d0 d s m c sv hw HN CTX S RM.
    destruct CTX as (AOK & ESP & BK & LSV & RSV).
    destruct S as (FPA & MC & ((lo & mid & DF) & CN) & DK & MI & GL).
    destruct RM as (AR & GZ & MF & DI & CAP).
    assert (NZ : n <> 0%N) by (destruct HN as [-> | ->]; discriminate).
    assert (PRG : d_prog d = d_prog d0) by (first [ destruct MF; assumption | dbgC "RDCL_PRG"; fail 1 ]).
    assert (LE : d_pc d <= d_fe d) by (first [ destruct MF; lia | dbgC "RDCL_LE"; fail 1 ]).
    assert (LP : 0 < zlength (d_prog d)) by (rewrite PRG; exact (proj2 AR)).
    destruct (VOP50 F FB RNG d s m c AOK BK FPA MC LP) as (VC & REL & WF).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_rdmodel.rd_model50 hp (ac_pay F) (ac_cfg F) n d c NZ REL WF)
      as (BR & CH & REL' & WF' & KEEP & PRS).
    exists (to_bytes (d_prog d)).
    split; [exact VC|].
    split; [exact BR|]. split; [exact CH|].
    split; [first [ exact (proj1 (proj2 (proj2 (proj2 KEEP)))) | dbgC "RDCL_DH"; fail 1 ]|].
    split; [first [ (unfold pws; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_rdmodel.rd_mvh50; reflexivity)
                  | dbgC "RDCL_PWS"; fail 1 ]|].
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_rdmodel.rd_fe50|].
    intros m' V' PB' MI' SZV' SZP' MU WM.
    destruct (ADV50 F FB RNG d (snd (choiceDA n d)) s m m' c (u8_pc c) lo mid sv AOK ESP BK LSV FPA MC DF DK MU WM MI' V'
                REL' WF' KEEP PRS) as (MC' & DF' & DK' & PR').
    split; [| split; [exact PR'|]].
    -  
      split; [exact FPA|]. split; [exact MC'|]. split; [| split; [exact DK'| split; [exact MI'|]]].
      + split; [exists lo, mid; exact DF'|].
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_frame.out_cell50 F FB lo mid sv m DF) as C0.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.rw_cells_C8_eqHA m _ _ _ CN C0) as EHW.
        rewrite EHW.
        exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_frame.out_cell50 F FB lo mid sv m' DF').
      + first [ (destruct MC' as (LA & LBL & errv & V0 & REL0 & WF0 & CH0 & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2
                                  & IB3 & ERR & SPC & MI0 & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & REST); exact GLOB)
              | dbgC "RDCL_GLOB"; fail 1 ].
    -  
      first [ exact (conj AR (conj GZ (conj
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_rdmodel.rd_mf50 hp (ac_pay F) (ac_cfg F) n 0 d0 d c NZ REL WF MF
                   ltac:(lia))
                (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv d _ PRS LE DI) CAP))))
            | dbgC "RDCL_ROOM"; fail 1 ].
  Qed.
End RD50cl.
