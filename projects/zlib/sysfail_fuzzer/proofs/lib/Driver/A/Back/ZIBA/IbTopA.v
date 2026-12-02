(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InfBack InfBackArrs1 InfBackArrs6 InflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel Require InfBackStart InfBackMu InfBackX InfBackO InfBackXArms2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA RTlsA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ShadowE1 RtCellsA Callee6a FrameA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require ItRec6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require IbCtx6a IbFp6a IbMcF6a IbA_TabBra IbRt6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA Require IbEntA4a IbE3bA IbE3fA IbE3dA IbEntA4c IbLoopA IbLeaveA2 IbEpiA IbTopA1 IbTopA2 IbPostKitA IbPostA IbFkA.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module ZB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.InflateBackStmtA.
Module IC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA.IbCtx6a.
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module RF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.RegsFull.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
Definition hidt (P : Prop) : Prop := P.
Ltac hide_t := repeat match goal with H : ?A \/ ?B |- _ => change (hidt (A \/ B)) in H end.
Ltac tlia := first [ lia | match goal with D : hidt _ |- _ => unfold hidt in D; lia end ].
Ltac hide1t H := lazymatch type of H with ?T => change (hidt T) in H end.
Section TopA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Hypothesis HSM0 : FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : FrameA.fake_release_a AHEAPa.
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Hypothesis AMEMCPY : forall fx : OP.FPState, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA.IbMcF6a.asan_memcpy_run6aM fx.
  Hypothesis TABS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA1.TAB_STMT AI.
  Theorem inflateBack_okA : ZB.inflateBack_stmtA AI.
  Proof.
    unfold ZB.inflateBack_stmtA.
    intros L RNG ms LB FK BM m FR fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv S w cp inp nin j1 j2 pad ist win in_null bytes ic oc
      BR LBin HA UAR SHB0 SMF MI RT ROD STK AL HL LS STOP SP16 SZ SW TP RA2 FRM
      ZS PV0 PV8 ZS0 PVA PVI PVL PVH NULL NB N1 NIN NINS ZB31 BF IN31 IC31
      WC W0 W8 WB WSZ WAW WA WI Ws Wl Wbytes Wn Sn
      CC CP0 CP8 CS0 CPA CPI CPL CPH ICOK INB INP0 INPS INPL INP47 INPA NINA NINL CALLS DZC DZW DCW DFB DIN DNIN E0 N0
      TLF TDF TOR TLB TLE TDB TDE RLO RLS RI RIS RFK FKA SFK RP RPS RC RCS RS RSS RW RWS RWW RINP RNIN
      FZP FCP WFK IFK NFK.
    hide1t WFK. hide1t IFK. hide1t NFK.
    set (LBk := map ArmStmtSA.to_ablock LB ++ FK).
    set (SP := bv_unsigned sp) in *.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (Ly1 & Ly2 & Ly3 & Ly4 & _ & _ & AF1 & AF2).
    assert (SP47 : SP <= 2 ^ 47) by first [ (clear - STOP Ly3; lia) | lia ].
    eapply evtF_cut.
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbEntA4a.ib_entry_pre AI HSM0 L RNG ms LBk m FR fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 lo pv cp HA SMF MI RT STK AL HL LS STOP SP16 SZ TP
               ltac:(clear - CP0 CPA; unfold amem_rng, SHB, HIGHMEM_LO, ZB.IBC_SIZE_A in CPA; lia)
               RLO RI RFK). }
    intros ms1 POST1.
    destruct POST1 as (F & R1 & M1 & -> & RF1 & H2 & H8 & H9 & H10 & H18 & H20 & H22 & H25 & H26 & H1 & H3 & H4 & SV1
                       & C432 & HA1 & F0 & F64 & ABK & FIN1 & FIN2 & SZF & SWF & FRC & MI1 & RT1 & SZ1 & AG1 & FKK1 & G1).
    assert (ZBn : 0 <= zlength bytes) by (unfold zlength; lia).
    assert (ZIn : 0 <= zlength (snd ic)) by (unfold zlength; lia).
    assert (NIN0 : 0 <= nin).
    { destruct in_null; [rewrite (proj1 NULL eq_refl); lia | pose proof (proj2 (NIN eq_refl)); lia]. }
    assert (NNp : 0 < zlength bytes -> 0 < nin).
    { intros H. destruct in_null; [rewrite (NB eq_refl) in H; unfold zlength in H; cbn in H; lia
                                 | exact (proj2 (NIN eq_refl))]. }
    assert (NNH : 0 < zlength bytes -> ZB.in_heap_listA LBk nin (zlength bytes)).
    { intros H. destruct in_null; [rewrite (NB eq_refl) in H; unfold zlength in H; cbn in H; lia
                                 | exact (proj2 (proj2 (proj2 (proj2 (NINS eq_refl H)))))]. }
    assert (NNL : (SP <= nin \/ nin + zlength bytes <= lo) /\ nin + zlength bytes < 2 ^ 47).
    { destruct in_null; [rewrite (proj1 NULL eq_refl), (NB eq_refl); unfold zlength; cbn; first [ (clear - AL ALo; lia) | lia ] | exact (NINL eq_refl)]. }
    destruct NNL as (NNL1 & NNL2).
    assert (NND : forall a, nin <= a < nin + zlength bytes -> ~ ZB.zbXA BM pv cp w ist a).
    { intros a Ha. destruct in_null; [rewrite (NB eq_refl) in Ha; unfold zlength in Ha; cbn in Ha; lia
                                    | exact (DNIN eq_refl a Ha)]. }
    assert (NN0 : zlength bytes = 0 -> nin = 0 \/ ~ ZB.zbXA BM pv cp w ist nin).
    { intros H. destruct in_null; [left; exact (proj1 NULL eq_refl)|].
      right; apply N0; [reflexivity | apply length_zero_iff_nil; unfold zlength in H; lia]. }
    assert (IPH : 0 < zlength (snd ic) -> ZB.in_heap_listA LBk inp (zlength (snd ic)))
      by (intros H; exact (proj2 (proj2 (proj2 (proj2 (INPS H)))))).
    assert (RNIN' : 0 < zlength bytes -> rng RNG nin (zlength bytes)
                    /\ rng RNG (shadow_of nin) (Z.of_nat (nshz nin (zlength bytes))) /\ ZB.win_shA RNG nin (zlength bytes)).
    { intros H. destruct in_null; [rewrite (NB eq_refl) in H; unfold zlength in H; cbn in H; lia | exact (RNIN eq_refl H)]. }
    pose proof BR as (GA & WBN & SCx & BL1 & BL2 & BL3 & SZS & SAM & SI & S16).
    hide_t.
    set (R0 := mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 ZB.A_IB_IN) (Z_to_bv 64 cp)
                   (Z_to_bv 64 ZB.A_IB_OUT) (Z_to_bv 64 cp) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
    set (v := IC.IBCV SP R0 pv S cp w 32768 nin inp (zlength (snd ic)) (zlength bytes) F (IC.fa_of SP)).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA1.hp_blocks AI L RNG ms LBk v M1 FFA FKA HA1) as HBL.
    assert (HBB : forall b, In b LBk ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
              /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI L RNG ms LBk m b HA Hb)).
    assert (HFD : forall b, In b LBk ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b <= F
              \/ F + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b)
      by (intros b Hb; exact (proj2 (proj2 (proj2 (HBL b Hb))))).
    assert (HLB : forall blk, In blk LB -> In (ArmStmtSA.to_ablock blk) LBk)
      by (intros blk Hb; unfold LBk; apply in_or_app; left; apply in_map; exact Hb).
    assert (C : IC.ibctx v).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbE3bA.e3_ctxA BM LB LBk R0 SP lo pv S w cp inp nin (zlength (snd ic)) (zlength bytes) F ist).
      all: try assumption.
      all: lia. }
    assert (FP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA.IbFp6a.IBFP v RNG).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbE3fA.e3_fpA L RNG R0 SP lo pv S w cp inp nin (zlength (snd ic)) (zlength bytes) F).
      all: try assumption.
      all: lia. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbE3dA.e3_memA AI L RNG ms LB FK BM m M1 R0 SP lo pv S w cp inp nin F j1 j2 pad ist win in_null bytes ic oc
                C BR LBin ROD STK AL LS SZ SW ZS ZS0 PVH NULL NB N1 NIN NINS BF IN31 IC31 WC WB WSZ WAW Ws Wl Wbytes Wn Sn
                CC CS0 CPH ICOK INB INPS CALLS TLF TDF TOR TLB TLE TDB TDE FKA HA1 F0 F64 SWF FRC MI1 RT1 SZ1 AG1 FKK1 G1
                SV1 C432)
      as (Lr & Wr & Cr & EL1 & EL2 & EL3 & SO & CM & ITB & FLC).
    set (ist' := InfBackArrs1.wa ist Lr Wr Cr) in *.
    destruct (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbEntA4c.ib_entryA (OP.mkFP FR fc) v C RNG FP eq_refl M1 R1 ist' win in_null bytes ic oc
                H2 H8 H9 H10 H18 H20 H22 H25 H26 H3 H4 NULL eq_refl eq_refl eq_refl SO CM)
      as (R3 & M3 & MS3 & IBM3 & HH3 & HV3 & CL3 & R3_1 & AG3 & G3).
    pose proof GA as (sblk & Eb & ES & EN).
    unfold A_hookStmt.HOOK_HDR_A in ES. unfold ZB.ISTATE_SIZE_A in EN. change AddrAS.osz_inflate_state with 7176 in EN.
    assert (ISk : In (ArmStmtSA.to_ablock sblk) LBk)
      by (apply HLB; apply (LBin (is_self_blk ist)); [left; reflexivity | exact Eb]).
    pose proof PVH as (bz & Hbz & Z1 & Z2). pose proof CPH as (bc & Hbc & Cb1 & Cb2).
    pose proof WB as (bw & IW & Wb1 & Wb2).
    assert (IWk : In (ArmStmtSA.to_ablock bw) LBk) by (apply HLB; exact IW).
    assert (HQ : ATOP + 4096 + 16384 <= IC.fa_of SP)
      by (pose proof (IC.fa_of_bounds SP) as (Fa1 & Fa2); unfold IC.IB_SAVE, ZB.IB_STACK_A in *; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA2.hpa_entry AI L RNG ms LBk v M1 M3 (ArmStmtSA.to_ablock sblk) bz C eq_refl HQ ISk
                  ltac:(cbn; lia) ltac:(cbn; lia) Hbz Z1 Z2 ITB FLC AG3 G3) as HP3.
    assert (HCL : Forall (fun iv => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_range CI
                                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA1.FKBo 0 (IC.bc_NF v) :: LBk) (ATOP + 4096) (fst iv) (snd iv - fst iv))
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA.IbA_TabBra.ib_mf_ivls v)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA2.hcl_of AI v LBk (ArmStmtSA.to_ablock sblk) bz bc (ArmStmtSA.to_ablock bw) C eq_refl HQ ISk
               ltac:(cbn; lia) ltac:(cbn; lia) Hbz Z1 Z2 Hbc Cb1 Cb2 IWk);
        cbn [ArmStmtSA.to_ablock OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]; try change (IC.bc_W v) with w; try change (IC.bc_WN v) with 32768;
        unfold ArmStmtSA.ab3_addr, ArmStmtSA.ab3_size, ZB.WIN_A in Wb1, Wb2; lia. }
    set (HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA1.HPA AI L RNG ms LBk v M3).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA1.HPA_mf AI L RNG ms LBk v M3 ltac:(cbn; lia) eq_refl C FFA FKA HCL) as HPmf.
    set (b0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel.InfBackStart.ib_start ist' win in_null bytes ic oc).
    assert (HI3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbLoopA.head_inv v HP b0 nin R3 M3).
    { split; [exact IBM3|]. split; [exact HP3|]. split; [exact HH3|]. split; [exact HV3|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel.InfBackStart.start_finv ist' win in_null bytes ic oc SO)|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel.InfBackStart.start_xinv ist' win in_null bytes ic oc SO) | exact CL3]. }
    destruct (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbLoopA.disp_step (OP.mkFP FR fc) v C RNG FP HP b0 nin R3 M3 HI3) as (R4 & M4 & MS4 & MF4 & AI4).
    assert (CST : ItRec6a.itb_cst L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA1.FKBo 0 (IC.bc_NF v) :: LBk) (IC.bc_CSP v) (IC.bc_S v) (getr (IC.bc_R0 v) 4)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA2.cst_of L v LBk (ArmStmtSA.to_ablock sblk) C eq_refl TP HQ STOP); cbn; try lia.
      - intros b [<- | Hb]; [exact ABK | exact (proj1 (HBL b Hb))].
      - exact FKA.
      - exact ISk.
      - exact (proj2 (proj2 (HBB _ ISk))).
      - unfold ZB.ISTATE_SIZE_A in SFK. change AddrAS.osz_inflate_state with 7176 in SFK. exact SFK. }
    assert (LIVE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA.IbA_TabBra.ib_liveA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA1.FKBo 0 (IC.bc_NF v) :: LBk))
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbFkA.ib_liveA_of v LBk FK (fun b Hb => in_or_app _ _ _ (or_intror Hb)) FZP FCP).
    assert (NFK' : 0 < zlength bytes -> nin + zlength bytes <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
                   \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
                      + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ <= nin).
    { intros H. destruct (Bool.bool_dec in_null true) as [E|E].
      - rewrite (NB E) in H. unfold zlength in H. cbn in H. clear - H. lia.
      - exact (NFK (Bool.not_true_is_false _ E) H). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbFkA.ib_fkapart_of v L C eq_refl HQ FKA AF1 AF2 SFK WFK IFK NFK') as FKAP. clear NFK'.
    pose proof (TABS (OP.mkFP FR fc) v RNG L ms LBk M3 C FP eq_refl eq_refl CST RFK FKAP LIVE ltac:(cbn; lia) FKA HCL) as TAB.
    set (inn := zlength bytes + (if fst ic then 0 else zlength (snd ic))).
    assert (INN0 : 0 <= inn) by (unfold inn; destruct (fst ic); lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel.InfBackStart.start_mu ist' win in_null bytes ic oc SO) as Hmu. fold b0 inn in Hmu.
    destruct (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbLoopA.ib_loopA (OP.mkFP FR fc) v C RNG FP eq_refl (AMEMCPY _) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel.InfBackXArms2.back_step_xinv HP HPmf
                (FrameA.fake_out L) TAB (Z.to_nat (16 * inn + 2)) (16 * (inn + 16)) b0 nin R4 M4 AI4
                ltac:(rewrite Hmu; lia) ltac:(lia))
      as (R5 & M5 & bp & b' & I1 & p' & MS5 & MF5 & HP5 & EL & Fbp & Xbp & EBp & IBM5 & HFL5 & HVL5 & CL5 & R5_19 & R5_24).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel.InfBackXArms2.back_step_oinv bp b' Fbp Xbp EBp) as OI.
    destruct (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbLeaveA2.lv_full (OP.mkFP FR fc) v C RNG FP eq_refl eq_refl b' p' I1 R5 M5 IBM5 (IC.IBFIX_L _ _ HFL5) HVL5
                CL5 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HFL5))))))) R5_19 R5_24 OI)
      as (R6 & M6 & MS6 & R6_19 & FR6 & R6_2 & CZ0 & CZ8 & C16 & C24 & C32 & C40 & EBI & EWS & AG6 & G6).
    pose proof (IC.fa_of_bounds SP) as (Fa1 & Fa2). unfold IC.IB_SAVE in Fa1.
    pose proof HP5 as (ITB5 & FLC5 & HK5). pose proof ITB5 as [HA5 _ _ _ _ _].
    pose proof IBM5 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr5 Msh5 MmF5 MmN5 MmZ5 MmS5 MmW5 MmC5 MmCs5 _ Mrt5 Minv5 _].
    destruct Mfr5 as (SV5 & FS5).
    destruct HFL5 as (F2_5 & F8_5 & F9_5 & F23_5 & F24_5 & F3_5 & F4_5 & F22_5).
    pose proof (IC.bx_d_ZC v C) as DZC'. pose proof (IC.bx_d_fN v C) as DfN.
    pose proof (IC.bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (IC.bx_d_sC v C) as DsC. pose proof (IC.bx_d_sZ v C) as DsZ.
    pose proof (IC.bx_NF v C) as (CNF1 & CNF2 & CNF3).
    unfold v in AG6, CZ0, CZ8, C16, C24, C32, C40, SV5, FS5, MmN5, F2_5, F8_5, F9_5, F23_5, F24_5, F3_5, F4_5, R6_19,
      DZC', DfN, Am_C, Am_F, Am_N, Am_Z, Am_S, Am_P, Am_W, DsC, DsZ, CNF1, CNF2, CNF3, FLC5.
    cbn [IC.bc_sp IC.bc_R0 IC.bc_ZP IC.bc_S IC.bc_CP IC.bc_W IC.bc_WN IC.bc_NF IC.bc_CSP] in AG6, CZ0, CZ8, C16, C24, C32,
      C40, SV5, FS5, MmN5, F2_5, F8_5, F9_5, F23_5, F24_5, F3_5, F4_5, DZC', DfN, Am_C, Am_F, Am_N, Am_Z, Am_S, Am_P,
      Am_W, DsC, DsZ, CNF1, CNF2, CNF3, FLC5.
    unfold v in MmF5, MmZ5, MmS5, MmW5, MmC5, MmCs5, Msh5, HK5.
    cbn [IC.bc_sp IC.bc_R0 IC.bc_ZP IC.bc_S IC.bc_CP IC.bc_W IC.bc_WN IC.bc_NF IC.bc_CSP] in MmF5, MmZ5, MmS5, MmW5, MmC5,
      MmCs5, Msh5.
    set (FA := IC.fa_of SP) in *.
    unfold IC.IB_NFR, IC.IB_SAVE in *.
    hide_t.
    assert (HA6 : AHEAPa L RNG ms (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA1.FKBo 0 F :: LBk) M6).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI L RNG ms _ M5 M6
               [(FA - 16, FA); (cp + 16, cp + 36); (cp + 40, cp + 48); (pv, pv + 12)] HA5).
      - intros x Hx. cbn [outside] in Hx. apply AG6; lia.
      - exact (ShadowKitA.wmono_grow _ M5 M6 G6).
      - apply Forall_forall. intros iv Hiv. cbn [In] in Hiv.
        destruct Hiv as [<- | [<- | [<- | [<- | []]]]]; cbn [fst snd].
        + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA2.ac_app; lia.
        + apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA2.ac_blk AI _ _ bc); [right; exact Hbc | lia | unfold ZB.IBC_SIZE_A in Cb2; lia].
        + apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA2.ac_blk AI _ _ bc); [right; exact Hbc | lia | unfold ZB.IBC_SIZE_A in Cb2; lia].
        + apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbTopA2.ac_blk AI _ _ bz); [right; exact Hbz | lia | unfold ZB.ZSTRM_SIZE_BA in Z2; lia]. }
    destruct (FFA L RNG ms _ M6 0 F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 0) HA6 (or_introl eq_refl))
      as (FLrw & FLrng & FLablk & FLtop & FLdis & FLci & FLbnd & FLF1 & FLF2).
    set (FL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fflag L 0 F) in *.
    assert (Ei : AddrAS.img_hi = (addr! AddrAS.img_hi)) by reflexivity.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in AF1.
    assert (FB : (addr! AddrAS.img_hi) <= F /\ F + 64 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in FIN2. lia. }
    assert (FLb : (addr! AddrAS.img_hi) <= FL /\ FL + 1 <= ATOP) by lia.
    assert (DfC : cp + 48 <= FA \/ SP <= cp).
    { pose proof (IbEntA2.iv_apart cp 48 FA (SP - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (DsC x Hx))); lia))). lia. }
    assert (DfZ : pv + 112 <= FA \/ SP <= pv).
    { pose proof (IbEntA2.iv_apart pv 112 FA (SP - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (DsZ x Hx))); lia))). lia. }
    assert (DCN : cp + 48 <= F \/ F + 64 <= cp).
    { pose proof (IbEntA2.iv_apart cp 48 F 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (DsC x Hx))); lia))). lia. }
    assert (DZN : pv + 112 <= F \/ F + 64 <= pv).
    { pose proof (IbEntA2.iv_apart pv 112 F 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (DsZ x Hx))); lia))). lia. }
    hide_t.
    assert (AG6' : MemRel.agree_out [(FA - 16, 16); (cp + 16, 20); (cp + 40, 8); (pv, 12)] M5 M6).
    { intros x Hx. cbn [MemRel.in_franges] in Hx. apply AG6; lia. }
    assert (TR6 : forall a n vv, MemRel.cell s6a_segs M5 a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
              (a + Z.of_nat n <= FA - 16 \/ FA <= a) -> (a + Z.of_nat n <= cp + 16 \/ cp + 48 <= a) ->
              (a + Z.of_nat n <= pv \/ pv + 12 <= a) -> MemRel.cell s6a_segs M6 a n vv).
    { intros a n vv X K0 K1 D1 D2 D3. eapply MemRel.cell_agree_out; [exact AG6' | | exact K0 | exact K1 | exact X].
      intros x Hx Hin. cbn [MemRel.in_franges] in Hin. first [ (clear - Hx Hin D1 D2 D3; lia) | lia ]. }
    pose proof (FS5 104 _ ltac:(cbn; repeat first [ (left; reflexivity) | right ])) as C104. pose proof (FS5 96 _ ltac:(cbn; repeat first [ (left; reflexivity) | right ])) as C96.
    pose proof (FS5 112 _ ltac:(cbn; repeat first [ (left; reflexivity) | right ])) as C112.
    assert (TRf : forall o vv, MemRel.cell s6a_segs M5 (FA + o) 8 vv -> 0 <= o -> o + 8 <= 472 ->
              MemRel.cell s6a_segs M6 (FA + o) 8 vv)
      by (intros o vv X K0 K1; apply TR6;
          [ exact X | first [ (clear - K0 HQ ALo; lia) | lia ] | first [ (clear - K1 Fa1 SP47; lia) | lia ]
          | first [ (clear - K0; right; lia) | tlia ]
          | first [ (unfold hidt in DfC; clear - K0 K1 DfC Fa1; lia) | tlia ]
          | first [ (unfold hidt in DfZ; clear - K0 K1 DfZ Fa1; lia) | tlia ] ]).
    apply TRf in C104; [| lia | lia]. apply TRf in C96; [| lia | lia]. apply TRf in C112; [| lia | lia].
    assert (TRs : forall o vv, MemRel.cell s6a_segs M5 (SP - 576 + o) 8 vv -> 472 <= o -> o + 8 <= 576 ->
              MemRel.cell s6a_segs M6 (SP - (576 - o)) 8 vv).
    { intros o vv X K0 K1. replace (SP - (576 - o)) with (SP - 576 + o) by lia.
      apply TR6;
        [ exact X | first [ (clear - K0 Fa1 HQ ALo; lia) | lia ] | first [ (clear - K1 SP47; lia) | lia ]
        | first [ (clear - K0 Fa1; right; lia) | tlia ]
        | first [ (unfold hidt in DfC; clear - K0 K1 DfC Fa1; lia) | tlia ]
        | first [ (unfold hidt in DfZ; clear - K0 K1 DfZ Fa1; lia) | tlia ] ]. }
    pose proof (TRs 568 _ (SV5 1 568 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S1.
    pose proof (TRs 560 _ (SV5 8 560 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S8.
    pose proof (TRs 552 _ (SV5 9 552 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S9.
    pose proof (TRs 544 _ (SV5 18 544 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S18.
    pose proof (TRs 536 _ (SV5 19 536 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S19.
    pose proof (TRs 528 _ (SV5 20 528 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S20.
    pose proof (TRs 520 _ (SV5 21 520 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S21.
    pose proof (TRs 512 _ (SV5 22 512 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S22.
    pose proof (TRs 504 _ (SV5 23 504 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S23.
    pose proof (TRs 496 _ (SV5 24 496 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S24.
    pose proof (TRs 488 _ (SV5 25 488 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S25.
    pose proof (TRs 480 _ (SV5 26 480 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S26.
    pose proof (TRs 472 _ (SV5 27 472 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) ltac:(lia) ltac:(lia)) as S27.
    change (576 - 568) with 8 in S1. change (576 - 560) with 16 in S8. change (576 - 552) with 24 in S9.
    change (576 - 544) with 32 in S18. change (576 - 536) with 40 in S19. change (576 - 528) with 48 in S20.
    change (576 - 520) with 56 in S21. change (576 - 512) with 64 in S22. change (576 - 504) with 72 in S23.
    change (576 - 496) with 80 in S24. change (576 - 488) with 88 in S25. change (576 - 480) with 96 in S26.
    change (576 - 472) with 104 in S27.
    assert (CF6 : MemRel.cell s6a_segs M6 (F + 56) 8 FL).
    { apply TR6; [exact FLC5 | lia | lia | | |]; tlia. }
    pose proof CM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                      & MSN1 & _).
    assert (G16 : forall x : word, M1 x <> None -> M6 x <> None).
    { intros x Hx. apply G6, (proj1 MF5), (proj1 MF4), G3, Hx. }
    set (rcode := ir_ret (w_r (InfBack.b_w (InfBack.back_leave OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b')))) in *.
    assert (E9 : OP.getr R6 9 = SymEx2Expr.zw FA) by (rewrite FR6 by reflexivity; exact F9_5).
    assert (E8 : OP.getr R6 8 = SymEx2Expr.zw SP) by (rewrite FR6 by reflexivity; exact F8_5).
    assert (E19 : OP.getr R6 19 = SymEx2Expr.zw (rcode mod 2 ^ 64)) by (rewrite SymEx2Expr.zw_mod; exact R6_19).
    assert (WN6 : forall x : word, F <= bv_unsigned x < F + 8 -> M6 x <> None)
      by (intros x Hx; apply G6, MmN5; lia).
    assert (WSN6 : forall x : word, shadow_of F <= bv_unsigned x < shadow_of F + 8 -> M6 x <> None).
    { intros x Hx. apply G16, MSN1. exact Hx. }
    assert (WFL6 : forall x : word, bv_unsigned x = FL -> M6 x <> None).
    { intros x Hx. apply (IbE3aA.mapped_of_wr_atA M6 FL 1 (proj2 FLrw) ltac:(right; lia)). lia. }
    assert (Rns : rng RNG (F / 2 ^ 3 + 2147450880) 8).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA.IbFp6a.fp_sh v RNG FP F IC.IB_NFR ltac:(left; cbn; tauto)) as X.
      rewrite ShadowSym.shadow_of_div in X. unfold IC.IB_NFR, nshz in X.
      rewrite !Z.shiftr_div_pow2 in X by lia. change (2 ^ 3) with 8 in X.
      replace (Z.of_nat (Z.to_nat ((F + 64 - 1) / 8 - F / 8 + 1))) with 8 in X
        by (clear - F64 FB; Z.div_mod_to_equations; lia).
      exact X. }
    assert (AmL : amem_rng FL 1).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in FLablk.
      unfold amem_rng, SHB, HIGHMEM_LO. lia. }
    assert (DNL : FL + 1 <= F \/ F + 64 <= FL).
    { pose proof (FLdis _ (or_introl eq_refl)) as X. cbn in X. exact X. }
    destruct (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbEpiA.ib_epi (OP.mkFP FR fc) RNG M6 R6 SP F FL (rcode mod 2 ^ 64)
                (bv_unsigned ra) (bv_unsigned s0) (bv_unsigned s1) (bv_unsigned s2) (bv_unsigned s3) (bv_unsigned s4)
                (bv_unsigned s5) (bv_unsigned s6) (bv_unsigned s7) (bv_unsigned s8) (bv_unsigned s9) (bv_unsigned s10)
                (bv_unsigned s11) E9 E8 E19 ltac:(first [ (clear - HQ Fa1 ALo SP47; lia) | lia ]) SP16
                ltac:(first [ (clear - FB; lia) | lia ]) ltac:(first [ (clear - FB AHi; lia) | lia ])
                ltac:(clear - F64; Z.div_mod_to_equations; lia) ltac:(first [ (clear - FLb AHi; lia) | lia ])
                ltac:(apply Z.mod_pos_bound; first [ reflexivity | lia ])
                (OP.u64_range ra) RA2 (OP.u64_range s0) (OP.u64_range s1)
                (OP.u64_range s2) (OP.u64_range s3) (OP.u64_range s4) (OP.u64_range s5)
                (OP.u64_range s6) (OP.u64_range s7) (OP.u64_range s8) (OP.u64_range s9)
                (OP.u64_range s10) (OP.u64_range s11)
                C104 C96 C112 CF6 S1 S8 S9 S18 S19 S20 S21 S22 S23 S24 S25 S26 S27
                ltac:(left; first [ (clear - FB HQ; lia) | (clear - FB HQ; subst FA; lia) | lia ])
                ltac:(left; first [ (clear - FLb HQ; lia) | (clear - FLb HQ; subst FA; lia) | lia ]) DNL Am_F Am_N AmL WN6 WSN6 WFL6
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA.IbFp6a.fp_obj v RNG FP FA (SP - FA) ltac:(cbn; repeat first [ (left; reflexivity) | right ]))
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA.IbFp6a.fp_obj v RNG FP F 64 ltac:(cbn; repeat first [ (left; reflexivity) | right ])) Rns FLrng)
      as (R7 & M7 & MS7 & R7_10 & R7_2 & R7_1 & R7_8 & R7_9 & R7_18 & R7_19 & R7_20 & R7_21 & R7_22 & R7_23 & R7_24
          & R7_25 & R7_26 & R7_27 & FR7 & AG7 & CFL7 & G7).
    pose proof (mstepsF_trans _ _ _ _ _ MS3 (mstepsF_trans _ _ _ _ _ MS4 (mstepsF_trans _ _ _ _ _ MS5
                  (mstepsF_trans _ _ _ _ _ MS6 MS7)))) as RUN.
    exists (MS R7 FR (SymEx2Expr.zw (bv_unsigned ra)) fc None M7 (seg_rom psegsAS)). split; [exact RUN|].
    pose proof (RF.msteps_rfull s6a_segs _ _ (mstepsF_msteps s6a_segs RNG _ _ RUN) RF1) as RF7.
    cbn [ms_regs OP.mkst MS] in RF7.
    destruct RF7 as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18
                     & x19 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & E7).
    assert (X3 : OP.getr R7 3 = gp).
    { rewrite FR7 by reflexivity. rewrite FR6 by reflexivity. rewrite F3_5. reflexivity. }
    assert (X4 : OP.getr R7 4 = tp).
    { rewrite FR7 by reflexivity. rewrite FR6 by reflexivity. rewrite F4_5. reflexivity. }
    clear FR7 FR6.
    subst R7.
    destruct (BridgeKit.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                x24 x25 x26 x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & _ & _ & _ & g8 & g9 & g10 & _ & _ & _ & _ & _ & _ & _ & g18 & g19 & g20 & g21 & g22 & g23
          & g24 & g25 & g26 & g27 & _).
    rewrite g1 in R7_1. rewrite g2 in R7_2. rewrite g3 in X3. rewrite g4 in X4. rewrite g8 in R7_8.
    rewrite g9 in R7_9. rewrite g10 in R7_10. rewrite g18 in R7_18. rewrite g19 in R7_19. rewrite g20 in R7_20.
    rewrite g21 in R7_21. rewrite g22 in R7_22. rewrite g23 in R7_23. rewrite g24 in R7_24. rewrite g25 in R7_25.
    rewrite g26 in R7_26. rewrite g27 in R7_27.
    rewrite SymEx2Expr.zw_u in R7_1, R7_8, R7_9, R7_18, R7_19, R7_20, R7_21, R7_22, R7_23, R7_24, R7_25, R7_26, R7_27.
    assert (X2 : x2 = sp) by (rewrite R7_2; unfold SP; apply SymEx2Expr.zw_u). clear R7_2.
    rewrite SymEx2Expr.zw_mod in R7_10.
    subst x1 x2 x3 x4 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
    clear g1 g2 g3 g4 g8 g9 g10 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27.
    assert (ERES : InfBack.ibr_rc (InfBack.inflateBack_m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out ist win in_null bytes ic oc
                                     (ZB.ib_in_nA bytes ic)) = rcode
                   /\ InfBack.ibr_win (InfBack.inflateBack_m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out ist win in_null bytes ic oc
                                         (ZB.ib_in_nA bytes ic)) = is_window (w_s (InfBack.b_w b'))
                   /\ InfBack.ibr_ins (InfBack.inflateBack_m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out ist win in_null bytes ic oc
                                         (ZB.ib_in_nA bytes ic)) = InfBack.b_i b'
                   /\ InfBack.ibr_outs (InfBack.inflateBack_m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out ist win in_null bytes ic oc
                                          (ZB.ib_in_nA bytes ic)) = InfBack.b_o (InfBack.back_leave OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b')).
    { pose proof (InfBackArrs6.inflateBack_m_arrays_free OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out ist Lr Wr Cr win in_null bytes
                    ic oc (ZB.ib_in_nA bytes ic) BL1 BL2 BL3 EL1 EL2 EL3) as (A1 & A2 & A3 & A4).
      change (iset_codes (iset_work (iset_lens ist Lr) Wr) Cr) with ist' in A1, A2, A3, A4.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel.InfBackStart.inflateBack_m_start in A1, A2, A3, A4. cbv zeta in A1, A2, A3, A4.
      change (ZB.ib_in_nA bytes ic) with inn in A1, A2, A3, A4. fold b0 in A1, A2, A3, A4. rewrite EL in A1, A2, A3, A4.
      cbn [InfBack.ibr_rc InfBack.ibr_win InfBack.ibr_ins InfBack.ibr_outs] in A1, A2, A3, A4.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostKitA.back_leave_keepA b') as (KW & KI).
      rewrite KW in A2. rewrite KI in A3.
      split; [rewrite <- A1; reflexivity|]. split; [rewrite <- A2; reflexivity|].
      split; [rewrite <- A3; reflexivity | rewrite <- A4; reflexivity]. }
    destruct ERES as (ERc & ERw & ERi & ERo).
    unfold ZB.ib_postA. rewrite ERc, ERw, ERi, ERo.
    assert (WM7 : forall x : word, m x <> None -> M7 x <> None).
    { intros x Hx. apply G7, G6, (proj1 MF5), (proj1 MF4), G3, G1, Hx. }
    assert (WMo : Frame.wmono psegsAS m M7) by exact (ShadowKitA.wmono_grow _ m M7 WM7).
    assert (AG7' : MemRel.agree_out [(F, 8); (shadow_of F, 8); (FL, 1)] M6 M7).
    { intros x Hx. cbn [MemRel.in_franges] in Hx. apply AG7; clear - Hx; lia. }
    assert (LY : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostA.ib_lay L SP FA F FL S pv cp w)
      by exact (conj Fa1 (conj Fa2 (conj SP16 (conj SP47 (conj HQ (conj FKA (conj AF1 (conj AF2 (conj ABK (conj FIN1
                  (conj FIN2 (conj F64 (conj FLablk (conj FLbnd (conj Am_S (conj Am_Z (conj Am_P Am_W))))))))))))))))).
    assert (BOK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostA.blk_ok LBk F FL).
    { intros b Hb. pose proof (HBL b Hb) as (X1 & X2 & X3 & X4).
      exact (conj X1 (conj X2 (conj X3 (conj X4 (FLdis b (or_intror Hb)))))). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostA.ka_chain L m M1 M3 M4 M5 M6 M7 SP FA F FL S pv cp w AG1 AG3 (proj2 MF4) (proj2 MF5) AG6' AG7'
                  LY) as KA.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostA.kb_chain LBk L m M1 M3 M5 M6 M7 SP FA F FL S pv cp w FKK1 AG3 HK5 AG6' AG7' BOK LY) as KB.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostA.post_strm_ex LBk m M7 S pv cp w nin (zlength bytes) j1 j2 ZS KB WMo PVH (IC.bx_d_ZS v C) DZC DZW
                PVA PVI) as (j1' & j2' & ZST).
    exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, M7, j1', j2'.
    split; [rewrite (BridgeKit.ret_pc_of_even ra RA2), SymEx2Expr.zw_u; reflexivity|].
    split; [exact FRM|].
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostA.post_out b' OI) as (ORc & ORng & OLen & OWb).
    split; [exact ORc|].
    split.
    {
      apply (FREL L RNG ms LBk M6 M7 0 F HA6).
      - intros x Hx. cbn [MemRel.in_franges] in Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize in Hx.
        change (2 ^ (6 + 0)) with 64 in Hx. change (64 / 8) with 8 in Hx. apply AG7; first [ (clear - Hx; lia) | (clear - Hx; subst FL; lia) | lia ].
      - exact G7.
      - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostKitA.cell1_own M7 FL 0 CFL7 ltac:(lia)). }
    assert (MI6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs M6).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA.IbRt6a.mem_inv_agree _ M5 M6 AG6'); [| exact Minv5].
      intros x Hx. cbn [MemRel.in_franges] in Hx. unfold IC.IB_CSTK in MmCs5.
      destruct Hx as [H|[H|[H|[H|[]]]]]; [apply MmCs5 | apply MmC5 | apply MmC5 | apply MmZ5]; lia. }
    split.
    {
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA.IbRt6a.mem_inv_agree _ M6 M7 AG7'); [| exact MI6].
      intros x Hx. cbn [MemRel.in_franges] in Hx.
      destruct Hx as [H|[H|[H|[]]]]; [apply WN6 | apply WSN6 | apply WFL6]; lia. }
    split.
    {
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA.IbRt6a.rt_cellsA_agree _ M6 M7 AG7').
      - intros x Hx Hin. cbn [MemRel.in_franges] in Hin. rewrite ShadowSym.shadow_of_div in Hin. change (2 ^ 3) with 8 in Hin.
        clear - Hx Hin FB FLb Ei. Z.div_mod_to_equations. lia.
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA.IbRt6a.rt_cellsA_agree _ M5 M6 AG6'); [| exact Mrt5].
        intros x Hx Hin. cbn [MemRel.in_franges] in Hin. first [ (clear - Hx Hin PVI CPI HQ ALo; lia) | lia ]. }
    split.
    {
      destruct STK as (St0 & St1 & St2). split; [exact St0|]. split; [exact St1|]. intros a Ha.
      destruct (St2 a Ha) as (_ & bb & Hb). rewrite ref_mrd_overlay in Hb by (first [ (rewrite wa_unsigned by (clear - Ha AL ALo SP47; lia); right; clear - Ha AL ALo; lia) | (rewrite wa_unsigned by lia; lia) ]).
      assert (NN : M7 (wa a) <> None) by (apply WM7; rewrite Hb; discriminate).
      split.
      - unfold wview. destruct (M7 (wa a)) eqn:E; [discriminate | contradiction].
      - rewrite ref_mrd_overlay by (first [ (rewrite wa_unsigned by (clear - Ha AL ALo SP47; lia); right; clear - Ha AL ALo; lia) | (rewrite wa_unsigned by lia; lia) ]).
        destruct (M7 (wa a)) as [b''|] eqn:E; [eauto | contradiction]. }
    pose proof Msh5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZC5).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostA.shz_mid L M5 M6 M7 SP FA F FL S pv cp w ZC5 AG6' AG7' LY) as Z7m.
    assert (Z7 : stk_shz0 psegsAS M7 SP ZB.IB_STACK_A) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostA.post_stk L m M7 SP FA F FL S pv cp w KA SZ Z7m LY).
    split; [exact Z7|].
    split.
    { assert (HCI : forall iv, In iv CI -> 0 <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI)
        by (intros iv Hiv; exact (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv)
                                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv))).
      assert (SFB : forall a, S <= a < S + 7176 -> LibRepA.fp_blksA BM (LibRepA.inf_blksA ist) a).
      { intros a Ha. exists (is_self_blk ist), sblk. split; [left; reflexivity|]. split; [exact Eb|].
        unfold ArmStmtSA.ab3_addr, ArmStmtSA.ab3_size. clear - Ha ES EN. lia. }
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostA.post_frame CI L LBk m M7 BM ist SP FA F FL S pv cp w KA KB WMo SZ Z7 HCI BOK SFB LY). }
    split; [exact ZST|].
    pose proof IBM5 as [_ _ _ _ _ _ Mwin5 _ _ _ _ Mctx5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Mctx5 as (CI0 & CI8 & CI12 & _).
    split.
    { assert (WH : ZB.in_heap_listA LBk w 32768).
      { exists (ArmStmtSA.to_ablock bw). split; [exact IWk|].
        cbn [ArmStmtSA.to_ablock OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size].
        unfold ArmStmtSA.ab3_addr, ArmStmtSA.ab3_size, ZB.WIN_A in Wb1, Wb2. clear - Wb1 Wb2. lia. }
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostA.post_win LBk L M5 M6 M7 (is_window (w_s (InfBack.b_w b'))) SP FA F FL S pv cp w Mwin5 AG6' AG7' WH
               BOK LY DZW DCW).
      exact (Frame.wr_at_transport psegsAS m M7 w _ (proj2 WC) WMo). }
    split.
    { unfold ZB.ibctx_cellsA.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA.IbPostA.post_ctx LBk L m M5 M6 M7 SP FA F FL S pv cp w inp ic oc pad _ _ _ _ _ _ CC CI0 CI8 CI12
               C16 C24 C32 C40 AG6' AG7' KB WMo CPH BOK LY (IC.bx_d_SC v C) DZC DCW). }
    split; [exact ORng|].
    split; [exact OLen | exact OWb].
  Qed.
End TopA.
