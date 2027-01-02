(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU ASpKitSSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_run_ctx SAU_VOP_checks SAU_VOP_note_budget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module PFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.
Module PLNm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Module KFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u32_specA_r2 dsl_u8_specA_r2_proof dsl_u32_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitBSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ObjectOperandsAU SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerFrameAU ObjectSerializeWalkAU.
Section ObjSerReady.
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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  #[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
  #[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).

  #[local] Abbreviation MINV := (MemInvA librep hp AI).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Hypothesis HVNOTE : VOP_note_callerSAU librep hp AI.

Import MState Arr USpTac FpKitA.
Local Open Scope Z_scope.
Local Lemma obj_slot_rel_check : forall (F : actxA) (d : DS) c slot,
  vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> 0 <= slot < 16 ->
  let e := nthN (Z.to_N slot) (d_h d) h_empty in
  exists ptr n, nth_error (mv_h c) (Z.to_nat slot) = Some (h_kind e,ptr,n) /\
    hp (h_p e) ptr /\ 0 <= ptr < 2^64 /\ n = h_n e /\ 0 <= h_kind e <= 64.
Proof.
  intros F d c slot REL WF IR e.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat slot)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
  pose proof (ASpKitTDSAU.hs_rel_nth_errorA hp _ _ _ _ _ _ HS E) as HR.
  unfold e. rewrite KFm.nthN_nth, ASpKitTDSAU.Z_nat_NA by lia.
  destruct HR as (EK & EP & PB & EN). subst kd.
  assert (INS : In (nth (Z.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
  pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ INS) as [KR _].
  exists p,n. repeat split; try assumption; lia.
Qed.

  Lemma obj_ser_readySAU :
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (s : trslotsSAU) (sv : svregsSAU)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
      dconstSAU K d -> dinv d -> aroomSAU d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = 6 ->
      x10 = wz (SAU_V_ENTRY 6) -> x11 = wz SAU_VOP_TABLE -> x12 = wz 6 ->
      14 <= d_fe d - d_pc d -> znth (d_prog d) (d_pc d) < 16 ->
      h_kind (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty) <> 0 ->
      DslRunD.kind_matches_u (h_kind (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty)) (znth (d_prog d) (d_pc d+1)) = true ->
      ExecF.evtF psegsAUS RNG (fun call => exists (c : vmc) (mn : mem) (ptr n : Z),
        vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d /\
        nth_error (mv_h c) (Z.to_nat (znth (d_prog d) (d_pc d))) = Some (h_kind (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty), ptr, n) /\
        hp (h_p (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty)) ptr /\ 0 <= ptr < 2^64 /\
        n = h_n (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty) /\
        presFA AI F (winFSAU F SPE) m mn /\
        (let p := mv_pc c in let payload := to_bytes (d_prog d) in
         let slot := USpTac.zbyte_at payload p in
         let kind := USpTac.zbyte_at payload (p+1) in
         let count := U_u32.u32_val (set_pc c (p+2)) payload in
         let low := U_u32.u32_val (set_pc c (p+6)) payload in
         let high := U_u32.u32_val (set_pc c (p+10)) payload in
         let hk := h_kind (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty) in let hn := n in
         exists mr y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31,
        call = MS (mkR (wz SAU_ser_callS.SAU_SER_RA_P2) (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A)
          y5 y6 y7 (wz SPE) (wz (ac_sp F)) (wz hk) (wz ptr) (wz hn) (wz (ac_sp F+SAU_S_OFF))
          y14 y15 y16 y17 (wz (V_A F+192)) (wz 16) (wz kind) (wz SHB) (wz slot)
          (wz (shadow_of (ac_fr F))) (wz high) (wz (V_A F)) (wz 1) (wz (V_A F+576)) y28 y29 y30 y31)
          FR (wz SAU_DSL_SERIALIZE) fc None mr (seg_rom psegsAUS) /\
        rw_cells psegsAUS mr (ac_sp F+8) [C8 (wz count)] /\
        rw_cells psegsAUS mr (ac_sp F+16) [C8 (wz low)] /\
        rw_cells psegsAUS mr (ac_sp F+SAU_S_OFF) (serSAU_cells DslBytes.fnv_basis 0 0) /\
        VAT psegsAUS mr (V_A F) (set_pc c (p+14)) /\
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ac_sp F,ac_sp F+24);(ac_sp F+SAU_S_OFF,ac_sp F+SAU_S_OFF+24)] mn mr /\
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS mn mr /\
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS mr /\
           MemInvAc librep hp AI F RNG (sd_pc d (p + 14)) st mr (set_pc c (p + 14)) /\
           sprivSAU F SPE s sv mr /\ presFA AI F (winFSAU F SPE) mn mr))
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (wz (SAU_V_ENTRY 6)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
      x20 x22 x24 x28 x29 x30 x31 FR fc SP FP (c & MCc) SPR SINV DC DI (NF & ROOM & NC)
      FRM PC SUB X10 X11 X12 AVAIL SlotInRange Live Wrong.
    subst x10 x11 x12. change (SAU_V_ENTRY 6) with SAU_V_OBJ.
    assert (OB : d_out_bytes d + 239 < 2^63) by lia.
    pose proof MCc as MC. apply MemInvAc_iff in MC. destruct MC as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & _ & WF0 & _).
    pose proof (vw_cur _ WF0) as ((OP0 & OPPC) & PCFE & FEPROG).
    assert (PC0 : 0 <= d_pc d) by (exact (Z.le_trans _ _ _ OP0 OPPC)).
    destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MCc ltac:(lia))
      as (CTX & REL0 & WFentry).
    pose proof REL0 as (_ & _ & EPC & _ & EFE & _).
    set (slot := znth (d_prog d) (d_pc d)) in SlotInRange,Live,Wrong.
    set (observed := h_kind (nthN (Z.to_N slot) (d_h d) h_empty)) in Live,Wrong.
    set (want := znth (d_prog d) (d_pc d+1)) in Wrong.
    assert (KB : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c) = slot).
    { rewrite EPC. exact (A_vop_libA.zbyte_at_to_bytesSA (d_prog d) (d_pc d)
                            (vw_prog d WFentry) PC0). }
    assert (KR : 0 <= slot < 256) by (rewrite <- KB; apply USpTac.zbyte_at_range).
    assert (KK : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c+1) = want).
    { rewrite EPC. unfold want. apply A_vop_libA.zbyte_at_to_bytesSA; [exact (vw_prog d WFentry)|lia]. }
    assert (KWant : 0 <= want < 256) by (rewrite <- KK; apply USpTac.zbyte_at_range).
    destruct (obj_slot_rel_check F d c slot REL0 WFentry ltac:(lia)) as (ptr & n & ROW & HPRow & PtrBounds & NRow & HKRange).
    fold observed in ROW, HKRange.
    pose proof CTX as CTXe.
    destruct CTXe as (_ & _ & _ & _ & _ & _ & _ & _ & LENc & CURc & FEc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PPc & _ & _).
    assert (PC0c : 0 <= mv_pc c) by (rewrite EPC; exact PC0).
    assert (AVAILc : 14 <= mv_frame_end c - mv_pc c) by (rewrite EFE, EPC; exact AVAIL).
    assert (PLc : 0 < mv_prog_len c) by lia.
    eapply ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ObjectOperandsAU.obj_fifth_negativeSAU)
        with (K:=K) (d:=d) (st:=st) (m:=m) (c:=c) (s:=s) (sv:=sv);
        first [eassumption | exact AVAILc]. }
    cbv beta zeta.
    intros ret (READY & FIFTH & _).
    destruct FIFTH as (mn & y1 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31
                       & -> & (cs & CSC & CSN & CS16)).
    cbn [ms_mem] in READY.
    destruct READY as (MCn & SPRn & PRn & MUn & WMn).
    destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG (sd_pc d (mv_pc c + 14)) st mn (set_pc c (mv_pc c + 14))
                SP FP MCn ltac:(change (0 < zlength (d_prog d)); lia)) as (CTXn & _ & _).
    destruct CTXn as (_ & _ & _ & VATn & _ & MIn & _ & ROn & _ & _ & _ & PSZn & _ & _ & _ & _ & _ & VZn & _ & _ & SBn & _ & _ & _).
    pose proof MCn as MCn2. apply MemInvAc_iff in MCn2. destruct MCn2 as (LAn & LBLn & errvn & MOn).
    pose proof MOn as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STKn & _).
    assert (SHn : shz psegsAUS mn (mv_prog c) (mv_prog_len c)).
    { apply shz0_shz; [lia|lia|exact PSZn]. }
    assert (InSlotW : 0 <= USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c) < 16) by (rewrite KB; lia).
    assert (ROWW : nth_error (mv_h c) (Z.to_nat (USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c))) = Some (observed,ptr,n))
      by (rewrite KB; exact ROW).
    assert (RightW : DslRunD.kind_matches_u observed (USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c+1)) = true)
      by (rewrite KK; exact Wrong).
    eapply ExecF.evtF_cut.
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ObjectSerializeWalkAU.obj_ser_entry_from_fifthSAU F K SPE RNG c (to_bytes (d_prog d)) m mn s sv FR fc
               y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 cs
               SP FP CTX SPRn SINV PC0c AVAILc VATn ROn SBn VZn SHn MIn STKn CSC CSN CS16
               observed ptr n InSlotW ROWW Live RightW). }
    intros call (mr & z5 & z6 & z7 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & -> & C8c & C16c & SRECc & VATr & MUr & WMr & MIr).
    assert (KEEP : MemInvAc librep hp AI F RNG (sd_pc d (mv_pc c + 14)) st mr (set_pc c (mv_pc c + 14))
                   /\ sprivSAU F SPE s sv mr /\ presFA AI F (winFSAU F SPE) mn mr).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SerializerFrameAU.ser_entry_keepSAU) with (K:=K) (m:=mn); eassumption. }
    destruct KEEP as (MCr & SPRr & PRr).
    apply ExecF.evtF_done.
    exists c, mn, ptr, n.
    split; [exact REL0|]. split; [exact WFentry|]. split; [exact ROW|]. split; [exact HPRow|].
    split; [exact PtrBounds|]. split; [exact NRow|]. split; [exact PRn|].
    cbv zeta.
    exists mr, z5, z6, z7, z14, z15, z16, z17, z28, z29, z30, z31.
    split; [reflexivity|]. split; [exact C8c|]. split; [exact C16c|]. split; [exact SRECc|]. split; [exact VATr|].
    split; [exact MUr|]. split; [exact WMr|]. split; [exact MIr|]. split; [exact MCr|]. split; [exact SPRr|exact PRr].
  Qed.
End ObjSerReady.
