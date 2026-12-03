(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import Strings.String.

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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_Vchk_lib SAU_ser_callS SAU_ser_callS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ObjectSerializeEntryAU ObjectModelAU.
Section ObjUnsupported.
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

  Hypothesis serializer : SAU_ser_callS.ser_callSAU_stmt zser_def zser_inf zser_gz zser_fd librep hp AI.

Local Ltac obj_seek target :=
  let rec loop fuel := lazymatch goal with
  | |- ExecF.evtF _ _ _ (MS _ _ ?k _ _ _ _) =>
    tryif unify k (wz target) then idtac else
    lazymatch fuel with
    | S ?n => first [progress rewrite USpTac.sx32_small by lia | let B := fresh in brF_f B | let B := fresh in brF_t B | zstep | StepF.step; zsimp]; loop n
    | O => fail 0 "OBJ SEEK FUEL"
    end end in loop 32%nat.

Local Ltac obj_literal :=
  lazymatch goal with |- ExecF.evtF ?g ?r ?q (MS ?rs ?fr ?pc ?fc ?rv ?m ?rom) =>
    let n := eval vm_compute in (bv_unsigned pc) in
    tryif StepF.is_closed_lits n then
      let resumed := constr:(ExecF.evtF g r q (MS rs fr (wz n) fc rv m rom)) in
      first [change resumed | cut resumed; [let H := fresh in intro H;
        exact (eq_rect (wz n) (fun k : word => ExecF.evtF g r q (MS rs fr k fc rv m rom)) H pc (MState.Z_to_bv_bv_unsigned pc))|idtac]]
    else fail 0 "OBJ OPEN RETURN PC" end.

  Lemma obj_unsupported_fullSAU :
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
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.ser_valSA zser_def zser_inf zser_gz zser_fd (sd_pc d (d_pc d + 14))
        (h_p (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty)) (h_n (nthN (Z.to_N (znth (d_prog d) (d_pc d))) (d_h d) h_empty)) = None ->
      implMDA RNG ((ok <- vop_checkD psa_so set_so_psa TGT 6 ;; if ok then ret tt else chk_fail) d) st
        (vpostSAU librep hp AI F SPE RNG s sv m)
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (wz (SAU_V_ENTRY 6)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
      x20 x22 x24 x28 x29 x30 x31 FR fc SP FP MINVh SPR SINV DC DI ROOMh
      FRM PC SUB X10 X11 X12 AVAIL SlotInRange Live Right Unsup.
    pose proof ROOMh as (NF & ROOM & NC).
    assert (OB : d_out_bytes d + 239 < 2^63) by lia.
    apply A_zallocA.implMDA_prefix.
    eapply ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ObjectSerializeEntryAU.obj_ser_readySAU) with (K:=K) (d:=d) (st:=st) (s:=s) (sv:=sv); eassumption. }
    intros call (c & mn & ptr & n & REL0 & WFentry & ROW & HPRow & PtrBounds & NRow & PRn & CALLP).
    cbv zeta in CALLP.
    destruct CALLP as (mr & z5 & z6 & z7 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & -> & C8c & C16c & SRECc
                       & VATr & MUr & WMr & MIr & MCr & SPRr & PRr).
    pose proof REL0 as (_ & _ & EPC & _ & EFE & _).
    pose proof (vw_cur _ WFentry) as ((OP0 & OPPC) & PCFE & FEPROG).
    assert (PC0 : 0 <= d_pc d) by (exact (Z.le_trans _ _ _ OP0 OPPC)).
    set (slot := znth (d_prog d) (d_pc d)) in *.
    set (observed := h_kind (nthN (Z.to_N slot) (d_h d) h_empty)) in *.
    set (want := znth (d_prog d) (d_pc d+1)) in *.
    assert (KB : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c) = slot).
    { rewrite EPC. exact (A_vop_libA.zbyte_at_to_bytesSA (d_prog d) (d_pc d)
                            (vw_prog d WFentry) PC0). }
    assert (KR : 0 <= slot < 256) by (rewrite <- KB; apply USpTac.zbyte_at_range).
    assert (KK : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c+1) = want).
    { rewrite EPC. unfold want. apply A_vop_libA.zbyte_at_to_bytesSA; [exact (vw_prog d WFentry)|lia]. }
    assert (KWant : 0 <= want < 256) by (rewrite <- KK; apply USpTac.zbyte_at_range).
    rewrite KB, KK.
    rewrite EPC in MCr.
    set (dn := sd_pc d (d_pc d + 14)) in *.
    set (cn := set_pc c (d_pc d + 14)) in *.
    assert (DIn : dinv dn).
    { pose proof DI as Hd. unfold dn.

      destruct Hd as [W ?L ?A ?H00]; destruct W; constructor; [constructor| | | | |]; cbn; try assumption; try lia. }
    assert (InSlot : 0 <= slot < 16) by lia.
    assert (ROWn : nth_error (mv_h cn) (Z.to_nat slot) = Some (observed, ptr, n)) by exact ROW.
    pose proof serializer as SC.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_callSAU_stmt in SC.
    eapply ExecF.evtF_cut.
    { eapply (SC F K SPE RNG dn st mr s sv cn slot observed ptr n);
        first [eassumption | right; reflexivity]. }
    intros back (r & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FRb & fcb & mb
                 & -> & FRMb & MIb & SPRb & PRb & CASE).
    lazymatch type of CASE with context [match ?scrut with _ => _ end] =>
      let SV := fresh "SV" in assert (SV : scrut = None) by exact Unsup; rewrite SV in CASE end.
    subst r.
    destruct MIb as (cb & MCb).
    assert (PRall : presFA AI F (winFSAU F SPE) m mb).
    { eapply presFA_trans; [eapply presFA_trans; [exact PRn|exact PRr]|exact PRb]. }
    obj_literal.
    obj_seek SAU_DSL_VNOTE.
    apply ExecF.evtF_done.
    assert (DCn : dconstSAU K dn) by exact DC.
    assert (OBn : d_out_bytes dn + 239 < 2^63) by exact OB.
    assert (NFn : d_n_fail dn + 2 < 2^63) by (change (d_n_fail d + 2 < 2^63); lia).
  assert (UL : forall v, (List.length (DslBytes.udecZ v) <= 24)%nat).
  { assert (UA : forall f v, (List.length (DslBytes.udigits_aux v f) <= f)%nat).
    { induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux List.length]; [lia|].
      destruct (v =? 0); cbn [List.length]; [lia|]. rewrite length_app. cbn [List.length]. specialize (IH (v / 10)). lia. }
    intro v. unfold DslBytes.udecZ, DslBytes.dec_fuel. destruct (v =? 0); [cbn;lia|apply UA]. }
  set (Qmid := fun (r : bool * DS) st' R' ms' => dconstSAU K (snd r) /\
         SAU_Vchk_lib.chk_midSAU librep hp AI F SPE RNG s sv m r st' R' ms').
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st Qmid).
  2:{ intros v d' st' R' ms' (DC' & MID). eapply SAU_Vchk_lib.chk_finishSAU with (K:=K); eassumption. }
    assert (FB : Forall (fun b => 0 <= b < 256) (d_prog d)) by exact (vw_prog d WFentry).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ObjectModelAU.obj_nonshort_model_check RESV zstepS zkill_def zkill_inf zkill_gz
                  zser_def zser_inf zser_gz zser_fd d st c FB PC0 EPC EFE AVAIL) as MODEL.
    cbv beta zeta in MODEL. fold slot in MODEL. fold observed in MODEL. fold want in MODEL. fold dn in MODEL.
    rewrite (proj2 (Z.leb_gt 16 slot) SlotInRange), (proj2 (Z.eqb_neq observed 0) Live), Right in MODEL.
    cbn [negb] in MODEL. cbv beta iota in MODEL.
    lazymatch type of MODEL with context [match ?scrut with _ => _ end] =>
      let SV := fresh "SV" in assert (SV : scrut = None) by exact Unsup; rewrite SV in MODEL end.
    cbv beta iota in MODEL.
    lazymatch goal with |- implMDA _ _ _ ?Q ?msn =>
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA at 1; rewrite MODEL;
      change (implMDA RNG (DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz
         ((DslBytes.s "expect obj slot="%string ++ DslBytes.udecZ slot) ++ DslBytes.s " kind="%string ++ DslBytes.udecZ want ++ DslBytes.s " unsupported FAIL"%string ++ [10]))
         (fun _ => DslMonad.retD false) dn) st Q msn) end.
    eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ dn st
               (fun r st1 R1 ms1 => Qmid (false,snd r) st1 R1 ms1)).
    - eapply (SAU_Vchk_lib.chk_note_to_midSAU librep hp AI) with (K:=K) (s:=s) (sv:=sv) (m0:=m)
         (c:=cb) (fmt:=PFm.FMT_expect_obj_unsupported) (args:=[PLm.PA_u slot; PLm.PA_u want]) (ok:=false); try eassumption.
      + vm_compute. reflexivity.
      + cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU app].
        split; [split; [lia | rewrite unsigned_lit by lia; apply Z.mod_small; lia]|].
        split; [split; [lia | rewrite unsigned_lit by lia; apply Z.mod_small; lia]|exact I].
      + apply PLNm.line_expect_obj_unsupported; lia.
      + vm_compute; reflexivity.
      + pose proof (UL slot). pose proof (UL want).
        unfold zlength. rewrite !length_app. cbn [List.length DslBytes.s]. lia.
      + change (KFm.bytes_ok ((DslBytes.s "expect obj slot="%string ++ DslBytes.udecZ slot) ++ DslBytes.s " kind="%string ++ DslBytes.udecZ want ++ DslBytes.s " unsupported FAIL"%string ++ [10])).
        repeat first [apply KFm.bytes_ok_app | apply KFm.bytes_ok_s | apply KFm.bytes_ok_udecZ | apply KFm.bytes_ok_sdecZ |
                      apply KFm.bytes_ok_cons; [lia|] | apply KFm.bytes_ok_nil].
      + unfold SAU_Vchk_lib.chk_backSAU; intros Rr fr' fc' mb2 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
        unfold lregsSAU. obj_literal. obj_seek SAU_FAIL_TAIL.
        apply ExecF.evtF_done. do 19 eexists. unfold lregsSAU. reflexivity.
    - intros [] d' st' R' ms' OUT. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. exact OUT.
  Qed.
End ObjUnsupported.
