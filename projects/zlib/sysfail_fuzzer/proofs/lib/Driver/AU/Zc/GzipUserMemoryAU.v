(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInputBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcIentMFA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputEntryMemoryAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInflateStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfWEA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcFkKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiBackStmtA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadObliv InflatePad InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require IbE3aA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require IbStk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflMem6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require MsgA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_En5a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_CallH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation fk_keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0)).

 
Ltac sharM :=
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz in *; rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
  rewrite ?Z2Nat.id in * by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.

 
Lemma in_cellsM : forall (M : mem) inp (inb : list Z) ocap z (pd : list Z),
  length pd = 4%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS M inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes inb) ->
  GzipInputBytes.bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (inp - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_CallH.cpA pd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb ocap z)))).
Proof.
  intros M inp inb ocap z pd PL B1 i Hi.
  assert (EI : ic_input (InflA_CallH.cpA pd (mkZCall inb ocap z))
               = InflatePadObliv.arr_padp pd (InflateInvC.arr_pad4 (arr_of_list inb))) by reflexivity.
  rewrite EI.
  pose proof (IbE3aA.bytes_cells1A M inp inb B1 (i - 4) ltac:(lia)) as C.
    rewrite InflatePadObliv.arr_get_padp by lia. rewrite InflatePad.arr_get_pad4.
    rewrite IbE3aA.e3_arr_get_of_listA by lia.
    replace (inp - 4 + 1 * i) with (inp + 1 * (i - 4)) by lia. exact C.
Qed.
Section MemA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).

   
  Lemma ent_memA : forall (R0 : bvmap 5 word) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB3 : list ablk3) (FK : list ablock)
      (BM : N -> option ablk3) (HA : Z -> option Z) (m m' : mem)
      (SP lo pv S inp outp W ocap flush F : Z) (inb : list Z) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) (sT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (junk : list byte)
      (pd : list Z),
    (forall b blk, BM b = Some blk -> In blk LB3) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INFW_STACK_A <= SP -> SP <= 2 ^ 47 -> SP mod 16 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INFW_STACK_A ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_at_hz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_za OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_zf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_hdr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHkStmtA.HKA_ZC) m BM
      HA pv z sT S W 0 ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA LB3 pv 112 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK pv 112) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.zi_cursorsA m pv inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) outp ocap ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes inb) -> length pd = 4%nat ->
    
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA LB3 inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m outp [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat ocap) junk] -> 0 <= ocap -> GzipOutputLayoutAU.location outp ocap ->
    (0 < ocap -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA LB3 outp ocap \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK outp ocap \/ GzipDecompStaticOutputAU.inside outp ocap)
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m outp ocap /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m outp ocap) -> outp + ocap <= 2 ^ 47 ->
     
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window sT) <> 0 -> W <> 0) ->
    (0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window sT) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m W (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window sT))) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INF_LENFIX_A 2048 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INF_DISTFIX_A 128 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INF_ORDER_A 38 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out ([(SP - 672, 672)] ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.fa_ofA SP) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) m m' ->
    fk_keep (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LB3 ++ FK) m m' -> (forall x, m x <> None -> m' x <> None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.fa_ofA SP) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK ->
    AHEAPa L RNG st (FKBo0 F :: map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LB3 ++ FK) m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwEntry.infw_fkokA L F ->
    (exists (j0 j1 j2 : word) (jk : list byte),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' F [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 32 jk; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F))]) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputEntryMemoryAU.CMEMA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcInfWEA.infw_cvZA R0 SP pv S inp outp W (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) ocap (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window sT)) flush
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zs_total_out z) F L)
      sT (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflA_CallH.cpA pd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb ocap z)) m'.
  Proof using.
    intros R0 L RNG st LB3 FK BM HA m m' SP lo pv S inp outp W ocap flush F inb z sT junk pd
      BMI ST AL LS SP47 SPm SZ0 SR PVB CUR INB PL IIB IAW OUT OC0 OI OPOS OP47 WNZ WAW TLF TDF TOR FKA
      AGo FKK GR MI RT SZM HM FOK FRC.
    pose proof (GzipOutputLayoutAU.output_lower_bound outp ocap OI) as out_low.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (fa_ofA_bounds SP) as (Fa1 & Fa2). unfold IA_SAVE in Fa1.
    unfold A_infwStmt.INFW_STACK_A in LS, SZ0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HM)
      as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    set (WN := arr_len (is_window sT)) in *.
    assert (ZI0 : 0 <= zlength inb) by (unfold zlength; lia).
     
    destruct SR as (ZS & _ & SC & SL & SW & SCo & SWn & _ & (GS & GW) & (WRS & WRW & WRZ) & _ & IV & SHk).
    destruct IV as (Sm & SI & S47 & _ & PVI & PVAm & _ & WP & _).
    destruct SHk as (ZSH & _).
    assert (PV47 : pv + 112 <= 2 ^ 47) by (clear - PVAm; unfold amem_rng, SHB, HIGHMEM_LO in PVAm; lia).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in *.
    destruct ZS as (ZSs & ZSa & ZSf & ZSo & ZSti & ZSto & ZSdt & ZSad & ZSm & _ & _ & _ & _ & _ & PV0 & PVm & _).
    destruct CUR as (CNi & CAi & CNo & CAo).
    assert (S8 : S mod 8 = 0) by (clear - Sm; Z.div_mod_to_equations; lia).
     
    pose proof (ZcFkKitA.in_block_of_placeZ LB3 FK pv 112 PVB) as INZ.
    destruct GS as (bs & EbS & ES & ENS). change (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) with 0 in ES, ENS.
    pose proof (BMI _ _ EbS) as IbS.
    assert (SB1 : ArmStmtSAU.ab3_addr bs <= S) by (unfold ArmStmtSAU.ab3_addr; lia).
    assert (SB2 : S + 7176 <= ArmStmtSAU.ab3_addr bs + ArmStmtSAU.ab3_size bs)
      by (unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size; lia).
    pose proof (blk_inM LB3 FK bs S 7176 IbS SB1 SB2) as INS.
    assert (WBK : WN <> 0 -> exists bw, In bw LB3 /\ ArmStmtSAU.ab3_addr bw <= W
                                       /\ W + WN <= ArmStmtSAU.ab3_addr bw + ArmStmtSAU.ab3_size bw).
    { intros Hw. pose proof (WNZ Hw) as W0. unfold ZRepA.ogrant_atA in GW. revert GW.
      destruct (is_window_blk sT) as [b|]; intros GW; [| exfalso; exact (W0 GW)].
      destruct GW as (bw & Eb & E1 & E2). change (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) with 0 in E1, E2.
      exists bw. unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size. split; [exact (BMI _ _ Eb) | lia]. }
    destruct IIB as (bi & Hbi & I1 & I2).
    pose proof (blk_inM LB3 FK bi inp (zlength inb) Hbi I1 I2) as INI.
     
    assert (INB' : bytes_at psegsAUS m' inp (Stdio.to_bytes inb)).
    { apply (bytes_keepM _ m m' inp _ INB FKK). intros i Hi. unfold Stdio.to_bytes in Hi. rewrite length_map in Hi.
      apply INI. unfold zlength. lia. }
     
    set (c := InflA_CallH.cpA pd (mkZCall inb ocap z)).
    pose proof (in_cellsM m' inp inb ocap z pd PL INB') as IC. fold c in IC.
    assert (Eni : ic_next_in c = 4) by reflexivity.
    assert (Eai : ic_avail_in c = zlength inb) by reflexivity.
    assert (Eti : ic_total_in c = zs_total_in z) by reflexivity.
    assert (Eno : ic_next_out c = 0) by reflexivity.
    assert (Eao : ic_avail_out c = ocap) by reflexivity.
    assert (Eto : ic_total_out c = zs_total_out z) by reflexivity.
    assert (Ems : ic_msg c = zs_msg z) by reflexivity.
    assert (Ead : ic_adler c = zs_adler z) by reflexivity.
    assert (Edt : ic_data_type c = zs_data_type z) by reflexivity.
    clearbody c.
     
    assert (AWT : forall P n, Callee6a.asan_win m P n -> Callee6a.asan_win m' P n).
    { intros P n (Ha & Hn & RLO & RHI & R1 & R2 & R3 & R4 & Hw). split; [exact Ha|]. split; [exact Hn|].
      exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      unfold shw in *. exact (wr_at_transport psegsAUS m m' _ _ Hw (ShadowKitA.wmono_grow _ m m' GR)). }
    assert (MWR : forall a n, wr_at psegsAUS m a n -> AddrAUS.img_hi <= a -> MemRel.mapped m' a n).
    { intros a n H Ha. apply (IbE3aA.mapped_of_wr_atA m' a n); [| right; exact Ha].
      exact (wr_at_transport psegsAUS m m' a n H (ShadowKitA.wmono_grow _ m m' GR)). }
    assert (MST : forall a n, lo <= a -> a + n <= SP -> MemRel.mapped m' a n).
    { intros a n H1 H2 x Hx. apply GR. exact (ZdDeflRepA.mapped_of_stkA m lo SP a n ST H1 H2 ltac:(lia) x Hx). }
     
    assert (TD : forall P len, 0 <= P -> P + len <= AddrAUS.img_hi -> 0 < len ->
              MemRel.disj_franges ([(SP - 672, 672)] ++ FrameA.fake_out L ++ stk_out (fa_ofA SP) FrameA.SM_STK)
                (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H0 H1 H2 x Hx.
      exact (tab_disjM SP lo (fa_ofA SP) (ABase.al_fake L) P len x AL ltac:(lia) ltac:(lia) FKA H0 H1 H2 Hx). }
    unfold ZcInfWEA.infw_cvZA.
    apply GzipOutputEntryMemoryAU.CMA;
      cbn [ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB ca_NI ca_NO ca_WN ca_flush ca_TOT0 ca_fa ca_ff ca_opq ca_NF
           ca_CSP ca_SCR ca_FK].
    all: try replace (inp - 4 + 4) with inp by lia; try replace (zlength inb + 4 - 4) with (zlength inb) by lia.
    -  
      exact (roda_of_invM m' MI).
    -  
      unfold ZiRepA.LENFIX_A, ZiRepA.DISTFIX_A in SC. unfold IA_LENFIX, IA_DISTFIX.
      exact (ISLayout.isl_scalars_agree s6a_segs _ _ _ m m' S _ _ SC (keep_agreeM _ m m' S 7176 FKK INS)
               (disj_inM S 7176 S ISLayout.isl_SIZE ltac:(lia) ltac:(unfold ISLayout.isl_SIZE; lia))
               ltac:(lia) ltac:(unfold ISLayout.isl_SIZE; lia)).
    -  
      refine (cells_keepM _ m m' S 7176 _ _ _ _ _ FKK INS _ _ _ _ _ _ SL); lia.
    -  
      refine (cells_keepM _ m m' S 7176 _ _ _ _ _ FKK INS _ _ _ _ _ _ SW); lia.
    -  
      refine (cells_keepM _ m m' S 7176 _ _ _ _ _ FKK INS _ _ _ _ _ _ SCo); lia.
    -  
      intros Hw. pose proof (WNZ Hw) as W0. destruct (WBK Hw) as (bw & Hbw & W1 & W2).
      destruct (WP W0) as (_ & _ & _ & WI & W47 & _).
      refine (cells_keepM _ m m' W WN _ _ _ _ _ FKK (blk_inM LB3 FK bw W WN Hbw W1 W2) _ _ _ _ _ _ (SWn W0)); lia.
    -  
      exact IC.
    -  
      rewrite Eno. intros i Hi. exfalso. lia.
    -  
      unfold izsA, GzipOutputCtxAU.izsA. cbn [ca_ZP ca_I0 ca_P0 ca_S ca_fa ca_ff ca_opq].
      rewrite Eni, Eai, Eti, Eno, Eao, Eto, Ems, Ead, Edt.
      replace (inp - 4 + 4) with inp by lia. replace (outp + 0) with outp by lia.
      split; [exact (zs_cell8M _ m m' pv 0 inp FKK GR INZ ltac:(lia) ltac:(lia) CNi)|].
      split; [exact (zs_cell4M _ m m' pv 8 (zlength inb) FKK GR INZ ltac:(lia) ltac:(lia) CAi)|].
      split; [exact (zs_cell8M _ m m' pv 16 _ FKK GR INZ ltac:(lia) ltac:(lia) ZSti)|].
      split; [exact (zs_cell8M _ m m' pv 24 outp FKK GR INZ ltac:(lia) ltac:(lia) CNo)|].
      split; [exact (zs_cell4M _ m m' pv 32 ocap FKK GR INZ ltac:(lia) ltac:(lia) CAo)|].
      split; [exact (zs_cell8M _ m m' pv 40 _ FKK GR INZ ltac:(lia) ltac:(lia) ZSto)|].
      split.
      { destruct ZSm as (ma & Mok & Mc). exists ma.
        split; [exact (zs_cell8M _ m m' pv 48 ma FKK GR INZ ltac:(lia) ltac:(lia) Mc) | exact (msg_okM _ _ Mok)]. }
      split; [exact (zs_cell8M _ m m' pv 56 S FKK GR INZ ltac:(lia) ltac:(lia) ZSs)|].
      split; [exact (zs_cell8M _ m m' pv 64 _ FKK GR INZ ltac:(lia) ltac:(lia) ZSa)|].
      split; [exact (zs_cell8M _ m m' pv 72 _ FKK GR INZ ltac:(lia) ltac:(lia) ZSf)|].
      split; [exact (zs_cell8M _ m m' pv 80 0 FKK GR INZ ltac:(lia) ltac:(lia) ZSo)|].
      split; [exact (zs_cell8M _ m m' pv 96 _ FKK GR INZ ltac:(lia) ltac:(lia) ZSad)|].
      exact (zs_cell4M _ m m' pv 88 _ FKK GR INZ ltac:(lia) ltac:(lia) ZSdt).
    -  
      split; [exact (shz0_heapM AI L RNG st LB3 FK m' F S 7176 bs HM IbS SB1 SB2 ltac:(lia) ltac:(lia) S8 eq_refl)|].
      split.
      { destruct PVB as [(bz & Hbz & Z1 & Z2) | PVF].
        - exact (shz0_heapM AI L RNG st LB3 FK m' F pv 112 bz HM Hbz Z1 Z2 ltac:(lia) ltac:(lia) PVm eq_refl).
        -  
          exact (ZcFkKitA.shz0_keep_fkZ _ FK m m' pv 112 (fun b Hb => in_or_app _ _ _ (or_intror Hb)) FKK PVF ltac:(lia) ltac:(lia)
                   PV47 ZSH). }
      split; [intros positive; exact (shz_heapM AI L RNG st LB3 FK m' F inp (zlength inb) bi HM Hbi I1 I2 ltac:(lia))|].
      split.
      { intros Ho. destruct (OPOS Ho) as ([(bo & Hbo & O1 & O2) | [OF | fixed]] & _ & OSH).
        - exact (shz_heapM AI L RNG st LB3 FK m' F outp ocap bo HM Hbo O1 O2 Ho).
        -  
          exact (ZcFkKitA.shz_keep_fkZ _ FK m m' outp ocap (fun b Hb => in_or_app _ _ _ (or_intror Hb)) FKK OF ltac:(lia) Ho OP47 OSH).
        - unfold GzipDecompStaticOutputAU.inside in fixed.
          eapply (ShadowE1.shz_agree s6a_segs _ m m' outp ocap); [lia|exact Ho|exact AGo|apply TD;lia|exact OSH]. }
      split.
      { intros Hw. destruct (WBK ltac:(lia)) as (bw & Hbw & W1 & W2).
        exact (shz_heapM AI L RNG st LB3 FK m' F W WN bw HM Hbw W1 W2 Hw). }
      assert (BLF : 0 <= IA_LENFIX /\ IA_LENFIX + 2048 <= AddrAUS.img_hi) by (unfold IA_LENFIX; lia).
      assert (BDF : 0 <= IA_DISTFIX /\ IA_DISTFIX + 128 <= AddrAUS.img_hi) by (unfold IA_DISTFIX; lia).
      assert (BOR : 0 <= IA_ORDER /\ IA_ORDER + 38 <= AddrAUS.img_hi) by (unfold IA_ORDER; lia).
      split; [exact (ShadowE1.shz0_agree s6a_segs _ m m' IA_LENFIX 2048 AGo
                       (TD IA_LENFIX 2048 (proj1 BLF) (proj2 BLF) ltac:(lia)) TLF)|].
      split; [exact (ShadowE1.shz0_agree s6a_segs _ m m' IA_DISTFIX 128 AGo
                       (TD IA_DISTFIX 128 (proj1 BDF) (proj2 BDF) ltac:(lia)) TDF)|].
      split; [exact (ShadowE1.shz_agree s6a_segs _ m m' IA_ORDER 38 (proj1 BOR) ltac:(lia) AGo
                       (TD IA_ORDER 38 (proj1 BOR) (proj2 BOR) ltac:(lia)) TOR)|].
       
      assert (K1 : shz0 s6a_segs m (fa_ofA SP - 16384) 12288).
      { unfold stk_shz0 in SZ0.
        apply (shz0_midM m (SP - (768 + 16384)) (768 + 16384)); [exact SZ0 | clear - SPm; Z.div_mod_to_equations; lia
            | lia | clear - Fa2; Z.div_mod_to_equations; lia | lia | lia | reflexivity | reflexivity | lia]. }
      assert (K2 : shz0 s6a_segs m' (fa_ofA SP - 16384) 12288).
      { apply (ShadowE1.shz0_agree s6a_segs _ m m' _ _ AGo); [| exact K1].
        intros x Hx.
        exact (stk_disjM SP lo (fa_ofA SP) (ABase.al_fake L) x AL ltac:(lia) SP47 ltac:(lia) Fa2 FKA AF2 Hx). }
      unfold StackA.stk_shz0, IA_CSTK. unfold stk_shz0, FrameA.SM_STK in SZM.
      replace 16384 with (8 * (1536 + 512)) by lia. replace 12288 with (8 * 1536) in K2 by lia.
      apply (proj2 (IbStk6a.shz0_split m' (fa_ofA SP - 8 * (1536 + 512)) 1536 512
                      ltac:(clear - Fa2; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) ltac:(lia))).
      replace (fa_ofA SP - 8 * (1536 + 512)) with (fa_ofA SP - 16384) by lia. split; [exact K2|].
      replace (fa_ofA SP - 16384 + 8 * 1536) with (fa_ofA SP - 4096) by lia. replace (8 * 512) with 4096 by lia.
      exact SZM.
    -  
      exact RT.
    -  
      exact MI.
    -  
      split; [intros Hw; exact (AWT _ _ (WAW Hw))|].
      split; [intros _; exact (AWT _ _ IAW)|].
      intros Ho. exact (AWT _ _ (proj1 (proj2 (OPOS Ho)))).
    -  
      apply MST; lia.
    -  
      unfold IA_NFR. destruct FRC as (k0 & k1 & k2 & jk & FRC).
      apply (IbE3aA.mapped_of_wr_atA m' F 64); [exact (IbE3aA.rw_cells_wrA m' F _ FRC) | right].
      destruct FOK as (_ & _ & FB & _). unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in FB. lia.
    -  
      exact (MWR pv 112 WRZ PVI).
    -  
      exact (MWR S 7176 WRS SI).
    -  
      pose proof (IbE3aA.rw_cells_wr_CBA m outp _ _ OUT) as X. rewrite Z2Nat.id in X by lia.
      destruct OI as [heap|fixed]; [left;exact (MWR outp ocap X heap)|now right].
    -  
      intros Hw. pose proof (WNZ Hw) as W0. destruct (WP W0) as (_ & _ & _ & WI & _).
      exact (MWR W WN (WRW W0) WI).
    -  
      unfold IA_CSTK. apply MST; lia.
  Qed.
End MemA.
