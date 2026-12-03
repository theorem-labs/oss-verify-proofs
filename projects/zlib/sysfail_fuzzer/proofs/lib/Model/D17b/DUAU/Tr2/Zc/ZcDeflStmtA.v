(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).



Definition DEFL_STACK_A : Z := 32768.

 
Definition strm_rngsA (BL : N -> option ablk3) (pv : Z) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) : list (Z * Z) :=
  (pv, 112) :: flat_map (fun b => match BL b with Some blk => [(snd (fst blk), snd blk)] | None => [] end)
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds).

Section ZcDeflStmtA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  

  Definition deflate_hkA (hk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ZRepA.hook_kindA) : Prop :=
    forall (L : alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LBk : list ablock) (m : mem)
           (BL : N -> option ablk3) (HA : Z -> option Z) (FR : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (junk : list byte),
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ZRepA.hka_za hk) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ZRepA.hka_zf hk) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ZRepA.hka_hdr hk) m BL HA pv z ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds = 0 ->
      (forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) -> BL b = Some blk ->
         In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk) ->
      (exists b, In b LBk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= pv
                 /\ pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
       
      AHEAPa L RNG st LBk m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_fake L mod 8 = 0 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m lo (bv_unsigned sp) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo + DEFL_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (bv_unsigned sp) DEFL_STACK_A -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowWrA.stk_shw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (bv_unsigned sp) DEFL_STACK_A ->
      tp = wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.RTlsA.RATP_A -> bv_unsigned ra mod 2 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.frm0 fc ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.img_hi <= pv -> pv + 112 <= lo ->
      Forall (fun r => fst r + snd r <= lo \/ bv_unsigned sp <= fst r) (strm_rngsA BL pv ds) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.ZdDeflRepA.zs_cursorsA m pv inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) outp out_cap ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb < 2^31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m outp [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < inp -> 0 < outp ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.img_hi <= inp - 1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.img_hi <= outp - 1 ->
      inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb <= 2^47 -> outp + out_cap <= 2^47 ->
      (bv_unsigned sp <= inp - 1 \/ inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb <= lo) -> (bv_unsigned sp <= outp - 1 \/ outp + out_cap <= lo) ->
      (forall a, inp - 1 <= a < inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (strm_rngsA BL pv ds) a) ->
      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (strm_rngsA BL pv ds) a /\ ~ (inp - 1 <= a < inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb)) ->
      (forall a, inp - 1 <= a < inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) a) ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) a) ->
      (0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb)) -> (0 < out_cap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m outp out_cap) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.img_lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.img_lo) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_NO_FLUSH <= flush <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_TREES -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZArmsD.dslp_window_bad ds = false ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs RNG
        (fun ms' => let '(ds', zr) := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflate_m ds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb out_cap z) flush in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (junk' : list byte),
             ms' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_rc zr)) a1 a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc ra) fc' None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.frm0 fc' /\ -2^31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_rc zr < 2^31
             

             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (strm_rngsA BL pv ds ++ [(outp, out_cap); (bv_unsigned sp - DEFL_STACK_A, DEFL_STACK_A)]
                           ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) m m'
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out (strm_rngsA BL pv ds ++ [(outp, out_cap)]) LBk m m'
             /\ (forall x : word, m x <> None -> m' x <> None)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' lo (bv_unsigned sp)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (bv_unsigned sp) DEFL_STACK_A /\ AHEAPa L RNG st LBk m'
              
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m'
              
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ZRepA.hka_za hk) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ZRepA.hka_zf hk) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ZRepA.hka_hdr hk) m' BL HA pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_strm zr) ds'
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds' = 0
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.ZdDeflRepA.zs_cursorsA m' pv (inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_consumed zr) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_consumed zr)
                  (outp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output zr)) (out_cap - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output zr))
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' outp [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output zr)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output zr));
                                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (out_cap - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output zr))) junk']
             /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_consumed zr <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zr_output zr))
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_deflate) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs)).
End ZcDeflStmtA.
