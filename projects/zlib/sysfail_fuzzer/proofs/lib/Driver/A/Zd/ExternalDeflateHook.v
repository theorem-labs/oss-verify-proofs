(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ZtRepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require ZSLayout DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader DeflateGz RefDeflatePost DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_1_free DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr SymEx2Tac.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

 

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import ZdDeflW4A.
Section HkA1.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).

  Definition deflate_hkA1 (hk : ZRepA.hook_kindA) : Prop :=
    forall (L : alayout) (RNG : footprint) (st : AsanCtrl.astate) (LBk : list ablock) (m : mem)
           (BL : N -> option ablk3) (HA : Z -> option Z) (FR : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m BL HA pv z ds -> ds_gzhead ds = 0 ->
      (forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk ->
         In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock blk) LBk) ->
      (exists b, In b LBk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= pv
                 /\ pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b) ->
      AHEAPa L RNG st LBk m ->
      

      (forall b, In b LBk -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b)
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                                + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b)) ->
      AFake_iface.afake_rng L RNG ->
      amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L) AFake_iface.FAKESZ ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L mod 8 = 0 ->
      Mem.mem_inv psegsAS m -> RtCellsA.rt_cellsA m ->
      stk psegsAS m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo + ZcDeflStmtA.DEFL_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegsAS m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      ShadowWrA.stk_shw psegsAS m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      AddrAS.img_hi <= pv -> pv + 112 <= lo ->
      Forall (fun r => fst r + snd r <= lo \/ bv_unsigned sp <= fst r) (ZcDeflStmtA.strm_rngsA BL pv ds) ->
      ZdDeflRepA.zs_cursorsA m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsAS m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 ->
      rw_cells psegsAS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < inp -> 0 < outp ->
      (0 < zlength inb /\ 0 < out_cap) -> AddrAS.img_hi <= outp - 1 ->
      inp + zlength inb <= 2^47 -> outp + out_cap <= 2^47 ->
      (bv_unsigned sp <= inp \/ inp + zlength inb <= lo) -> (bv_unsigned sp <= outp - 1 \/ outp + out_cap <= lo) ->
      (forall a, inp <= a < inp + zlength inb -> ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a) ->
      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a /\ (outp <= a -> ~ (inp <= a < inp + zlength inb))) ->
      (inp + zlength inb <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= inp) ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ in_franges (FrameA.fake_out L) a) ->
      (0 < zlength inb -> ZdStmtA.slice_okA RNG m inp (zlength inb)) -> (0 < out_cap -> ZdStmtA.slice_okA RNG m outp out_cap) ->
       
      DeflKitA6a.rwin m inp (zlength inb) -> DeflKitA6a.rwin m outp out_cap ->
      CalleeF6a.win_shad_rng RNG inp (zlength inb) -> CalleeF6a.win_shad_rng RNG outp out_cap ->
      

      rng RNG inp (zlength inb) -> rng RNG outp out_cap ->
       
      ZdStmtA.slice_okA RNG m pv 112 ->
       
      (out_cap = 0 \/ exists b, In b LBk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= outp
                               /\ outp + out_cap <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                                                    + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b) ->
      

      Forall (fun r => fst r + snd r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
                       \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + AFake_iface.FAKESZ <= fst r)
             (blk_rngsA BL ds) ->
      DeflBlkApiF6a.fake_okA L LBk (pv, 112) ->
      rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
       
      Z_NO_FLUSH <= flush <= Z_BLOCK -> ZArmsD.dslp_window_bad ds = false ->
      evtF psegsAS RNG
        (fun ms' => let '(ds', zr) := Deflate.deflate_m ds (mkZCall inb out_cap z) flush in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (junk' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1 a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsAS)
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
             /\ agree_out (ZcDeflStmtA.strm_rngsA BL pv ds
                             ++ [(outp, out_cap); (bv_unsigned sp - ZcDeflStmtA.DEFL_STACK_A, ZcDeflStmtA.DEFL_STACK_A)]
                           ++ FrameA.fake_out L) m m'
             /\ FrameA.fk_keep_out (ZcDeflStmtA.strm_rngsA BL pv ds ++ [(outp, out_cap)]) LBk m m'
             /\ (forall x : word, m x <> None -> m' x <> None)
             /\ Mem.mem_inv psegsAS m' /\ RtCellsA.rt_cellsA m' /\ stk psegsAS m' lo (bv_unsigned sp)
             /\ stk_shz0 psegsAS m' (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A /\ AHEAPa L RNG st LBk m'
             /\ TreesApiF6a.trees_tab_shz m' /\ DeflPremA.dcfg_okA m' /\ Ck6aStmt.ck_tabs_shz0 m'
             /\ ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m' BL HA pv (zr_strm zr) ds'
             /\ ds_gzhead ds' = 0
             /\ ZdDeflRepA.zs_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                  (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
             /\ rw_cells psegsAS m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                         CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']
             /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz AddrAS.f_deflate) fc None m (seg_rom psegsAS)).

End HkA1.
