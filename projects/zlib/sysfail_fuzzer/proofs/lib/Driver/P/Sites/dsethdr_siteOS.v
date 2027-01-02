(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require HdNewT.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepPin_r2 HdNew_r2.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DEFLATESETHEADER_S : Z := AddrPS.f_deflateSetHeader.
Definition DSETHDR_DEPTH_S : Z := 16384.



Definition dsethdr_hid (d : DS) (g : gz_header) : Z := fst (zt_new_head (d_t d) g).
Definition dsethdr_rc (d : DS) (g : gz_header) (ds1 : deflate_state) : Z := snd (deflateSetHeader_m ds1 (dsethdr_hid d g)).
Definition dsethdr_d (d : DS) (g : gz_header) (slot : N) (z1 : zstrm) (ds1 : deflate_state) (hn1 : Z) : DS :=
  def_slot_set (sd_t d (snd (zt_new_head (d_t d) g))) slot z1 (fst (deflateSetHeader_m ds1 (dsethdr_hid d g))) hn1.

Section DsethdrSiteOS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.

   
  Definition dsethdr_postOS (F : actxS) (d : DS) (st : PState) (m : mem) (c : vmc) (pre : list block) (g : gz_header)
      (slot : N) (z1 : zstrm) (ds1 : deflate_state) (hn1 : Z) (sp : Z) (frame : list cell)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 (dsethdr_rc d g ds1)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ -2^31 <= dsethdr_rc d g ds1 < 2^31
      /\ MemInvSc librep hp F (dsethdr_d d g slot z1 ds1 hn1) st m' c
      /\ dinv (dsethdr_d d g slot z1 ds1 hn1)
      /\ presS F (winVS F) m m'
      /\ (forall a, in_block pre a -> m' (wa a) = m (wa a))
      /\ rw_cells psegsS m' sp frame.

  

  Definition dsethdr_siteOS_stmt : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.LR_SLOT_DEFHDR_B_lawS trep tfp srep_def librep ->
       
    LR_BLKS_lawS librep ->                             
    LR_ZTINV_lawS librep ->                            
    LR_HP_SOME_lawS hp ->                              
    LR_HP_NZ_lawS hp ->                                
    LR_ZSTRM_lawS librep ->                            
    LR_ARENA_lawS librep ->                            
    HdNewT.TREP_FP_T trep tfp ->                       
    HdNewT.SLOTW_T librep ->                           
    forall (F : actxS) (d b : DS) (st : PState) (m : mem) (c : vmc) (LA0 pre LBL : list block)
           (g : gz_header) (hb eb nb cb : block) (pe pn pcm : Z) (slot : N) (z1 : zstrm) (ds1 : deflate_state) (hn1 : Z)
           (sp : Z) (frame : list cell)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      sactx_ok F ->
      

      VAT psegsS m (ac_sp F + S_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
      arena_chain psegsS m (mv_arena c) (d_arena d) (pre ++ LA0) -> scratch_ok m d (pre ++ LA0) ->
      RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m ->
      Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->    
      d_arena d = pin_names pre ++ d_arena b -> d_h d = d_h b -> d_t d = d_t b -> d_blocks d = d_blocks b ->
      librep m b (pws c) LA0 LBL ->
      aef_cells psegsS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
      bytes_at psegsS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsS m (ac_cfg F) (to_bytes (d_cfg d)) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegsS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] ->
      stdout_ptr_cells m -> prelro_cells0 m ->
      TrampSysStmtS.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsS m ->
      mem_inv psegsS m -> stk psegsS m (ac_lo F) (ac_sp F) -> rauxv_ok m (ac_ab F) ->
      ((forall i g0, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g0) -> GzBoundS.gz_runU (d_steps d) g0) /\ astr_okS m) ->
      dinv d ->
      BlkDef.dblk d ->   

       
      rw_cells psegsS m sp frame -> ac_sp F - S_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
      sp <= ac_sp F - S_DS_FRAME ->    
      ac_lo F + DSETHDR_DEPTH_S <= sp ->
       
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
      Z.land hn1 DEF_USED = 0 \/ WB_OF hn1 <= 15 ->
       
      In hb pre -> blk_size hb = 96 -> hdr_cellsO m (blk_addr hb + 16) g pe pn pcm -> hdr_fitsO g ->
      gzh_extra_max g = 0 -> gzh_name_max g = 0 -> gzh_comm_max g = 0 -> gzh_done g = 0 ->
      ZtInvU.hdr_nul g -> ZtInvU.hdr_xlen g ->
      hbufO m pre (gzh_extra g) eb pe -> hbufO m pre (gzh_name g) nb pn -> hbufO m pre (gzh_comment g) cb pcm ->
      (gzh_extra g <> None -> eb <> hb) ->
      (gzh_name g <> None -> nb <> hb /\ (gzh_extra g <> None -> nb <> eb)) ->
      (gzh_comment g <> None -> cb <> hb /\ (gzh_extra g <> None -> cb <> eb) /\ (gzh_name g <> None -> cb <> nb)) ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegsS (dsethdr_postOS F d st m c pre g slot z1 ds1 hn1 sp frame FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz (blk_addr hb + 16)) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATESETHEADER_S) fc None m (seg_rom psegsS)).
End DsethdrSiteOS.
