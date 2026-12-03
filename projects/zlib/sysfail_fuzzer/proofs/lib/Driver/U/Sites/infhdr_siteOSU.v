(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState InflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.                     
Import -(notations) DslZlibS.                                                                     
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.                                       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.                          
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.                           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.                
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require HdNewTU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepPin_r2 HdNew_r2.        
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).                            
#[local] Abbreviation mem := (word -> option byte).

Definition P_INFLATEGETHEADER_SU : Z := AddrUS.f_inflateGetHeader.                                
 
Definition INFHDR_DEPTH_SU : Z := 16384.                                                           

 
Definition infhdr_hid (d : DS) (g : gz_header) : Z := fst (zt_new_head (d_t d) g).
Definition infhdr_view (g : gz_header) : ibufs := {| ib_extra := gzh_extra g; ib_name := gzh_name g; ib_comm := gzh_comment g |}.
Definition infhdr_t2 (d : DS) (g : gz_header) : DslZlibS.zt :=                                   
  let t1 := snd (zt_new_head (d_t d) g) in zt_set_ibufs t1 (ib_update (zt_ibufs t1) (infhdr_hid d g) (infhdr_view g)).
Definition infhdr_call (d : DS) (g : gz_header) (ist : inflate_state) : inflate_state * Z * gz_header :=
  inflateGetHeader_m ist (infhdr_hid d g) g.
Definition infhdr_rc (d : DS) (g : gz_header) (ist : inflate_state) : Z := snd (fst (infhdr_call d g ist)).
Definition infhdr_d (d : DS) (g : gz_header) (slot : N) (z : zstrm) (ist : inflate_state) (hn : Z) : DS :=
  let '(ist', _, h') := infhdr_call d g ist in
  let t2 := infhdr_t2 d g in
  let d3 := sd_t d (zt_set_heads t2 (hd_update (zt_heads t2) (infhdr_hid d g) h')) in
  sd_h d3 (set_nthN slot (d_h d3) {| h_kind := K_INF; h_p := Some (ZO_inf z ist'); h_n := hn |}).

 
Definition infhdr_rec_cells (hs pe pn pcm : Z) (g : gz_header) : list cell :=
  [C8 (Z_to_bv 64 hs); C8 (Z_to_bv 64 pe); C8 (Z_to_bv 64 pn); C8 (Z_to_bv 64 pcm);
   C4 (Z_to_bv 64 (gzh_extra_max g)); C4 (Z_to_bv 64 (gzh_name_max g)); C4 (Z_to_bv 64 (gzh_comm_max g)); C4 (Z_to_bv 64 0)].

 
Definition infhdr_max_ok (o : option (list Z)) (mx : Z) : Prop :=
  match o with None => mx = 0 | Some l => mx = Z.of_nat (length l) /\ 0 < mx end.

Section InfhdrSiteOSU.                                                                              
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.                                               
   
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.

   
  Definition infhdr_ihdr_law (P : mem -> DS -> list Z -> list block -> list block -> Prop) (d1 : DS) (hid hs pe pn pcm : Z)
      (g : gz_header) : Prop :=
    forall (st0 : PState) (m1 m2 : mem) (d' : DS) (ps : list Z) (LB LA LBL : list block),
      P m1 d' ps LA LBL -> d_h d' = d_h d1 -> d_t d' = d_t d1 -> d_blocks d' = d_blocks d1 -> d_arena d' = d_arena d1 ->
      RHEAP st0 (LB ++ LA ++ LBL) m1 ->
      rw_cells psegsUS m2 AddrUS.d_ihdr (infhdr_rec_cells hs pe pn pcm g) -> munch [(AddrUS.d_ihdr, AddrUS.d_ihdr + 48)] m1 m2 ->    
      wmono psegsUS m1 m2 ->                                                                       
      librep m2 (sd_t d' (zt_set_ihdr (d_t d') hid)) ps LA LBL.

   
  Definition infhdr_postOSU (F : actxSU) (sp : Z) (d : DS) (st : PState) (m : mem) (c : vmc) (frame : list cell)    
      (pre : list block) (g : gz_header)
      (hb : block) (pe pn pcm : Z) (slot : N) (z : zstrm) (ist : inflate_state) (hn : Z)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem)
           (P : mem -> DS -> list Z -> list block -> list block -> Prop),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 (infhdr_rc d g ist)) a1 a2 a3 a4 a5 a6 a7    
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegsUS)    
      /\ frm0 fc' /\ -2^31 <= infhdr_rc d g ist < 2^31
      /\ LR_FRAME_lawSU P /\ LR_VM_lawSU P /\ (forall m0 d0 ps LA LBL, P m0 d0 ps LA LBL -> librep m0 d0 ps LA LBL)    
      /\ infhdr_ihdr_law P (infhdr_d d g slot z ist hn) (infhdr_hid d g) (blk_addr hb + 16) pe pn pcm g
      /\ 0 < infhdr_hid d g
      /\ MemInvSUc P hp F (infhdr_d d g slot z ist hn) st m' c                                     
      /\ dinv (infhdr_d d g slot z ist hn)
      /\ rw_cells psegsUS m' sp frame      
      /\ presSU F (winVSU F) m m'.                                                                  

  

  Definition infhdr_siteOSU_stmt : Prop :=                                                        
    forall (F : actxSU) (sp : Z) (d b : DS) (st : PState) (m : mem) (c : vmc) (LA0 pre LBL : list block) (frame : list cell)    
           (g : gz_header) (hb eb nb cb : block) (pe pn pcm : Z) (slot : N) (z : zstrm) (ist : inflate_state) (hn : Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      LR_SLOT_INFHDR_lawSU librep srep_inf trep tfp ->    
      LR_BLKS_lawSU librep -> LR_ZTINV_lawSU librep ->     
      LR_HP_SOME_lawSU hp -> LR_HP_NZ_lawSU hp ->           
      LR_ZSTRM_lawSU librep ->                             
      LR_ARENA_lawSU librep ->                             
      HdNewTU.TREP_FP_T trep tfp -> HdNewTU.SLOTW_T librep ->    
      HdNewTU.IHDRP_T trep tfp srep_inf librep ->    
      suactx_ok F ->                                                                               
       
      VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->    
      arena_chain psegsUS m (mv_arena c) (d_arena d) (pre ++ LA0) -> scratch_ok m d (pre ++ LA0) ->    
      RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m ->                                              
      Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->                              
      d_arena d = pin_names pre ++ d_arena b -> d_h d = d_h b -> d_t d = d_t b -> d_blocks d = d_blocks b ->
      librep m b (pws c) LA0 LBL ->                                                               
      (4 <= length LA0)%nat ->    
      aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->                     
      bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->    
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] ->                
      stdout_ptr_cells m -> prelro_cells0 m ->                                                    
      TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->                   
      mem_inv psegsUS m -> stk psegsUS m (ac_lo F) (ac_sp F) -> rauxv_ok m (ac_ab F) ->            
      ((forall (j : N) (gz : GzStateS.gzst), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz gz) ->
         GzBoundS.gz_runU (d_steps d) gz) /\ astr_okSU m) ->    
       
      rw_cells psegsUS m sp frame -> ac_sp F - SU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->    
      sp <= ac_sp F - SU_DS_FRAME -> ac_lo F + INFHDR_DEPTH_SU <= sp ->                           
      dinv d ->
       
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} ->
       
      In hb pre -> blk_size hb = 96 -> hdr_cellsO m (blk_addr hb + 16) g pe pn pcm -> hdr_fitsO g -> gzh_done g = 0 ->
      infhdr_max_ok (gzh_extra g) (gzh_extra_max g) -> infhdr_max_ok (gzh_name g) (gzh_name_max g) ->
      infhdr_max_ok (gzh_comment g) (gzh_comm_max g) ->
      hbufO m pre (gzh_extra g) eb pe -> hbufO m pre (gzh_name g) nb pn -> hbufO m pre (gzh_comment g) cb pcm ->
      (gzh_extra g <> None -> eb <> hb) ->
      (gzh_name g <> None -> nb <> hb /\ (gzh_extra g <> None -> nb <> eb)) ->
      (gzh_comment g <> None -> cb <> hb /\ (gzh_extra g <> None -> cb <> eb) /\ (gzh_name g <> None -> cb <> nb)) ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegsUS (infhdr_postOSU F sp d st m c frame pre g hb pe pn pcm slot z ist hn FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)    
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9                               
                 (wz (nthN slot (pws c) 0)) (wz (blk_addr hb + 16)) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_INFLATEGETHEADER_SU) fc None m (seg_rom psegsUS)).    
End InfhdrSiteOSU.
