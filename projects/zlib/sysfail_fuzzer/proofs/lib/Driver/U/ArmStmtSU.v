(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.                                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.                                             
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.                           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.                  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef BlkDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.                                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.                                                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.                      
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require AstrOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.             
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

                                                                           
                                                                            
                                                                           
Definition ARM_STACK_SU : Z := 65536.                                                                                         
Definition SU_DEFLATE_END : Z := AddrUS.f_deflateEnd.   Definition SU_INFLATE_END : Z := AddrUS.f_inflateEnd.
Definition SU_GZCLOSE : Z := AddrUS.f_gzclose.                                       
Definition SU_SER_RA_SNAP : Z := (addr! (AddrUS.f_target_run + 0x394)).                                                          
Definition SU_SER_RA_OBJ  : Z := (addr! (AddrUS.f_target_run + 0x7d8)).                                                       
                                                                                                             
                                                                                                                   
Definition plib_wSU (a : Z) : Prop :=
  (PLIB_W_LO <= a < PLIB_W_HI) \/ ralloc_static a \/ (RSTDOUT <= a < RSTDOUT + 232) \/ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024).
Definition prelro_cells0 (m : mem) : Prop := forall a, PRELRO_LO <= a < PRELRO_HI -> m (wz a) = None.
Definition sbufs_cellsSU (m : mem) : Prop :=
  (exists io, rw_cells psegsUS m SU_SC_IO [CB 32769 io]) /\ (exists fb, rw_cells psegsUS m SU_SC_FILE [CB 65536 fb])
  /\ (exists sa, rw_cells psegsUS m SU_SC_ASTR [CB 40001 sa]) /\ (exists sw, rw_cells psegsUS m SU_SER_WIN [CB 32768 sw]).
Definition astr_okSU (m : mem) : Prop :=
  exists sa, rw_cells psegsUS m SU_SC_ASTR [CB 40001 sa] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.AstrOk.astr_ok sa.

                                                                           
                                                                            
                                                                           
Section ArmStmtSU.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
                                                                                                                             
                                                                                                                    
  Variable srep_def  : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf  : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
                                                                                                                                       
                                         
  Variable trep      : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
                                                                                                                                           
                                                                            
  Variable hfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.

                                                                           
                                                                            
                                                                           
                                                                                                                                 
  Record actxSU : Type := ACTXSU {
    ac_sp : Z;  ac_gp : Z;  ac_buf : block;  ac_lb : list block;  ac_pay : Z;  ac_cfg : Z;  ac_lo : Z;  ac_ab : Z;  ac_k : suconst }.
  Definition suactx_ok (F : actxSU) : Prop :=
    ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME
    /\ ac_sp F + SU_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47 /\ In (ac_buf F) (ac_lb F) /\ pk_cfg (ac_k F) = ac_cfg F.

                                                                                                                          
                   
  Definition pclientSU (F : actxSU) (W : Z -> Prop) (a : Z) : Prop :=
    (ac_sp F - SU_DS_FRAME <= a /\ ~ W a) \/ in_block (ac_lb F) a \/ (PRELRO_LO <= a < GLOBALS_TOP /\ ~ plib_wSU a).
  Definition presSU (F : actxSU) (W : Z -> Prop) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> pclientSU F W a ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
  Definition winVSU (F : actxSU) (a : Z) : Prop := ac_sp F + SU_V_OFF <= a < ac_sp F + SU_V_OFF + 648.
                                                        
  Definition winDSU (F : actxSU) (a : Z) : Prop := ac_sp F - SU_DS_FRAME <= a < ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF.
  Definition winArmSU (F : actxSU) (a : Z) : Prop := winVSU F a \/ winDSU F a.
                                                                                          
  Definition winTRSU (F : actxSU) (a : Z) : Prop := a < ac_sp F.

                                                                                                                              
                                                                                                                        
  Definition pay_arena (LA : list block) : list block := firstn (length LA - 4) LA.
  Definition str_outSU (F : actxSU) (LA : list block) (a n : Z) : Prop :=
    0 <= n /\ forall x, a <= x < a + n ->
      winDSU F x \/ in_block (pay_arena LA) x \/ (SU_SC_ASTR <= x < SU_SC_ASTR + 40001) \/ ro_addr psegsUS (wz x) = true.

                                                                                                                        
  Definition presASU (LA : list block) (pv : Z) (m m' : mem) : Prop :=
    forall a, in_block LA a -> ~ (pv <= a < pv + 112) -> m' (wa a) = m (wa a).

                                                                           
                                                                            
                                                                           
                                                              
  Definition scratch_ok (m : mem) (d : DS) (LA : list block) : Prop :=
    zt_in_ok (d_t d) = true /\ zt_out_ok (d_t d) = true /\ zt_dict_ok (d_t d) = true /\ zt_win_ok (d_t d) = true
    /\ exists (LA0 : list block) (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (j1 j2 j3 : list byte),
         LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
         /\ rw_cells psegsUS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]
         /\ rw_cells psegsUS m (A1 + 16) [CB 8192 j1] /\ rw_cells psegsUS m (A2 + 16) [CB 16384 j2] /\ rw_cells psegsUS m (A3 + 16) [CB 32768 j3].
  Definition lib_arena (LA : list block) : list block := firstn (length LA - 3) LA.
  Definition pws (c : vmc) : list Z := map (fun x : Z * Z * Z => snd (fst x)) (mv_h c).

  Definition MemInvSUc (F : actxSU) (d : DS) (s : PState) (m : mem) (c : vmc) : Prop :=
    exists (LA LBL : list block),
      VAT psegsUS m (ac_sp F + SU_V_OFF) c                                               
      /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d                                   
      /\ arena_chain psegsUS m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA           
      /\ RHEAP s (ac_lb F ++ LA ++ LBL) m                                              
      /\ Malloc.c_brk (Malloc.s_ctx (ps_m s)) <> Malloc.BrkUntried                                                
      /\ librep m d (pws c) LA LBL                                                     
      /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d                                     
      /\ stdout_file m (ps_so s)                                                      
      /\ bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d))              
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F                                           
      /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)                                        
      /\ rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]                                     
      /\ stdout_ptr_cells m /\ prelro_cells0 m                                             
      /\ TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d))                                                
      /\ sbufs_cellsSU m                                                                                            
      /\ mem_inv psegsUS m /\ stk psegsUS m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F)                     
      /\ (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
            GzBoundS.gz_runU (d_steps d) g)                                                                              
      /\ astr_okSU m.
  Definition MemInvSU (F : actxSU) (d : DS) (s : PState) (m : mem) : Prop := exists c : vmc, MemInvSUc F d s m c.

                                                                                                                             
                                                              
  Definition MemInvSUKc (F : actxSU) (i : N) (pv : Z) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) : Prop :=
      VAT psegsUS m (ac_sp F + SU_V_OFF) c
      /\ vm_rel hp (ac_pay F) (ac_cfg F) (hclr i d) c /\ vm_wf d
      /\ arena_chain psegsUS m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA
      /\ RHEAP s (ac_lb F ++ LA ++ LBL) m
      /\ Malloc.c_brk (Malloc.s_ctx (ps_m s)) <> Malloc.BrkUntried
      /\ librep m d (set_nthN i (pws c) pv) LA LBL
      /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (ps_so s)
      /\ bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d))
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
      /\ rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]
      /\ stdout_ptr_cells m /\ prelro_cells0 m
      /\ TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d))
      /\ sbufs_cellsSU m
      /\ mem_inv psegsUS m /\ stk psegsUS m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F)
      /\ (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g)
      /\ astr_okSU m.
  Definition MemInvSUK (F : actxSU) (i : N) (pv : Z) (d : DS) (s : PState) (m : mem) : Prop :=
    exists (c : vmc) (LA LBL : list block), MemInvSUKc F i pv d s m c LA LBL.

                                                                                                                       
                                                                                                                   
                                                              
  Definition MemInvSUcNL (F : actxSU) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word) : Prop :=
      VAT psegsUS m (ac_sp F + SU_V_OFF) c
      /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegsUS m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA
      /\ RHEAP s (ac_lb F ++ LA ++ LBL) m
      /\ Malloc.c_brk (Malloc.s_ctx (ps_m s)) <> Malloc.BrkUntried
      /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (ps_so s)
      /\ bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d))
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
      /\ rw_cells psegsUS m RERRNO [C4 errv]
      /\ stdout_ptr_cells m /\ prelro_cells0 m
      /\ TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d))
      /\ sbufs_cellsSU m
      /\ mem_inv psegsUS m /\ stk psegsUS m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F)
      /\ (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g)
      /\ astr_okSU m.
  Lemma MemInvSUc_NL : forall F d s m c, MemInvSUc F d s m c <->
      exists LA LBL, MemInvSUcNL F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) /\ librep m d (pws c) LA LBL.
  Proof using Type.
    intros F d s m c. unfold MemInvSUc, MemInvSUcNL. split.
    - intros (LA & LBL & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
              H19 & H20 & H21 & H22 & H23 & H24).
      exists LA, LBL. split; [| exact H8].
      exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13
              (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21 (conj H22 (conj H23
              H24)))))))))))))))))))))).
    - intros (LA & LBL & (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 &
              H20 & H21 & H22 & H23 & H24) & H8).
      exists LA, LBL.
      exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
              (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21 (conj H22
              (conj H23 H24))))))))))))))))))))))).
  Qed.

                                                                           
                                                                            
                                                                           
                                                                                
  Definition begun_okSU (m : mem) (d : DS) : Prop :=
    Forall (fun e => e = h_empty) (d_h d) /\ d_blocks d = [] /\ zt_heads (d_t d) = [] /\ zt_ibufs (d_t d) = [] /\ zt_ihdr (d_t d) = 0
    /\ 1 <= zt_next_hid (d_t d).
  Definition arena_blocks_of (d : DS) (LA : list block) : Prop :=
    map (fun b : block => fst (fst b)) LA = map fst (d_arena d).
                                                                         
  Definition lr_file_stmtSU : Prop :=
    forall m d ps LA LBL i kind o bs pv, librep m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
        (kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs) -> 0 < pv < 2^64 -> bytes_at psegsUS m pv (to_bytes bs) ->
        (exists p A t, In (p, A, t) (pay_arena LA) /\ pv = A + 16 /\ 16 + zlength bs <= t) ->
        (forall j, (j < 16)%N -> j <> i -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> pv) ->
        forall (m0 : mem) (d0 : DS) ps0 LA0 LBL0 blk, librep m0 d0 ps0 LA0 LBL0 -> d_t d0 = d_t d -> LA = blk :: LA0 ->
        (forall a, pv <= a < pv + zlength bs -> ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ in_block (lib_arena LA0) a) ->
        librep m (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o; h_n := zlength bs |})) (set_nthN i ps pv) LA LBL.

                                                                           
                                                                            
                                                                           
  Definition LR_FRAME_lawSU : Prop :=
    forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Definition LR_FRAME_S_lawSU : Prop :=
    forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Definition LR_VM_lawSU : Prop :=
    forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
      librep m d' ps LA LBL.
  Definition LR_CLEAR_lawSU : Prop :=
    forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
      librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Definition LR_ARENA_lawSU : Prop :=
    forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Definition LR_BEGIN_lawSU : Prop :=
    forall m d ps (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (cs40 : list cell),
      begun_okSU m d -> ps = repeat 0 16%nat -> length (d_h d) = 16%nat -> zt_win (d_t d) = arr_make (Z.of_N SC_WIN) 0 ->
      cells_size cs40 = 40%nat -> rw_cells psegsUS m PDSL_STATICS cs40 ->
      rw_cells psegsUS m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->
      rw_cells psegsUS m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegsUS m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      ZtInvU.ZT_ERRNO_RANGE d \/ (exists m' d' ps' LA' LBL', librep m' d' ps' LA' LBL' /\ zt_errno (d_t d') = zt_errno (d_t d)) ->
      librep m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [].
  Definition LR_EMPTY_lawSU : Prop :=
    forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [].
  Definition LR_STATICS_lawSU : Prop :=
    forall m d ps LA LBL, librep m d ps LA LBL -> exists cs, cells_size cs = 88%nat /\ rw_cells psegsUS m PDSL_STATICS cs.
  Definition LR_FA_READY_lawSU : Prop :=
    forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegsUS m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
  Definition LR_BYTES_lawSU : Prop :=
    forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegsUS m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
                                                                                                                            
                                                                                                                        
                                                  
                                                                                                               
  Definition LR_KINDS_lawSU : Prop := forall m d ps LA LBL, librep m d ps LA LBL ->
      (forall e, In e (d_h d) ->
         (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
         /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
         /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs))
         /\ (h_kind e = K_GZ <-> exists g, h_p e = Some (ZO_gz g)) /\ (h_kind e = K_FD <-> exists fd, h_p e = Some (ZO_fd fd)))
      /\ (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
            GzStateP.gz_handle_inv psegsUS gz_defrep gz_infrep gz_rhinv gz_whinv m (LibBlkMap.bmap (d_blocks d) LBL) (nthN i ps 0) g)
      /\ (forall i fd, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_fd fd) ->
            nthN i ps 0 = fd + 1 /\ h_n (nthN i (d_h d) h_empty) = fd).
                                                                                                                            
  Lemma LR_KINDS_lawSU_ed7_iff :
    (forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
       (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
       /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
       /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs))
       /\ (h_kind e = K_GZ <-> exists g, h_p e = Some (ZO_gz g)) /\ (h_kind e = K_FD <-> exists fd, h_p e = Some (ZO_fd fd)))
    /\ (forall m d ps LA LBL, librep m d ps LA LBL ->
         (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
            GzStateP.gz_handle_inv psegsUS gz_defrep gz_infrep gz_rhinv gz_whinv m (LibBlkMap.bmap (d_blocks d) LBL) (nthN i ps 0) g)
         /\ (forall i fd, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_fd fd) ->
            nthN i ps 0 = fd + 1 /\ h_n (nthN i (d_h d) h_empty) = fd))
    <-> LR_KINDS_lawSU.
  Proof.
    unfold LR_KINDS_lawSU. split.
    - intros [H1 H2] m d ps LA LBL HL. split; [intros e He; exact (H1 m d ps LA LBL e HL He)| exact (H2 m d ps LA LBL HL)].
    - intros H. split.
      + intros m d ps LA LBL e HL He. exact (proj1 (H m d ps LA LBL HL) e He).
      + intros m d ps LA LBL HL. exact (proj2 (H m d ps LA LBL HL)).
  Qed.
  Definition LR_HP_NONE_lawSU : Prop := forall pv, hp None pv <-> pv = 0.
  Definition LR_HP_SOME_lawSU : Prop := forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Definition LR_HP_NZ_lawSU : Prop := forall o pv, hp (Some o) pv -> 0 < pv.
                                                                                                                           
                                                                                                                         
  Definition LR_ZSTRM_lawSU : Prop :=
    forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      ((exists z ds, o = ZO_def z ds) \/ (exists z st, o = ZO_inf z st)) ->
                                                                                                                         
                                                                                                                     
                           
      exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ nthN i ps 0 + 112 <= A + t.
  Definition LR_SER_NOWIN13_lawSU : Prop :=
    forall m d ps LA LBL i z ds, librep m d ps LA LBL ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> dslp_win13 ds = false.

                                                                                                                          
                                                                                                                               
                                                                                                                           
                                                                                                                      
  Definition LR_REFILE_GZ_lawSU : Prop :=
   forall m m' d d' ps LA LBL LBL' i g g' s' e' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block),
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    d_h d' = set_nthN i (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
    d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s') e' -> d_arena d' = d_arena d ->
    incl F (GzStateS.gz_blks g) ->
    d_blocks d' = nb ++ LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ LibBlkMap.lrems F (d_blocks d) LBL ->
    LibBlkMap.lbl_rel nb NL ->
    List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
    Permutation (map fst (d_blocks d')) (LibInvD.slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
    GzStateP.gz_handle_inv psegsUS gz_defrep gz_infrep gz_rhinv gz_whinv m' (LibBlkMap.bmap (d_blocks d') LBL') (nthN i ps 0) g' ->
    (forall a, in_block (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d) LBL) a \/ in_block (lib_arena LA) a \/
               (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
    (forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d') LBL') (nthN i ps 0) g' a ->
       ~ in_block (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
       /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
    librep m' d' ps LA LBL'.

  Definition LR_REFILE_DEF_lawSU : Prop :=
   forall m m' d d' ps LA LBL LBL' i z z' ds ds' s' e' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block),
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    d_h d' = set_nthN i (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
    d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s') e' -> d_arena d' = d_arena d ->
    incl F (LibInvD.def_blks ds) ->
    d_blocks d' = nb ++ LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ LibBlkMap.lrems F (d_blocks d) LBL ->
    LibBlkMap.lbl_rel nb NL ->
    List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
    Permutation (map fst (d_blocks d')) (LibInvD.slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
    ZdRdiBlkDefU.dsk_blk ds' ->
                                                                                                     
    (forall HA, srep_def m (LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z ds ->
                srep_def m' (LibBlkMap.bmap (d_blocks d') LBL') HA (nthN i ps 0) z' ds') ->
    (forall a, in_block (LibBlkMap.lrems (LibInvD.def_blks ds) (d_blocks d) LBL) a
               \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
               \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
    (forall a b k, In b (LibInvD.def_blks ds') -> LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
       blk_addr k <= a < blk_addr k + blk_size k ->
       ~ in_block (LibBlkMap.lrems (LibInvD.def_blks ds) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
       /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
                                                                                                                       
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    librep m' d' ps LA LBL'.

  Definition LR_REFILE_INF_lawSU : Prop :=
   forall m m' d d' ps LA LBL LBL' i z z' st st' s' e' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block),
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    d_h d' = set_nthN i (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
    d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s') e' -> d_arena d' = d_arena d ->
    incl F (LibInvD.inf_blks st) ->
    d_blocks d' = nb ++ LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ LibBlkMap.lrems F (d_blocks d) LBL ->
    LibBlkMap.lbl_rel nb NL ->
    List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
    Permutation (map fst (d_blocks d')) (LibInvD.slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
    (forall HA, srep_inf m (LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z st ->
                srep_inf m' (LibBlkMap.bmap (d_blocks d') LBL') HA (nthN i ps 0) z' st') ->
    (forall a, in_block (LibBlkMap.lrems (LibInvD.inf_blks st) (d_blocks d) LBL) a
               \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
               \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
    (forall a b k, In b (LibInvD.inf_blks st') -> LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
       blk_addr k <= a < blk_addr k + blk_size k ->
       ~ in_block (LibBlkMap.lrems (LibInvD.inf_blks st) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
       /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
                                                                                                                       
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    librep m' d' ps LA LBL'.

                                                                           
                                                                            
                                                                           
  Definition arm_postSU (F : actxSU) (k : N) (d : DS) (m : mem) (sv : list word) (gp tp : word)
      (r : Z * DS) (s' : PState) (ms' : machine_state) : Prop :=
    let '(rc0, d4) := r in
    exists (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (loc' : list byte),
      ms' = MS (mkR ra (wz (ac_sp F - SU_DS_FRAME)) gp tp t0 t1 t2 s0 (wz rc0) a0 a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz SU_DEPI) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc' /\ 0 <= rc0 <= 2
      /\ MemInvSU F d4 s' m'
      /\ rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)                                          
      /\ rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) [CB 248 loc']                                                              
      /\ presSU F (winArmSU F) m m'
      /\ arm_frame d d4.

                                                                                                                       
                                                                                             
  Definition gz_roomSU (d : DS) : Prop :=
    1 <= d_steps d
    /\ (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d - 1) g).

  Definition arm_stmtSU (k : N) : Prop :=
    forall (F : actxSU) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (sv : list word) (loc : list byte) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      suactx_ok F -> MemInvSU F d s m -> dinv d -> arm_room d -> d_nbits d = 0 ->
      length sv = 13%nat -> rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
      rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 248 loc] ->
      gp = wz (ac_gp F) -> tp = wz RATP -> frm0 fc ->
      ((28 <= k)%N -> SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX
                      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (d_t d))) ->
      gz_roomSU d ->
      implM psegsUS (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k d) s
            (arm_postSU F k d m sv gp tp)
            (MS (mkR ra (wz (ac_sp F - SU_DS_FRAME)) gp tp t0 t1 t2 (wz (ac_sp F + SU_V_OFF)) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz (SU_ARM_ENTRY k)) fc None m (seg_rom psegsUS)).

                                                                                                     
  Definition arm_stmtSUx (k : N) : Prop :=
    forall (F : actxSU) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (sv : list word) (loc : list byte) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      suactx_ok F -> MemInvSU F d s m -> dinv d -> arm_room d -> d_nbits d = 0 ->
      length sv = 13%nat -> rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
      rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 248 loc] ->
      gp = wz (ac_gp F) -> tp = wz RATP -> frm0 fc ->
      ((28 <= k)%N -> SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX
                      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (d_t d))) ->
      gz_roomSU d ->
      ExitKitUS.exit_kitSU m ->
      implM psegsUS (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k d) s
            (arm_postSU F k d m sv gp tp)
            (MS (mkR ra (wz (ac_sp F - SU_DS_FRAME)) gp tp t0 t1 t2 (wz (ac_sp F + SU_V_OFF)) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz (SU_ARM_ENTRY k)) fc None m (seg_rom psegsUS)).
  Lemma arm_stmtSUx_of : forall k, arm_stmtSU k -> arm_stmtSUx k.
  Proof using Type. intros k H. unfold arm_stmtSUx. unfold arm_stmtSU in H. intros. eapply H; eassumption. Qed.

                                                                                                         
  Definition arm_stmtSUxB (k : N) : Prop :=
    forall (F : actxSU) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (sv : list word) (loc : list byte) (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      suactx_ok F -> MemInvSU F d s m -> dinv d -> arm_room d -> d_nbits d = 0 ->
      length sv = 13%nat -> rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
      rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 248 loc] ->
      gp = wz (ac_gp F) -> tp = wz RATP -> frm0 fc ->
      ((28 <= k)%N -> SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX
                      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (d_t d))) ->
      gz_roomSU d ->
      ExitKitUS.exit_kitSU m -> bud_pre d ->
      implM psegsUS (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k d) s
            (fun r s' ms' => arm_postSU F k d m sv gp tp r s' ms' /\ bud_post (snd r))
            (MS (mkR ra (wz (ac_sp F - SU_DS_FRAME)) gp tp t0 t1 t2 (wz (ac_sp F + SU_V_OFF)) (wz 2) a0 a1 a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz (SU_ARM_ENTRY k)) fc None m (seg_rom psegsUS)).

                                                   
  Lemma arm_postSU_frame : forall F k d m sv gp tp r s' ms', arm_postSU F k d m sv gp tp r s' ms' -> arm_frame d (snd r).
  Proof.
    intros F k d m sv gp tp [rc0 d4] s' ms' H. cbn [snd]. cbn beta iota in H.
    destruct H as (ra & t0 & t1 & t2 & s0 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7 & s8 & s9 & s10
                   & s11 & t3 & t4 & t5 & t6 & FR' & fc' & m' & loc' & _ & _ & _ & _ & _ & _ & _ & AF).
    exact AF.
  Qed.

                                                                                                                             
                                                                                                                                
                                                                     
  Theorem arm_stmtSUxB_of : forall (PS : DS -> Prop) k,
    (forall F d s m, MemInvSU F d s m -> PS d) -> arm_stmtSUx k ->
    bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd PS k ->
    blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd PS k -> arm_stmtSUxB k.
  Proof.
    intros PS k MPS AX BKk BKKk. unfold arm_stmtSUxB.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DI AR NB LSV SV LOC Egp Etp FC FCAP GR XK BPRE.
    pose proof BPRE as [S1 [BP KP]].
    eapply implM_mono.
    - eapply (implM_tall_and psegsUS _ _ _
                (fun p : (Z * DS) * PState => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                              /\ dblk (snd (fst p)))).
      + eapply AX; eassumption.
      + eapply tall_and2.
        * apply (BKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F d s m MI)| exact BP].
        * apply (BKKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F d s m MI)| exact BP| exact KP].
    - intros r s' ms' [PO [BD KD]]. split; [exact PO|].
      pose proof (arm_postSU_frame _ _ _ _ _ _ _ _ _ _ PO) as AF.
      unfold bud_post. split; [| exact KD]. eapply dbud_mono; [exact BD|].
      pose proof (af_steps _ _ AF) as ES. lia.
  Qed.

  Theorem arm_stmtSUxB_of0 : forall k, arm_stmtSUx k ->
    bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) k ->
    blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) k -> arm_stmtSUxB k.
  Proof. intros k AX BKk BKKk. exact (arm_stmtSUxB_of (fun _ => True) k (fun _ _ _ _ _ => I) AX BKk BKKk). Qed.

                                                                           
                                                                                  
                                                                           
                                                                                                                    
  Definition PS_cells0SU (m : mem) (F : actxSU) : Prop :=
    rw_cells psegsUS m (ac_sp F + SU_S_OFF) [C8 (wz fnv_basis); C8 (wz 0); C4 (wz 0)].
  Definition PS_cellsNSU (m : mem) (F : actxSU) (stream : list Z) : Prop :=
    let acc := firstn (Z.to_nat 4194304) stream in
    rw_cells psegsUS m (ac_sp F + SU_S_OFF)
      [C8 (wz (fnv64 acc)); C8 (wz (zlength acc)); C4 (wz (if zlength stream <=? 4194304 then 0 else 1))].

                                                                                                          
  Definition ser_postSU (F : actxSU) (m : mem) (stream : list Z) (d : DS) (s : PState) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc' /\ MemInvSU F d s m' /\ PS_cellsNSU m' F stream
      /\ presSU F (fun a => winVSU F a \/ (ac_sp F + SU_S_OFF <= a < ac_sp F + SU_S_OFF + 20) \/ winTRSU F a) m m'.

  Definition ser_stmtSU (kind : Z) (streamf : DS -> DslZlibS.zobj -> Z -> option (list Z)) : Prop :=
    forall (F : actxSU) (d : DS) (s : PState) (c : vmc) (i : N) (o : DslZlibS.zobj) (n : Z) (stream : list Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      suactx_ok F -> MemInvSUc F d s m c -> dinv d -> PS_cells0SU m F ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |} -> streamf d o n = Some stream ->
      sp = wz (ac_sp F) -> gp = wz (ac_gp F) -> tp = wz RATP -> (ra = wz SU_SER_RA_SNAP \/ ra = wz SU_SER_RA_OBJ) ->
      a0 = wz kind -> a1 = wz (nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (ac_sp F + SU_S_OFF) -> frm0 fc ->
      evt psegsUS (ser_postSU F m stream d s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz SU_DSL_SERIALIZE) fc None m (seg_rom psegsUS)).

                                                                                                 
  Definition ser_def_streamfSU (d : DS) (o : DslZlibS.zobj) (n : Z) : option (list Z) :=
    match o with ZO_def z ds => Some (zser_def (d_t d) n z ds) | _ => None end.
  Definition ser_inf_streamfSU (d : DS) (o : DslZlibS.zobj) (n : Z) : option (list Z) :=
    match o with ZO_inf z st => Some (zser_inf (d_t d) n z st) | _ => None end.
  Definition ser_bytes_streamfSU (d : DS) (o : DslZlibS.zobj) (n : Z) : option (list Z) :=
    match o with ZO_raw bs | ZO_zbuf bs => Some bs | _ => None end.
  Definition ser_gz_streamfSU (d : DS) (o : DslZlibS.zobj) (n : Z) : option (list Z) :=
    match o with ZO_gz g => Some (zser_gz (d_t d) n g) | _ => None end.
  Definition ser_fd_streamfSU (d : DS) (o : DslZlibS.zobj) (n : Z) : option (list Z) :=
    match o with ZO_fd _ => Some (zser_fd (d_t d) n) | _ => None end.

                                                                           
                                                                                       
                                                                           
                                                                                                                               
                                                                                                          
                                                                                                                                           
                                                                                                                            
                                                                                                                       
                                                                                                            
  Definition LR_SLOT_DEF_lawSU : Prop :=
   forall m d ps LA LBL i z ds,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
                                                                                                                             
                                                                                                            
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_def m (LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z ds
      /\ forall m' d' LBL' z' ds' s' e' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s') e' -> d_arena d' = d_arena d ->
        incl F (LibInvD.def_blks ds) ->
        d_blocks d' = nb ++ LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ LibBlkMap.lrems F (d_blocks d) LBL ->
        LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (LibInvD.slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
        ZdRdiBlkDefU.dsk_blk ds' ->
        srep_def m' (LibBlkMap.bmap (d_blocks d') LBL') HA (nthN i ps 0) z' ds' ->
        (forall a, in_block (LibBlkMap.lrems (LibInvD.def_blks ds) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (LibInvD.def_blks ds') -> LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (LibBlkMap.lrems (LibInvD.def_blks ds) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
           /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librep m' d' ps LA LBL'.

                                                                                                                           
                                                                                                                              
                                                                                                                             
                                                                                                                          
                                                                                                                          
                                                                                                                           
                                                                                                                            
                                               
  Definition LR_SLOT_INF_lawSU : Prop :=
   forall m d ps LA LBL i z st,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
                                                                                                                       
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_inf m (LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z st /\ trep m (d_t d) LA HA
                       
      /\ (forall m' d' LBL' z' st' s' e' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s') e' -> d_arena d' = d_arena d ->
        incl F (LibInvD.inf_blks st) ->
        d_blocks d' = nb ++ LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ LibBlkMap.lrems F (d_blocks d) LBL ->
        LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (LibInvD.slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
        srep_inf m' (LibBlkMap.bmap (d_blocks d') LBL') HA (nthN i ps 0) z' st' ->
        (forall a, in_block (LibBlkMap.lrems (LibInvD.inf_blks st) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (LibInvD.inf_blks st') -> LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (LibBlkMap.lrems (LibInvD.inf_blks st) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
           /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librep m' d' ps LA LBL')
                      
      /\ (forall m' d' LBL' z' st' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block),
        is_head st <> 0 ->
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) -> DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d) ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        map fst (DslZlibS.zt_heads (d_t d')) = map fst (DslZlibS.zt_heads (d_t d)) ->
        (forall k g, k <> is_head st -> (In (k, g) (DslZlibS.zt_heads (d_t d')) <-> In (k, g) (DslZlibS.zt_heads (d_t d)))) ->
        trep m' (d_t d') LA HA ->
        (forall a, tfp (d_t d') LA HA a -> tfp (d_t d) LA HA a \/ hfp (d_t d) LA HA (is_head st) a) ->
        incl F (LibInvD.inf_blks st) ->
        d_blocks d' = nb ++ LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ LibBlkMap.lrems F (d_blocks d) LBL ->
        LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (LibInvD.slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
        srep_inf m' (LibBlkMap.bmap (d_blocks d') LBL') HA (nthN i ps 0) z' st' ->
        (forall a, in_block (LibBlkMap.lrems (LibInvD.inf_blks st) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
                       /\ ~ (tfp (d_t d) LA HA a /\ hfp (d_t d) LA HA (is_head st) a))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (LibInvD.inf_blks st') -> LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (LibBlkMap.lrems (LibInvD.inf_blks st) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
           /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librep m' d' ps LA LBL').

                                                                                                                                         
                                                                                                                          
                                                                                                                              
                                                                                                       
  Definition LR_SLOT_DEFHDR_lawSU : Prop :=
   forall m d ps LA LBL i z ds,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
                                                                                                                       
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_def m (LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z ds /\ trep m (d_t d) LA HA
      /\ forall m' d' LBL' z' ds' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block) (HA' : Z -> option Z),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) -> DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d) ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        (forall k h, nth_error (DslZlibS.zt_heads (d_t d)) k = Some h -> nth_error (DslZlibS.zt_heads (d_t d')) k = Some h) ->
        incl F (LibInvD.def_blks ds) ->
        d_blocks d' = nb ++ LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ LibBlkMap.lrems F (d_blocks d) LBL ->
        LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (LibInvD.slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
        ZdRdiBlkDefU.dsk_blk ds' ->
        (forall a h, HA a = Some h -> HA' a = Some h) ->
        trep m' (d_t d') LA HA' ->
        srep_def m' (LibBlkMap.bmap (d_blocks d') LBL') HA' (nthN i ps 0) z' ds' ->
        (forall a, tfp (d_t d') LA HA' a -> tfp (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arena LA) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> blk_addr blk + 16)
            /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
            /\ ~ in_block (LibBlkMap.lrems (LibInvD.def_blks ds) (d_blocks d) LBL) a)) ->
        (forall a, in_block (LibBlkMap.lrems (LibInvD.def_blks ds) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (LibInvD.def_blks ds') -> LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (LibBlkMap.lrems (LibInvD.def_blks ds) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
           /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librep m' d' ps LA LBL'.

  Definition LR_SLOT_INFHDR_lawSU : Prop :=
   forall m d ps LA LBL i z st,
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
                                                                                                                       
    (exists (s : PState) (LB : list block), RHEAP s (LB ++ LA ++ LBL) m) ->
    exists HA : Z -> option Z,
      srep_inf m (LibBlkMap.bmap (d_blocks d) LBL) HA (nthN i ps 0) z st /\ trep m (d_t d) LA HA
      /\ forall m' d' LBL' z' st' (F : list N) (nb : list (N * (bptr * Z))) (NL : list block) (HA' : Z -> option Z),
        d_h d' = set_nthN i (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := h_n (nthN i (d_h d) h_empty) |} ->
        d_arena d' = d_arena d ->
        DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d) -> DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d) ->
        DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d) ->
        (forall k h, nth_error (DslZlibS.zt_heads (d_t d)) k = Some h -> nth_error (DslZlibS.zt_heads (d_t d')) k = Some h) ->
        incl F (LibInvD.inf_blks st) ->
        d_blocks d' = nb ++ LibBlkMap.brems F (d_blocks d) -> LBL' = NL ++ LibBlkMap.lrems F (d_blocks d) LBL ->
        LibBlkMap.lbl_rel nb NL ->
        List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
        Permutation (map fst (d_blocks d')) (LibInvD.slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
        (forall a h, HA a = Some h -> HA' a = Some h) ->
        trep m' (d_t d') LA HA' ->
        srep_inf m' (LibBlkMap.bmap (d_blocks d') LBL') HA' (nthN i ps 0) z' st' ->
                                                                                                                                    
                                                                
        (forall a, tfp (d_t d') LA HA' a -> tfp (d_t d) LA HA a \/
           ((exists blk, In blk (lib_arena LA) /\ blk_addr blk <= a < blk_addr blk + blk_size blk
                         /\ forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> blk_addr blk + 16)
            /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
            /\ ~ in_block (LibBlkMap.lrems (LibInvD.inf_blks st) (d_blocks d) LBL) a)) ->
                                                                                                                                       
        (forall a, in_block (LibBlkMap.lrems (LibInvD.inf_blks st) (d_blocks d) LBL) a
                   \/ (in_block (lib_arena LA) a /\ ~ (nthN i ps 0 <= a < nthN i ps 0 + 112)
                       /\ ~ (tfp (d_t d') LA HA' a /\ ~ tfp (d_t d) LA HA a))
                   \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
        (forall a b k, In b (LibInvD.inf_blks st') -> LibBlkMap.bmap (d_blocks d') LBL' b = Some k ->
           blk_addr k <= a < blk_addr k + blk_size k ->
           ~ in_block (LibBlkMap.lrems (LibInvD.inf_blks st) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
           /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
        librep m' d' ps LA LBL'.

                                                                                                                                     
                                           
  Definition LR_ZTINV_lawSU : Prop := forall m d ps LA LBL, librep m d ps LA LBL -> ZtInvU.ztinv d.
                                                                                                                                              
                                                                                                                             
                                                                                                               
                                                                                                                       
  Definition LR_BLKS_lawSU : Prop := forall m d ps LA LBL, librep m d ps LA LBL ->
      Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) /\ LibBlkMap.lbl_rel (d_blocks d) LBL.

                                                                                                                            
                                                                                                                              
                                                            
  Definition LR_DROP_GZ_lawSU : Prop :=
   forall m m' d d' ps LA LBL i g s' e',
    librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    d_h d' = set_nthN i (d_h d) h_empty ->
    d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s') e' -> d_arena d' = d_arena d ->
    d_blocks d' = LibBlkMap.brems (GzStateS.gz_blks g) (d_blocks d) ->
    List.NoDup (map fst (d_blocks d)) ->
    Permutation (map fst (d_blocks d')) (LibInvD.slots_blks (d_h d')) -> ZtInvU.ztinv d' ->
    (forall a, in_block (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d) LBL) a \/ in_block (lib_arena LA) a \/
               (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
    librep m' d' (set_nthN i ps 0) LA (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d) LBL).

  Record arm_machSU : Prop := mkArmMachSU {
    lr_frame : LR_FRAME_lawSU;
    lr_frame_s : LR_FRAME_S_lawSU;
    lr_vm : LR_VM_lawSU;
    lr_clear : LR_CLEAR_lawSU;
    lr_arena : LR_ARENA_lawSU;
    lr_begin : LR_BEGIN_lawSU;
    lr_empty : LR_EMPTY_lawSU;
    lr_statics : LR_STATICS_lawSU;
    lr_fa_ready : LR_FA_READY_lawSU;
    lr_bytes : LR_BYTES_lawSU;
    lr_kinds : LR_KINDS_lawSU;
    lr_hp_none : LR_HP_NONE_lawSU;
    lr_hp_some : LR_HP_SOME_lawSU;
    lr_hp_nz : LR_HP_NZ_lawSU;
    lr_zstrm : LR_ZSTRM_lawSU;
    lr_ser_nowin13 : LR_SER_NOWIN13_lawSU;
    lr_refile_gz : LR_REFILE_GZ_lawSU;               
    lr_refile_def : LR_REFILE_DEF_lawSU;             
    lr_refile_inf : LR_REFILE_INF_lawSU;             
    am_step : forall k, (k < 59)%N -> k <> 27%N -> arm_stmtSUxB k;                                        
    am_ser_def  : ser_stmtSU K_DEF  ser_def_streamfSU;
    am_ser_inf  : ser_stmtSU K_INF  ser_inf_streamfSU;
    am_ser_raw  : ser_stmtSU K_RAW  ser_bytes_streamfSU;
    am_ser_zbuf : ser_stmtSU K_ZBUF ser_bytes_streamfSU;
    am_ser_gz   : ser_stmtSU K_GZ   ser_gz_streamfSU;
    am_ser_fd   : ser_stmtSU K_FD   ser_fd_streamfSU;
                                        
    lr_slot_def : LR_SLOT_DEF_lawSU;  lr_slot_inf : LR_SLOT_INF_lawSU;
    lr_slot_defhdr : LR_SLOT_DEFHDR_lawSU;  lr_slot_infhdr : LR_SLOT_INFHDR_lawSU;
    lr_ztinv : LR_ZTINV_lawSU;  lr_blks : LR_BLKS_lawSU;  lr_drop_gz : LR_DROP_GZ_lawSU
  }.
End ArmStmtSU.

                                                                                   
Definition SER_STACK_SU : Z := 16384.
