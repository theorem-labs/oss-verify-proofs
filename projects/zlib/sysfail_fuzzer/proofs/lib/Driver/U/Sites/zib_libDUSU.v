(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InfBack.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookU ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition U_INFLATEBACKINIT_ : Z := AddrUS.f_inflateBackInit_.
Definition U_INFLATEBACK : Z := AddrUS.f_inflateBack.
Definition U_INFLATEBACKEND : Z := AddrUS.f_inflateBackEnd.
 
Definition U_IB_IN : Z := AddrUS.f_ib_in.
Definition U_IB_OUT : Z := AddrUS.f_ib_out.
 
Definition WIN_U : Z := Z.of_N SC_WIN.
 
Definition ISTATE_SIZE : Z := SIZEOF_inflate_state.



Definition zstrm_back_cells (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [CB 56 j1; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 ZiStmtDU.U_FA_ZALLOC_HOOK''); C8 (Z_to_bv 64 ZiStmtDU.U_FA_ZFREE_HOOK'');
   C8 (Z_to_bv 64 0); CB 24 j2].
 
Definition zstrm_back_in_cells (nin ain : Z) (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [C8 (Z_to_bv 64 nin); C4 (Z_to_bv 64 ain); CB 44 j1; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 ZiStmtDU.U_FA_ZALLOC_HOOK'');
   C8 (Z_to_bv 64 ZiStmtDU.U_FA_ZFREE_HOOK''); C8 (Z_to_bv 64 0); CB 24 j2].



Definition IBC_SIZE : Z := 48.
Definition ibctx_cells (inp : Z) (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst) (pad : word) : list cell :=
  [C8 (Z_to_bv 64 inp); C4 (Z_to_bv 64 (zlength (snd ic))); C4 (Z_to_bv 64 (if fst ic then 1 else 0));
   C8 (Z_to_bv 64 (ZArmsGen.ibo_total oc)); C8 (Z_to_bv 64 (ZArmsGen.ibo_calls oc)); C4 (Z_to_bv 64 (ZArmsGen.ibo_stopped oc));
   C4 pad; C8 (Z_to_bv 64 (ZArmsGen.ibo_h oc))].
 
Definition ibctx_ok (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst) : Prop :=
  zlength (snd ic) < 2^32 /\ Forall (fun b => 0 <= b < 256) (snd ic)
  /\ 0 <= ZArmsGen.ibo_total oc <= IB_OUT_MAX /\ 0 <= ZArmsGen.ibo_calls oc < 2^62
  /\ (ZArmsGen.ibo_stopped oc = 0 \/ ZArmsGen.ibo_stopped oc = 1) /\ 0 <= ZArmsGen.ibo_h oc < 2^64.


Definition ibout_rng (oc : ZArmsGen.ib_outst) : Prop :=
  0 <= ZArmsGen.ibo_total oc <= IB_OUT_MAX + WIN_U /\ 0 <= ZArmsGen.ibo_calls oc < 2^63
  /\ (ZArmsGen.ibo_stopped oc = 0 \/ ZArmsGen.ibo_stopped oc = 1) /\ 0 <= ZArmsGen.ibo_h oc < 2^64.



Definition ib_in_n (bytes : list Z) (ic : ZArmsGen.ib_inst) : Z :=
  zlength bytes + (if fst ic then 0 else zlength (snd ic)).

Section ZiBackStmtDUSU.
  Context {rc : runConstT}.
  

  Variable brep_inf : mem -> (N -> option block) -> Z -> Z -> inflate_state -> Prop.

   
  Definition brep_laws : Prop :=
    (forall m m' L S w ist, brep_inf m L S w ist ->
       (forall a, fp_blks L (inf_blks ist) a -> m' (wa a) = m (wa a)) -> brep_inf m' L S w ist)
    /\ (forall m L L' S w ist, brep_inf m L S w ist ->
       (forall b, In b (inf_blks ist) -> L' b = L b) -> brep_inf m L' S w ist).

  

  Definition zbiX (pv : Z) (a : Z) : Prop := ZiStmtDU.ziiX pv a.

  

  Definition inflateBackInit_stmtSU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv w wb : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
      lbl_rel (d_blocks d) LBL -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDU.ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
       
      rw_cells psegsUS m pv ZiStmtDU.fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= 2^64 ->
      bv_unsigned sp <= pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= ab ->
       
      0 < w < 2^64 -> 8 <= wb <= 15 ->
      implM psegsUS (zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, z1, rcv) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc'
              
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDU.ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
              
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried /\ ps_so st' = ps_so st
             /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (zbiX pv) m m'
             /\ -2^31 <= rcv < 2^31
             /\ match os with
                | Some ist => rcv = Z_OK /\ Permutation (map fst nb) (inf_blks ist) /\ 0 < is_wsize ist <= WIN_U
                              /\ is_wnext ist = 0 /\ is_sane ist = 1    
                              /\ exists (S : Z) (j1 j2 : list byte),
                                   ZRepU.grant_at (bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk ist) S ISTATE_SIZE
                                   /\ rw_cells psegsUS m' pv (zstrm_back_cells j1 S j2)
                                   /\ brep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) S w ist
                | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsUS m' pv ZiStmtDU.fresh_zstream_cells'
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 w) (Z_to_bv 64 ZiStmtDU.U_ZLIB_VERSION_STR')
                 (Z_to_bv 64 ZiStmtDU.ZSTRM_SIZE') a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATEBACKINIT_) fc None m (seg_rom psegsUS)).

  

  Definition zbX (L : N -> option block) (pv cp w : Z) (ist : inflate_state) (a : Z) : Prop :=
    fp_strm pv a \/ (cp <= a < cp + IBC_SIZE) \/ (w <= a < w + WIN_U) \/ fp_blks L (inf_blks ist) a.

  

  Definition inflateBack_stmtSU : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv S w cp inp nin : Z) (j1 j2 : list byte) (pad : word) (ist : inflate_state) (win : arr) (in_null : bool) (bytes : list Z)
           (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst),
       
      brep_inf m L S w ist -> ZRepU.grant_at L (is_self_blk ist) S ISTATE_SIZE ->
      (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) ->
      RHEAP st LB m -> rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
       
      0 < pv -> pv mod 8 = 0 -> pv + ZiStmtDU.ZSTRM_SIZE' <= 2^64 -> bv_unsigned sp <= pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= ab ->
      rw_cells psegsUS m pv (zstrm_back_in_cells nin (zlength bytes) j1 S j2) ->
      (in_null = true <-> nin = 0) -> (in_null = true -> bytes = []) ->
      (in_null = false -> fst ic = true) ->    
      (in_null = false -> bytes_at psegsUS m nin (to_bytes bytes) /\ 0 < nin /\ nin + zlength bytes <= 2^64) ->
      zlength bytes < 2^32 -> Forall (fun b => 0 <= b < 256) bytes ->
      ib_in_n bytes ic < 2^31 -> zlength (snd ic) < 2^31 ->    
       
      rw_cells psegsUS m w [CB (Z.to_nat WIN_U) (to_bytes (arr_slice win 0 WIN_U))] -> 0 < w -> w + WIN_U <= 2^64 ->
      (exists b, In b LB /\ blk_addr b <= w /\ w + WIN_U <= blk_addr b + blk_size b) ->
      0 < is_wsize ist <= WIN_U ->
      arr_len win = WIN_U -> (forall j, 0 <= arr_get win j < 256) ->    
      is_wnext ist = 0 -> is_sane ist = 1 ->    
       
      rw_cells psegsUS m cp (ibctx_cells inp ic oc pad) -> 0 < cp -> cp mod 8 = 0 -> cp + IBC_SIZE <= 2^64 ->
      bv_unsigned sp <= cp -> cp + IBC_SIZE <= ab ->
      ibctx_ok ic oc -> bytes_at psegsUS m inp (to_bytes (snd ic)) -> 0 < inp -> inp + zlength (snd ic) <= 2^64 ->
      (bv_unsigned sp <= inp \/ inp + zlength (snd ic) <= lo) -> inp + zlength (snd ic) < 2^63 ->    
      (in_null = false -> (bv_unsigned sp <= nin \/ nin + zlength bytes <= lo) /\ nin + zlength bytes < 2^63) ->
      ZArmsGen.ibo_calls oc <= ZArmsGen.ibo_total oc ->    
       
      (pv + ZiStmtDU.ZSTRM_SIZE' <= cp \/ cp + IBC_SIZE <= pv) -> (pv + ZiStmtDU.ZSTRM_SIZE' <= w \/ w + WIN_U <= pv) ->
      (cp + IBC_SIZE <= w \/ w + WIN_U <= cp) ->
      (forall a, fp_blks L (inf_blks ist) a -> ~ fp_strm pv a /\ ~ (cp <= a < cp + IBC_SIZE) /\ ~ (w <= a < w + WIN_U)) ->
      (forall a, inp <= a < inp + zlength (snd ic) -> ~ zbX L pv cp w ist a) ->
      (in_null = false -> forall a, nin <= a < nin + zlength bytes -> ~ zbX L pv cp w ist a) ->
      (zlength (snd ic) = 0 -> ~ zbX L pv cp w ist inp) ->    
      (in_null = false -> bytes = [] -> ~ zbX L pv cp w ist nin) ->
      ArmStmtSU.prelro_cells0 m ->    
      evt psegsUS
        (fun ms' => let res := InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist win in_null bytes ic oc (ib_in_n bytes ic) in
           exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem) (j1' j2' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (InfBack.ibr_rc res)) a1 a2 a3 a4 a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc' /\ -2^31 <= InfBack.ibr_rc res < 2^31
             /\ RHEAP st LB m' /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp)
             /\ rpres LB (bv_unsigned sp) (zbX L pv cp w ist) m m'
             /\ rw_cells psegsUS m' pv (zstrm_back_cells j1' S j2')
             /\ rw_cells psegsUS m' w [CB (Z.to_nat WIN_U) (to_bytes (arr_slice (InfBack.ibr_win res) 0 WIN_U))]
             /\ rw_cells psegsUS m' cp (ibctx_cells inp (InfBack.ibr_ins res) (InfBack.ibr_outs res) pad)
             /\ ibout_rng (InfBack.ibr_outs res)
             /\ arr_len (InfBack.ibr_win res) = WIN_U /\ (forall j, 0 <= arr_get (InfBack.ibr_win res) j < 256))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 U_IB_IN) (Z_to_bv 64 cp) (Z_to_bv 64 U_IB_OUT) (Z_to_bv 64 cp)
                 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_INFLATEBACK) fc None m (seg_rom psegsUS)).

  

  Definition inflateBackEnd_stmtSU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv S : Z) (errv : word) (j1 j2 : list byte) (ist : inflate_state) (z : zstrm) (blk : block),
      RHEAP st (LB ++ LBL) m -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
      lbl_rel (d_blocks d) LBL -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
       
      bmap (d_blocks d) LBL (is_self_blk ist) = Some blk -> S = blk_addr blk + HookU.HOOK_HDR ->
       
      rw_cells psegsUS m pv (zstrm_back_cells j1 S j2) -> pv mod 8 = 0 -> 0 < pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= 2^64 ->
      bv_unsigned sp <= pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= ab ->
      implM psegsUS (zliftD raw_malloc raw_free req_fa G0 (fun hk => InfBack.inflateBackEnd_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(z', rcv) := res in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc' /\ rcv = Z_OK
             /\ d' = sd_blocks d (blk_remove (is_self_blk ist) (d_blocks d))
              
             /\ lbl_rel (blk_remove (is_self_blk ist) (d_blocks d)) (lb_remove (blk_id blk) LBL)
             /\ RHEAP st' (LB ++ lb_remove (blk_id blk) LBL) m' /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried /\ ps_so st' = ps_so st
             /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegsUS m' pv (zstrm_back_cells j1 0 j2)
             /\ rpres (LB ++ lb_remove (blk_id blk) LBL) (bv_unsigned sp) (fp_strm pv) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATEBACKEND) fc None m (seg_rom psegsUS)).

   
  Record zib_libDUSU : Prop := mkZibLibDUSU {
    zib_laws : brep_laws;
    zib_init : inflateBackInit_stmtSU;
    zib_back : inflateBack_stmtSU;
    zib_end : inflateBackEnd_stmtSU
  }.
End ZiBackStmtDUSU.

 
 
 


Definition bstate_cells (j0 j1 jp j3 j3' j4 : list byte) (w : Z) (ist : inflate_state) : list cell :=
  [CB 32 j0; C4 (Z_to_bv 64 (is_dmax ist)); CB 32 j1; C4 (Z_to_bv 64 (is_wbits ist)); C4 (Z_to_bv 64 (is_wsize ist));
   C4 (Z_to_bv 64 (is_whave ist)); C4 (Z_to_bv 64 (is_wnext ist)); CB 4 jp; C8 (Z_to_bv 64 w); CB 4000 j3; CB 3064 j3';
   C4 (Z_to_bv 64 (is_sane ist)); CB 12 j4].
Lemma brep_layout :
  32 = AddrUS.o_inflate_state__dmax /\ 32 + 4 + 32 = AddrUS.o_inflate_state__wbits /\ 72 = AddrUS.o_inflate_state__wsize
  /\ 76 = AddrUS.o_inflate_state__whave /\ 80 = AddrUS.o_inflate_state__wnext /\ 84 + 4 = AddrUS.o_inflate_state__window
  /\ 96 + 4000 + 3064 = AddrUS.o_inflate_state__sane /\ 7160 + 4 + 12 = AddrUS.osz_inflate_state
  /\ AddrUS.osz_inflate_state = ISTATE_SIZE.
Proof. repeat split. Qed.
Lemma bstate_cells_size : forall j0 j1 jp j3 j3' j4 w ist, Z.of_nat (cells_size (bstate_cells j0 j1 jp j3 j3' j4 w ist)) = 7176.
Proof. reflexivity. Qed.

Section Rep.
  Context {rc : runConstT}.
  Definition brep_infU (m : mem) (L : N -> option block) (S w : Z) (ist : inflate_state) : Prop :=
    ZRepU.grant_at L (is_self_blk ist) S ISTATE_SIZE /\ is_window_blk ist = None
    /\ exists j0 j1 jp j3 j3' j4, rw_cells psegsUS m S (bstate_cells j0 j1 jp j3 j3' j4 w ist)
    /\ arr_len (is_lens ist) = 320 /\ arr_len (is_work ist) = 288 /\ arr_len (is_codes ist) = 1444.
  Lemma inf_blks_back : forall ist, is_window_blk ist = None -> inf_blks ist = [is_self_blk ist].
  Proof. intros ist H. unfold inf_blks. rewrite H. reflexivity. Qed.
End Rep.

 
Definition zib_libDUSU_stmt {rc : runConstT} : Prop := zib_libDUSU brep_infU.
