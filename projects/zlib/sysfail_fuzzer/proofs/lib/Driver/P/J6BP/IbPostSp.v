(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InfBack. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel Require InfBackO InfBackStart.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiBackStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec CatSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require IbCtx6p IbLeaveF6p.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module OC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ibst := (@InfBack.bst ZArmsGen.ib_inst ZArmsGen.ib_outst).

 
Definition bk_opost (b : ibst) : Prop :=
  let w := InfBack.b_w b in let s := w_s w in let r := w_r w in
  ZIface.arr_len (InflateState.is_window s) = 32768
  /\ (ZArmsGen.ibo_stopped (InfBack.b_o b) = 0 \/ ZArmsGen.ibo_stopped (InfBack.b_o b) = 1)
  /\ (ir_left r = InflateState.is_wsize s ->
        0 <= ZArmsGen.ibo_total (InfBack.b_o b) <= DslZlib.IB_OUT_MAX + 32768
        /\ 0 <= ZArmsGen.ibo_calls (InfBack.b_o b) < 2 ^ 63)
  /\ - 2 ^ 31 <= ir_ret r < 2 ^ 31.

Section Post.
  Context {rc : runConstT}.

   
  Definition ib_post_q (L : N -> option block) (LB : list block) (st : PState) (m : mem) (F : bvmap 5 word)
             (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab pv S w cp inp : Z) (pad : word)
             (ist : InflateState.inflate_state) (res : InfBack.ib_result) (ms' : machine_state) : Prop :=
    exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem) (errv' : word)
           (j1' j2' : list byte),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (InfBack.ibr_rc res)) a1 a2 a3 a4 a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ frm0 fc' /\ -2^31 <= InfBack.ibr_rc res < 2^31
      /\ RHEAP st LB m' /\ rw_cells psegsS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ mem_inv psegsS m'
      /\ stk psegsS m' lo (bv_unsigned sp)
      /\ rpres LB (bv_unsigned sp) (ZiBackStmtDP.zbX L pv cp w ist) m m'
      /\ rw_cells psegsS m' pv (ZiBackStmtDP.zstrm_back_cells j1' S j2')
      /\ rw_cells psegsS m' w [CB (Z.to_nat ZiBackStmtDP.WIN_P) (to_bytes (arr_slice (InfBack.ibr_win res) 0 ZiBackStmtDP.WIN_P))]
      /\ rw_cells psegsS m' cp (ZiBackStmtDP.ibctx_cells inp (InfBack.ibr_ins res) (InfBack.ibr_outs res) pad)
      /\ ZiBackStmtDP.ibout_rng (InfBack.ibr_outs res)
      /\ arr_len (InfBack.ibr_win res) = ZiBackStmtDP.WIN_P
      /\ (forall j, 0 <= j < ZiBackStmtDP.WIN_P -> 0 <= arr_get (InfBack.ibr_win res) j < 256).

  Definition ib_post_stmt : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (errv : word) (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv S w cp inp nin : Z) (j1 j2 : list byte) (pad : word) (ist : InflateState.inflate_state)
           (win : arr) (in_null : bool) (bytes : list Z) (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst)
           (v : IbCtx6p.ibcv) (R' : bvmap 5 word) (M' Mp : mem) (b' : ibst) (I1 : Z),
       
      ZRepP.grant_at L (InflateState.is_self_blk ist) S ZiBackStmtDP.ISTATE_SIZE ->
      (forall b blk, In b (LibInvD.inf_blks ist) -> L b = Some blk -> In blk LB) ->
      RHEAP st LB m -> rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp ->
      bv_unsigned sp <= ab -> ab <= 2^47 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      bv_unsigned sp <= pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
      rw_cells psegsS m pv (ZiBackStmtDP.zstrm_back_in_cells nin (zlength bytes) j1 S j2) ->
      rw_cells psegsS m w [CB (Z.to_nat ZiBackStmtDP.WIN_P) (to_bytes (arr_slice win 0 ZiBackStmtDP.WIN_P))] ->
      (exists b, In b LB /\ blk_addr b <= w /\ w + ZiBackStmtDP.WIN_P <= blk_addr b + blk_size b) ->
      rw_cells psegsS m cp (ZiBackStmtDP.ibctx_cells inp ic oc pad) ->
      bv_unsigned sp <= cp -> cp + ZiBackStmtDP.IBC_SIZE <= ab ->
       
      IbCtx6p.ibctx v -> IbCtx6p.bc_sp v = bv_unsigned sp -> IbCtx6p.bc_ZP v = pv -> IbCtx6p.bc_S v = S ->
      IbCtx6p.bc_CP v = cp -> IbCtx6p.bc_W v = w -> IbCtx6p.bc_WN v = ZiBackStmtDP.WIN_P -> IbCtx6p.bc_INP v = inp ->
      IbCtx6p.bc_R0 v = mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 ZiBackStmtDP.P_IB_IN) (Z_to_bv 64 cp)
                           (Z_to_bv 64 ZiBackStmtDP.P_IB_OUT) (Z_to_bv 64 cp) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6 ->
       
      OC.msteps DPSImg.psegsS
        (@OP.mkst (OP.mkFP F fc) (IbCtx6p.bc_R0 v) (Z_to_bv 64 ZiBackStmtDP.P_INFLATEBACK) m Segs6p.s6p_rom)
        (@OP.mkst (OP.mkFP F fc) R' (OP.getr (IbCtx6p.bc_R0 v) 1) M' Segs6p.s6p_rom) ->
       
      IbCtx6p.ib_mframe v m Mp ->
       
      InfBack.back_loop ZArmsGen.ib_in ZArmsGen.ib_out (16 * (ZiBackStmtDP.ib_in_n bytes ic + 16))
        (InfBackStart.ib_start ist win in_null bytes ic oc) = b' ->
      IbCtx6p.IBMEM v b' I1 Mp -> InfBackO.bk_oinv b' ->
      OP.getr R' 10 = Z_to_bv 64 (ir_ret (w_r (InfBack.b_w (InfBack.back_leave ZArmsGen.ib_out b')))) ->
      OP.getr R' 2 = Z_to_bv 64 (IbCtx6p.bc_sp v) -> IbLeaveF6p.ibsaved_ok v R' ->
      MemRel.cell DPSImg.psegsS M' (IbCtx6p.bc_CP v + 16) 8
        (ZArmsGen.ibo_total (InfBack.b_o (InfBack.back_leave ZArmsGen.ib_out b'))) ->
      MemRel.cell DPSImg.psegsS M' (IbCtx6p.bc_CP v + 24) 8
        (ZArmsGen.ibo_calls (InfBack.b_o (InfBack.back_leave ZArmsGen.ib_out b'))) ->
      MemRel.cell DPSImg.psegsS M' (IbCtx6p.bc_CP v + 32) 4
        (ZArmsGen.ibo_stopped (InfBack.b_o (InfBack.back_leave ZArmsGen.ib_out b'))) ->
      MemRel.cell DPSImg.psegsS M' (IbCtx6p.bc_CP v + 40) 8
        (ZArmsGen.ibo_h (InfBack.b_o (InfBack.back_leave ZArmsGen.ib_out b'))) ->
      (forall x : word, ~ (IbCtx6p.bc_CP v + 16 <= bv_unsigned x < IbCtx6p.bc_CP v + 36) ->
         ~ (IbCtx6p.bc_CP v + 40 <= bv_unsigned x < IbCtx6p.bc_CP v + 48) ->
         ~ (IbCtx6p.bc_ZP v <= bv_unsigned x < IbCtx6p.bc_ZP v + 12) -> M' x = Mp x) ->
       
      OP.getr R' 3 = gp -> OP.getr R' 4 = tp ->
      

      (forall x : word, pv + 56 <= bv_unsigned x < pv + 88 \/ cp + 36 <= bv_unsigned x < cp + 40 -> Mp x = m x) ->
       
      bk_opost b' ->
      evt psegsS
        (ib_post_q L LB st m F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv S w cp inp pad ist
           (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist win in_null bytes ic oc
              (ZiBackStmtDP.ib_in_n bytes ic)))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 ZiBackStmtDP.P_IB_IN) (Z_to_bv 64 cp)
                 (Z_to_bv 64 ZiBackStmtDP.P_IB_OUT) (Z_to_bv 64 cp) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ZiBackStmtDP.P_INFLATEBACK) fc None m (seg_rom psegsS)).
End Post.
