(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InfBack InfBackArrs1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel Require InfBackStart.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmtDU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiBackStmtDU ZiBackRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6B Require IbCtx6 IbEntry2.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section E3.
  Context {rc : runConstT}.

   
  Definition ib_cv (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
             (pv S w cp inp nin : Z) (bytes : list Z) (ic : ZArmsGen.ib_inst) : IbCtx6.ibcv :=
    IbCtx6.IBCV (bv_unsigned sp)
      (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 ZiBackStmtDU.U_IB_IN) (Z_to_bv 64 cp)
           (Z_to_bv 64 ZiBackStmtDU.U_IB_OUT) (Z_to_bv 64 cp) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      pv S cp w ZiBackStmtDU.WIN_U nin inp (zlength (snd ic)) (zlength bytes).

  Definition ib_e3_stmt : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv S w cp inp nin : Z) (j1 j2 : list byte) (pad : word) (ist : inflate_state) (win : arr)
           (in_null : bool) (bytes : list Z) (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst),
       
      ZiBackRepU.brep_infU m L S w ist -> ZRepU.grant_at L (is_self_blk ist) S ZiBackStmtDU.ISTATE_SIZE ->
      (forall b blk, In b (LibInvD.inf_blks ist) -> L b = Some blk -> In blk LB) ->
      RHEAP st LB m -> rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 < pv -> pv mod 8 = 0 -> pv + ZiStmtDU.ZSTRM_SIZE' <= 2^64 -> bv_unsigned sp <= pv -> pv + ZiStmtDU.ZSTRM_SIZE' <= ab ->
      rw_cells psegsUS m pv (ZiBackStmtDU.zstrm_back_in_cells nin (zlength bytes) j1 S j2) ->
      (in_null = true <-> nin = 0) -> (in_null = true -> bytes = []) ->
      (in_null = false -> fst ic = true) ->
      (in_null = false -> bytes_at psegsUS m nin (to_bytes bytes) /\ 0 < nin /\ nin + zlength bytes <= 2^64) ->
      zlength bytes < 2^32 -> Forall (fun b => 0 <= b < 256) bytes ->
      ZiBackStmtDU.ib_in_n bytes ic < 2^31 -> zlength (snd ic) < 2^31 ->
      rw_cells psegsUS m w [CB (Z.to_nat ZiBackStmtDU.WIN_U) (to_bytes (arr_slice win 0 ZiBackStmtDU.WIN_U))] -> 0 < w ->
      w + ZiBackStmtDU.WIN_U <= 2^64 ->
      (exists b, In b LB /\ blk_addr b <= w /\ w + ZiBackStmtDU.WIN_U <= blk_addr b + blk_size b) ->
      0 < is_wsize ist <= ZiBackStmtDU.WIN_U ->
      arr_len win = ZiBackStmtDU.WIN_U -> (forall j, 0 <= arr_get win j < 256) ->
      is_wnext ist = 0 -> is_sane ist = 1 ->
      rw_cells psegsUS m cp (ZiBackStmtDU.ibctx_cells inp ic oc pad) -> 0 < cp -> cp mod 8 = 0 ->
      cp + ZiBackStmtDU.IBC_SIZE <= 2^64 -> bv_unsigned sp <= cp -> cp + ZiBackStmtDU.IBC_SIZE <= ab ->
      ZiBackStmtDU.ibctx_ok ic oc -> bytes_at psegsUS m inp (to_bytes (snd ic)) -> 0 < inp ->
      inp + zlength (snd ic) <= 2^64 ->
      (bv_unsigned sp <= inp \/ inp + zlength (snd ic) <= lo) -> inp + zlength (snd ic) < 2^63 ->
      (in_null = false -> (bv_unsigned sp <= nin \/ nin + zlength bytes <= lo) /\ nin + zlength bytes < 2^63) ->
      ZArmsGen.ibo_calls oc <= ZArmsGen.ibo_total oc ->
      (pv + ZiStmtDU.ZSTRM_SIZE' <= cp \/ cp + ZiBackStmtDU.IBC_SIZE <= pv) ->
      (pv + ZiStmtDU.ZSTRM_SIZE' <= w \/ w + ZiBackStmtDU.WIN_U <= pv) ->
      (cp + ZiBackStmtDU.IBC_SIZE <= w \/ w + ZiBackStmtDU.WIN_U <= cp) ->
      (forall a, LibRepP.fp_blks L (LibInvD.inf_blks ist) a ->
         ~ LibRepP.fp_strm pv a /\ ~ (cp <= a < cp + ZiBackStmtDU.IBC_SIZE) /\ ~ (w <= a < w + ZiBackStmtDU.WIN_U)) ->
      (forall a, inp <= a < inp + zlength (snd ic) -> ~ ZiBackStmtDU.zbX L pv cp w ist a) ->
      (in_null = false -> forall a, nin <= a < nin + zlength bytes -> ~ ZiBackStmtDU.zbX L pv cp w ist a) ->
      (zlength (snd ic) = 0 -> ~ ZiBackStmtDU.zbX L pv cp w ist inp) ->
      (in_null = false -> bytes = [] -> ~ ZiBackStmtDU.zbX L pv cp w ist nin) ->
      ArmStmtSU.prelro_cells0 m ->
       
      let v := ib_cv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 pv S w cp inp nin bytes ic in
      IbCtx6.ibctx v
      /\ exists Lr Wr Cr : arr,
           arr_len Lr = 320 /\ arr_len Wr = 288 /\ arr_len Cr = 1444
           /\ InfBackStart.ib_start_ok (InfBackArrs1.wa ist Lr Wr Cr) win in_null bytes ic oc
           /\ IbEntry2.ib_callmem v m (InfBackArrs1.wa ist Lr Wr Cr) win bytes ic oc.
End E3.
