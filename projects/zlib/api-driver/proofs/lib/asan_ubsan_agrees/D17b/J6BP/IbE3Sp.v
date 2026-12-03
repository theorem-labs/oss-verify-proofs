(* ZIB_P, P-TOP E3 (g-residue): the P twin of           (       ), the STATEMENT of the entry bridge: from
   inflateBack_stmtP's premises (DP/Zi/ZiBackStmtDP         , word for word, with brep_inf := ZiBackRepP.brep_infP;
   unit-d's text is J6B's U statement with the build's names) to what IbMain6p.ib_main takes:
   the walk's context [ibctx v] for the call's values, and the call's memory [ib_callmem] and model facts
   [ib_start_ok] for the state with its three arrays read from memory (InfBackArrs1.wa; brep_infP leaves those
   bytes free, and InfBackArrs6.inflateBack_m_arrays_free says the result does not depend on them). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InfBack InfBackArrs1 InfBackStart.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmtDP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiBackStmtDP ZiBackRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.             
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbCtx6p IbEntry2p.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section E3.
  Context {rc : runConstT}.

  (** the walk's constants for the call (IbCtx6p.ibcv), from the statement's values *)
  Definition ib_cv (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
             (pv S w cp inp nin : Z) (bytes : list Z) (ic : ZArmsGen.ib_inst) : IbCtx6p.ibcv :=
    IbCtx6p.IBCV (bv_unsigned sp)
      (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 ZiBackStmtDP.P_IB_IN) (Z_to_bv 64 cp)
           (Z_to_bv 64 ZiBackStmtDP.P_IB_OUT) (Z_to_bv 64 cp) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      pv S cp w ZiBackStmtDP.WIN_P nin inp (zlength (snd ic)) (zlength bytes).

  Definition ib_e3_stmt : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv S w cp inp nin : Z) (j1 j2 : list byte) (pad : word) (ist : inflate_state) (win : arr)
           (in_null : bool) (bytes : list Z) (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst),
      (* inflateBack_stmtP's premises (env17 fcba4428), brep_inf := brep_infP *)
      ZiBackRepP.brep_infP m L S w ist -> ZRepP.grant_at L (is_self_blk ist) S ZiBackStmtDP.ISTATE_SIZE ->
      (forall b blk, In b (LibInvD.inf_blks ist) -> L b = Some blk -> In blk LB) ->
      RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 < pv -> pv mod 8 = 0 -> pv + ZiStmtDP.ZSTRM_SIZE' <= 2^64 -> bv_unsigned sp <= pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
      rw_cells psegs m pv (ZiBackStmtDP.zstrm_back_in_cells nin (zlength bytes) j1 S j2) ->
      (in_null = true <-> nin = 0) -> (in_null = true -> bytes = []) ->
      (in_null = false -> fst ic = true) ->
      (in_null = false -> bytes_at psegs m nin (to_bytes bytes) /\ 0 < nin /\ nin + zlength bytes <= 2^64) ->
      zlength bytes < 2^32 -> Forall (fun b => 0 <= b < 256) bytes ->
      ZiBackStmtDP.ib_in_n bytes ic < 2^31 -> zlength (snd ic) < 2^31 ->
      rw_cells psegs m w [CB (Z.to_nat ZiBackStmtDP.WIN_P) (to_bytes (arr_slice win 0 ZiBackStmtDP.WIN_P))] -> 0 < w ->
      w + ZiBackStmtDP.WIN_P <= 2^64 ->
      (exists b, In b LB /\ blk_addr b <= w /\ w + ZiBackStmtDP.WIN_P <= blk_addr b + blk_size b) ->
      0 < is_wsize ist <= ZiBackStmtDP.WIN_P ->
      arr_len win = ZiBackStmtDP.WIN_P -> (forall j, 0 <= arr_get win j < 256) ->
      is_wnext ist = 0 -> is_sane ist = 1 ->
      rw_cells psegs m cp (ZiBackStmtDP.ibctx_cells inp ic oc pad) -> 0 < cp -> cp mod 8 = 0 ->
      cp + ZiBackStmtDP.IBC_SIZE <= 2^64 -> bv_unsigned sp <= cp -> cp + ZiBackStmtDP.IBC_SIZE <= ab ->
      ZiBackStmtDP.ibctx_ok ic oc -> bytes_at psegs m inp (to_bytes (snd ic)) -> 0 < inp ->
      inp + zlength (snd ic) <= 2^64 ->
      (bv_unsigned sp <= inp \/ inp + zlength (snd ic) <= lo) -> inp + zlength (snd ic) < 2^63 ->
      (in_null = false -> (bv_unsigned sp <= nin \/ nin + zlength bytes <= lo) /\ nin + zlength bytes < 2^63) ->
      ZArmsGen.ibo_calls oc <= ZArmsGen.ibo_total oc ->
      (pv + ZiStmtDP.ZSTRM_SIZE' <= cp \/ cp + ZiBackStmtDP.IBC_SIZE <= pv) ->
      (pv + ZiStmtDP.ZSTRM_SIZE' <= w \/ w + ZiBackStmtDP.WIN_P <= pv) ->
      (cp + ZiBackStmtDP.IBC_SIZE <= w \/ w + ZiBackStmtDP.WIN_P <= cp) ->
      (forall a, LibRepP.fp_blks L (LibInvD.inf_blks ist) a ->
         ~ LibRepP.fp_strm pv a /\ ~ (cp <= a < cp + ZiBackStmtDP.IBC_SIZE) /\ ~ (w <= a < w + ZiBackStmtDP.WIN_P)) ->
      (forall a, inp <= a < inp + zlength (snd ic) -> ~ ZiBackStmtDP.zbX L pv cp w ist a) ->
      (in_null = false -> forall a, nin <= a < nin + zlength bytes -> ~ ZiBackStmtDP.zbX L pv cp w ist a) ->
      (zlength (snd ic) = 0 -> ~ ZiBackStmtDP.zbX L pv cp w ist inp) ->
      (in_null = false -> bytes = [] -> ~ ZiBackStmtDP.zbX L pv cp w ist nin) ->
      DP.Tr2.ArmStmtP.prelro_cells0 m ->
      (* the bridge's conclusion *)
      let v := ib_cv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 pv S w cp inp nin bytes ic in
      IbCtx6p.ibctx v
      /\ exists Lr Wr Cr : arr,
           arr_len Lr = 320 /\ arr_len Wr = 288 /\ arr_len Cr = 1444
           /\ InfBackStart.ib_start_ok (InfBackArrs1.wa ist Lr Wr Cr) win in_null bytes ic oc
           /\ IbEntry2p.ib_callmem v m (InfBackArrs1.wa ist Lr Wr Cr) win bytes ic oc.
End E3.
