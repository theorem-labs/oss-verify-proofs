(* ZIB_P, P-TOP E4 (g-residue): the P twin of             (          ), the STATEMENT of inflateBack's post: from the
   run entry -> return (the prologue, then IbBody6p.ib_body) and ib_body's export, to inflateBack_stmtP's evt post
   (DP/Zi/ZiBackStmtDP 857390ea). The post body is inflateBack_stmtP's (the window conjuncts last, as on U).
   Proof: J6BP/IbPost6p. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InfBack InfBackO InfBackStart.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmtDP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiBackStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbCtx6p IbLeaveF6p.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module OC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ibst := (@InfBack.bst ZArmsGen.ib_inst ZArmsGen.ib_outst).

(** the model facts at the loop's last state the post needs beyond bk_oinv (ask: BK_OUT's bk_oinv carries them) *)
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

  (** inflateBack_stmtP's post (        ) with the window conjuncts (                   ) appended *)
  Definition ib_post_q (L : N -> option block) (LB : list block) (st : PState) (m : mem) (F : bvmap 5 word)
             (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab pv S w cp inp : Z) (pad : word)
             (ist : InflateState.inflate_state) (res : InfBack.ib_result) (ms' : machine_state) : Prop :=
    exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem) (errv' : word)
           (j1' j2' : list byte),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (InfBack.ibr_rc res)) a1 a2 a3 a4 a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= InfBack.ibr_rc res < 2^31
      /\ RHEAP st LB m' /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ rpres LB (bv_unsigned sp) (ZiBackStmtDP.zbX L pv cp w ist) m m'
      /\ rw_cells psegs m' pv (ZiBackStmtDP.zstrm_back_cells j1' S j2')
      /\ rw_cells psegs m' w [CB (Z.to_nat ZiBackStmtDP.WIN_P) (to_bytes (arr_slice (InfBack.ibr_win res) 0 ZiBackStmtDP.WIN_P))]
      /\ rw_cells psegs m' cp (ZiBackStmtDP.ibctx_cells inp (InfBack.ibr_ins res) (InfBack.ibr_outs res) pad)
      /\ ZiBackStmtDP.ibout_rng (InfBack.ibr_outs res)
      /\ arr_len (InfBack.ibr_win res) = ZiBackStmtDP.WIN_P
      /\ (forall j, 0 <= j < ZiBackStmtDP.WIN_P -> 0 <= arr_get (InfBack.ibr_win res) j < 256).

  Definition ib_post_stmt : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (errv : word) (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv S w cp inp nin : Z) (j1 j2 : list byte) (pad : word) (ist : InflateState.inflate_state)
           (win : arr) (in_null : bool) (bytes : list Z) (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst)
           (v : IbCtx6p.ibcv) (R' : bvmap 5 word) (M' Mp : mem) (b' : ibst) (I1 : Z),
      (* inflateBack_stmtP's premises the post reads *)
      ZRepP.grant_at L (InflateState.is_self_blk ist) S ZiBackStmtDP.ISTATE_SIZE ->
      (forall b blk, In b (LibInvD.inf_blks ist) -> L b = Some blk -> In blk LB) ->
      RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp ->
      bv_unsigned sp <= ab -> ab <= 2^47 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      bv_unsigned sp <= pv -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
      rw_cells psegs m pv (ZiBackStmtDP.zstrm_back_in_cells nin (zlength bytes) j1 S j2) ->
      rw_cells psegs m w [CB (Z.to_nat ZiBackStmtDP.WIN_P) (to_bytes (arr_slice win 0 ZiBackStmtDP.WIN_P))] ->
      (exists b, In b LB /\ blk_addr b <= w /\ w + ZiBackStmtDP.WIN_P <= blk_addr b + blk_size b) ->
      rw_cells psegs m cp (ZiBackStmtDP.ibctx_cells inp ic oc pad) ->
      bv_unsigned sp <= cp -> cp + ZiBackStmtDP.IBC_SIZE <= ab ->
      (* the walk's context (E3) and its names for the call's values *)
      IbCtx6p.ibctx v -> IbCtx6p.bc_sp v = bv_unsigned sp -> IbCtx6p.bc_ZP v = pv -> IbCtx6p.bc_S v = S ->
      IbCtx6p.bc_CP v = cp -> IbCtx6p.bc_W v = w -> IbCtx6p.bc_WN v = ZiBackStmtDP.WIN_P -> IbCtx6p.bc_INP v = inp ->
      IbCtx6p.bc_R0 v = mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 ZiBackStmtDP.P_IB_IN) (Z_to_bv 64 cp)
                           (Z_to_bv 64 ZiBackStmtDP.P_IB_OUT) (Z_to_bv 64 cp) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6 ->
      (* the run, entry to the return: E1's prologue, then IbBody6p.ib_body *)
      OC.msteps DPImg.psegs
        (@OP.mkst (OP.mkFP F fc) (IbCtx6p.bc_R0 v) (Z_to_bv 64 ZiBackStmtDP.P_INFLATEBACK) m Segs6p.s6p_rom)
        (@OP.mkst (OP.mkFP F fc) R' (OP.getr (IbCtx6p.bc_R0 v) 1) M' Segs6p.s6p_rom) ->
      (* the memory: E1's frame, then the loop's (ib_body's ib_mframe v M Mp) *)
      IbCtx6p.ib_mframe v m Mp ->
      (* ib_body's export *)
      InfBack.back_loop ZArmsGen.ib_in ZArmsGen.ib_out (16 * (ZiBackStmtDP.ib_in_n bytes ic + 16))
        (InfBackStart.ib_start ist win in_null bytes ic oc) = b' ->
      IbCtx6p.IBMEM v b' I1 Mp -> InfBackO.bk_oinv b' ->
      OP.getr R' 10 = Z_to_bv 64 (ir_ret (w_r (InfBack.b_w (InfBack.back_leave ZArmsGen.ib_out b')))) ->
      OP.getr R' 2 = Z_to_bv 64 (IbCtx6p.bc_sp v) -> IbLeaveF6p.ibsaved_ok v R' ->
      MemRel.cell DPImg.psegs M' (IbCtx6p.bc_CP v + 16) 8
        (ZArmsGen.ibo_total (InfBack.b_o (InfBack.back_leave ZArmsGen.ib_out b'))) ->
      MemRel.cell DPImg.psegs M' (IbCtx6p.bc_CP v + 24) 8
        (ZArmsGen.ibo_calls (InfBack.b_o (InfBack.back_leave ZArmsGen.ib_out b'))) ->
      MemRel.cell DPImg.psegs M' (IbCtx6p.bc_CP v + 32) 4
        (ZArmsGen.ibo_stopped (InfBack.b_o (InfBack.back_leave ZArmsGen.ib_out b'))) ->
      MemRel.cell DPImg.psegs M' (IbCtx6p.bc_CP v + 40) 8
        (ZArmsGen.ibo_h (InfBack.b_o (InfBack.back_leave ZArmsGen.ib_out b'))) ->
      (forall x : word, ~ (IbCtx6p.bc_CP v + 16 <= bv_unsigned x < IbCtx6p.bc_CP v + 36) ->
         ~ (IbCtx6p.bc_CP v + 40 <= bv_unsigned x < IbCtx6p.bc_CP v + 48) ->
         ~ (IbCtx6p.bc_ZP v <= bv_unsigned x < IbCtx6p.bc_ZP v + 12) -> M' x = Mp x) ->
      (* NOT in ib_body's export (ask): gp / tp at the return, as IBFIX keeps them *)
      OP.getr R' 3 = gp -> OP.getr R' 4 = tp ->
      (* NOT in ib_body's export (ask): the bytes ib_mframe's regions cover but no store writes: the z_stream's
         state / hooks / opaque and the ctx's pad *)
      (forall x : word, pv + 56 <= bv_unsigned x < pv + 88 \/ cp + 36 <= bv_unsigned x < cp + 40 -> Mp x = m x) ->
      (* NOT in bk_oinv (ask BK_OUT) *)
      bk_opost b' ->
      evt psegs
        (ib_post_q L LB st m F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab pv S w cp inp pad ist
           (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist win in_null bytes ic oc
              (ZiBackStmtDP.ib_in_n bytes ic)))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 ZiBackStmtDP.P_IB_IN) (Z_to_bv 64 cp)
                 (Z_to_bv 64 ZiBackStmtDP.P_IB_OUT) (Z_to_bv 64 cp) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ZiBackStmtDP.P_INFLATEBACK) fc None m (seg_rom psegs)).
End Post.
