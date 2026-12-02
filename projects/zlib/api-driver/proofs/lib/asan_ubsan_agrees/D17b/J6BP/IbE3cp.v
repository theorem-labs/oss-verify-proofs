(* ZIB_P, P-TOP E3 (g-residue): the P twin of           (       ). E3's second half, the state's three arrays read
   out of its memory (brep_infP leaves those bytes free), the model facts [InfBackStart.ib_start_ok] and the call's
   memory [IbEntry2p.ib_callmem] for the state with those arrays, from inflateBack_stmtP's premises (only those it
   reads). [UR] (ArmStmtP.prelro_cells0) is there because ib_callmem's rod6p_clear reaches into .data.rel.ro. The
   frame is 240 bytes on P. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateInv InfBack InfBackArrs1 InfBackStart.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells Mem Step Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmtDP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiBackStmtDP ZiBackRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.             
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbCtx6p IbEntry2p IbE3Sp IbE3ap IbE3bp.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

Lemma wa_lens : forall s L W C, is_lens (InfBackArrs1.wa s L W C) = L. Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_work : forall s L W C, is_work (InfBackArrs1.wa s L W C) = W. Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_codes : forall s L W C, is_codes (InfBackArrs1.wa s L W C) = C. Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_wsize : forall s L W C, is_wsize (InfBackArrs1.wa s L W C) = is_wsize s. Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_wnext : forall s L W C, is_wnext (InfBackArrs1.wa s L W C) = is_wnext s. Proof. intros s L W C. destruct s; reflexivity. Qed.
Lemma wa_sane : forall s L W C, is_sane (InfBackArrs1.wa s L W C) = is_sane s. Proof. intros s L W C. destruct s; reflexivity. Qed.

Section E3c.
  Context {rc : runConstT}.

  Lemma e3_mem : forall (st : PState) (LB : list block) (L : N -> option block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv S w cp inp nin : Z) (j1 j2 : list byte) (pad : word) (ist : inflate_state) (win : arr)
           (in_null : bool) (bytes : list Z) (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst),
      ZiBackRepP.brep_infP m L S w ist ->
      (forall b blk, In b (LibInvD.inf_blks ist) -> L b = Some blk -> In blk LB) -> RHEAP st LB m ->
      mem_inv psegs m -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp ->
      bv_unsigned sp <= pv ->
      rw_cells psegs m pv (ZiBackStmtDP.zstrm_back_in_cells nin (zlength bytes) j1 S j2) ->
      (in_null = true <-> nin = 0) -> (in_null = true -> bytes = []) ->
      (in_null = false -> fst ic = true) ->
      (in_null = false -> bytes_at psegs m nin (to_bytes bytes) /\ 0 < nin /\ nin + zlength bytes <= 2^64) ->
      Forall (fun b => 0 <= b < 256) bytes ->
      ZiBackStmtDP.ib_in_n bytes ic < 2^31 -> zlength (snd ic) < 2^31 ->
      rw_cells psegs m w [CB (Z.to_nat ZiBackStmtDP.WIN_P) (to_bytes (arr_slice win 0 ZiBackStmtDP.WIN_P))] ->
      (exists b, In b LB /\ blk_addr b <= w /\ w + ZiBackStmtDP.WIN_P <= blk_addr b + blk_size b) ->
      0 < is_wsize ist <= ZiBackStmtDP.WIN_P ->
      arr_len win = ZiBackStmtDP.WIN_P -> (forall j, 0 <= arr_get win j < 256) ->
      is_wnext ist = 0 -> is_sane ist = 1 ->
      rw_cells psegs m cp (ZiBackStmtDP.ibctx_cells inp ic oc pad) -> bv_unsigned sp <= cp ->
      ZiBackStmtDP.ibctx_ok ic oc -> bytes_at psegs m inp (to_bytes (snd ic)) ->
      ZArmsGen.ibo_calls oc <= ZArmsGen.ibo_total oc ->
      exists Lr Wr Cr : arr,
        arr_len Lr = 320 /\ arr_len Wr = 288 /\ arr_len Cr = 1444
        /\ InfBackStart.ib_start_ok (InfBackArrs1.wa ist Lr Wr Cr) win in_null bytes ic oc
        /\ IbEntry2p.ib_callmem (IbE3Sp.ib_cv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                                  pv S w cp inp nin bytes ic)
             m (InfBackArrs1.wa ist Lr Wr Cr) win bytes ic oc.
  Proof.
    intros st LB L m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo pv S w cp inp nin j1 j2 pad ist win in_null bytes ic oc
           BR LBin RH MI UR ST AL LS SPV ZS NULL NB N1 NIN BF IN31 IC31 WC WB Ws Wl Wbytes Wn Sn CC SPC ICOK INB CALLS.
    pose proof (@ATOP_lo rc) as AT.
    pose proof BR as (GA & _ & j0 & j1' & jp & j3 & j3' & j4 & SC & _).
    destruct (IbE3bp.e3_sblk st LB L m ist S GA LBin RH) as (S0 & _ & SA' & SO & _).
    destruct (IbE3bp.e3_wblk st LB m w RH WB) as (WA & WO).
    unfold ZiStmtDP.ZI_STACK_P in LS.
    change ZiBackStmtDP.WIN_P with 32768 in Ws, Wl.
    (* the window's cell keeps WIN_P symbolic: Z.to_nat 32768 as a unary nat overflows the kernel's stack *)
    pose proof (IbE3ap.rw_cells_bytes_CB m w _ _ WC) as WCb.
    pose proof (IbE3ap.rw_cells_wr_CB m w _ _ WC) as WCw.
    rewrite Z2Nat.id in WCw by (change ZiBackStmtDP.WIN_P with 32768; lia).
    pose proof (IbE3ap.rw_cells_wr m S _ SC) as SCw. rewrite ZiBackRepP.bstate_cells_size in SCw.
    (* the state's 7176 bytes and the three arrays read out of them *)
    set (bs := cells_bytes (ZiBackRepP.bstate_cells j0 j1' jp j3 j3' j4 w ist)).
    pose proof (IbE3ap.rw_cells_bytes m S _ SC) as SB. fold bs in SB.
    assert (Lbs : Z.of_nat (length bs) = 7176).
    { unfold bs. rewrite cells_bytes_length by exact (proj1 (proj1 SC)). apply ZiBackRepP.bstate_cells_size. }
    set (Lr := IbE3ap.rd_arr bs 168 2 320). set (Wr := IbE3ap.rd_arr bs 808 2 288). set (Cr := IbE3ap.rd_arr bs 1384 4 1444).
    exists Lr, Wr, Cr.
    assert (EL1 : arr_len Lr = 320) by (apply IbE3ap.rd_arr_len; lia).
    assert (EL2 : arr_len Wr = 288) by (apply IbE3ap.rd_arr_len; lia).
    assert (EL3 : arr_len Cr = 1444) by (apply IbE3ap.rd_arr_len; lia).
    split; [exact EL1|]. split; [exact EL2|]. split; [exact EL3|].
    destruct ICOK as (IC32 & ICb & OT & OC & OS & OH).
    split.
    { (* ib_start_ok *)
      unfold InfBackStart.ib_start_ok. rewrite wa_lens, wa_work, wa_codes, wa_wsize, wa_wnext, wa_sane.
      split; [exact EL1|]. split; [exact EL2|]. split; [exact EL3|].
      split.
      { unfold InflateInv.ARRB. split; [| split].
        - intros i Hi. exact (IbE3ap.rd_arr_bound bs 168 2 320 i ltac:(lia) Hi ltac:(lia)).
        - intros i Hi. exact (IbE3ap.rd_arr_bound bs 808 2 288 i ltac:(lia) Hi ltac:(lia)).
        - intros i Hi. exact (IbE3ap.rd_arr_bound bs 1384 4 1444 i ltac:(lia) Hi ltac:(lia)). }
      split; [lia|]. split; [exact Wn|]. split; [exact Sn|]. split; [exact Wl|]. split; [exact Wbytes|].
      split; [exact NB|]. split; [exact N1|]. split; [exact BF|]. split; [exact ICb|].
      unfold ZiBackStmtDP.ib_in_n in IN31.
      split; [exact IN31|]. split; [exact IC31|]. split; [unfold DslZlib.IB_OUT_MAX in *; exact OT|].
      split; [lia|]. split; [exact OH|]. exact OS. }
    (* ib_callmem *)
    unfold IbEntry2p.ib_callmem.
    cbn [IbE3Sp.ib_cv IbCtx6p.bc_sp IbCtx6p.bc_ZP IbCtx6p.bc_S IbCtx6p.bc_CP IbCtx6p.bc_W IbCtx6p.bc_WN
         IbCtx6p.bc_NIN IbCtx6p.bc_INP IbCtx6p.bc_INN IbCtx6p.bc_NN].
    rewrite wa_lens, wa_work, wa_codes, wa_wsize, wa_wnext, wa_sane.
    change ZiBackStmtDP.WIN_P with 32768. unfold IbCtx6p.IB_FRAME.
    split; [exact (IbE3ap.rod6_of_DP m MI UR)|].
    split; [exact (IbE3ap.rw_cells_cell8 m pv _ 56 S ZS eq_refl)|].
    split; [pose proof (IbE3ap.rw_cells_cell8 m pv _ 0 nin ZS eq_refl) as X; rewrite Z.add_0_r in X; exact X|].
    split; [intros _; exact (IbE3ap.rw_cells_cell4 m pv _ 8 (zlength bytes) ZS eq_refl)|].
    split; [exact (IbE3ap.rw_cells_cell4 m S _ 72 (is_wsize ist) SC eq_refl)|].
    split; [exact (IbE3ap.rw_cells_cell8 m S _ 88 w SC eq_refl)|].
    split; [exact (IbE3ap.rw_cells_cell4 m S _ 80 (is_wnext ist) SC eq_refl)|].
    split; [exact (IbE3ap.rw_cells_cell4 m S _ 7160 (is_sane ist) SC eq_refl)|].
    split; [exact (IbE3ap.rd_arr_cells m S bs 168 2 320 SB ltac:(lia) ltac:(lia) ltac:(lia))|].
    split; [exact (IbE3ap.rd_arr_cells m S bs 808 2 288 SB ltac:(lia) ltac:(lia) ltac:(lia))|].
    split; [exact (IbE3ap.rd_arr_cells m S bs 1384 4 1444 SB ltac:(lia) ltac:(lia) ltac:(lia))|].
    split.
    { exact (IbE3ap.bytes_cells_slice m w win ZiBackStmtDP.WIN_P ltac:(change ZiBackStmtDP.WIN_P with 32768; lia) WCb). }
    split.
    { destruct in_null.
      - rewrite (NB eq_refl). intros i Hi. exfalso. unfold zlength in Hi. cbn in Hi. lia.
      - exact (IbE3ap.bytes_cells_arr m nin bytes (proj1 (NIN eq_refl))). }
    split; [pose proof (IbE3ap.rw_cells_cell8 m cp _ 0 inp CC eq_refl) as X; rewrite Z.add_0_r in X; exact X|].
    split; [exact (IbE3ap.rw_cells_cell4 m cp _ 8 (zlength (snd ic)) CC eq_refl)|].
    split; [exact (IbE3ap.rw_cells_cell4 m cp _ 12 (if fst ic then 1 else 0) CC eq_refl)|].
    split; [exact (IbE3ap.rw_cells_cell8 m cp _ 16 (ZArmsGen.ibo_total oc) CC eq_refl)|].
    split; [exact (IbE3ap.rw_cells_cell8 m cp _ 24 (ZArmsGen.ibo_calls oc) CC eq_refl)|].
    split; [exact (IbE3ap.rw_cells_cell4 m cp _ 32 (ZArmsGen.ibo_stopped oc) CC eq_refl)|].
    split; [exact (IbE3ap.rw_cells_cell8 m cp _ 40 (ZArmsGen.ibo_h oc) CC eq_refl)|].
    split; [intros _; exact (IbE3ap.bytes_cells_arr m inp (snd ic) INB)|].
    split; [exact (IbE3ap.mapped_of_stk m lo (bv_unsigned sp) (bv_unsigned sp - 240) 240 ST ltac:(lia) ltac:(lia) ltac:(lia))|].
    split; [exact (IbE3ap.mapped_of_stk m lo (bv_unsigned sp) (bv_unsigned sp - 240 - 4096) 4096 ST
                     ltac:(lia) ltac:(lia) ltac:(lia))|].
    split; [apply (IbE3ap.mapped_of_wr_at m pv 112); [exact (IbE3ap.rw_cells_wr m pv _ ZS) | right; lia]|].
    split; [apply (IbE3ap.mapped_of_wr_at m S 7176); [exact SCw | exact SO]|].
    split; [apply (IbE3ap.mapped_of_wr_at m w 32768); [exact WCw | exact WO]|].
    apply (IbE3ap.mapped_of_wr_at m cp 48); [exact (IbE3ap.rw_cells_wr m cp _ CC) | right; lia].
  Qed.
End E3c.
