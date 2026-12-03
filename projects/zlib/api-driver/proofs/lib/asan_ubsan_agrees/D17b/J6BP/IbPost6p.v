(* reloc14 a1696590f61f65de992d1e3f004fc1cd *)
(* ZIB_P, P-TOP E4 (g-residue): the P twin of             (          ), the proof of IbPostSp.ib_post_stmt,
   inflateBack's post: the run's end state as inflateBack_stmtP's evt post. The memory changed only in the call's five
   regions (the callees' stack below sp: 240 + 4096 bytes on P, the state, the z_stream, the ctx, the window), so the
   heap, the client addresses outside zbX, errno, auxv, the read-only image and the stack hold as before; the
   z_stream / window / ctx cells are read off the walk's export. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InfBack InfBackO InfBackStart.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmtDP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiBackStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require PA_wviewP.   (*                        the one lemma, its own home *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatSim StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbCtx6p IbLeaveF6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbPostSp.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ibst := (@InfBack.bst ZArmsGen.ib_inst ZArmsGen.ib_outst).

Section Post.
  Context {rc : runConstT}.

  (** the call's five regions *)
  Definition ib_regions (v : IbCtx6p.ibcv) : list (Z * Z) :=
    [(IbCtx6p.bc_sp v - 4336, IbCtx6p.bc_sp v); (IbCtx6p.bc_S v, IbCtx6p.bc_S v + 7176);
     (IbCtx6p.bc_ZP v, IbCtx6p.bc_ZP v + 112); (IbCtx6p.bc_CP v, IbCtx6p.bc_CP v + 48);
     (IbCtx6p.bc_W v, IbCtx6p.bc_W v + IbCtx6p.bc_WN v)].

  Lemma post_munch : forall (v : IbCtx6p.ibcv) (m Mp M' : mem),
    IbCtx6p.ib_mframe v m Mp ->
    (forall x : word, ~ (IbCtx6p.bc_CP v + 16 <= bv_unsigned x < IbCtx6p.bc_CP v + 36) ->
       ~ (IbCtx6p.bc_CP v + 40 <= bv_unsigned x < IbCtx6p.bc_CP v + 48) ->
       ~ (IbCtx6p.bc_ZP v <= bv_unsigned x < IbCtx6p.bc_ZP v + 12) -> M' x = Mp x) ->
    munch (ib_regions v) m M'.
  Proof.
    intros v m Mp M' [_ MF] AG x Hx. unfold ib_regions in Hx. cbn [outside] in Hx.
    rewrite AG by lia. apply MF; unfold IbCtx6p.IB_FRAME; lia.
  Qed.

  (** the image's constants: errno and auxv in the data segment, the read-only part below it *)
  Lemma img_facts : AddrP.img_lo = AddrP.img_lo /\ AddrP.seg2_lo = AddrP.seg2_lo /\ AddrP.img_hi = AddrP.img_hi
                    /\ RERRNO = AddrP.d_builtin_tls + 0x24 /\ RAUXV_CELL = AddrP.d___libc + 0x8.
  Proof. repeat split; vm_compute; reflexivity. Qed.

  (** inf_leave keeps the state, the window and the in descriptor *)
  Lemma back_leave_keep : forall b : ibst,
    w_s (InfBack.b_w (InfBack.back_leave ZArmsGen.ib_out b)) = w_s (InfBack.b_w b)
    /\ InfBack.b_i (InfBack.back_leave ZArmsGen.ib_out b) = InfBack.b_i b.
  Proof.
    intros b. unfold InfBack.back_leave. cbv zeta.
    destruct (_ <? _); [| split; reflexivity].
    destruct (ZArmsGen.ib_out _ _) as [o' stop]. split; reflexivity.
  Qed.

  (** mem_inv survives a change outside the read-only image [img_lo, seg2_lo) *)
  Lemma mem_inv_munch : forall W (m m' : mem), mem_inv psegs m -> munch W m m' ->
    (forall x, AddrP.img_lo <= x < AddrP.seg2_lo -> outside W x) -> mem_inv psegs m'.
  Proof.
    intros W m m' MI MU HW a b Hab. rewrite p_ro_addr.
    destruct ((AddrP.img_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrP.seg2_lo))%bool eqn:E; [|reflexivity].
    apply andb_prop in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
    rewrite (MU a (HW _ (conj E1 E2))) in Hab. pose proof (MI a b Hab) as X. rewrite p_ro_addr in X.
    rewrite <- X. symmetry. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
  Qed.

  (** a cell the walk knows, on writable memory, as the statement's cell *)
  Lemma rw8_of : forall (m : mem) a v, MemRel.cell DPImg.psegs m a 8 v -> wr_at psegs m a 8 ->
    rw_cells psegs m a [C8 (Z_to_bv 64 v)].
  Proof.
    intros m a v C W. pose proof W as (W0 & W1 & _). split; [| exact W].
    apply CellBridge.cell_ro_cells_C8; [exact C | exact W0 | exact W1].
  Qed.
  Lemma rw4_of : forall (m : mem) a v, MemRel.cell DPImg.psegs m a 4 v -> wr_at psegs m a 4 ->
    rw_cells psegs m a [C4 (Z_to_bv 64 v)].
  Proof.
    intros m a v C W. pose proof W as (W0 & W1 & _). split; [| exact W].
    apply CellBridge.cell_ro_cells_C4; [exact C | exact W0 | exact W1].
  Qed.
  Lemma wr_sub : forall (m : mem) a n k l, wr_at psegs m a n -> 0 <= k -> 0 <= l -> k + l <= n -> wr_at psegs m (a + k) l.
  Proof.
    intros m a n k l (W0 & W1 & W) K0 L0 KL. split; [lia|]. split; [lia|].
    intros i Hi. replace (a + k + i) with (a + (k + i)) by lia. apply W. lia.
  Qed.

  (** the window's byte cells read as bytes (ZiGetDictU's) *)
  Lemma arr_slice_nat_length' : forall (a : arr) ofs n, length (arr_slice_nat a ofs n) = n.
  Proof. intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs; cbn [arr_slice_nat length]; [reflexivity| rewrite IH; reflexivity]. Qed.
  Lemma arr_slice_nat_nth_error' : forall (a : arr) ofs n i, (i < n)%nat ->
    nth_error (arr_slice_nat a ofs n) i = Some (arr_get a (ofs + Z.of_nat i)).
  Proof.
    intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs i Hi; [lia|].
    destruct i as [|i]; cbn [arr_slice_nat nth_error].
    - rewrite Z.add_0_r. reflexivity.
    - rewrite IH by lia. f_equal. f_equal. lia.
  Qed.
  Lemma cells1_bytes_at' : forall (m : mem) A n (w : arr) l,
    MemRel.cells psegs m A 1 1 n (arr_get w) -> 0 <= A -> A + n <= 2^64 -> 0 <= l <= n ->
    bytes_at psegs m A (to_bytes (arr_slice w 0 l)).
  Proof.
    intros m A n w l C A0 A1 L0. unfold to_bytes, arr_slice.
    split; [lia|]. rewrite length_map, arr_slice_nat_length'. split; [lia|].
    intros i Hi.
    rewrite nth_error_map, arr_slice_nat_nth_error' by exact Hi. cbn [option_map].
    pose proof (C (0 + Z.of_nat i) ltac:(lia)) as Ci. apply (CellBridge.cell_ov psegs) in Ci.
    pose proof (CellBridge.ov_bytes_at psegs m (Z_to_le_bytes 1 (arr_get w (0 + Z.of_nat i))) (A + 1 * (0 + Z.of_nat i))
                  ltac:(lia) ltac:(cbn; lia) Ci) as (_ & _ & B).
    specialize (B 0%nat ltac:(cbn; lia)). rewrite Z.add_0_r in B.
    replace (A + 1 * (0 + Z.of_nat i)) with (A + Z.of_nat i) in B by lia.
    rewrite B. reflexivity.
  Qed.

  (** one cell off the front of a list, and back on *)
  Lemma rw_split1 : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) ->
    rw_cells psegs m A [c] /\ rw_cells psegs m (A + Z.of_nat (csize c)) cs.
  Proof.
    intros m A c cs H. apply (proj1 (Malloc_ifaceP.rw_cells_app _ _ _ [c] cs)) in H.
    cbn [cells_size] in H. rewrite Nat.add_0_r in H. exact H.
  Qed.
  Lemma rw_join1 : forall (m : mem) A c cs, rw_cells psegs m A [c] -> rw_cells psegs m (A + Z.of_nat (csize c)) cs ->
    rw_cells psegs m A (c :: cs).
  Proof.
    intros m A c cs H1 H2. apply (proj2 (Malloc_ifaceP.rw_cells_app _ _ _ [c] cs)).
    cbn [cells_size]. rewrite Nat.add_0_r. split; assumption.
  Qed.
  Lemma rw_at : forall (m : mem) A A' cs, A = A' -> rw_cells psegs m A cs -> rw_cells psegs m A' cs.
  Proof. intros m A A' cs E H. subst A'. exact H. Qed.

  Lemma zlength_slice0 : forall (a : arr) n, 0 <= n -> zlength (arr_slice a 0 n) = n.
  Proof. intros a n Hn. unfold zlength, arr_slice. rewrite arr_slice_nat_length'. lia. Qed.

  Lemma getr_mkR_Z : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                            x26 x27 x28 x29 x30 x31 : word,
    let R := mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                 x29 x30 x31 in
    OP.getr R (Z_to_bv 5 1) = x1 /\ OP.getr R (Z_to_bv 5 2) = x2 /\ OP.getr R (Z_to_bv 5 3) = x3
    /\ OP.getr R (Z_to_bv 5 4) = x4 /\ OP.getr R (Z_to_bv 5 8) = x8 /\ OP.getr R (Z_to_bv 5 9) = x9
    /\ OP.getr R (Z_to_bv 5 10) = x10 /\ OP.getr R (Z_to_bv 5 18) = x18 /\ OP.getr R (Z_to_bv 5 19) = x19
    /\ OP.getr R (Z_to_bv 5 20) = x20 /\ OP.getr R (Z_to_bv 5 21) = x21 /\ OP.getr R (Z_to_bv 5 22) = x22
    /\ OP.getr R (Z_to_bv 5 23) = x23 /\ OP.getr R (Z_to_bv 5 24) = x24 /\ OP.getr R (Z_to_bv 5 25) = x25
    /\ OP.getr R (Z_to_bv 5 26) = x26 /\ OP.getr R (Z_to_bv 5 27) = x27.
  Proof. intros. repeat split; reflexivity. Qed.

  Theorem ib_post : ib_post_stmt.
  Proof.
    unfold ib_post_stmt.
    intros st LB L m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo ab pv S w cp inp nin j1 j2 pad ist win in_null bytes ic oc v R' M' Mp b' I1
           GS IBL HP ERR AUX MI ST ATL SPL SPA AB RA FRM PVS PVA ZC WC WB CC CPS CPA
           C ESP EZP ES ECP EW EWN EINP ER0 RUN MF EL HM HO R10 R2 SV Ct Cc Cs Ch AG R3 R4 KEEP OPo.
    pose proof (MstepsGrows.msteps_mem_grows DPImg.psegs _ _ RUN) as GR. cbn [ms_mem OP.mkst] in GR.
    assert (WM : wmono psegs m M') by exact (mem_grows_wmono psegs m M' GR).
    pose proof (post_munch v m Mp M' MF AG) as MU.
    pose proof SV as SV'.
    rewrite ER0 in RUN.
    eapply (evt_of_msteps_mkR psegs _ _ F _ _ fc m M' (seg_rom psegs) R'); [apply rfull_mkR | exact RUN |].
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
           x31 ER'.
    (* the registers at the return *)
    unfold IbLeaveF6p.ibsaved_ok in SV'. rewrite ER', ER0 in SV'.
    destruct (getr_mkR_Z x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                x26 x27 x28 x29 x30 x31)
      as (X1 & X2 & X3 & X4 & X8 & X9 & X10 & X18 & X19 & X20 & X21 & X22 & X23 & X24 & X25 & X26 & X27).
    destruct (getr_mkR_Z ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 ZiBackStmtDP.P_IB_IN) (Z_to_bv 64 cp)
                (Z_to_bv 64 ZiBackStmtDP.P_IB_OUT) (Z_to_bv 64 cp) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      as (Y1 & Y2 & Y3 & Y4 & Y8 & Y9 & Y10 & Y18 & Y19 & Y20 & Y21 & Y22 & Y23 & Y24 & Y25 & Y26 & Y27).
    cbv zeta in X1, X2, X3, X4, X8, X9, X10, X18, X19, X20, X21, X22, X23, X24, X25, X26, X27,
                Y1, Y2, Y3, Y4, Y8, Y9, Y10, Y18, Y19, Y20, Y21, Y22, Y23, Y24, Y25, Y26, Y27.
    Local Ltac sv H r o E X Y := pose proof (H r o ltac:(cbn; tauto)) as E; rewrite X, Y in E.
    sv SV' 1 232 E1 X1 Y1. sv SV' 8 224 E8 X8 Y8. sv SV' 9 216 E9 X9 Y9. sv SV' 18 208 E18 X18 Y18.
    sv SV' 19 200 E19 X19 Y19. sv SV' 20 192 E20 X20 Y20. sv SV' 21 184 E21 X21 Y21. sv SV' 22 176 E22 X22 Y22.
    sv SV' 23 168 E23 X23 Y23. sv SV' 24 160 E24 X24 Y24. sv SV' 25 152 E25 X25 Y25. sv SV' 26 144 E26 X26 Y26.
    sv SV' 27 136 E27 X27 Y27.
    assert (E2 : x2 = sp).
    { rewrite <- X2. rewrite ER', ESP in R2. rewrite Z_to_bv_bv_unsigned in R2. exact R2. }
    assert (E3 : x3 = gp) by (rewrite <- X3, <- R3, ER'; reflexivity).
    assert (E4 : x4 = tp) by (rewrite <- X4, <- R4, ER'; reflexivity).
    assert (E10 : x10 = Z_to_bv 64 (ir_ret (w_r (InfBack.b_w (InfBack.back_leave ZArmsGen.ib_out b'))))).
    { rewrite <- X10, <- R10, ER'. reflexivity. }
    assert (Y1' : OP.getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 ZiBackStmtDP.P_IB_IN)
                             (Z_to_bv 64 cp) (Z_to_bv 64 ZiBackStmtDP.P_IB_OUT) (Z_to_bv 64 cp) a5 a6 a7 s2 s3 s4 s5
                             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 1 = ret_pc ra).
    { rewrite (ret_pc_of_even ra RA). exact Y1. }
    rewrite Y1'.
    subst x1 x2 x3 x4 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
    clear X1 X2 X3 X4 X8 X9 X10 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27
          Y1 Y2 Y3 Y4 Y8 Y9 Y10 Y18 Y19 Y20 Y21 Y22 Y23 Y24 Y25 Y26 Y27 Y1' SV SV'.
    (* the model's result *)
    rewrite InfBackStart.inflateBack_m_start, EL.
    set (bl := InfBack.back_leave ZArmsGen.ib_out b') in *.
    unfold ib_post_q. cbv zeta. cbn [InfBack.ibr_rc InfBack.ibr_win InfBack.ibr_ins InfBack.ibr_outs].
    destruct (back_leave_keep b') as (KW & KI). fold bl in KW, KI. rewrite KW, KI.
    assert (WINU : ZiBackStmtDP.WIN_P = 32768) by reflexivity.
    assert (ISZ : ZiBackStmtDP.ISTATE_SIZE = 7176) by reflexivity.
    assert (IBCS : ZiBackStmtDP.IBC_SIZE = 48) by reflexivity.
    assert (ZSS : ZiStmtDP.ZSTRM_SIZE' = 112) by reflexivity.
    assert (ZIS : ZiStmtDP.ZI_STACK_P = 16384) by reflexivity.
    destruct img_facts as (I1v & I2v & I3v & I4v & I5v).
    (* the walk's names *)
    destruct v as [vsp vR0 vZP vS vCP vW vWN vNIN vINP vINN vNN].
    cbn [IbCtx6p.bc_sp IbCtx6p.bc_R0 IbCtx6p.bc_ZP IbCtx6p.bc_S IbCtx6p.bc_CP IbCtx6p.bc_W IbCtx6p.bc_WN IbCtx6p.bc_NIN
         IbCtx6p.bc_INP IbCtx6p.bc_INN IbCtx6p.bc_NN] in ESP, EZP, ES, ECP, EW, EWN, EINP, Ct, Cc, Cs, Ch, AG.
    subst vsp vZP vS vCP vW vWN vINP.
    pose proof C as C'.
    destruct C' as [Cret Csp XZ XS XC XW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW Oz Oc Os Ow
                    NI DNf DNZ DNS DNC DNW Sb].
    cbn [IbCtx6p.bc_sp IbCtx6p.bc_R0 IbCtx6p.bc_ZP IbCtx6p.bc_S IbCtx6p.bc_CP IbCtx6p.bc_W IbCtx6p.bc_WN IbCtx6p.bc_NIN
         IbCtx6p.bc_INP IbCtx6p.bc_INN IbCtx6p.bc_NN] in Csp, XZ, XS, XC, XW, DfZ, DfS, DfC, DfW, DZS, DZC, DZW, DSC, DSW,
                                                     DCW, Oz, Oc, Os, Ow, Sb.
    rewrite WINU in *. unfold IbCtx6p.IB_FRAME in *.
    clear Cret CI DIf DIZ DIS DIC DIW NI DNf DNZ DNS DNC DNW.
    (* the heap's blocks lie below ATOP *)
    assert (BLK : forall b, In b LB -> 0 < blk_addr b /\ blk_addr b + blk_size b <= ATOP)
      by (intros b Hb; pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (B0 & _ & _ & B3 & _); lia).
    (* the state's block and the window's *)
    destruct GS as (sblk & SL & SA & SE). rewrite ISZ in SE.
    assert (SIN : In sblk LB) by (apply (IBL (is_self_blk ist) sblk); [left; reflexivity | exact SL]).
    destruct WB as (wblk & WIN & WB1 & WB2).
    pose proof (BLK sblk SIN) as (SB0 & SB1). pose proof (BLK wblk WIN) as (WBb0 & WBb1).
    unfold ZRepP.HOOK_HDR in SA.
    (* the order of the regions (lia stays cheap: no separation disjunctions but ZP / CP's) *)
    rewrite ZIS in SPL. rewrite ZSS in PVA. rewrite IBCS in CPA.
    assert (HSW : w + 32768 <= bv_unsigned sp - 16384) by (clear - WB2 WBb1 ATL SPL; lia).
    assert (HSS : S + 7176 <= bv_unsigned sp - 4336) by (clear - Sb; lia).
    assert (HSP : AddrP.img_hi + 4336 <= bv_unsigned sp) by (clear - Csp; lia).
    clear DfZ DfS DfC DfW DZS DZW DSC DSW DCW Sb.
    (* the memory: changed only in the call's regions, the z_stream's middle and the ctx's pad kept *)
    set (W2 := [(bv_unsigned sp - 4336, bv_unsigned sp); (S, S + 7176); (pv, pv + 56); (pv + 88, pv + 112);
                (cp, cp + 36); (cp + 40, cp + 48); (w, w + 32768)]).
    assert (MU2 : munch W2 m M').
    { intros x Hx. subst W2. cbn [outside] in Hx. destruct MF as [_ MF2].
      cbn [IbCtx6p.bc_sp IbCtx6p.bc_ZP IbCtx6p.bc_S IbCtx6p.bc_CP IbCtx6p.bc_W IbCtx6p.bc_WN] in MF2.
      assert (D : (pv + 56 <= bv_unsigned x < pv + 88 \/ cp + 36 <= bv_unsigned x < cp + 40)
                  \/ ~ (pv + 56 <= bv_unsigned x < pv + 88 \/ cp + 36 <= bv_unsigned x < cp + 40)) by lia.
      rewrite AG by (clear - Hx DZC; lia).
      destruct D as [D|D]; [exact (KEEP x D)|].
      apply MF2; unfold IbCtx6p.IB_FRAME; clear - Hx D; lia. }
    assert (AGF : MemRel.agree_out [(cp + 16, 20); (cp + 40, 8); (pv, 12)] Mp M').
    { intros x Hx. cbn [MemRel.in_franges] in Hx. apply AG; lia. }
    clear MU AG.
    (* writable in M' *)
    assert (WZ : wr_at psegs M' pv 112) by exact (wr_at_transport psegs m M' pv 112 (proj2 ZC) WM).
    assert (WCx : wr_at psegs M' cp 48) by exact (wr_at_transport psegs m M' cp 48 (proj2 CC) WM).
    assert (WWx : wr_at psegs M' w 32768) by exact (wr_at_transport psegs m M' w 32768 (proj2 WC) WM).
    pose proof WZ as (WZ0 & WZ1 & WZ2).
    destruct (PA_wviewP.rw_cb_of_wviewP M' pv 56 ltac:(lia) ltac:(cbn; lia) ltac:(right; lia)
                ltac:(intros a Ha; pose proof (WZ2 (a - pv) ltac:(cbn in Ha; lia)) as Q;
                      replace (pv + (a - pv)) with a in Q by lia; exact Q))
      as (j1' & J1).
    destruct (PA_wviewP.rw_cb_of_wviewP M' (pv + 88) 24 ltac:(lia) ltac:(cbn; lia) ltac:(right; lia)
                ltac:(intros a Ha; pose proof (WZ2 (a - pv) ltac:(cbn in Ha; lia)) as Q;
                      replace (pv + (a - pv)) with a in Q by lia; exact Q))
      as (j2' & J2).
    exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, fc, M', errv, j1', j2'.
    split; [reflexivity|]. split; [exact FRM|].
    unfold bk_opost in OPo. cbv zeta in OPo. destruct OPo as (OWl & OSt & OL & OR).
    unfold InfBackO.bk_oinv in HO. cbv zeta in HO. destruct HO as (Ows & Olw & Ocnt & Oh & Owb & _).
    split.
    { (* the rc range *)
      unfold bl, InfBack.back_leave. cbv zeta. destruct (_ <? _); [| exact OR].
      unfold ZArmsGen.ib_out. cbv zeta.
      destruct (_ <? _); cbn [InfBack.b_w InfBack.set_ret wset_r w_r irset_ret ir_ret andb];
        [destruct (ir_ret _ =? Z_STREAM_END); [unfold Z_BUF_ERROR; lia | exact OR] | exact OR]. }
    split.
    { (* the heap *)
      apply (RMalloc_ifaceP.RHEAP_frame_proof st LB m M' W2 HP MU2 WM).
      apply Forall_forall. intros iv Hiv. subst W2. cbn [In] in Hiv. unfold rclient_write_ok.
      destruct Hiv as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; cbn [fst snd].
      - left. lia.
      - right; right. exists sblk. split; [exact SIN| lia].
      - left. lia.
      - left. lia.
      - left. lia.
      - left. lia.
      - right; right. exists wblk. split; [exact WIN| lia]. }
    split.
    { (* errno *)
      eapply (rw_cells_transport psegs W2 m M'); [exact ERR | exact MU2 | exact WM |].
      subst W2. cbn [disjoint_from cells_size csize]. rewrite I4v. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
      repeat split; lia. }
    split.
    { (* auxv *)
      apply (rauxv_ok_frame m M' ab W2 AUX MU2 WM).
      apply Forall_forall. intros iv Hiv. subst W2. cbn [In] in Hiv.
      destruct Hiv as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; cbn [fst snd]; rewrite I5v; lia. }
    split.
    { (* the read-only image *)
      apply (mem_inv_munch W2 m M' MI MU2). intros x Hx. subst W2. cbn [outside].
      repeat split; lia. }
    split; [exact (ZdDeflRepP.stk_grows m M' lo (bv_unsigned sp) ST GR WM)|].
    split.
    { (* the client addresses outside the call's writes *)
      intros a Ha Hcl Hnz. split; [| intros Hw; exact (WM _ Hw)].
      apply MU2. rewrite wa_unsigned by lia. subst W2. cbn [outside].
      unfold ZiBackStmtDP.zbX in Hnz.
      assert (NS : ~ (bv_unsigned sp - 4336 <= a < bv_unsigned sp)).
      { intros H. unfold rclient_addr, in_block in Hcl.
        destruct Hcl as [H1 | [((H1 & H2) & _) | (b & Hb & B1 & B2)]]; [lia | lia |].
        pose proof (BLK b Hb). lia. }
      assert (NSS : ~ (S <= a < S + 7176)).
      { intros H. apply Hnz. right; right; right. exists (is_self_blk ist), sblk.
        split; [left; reflexivity|]. split; [exact SL| clear - H SA SE SB0 SB1; lia]. }
      assert (NZ : ~ (pv <= a < pv + 112)) by (intros H; apply Hnz; left; exact H).
      assert (NC : ~ (cp <= a < cp + 48)) by (intros H; apply Hnz; right; left; rewrite IBCS; exact H).
      assert (NW : ~ (w <= a < w + 32768)) by (intros H; apply Hnz; right; right; left; rewrite WINU; exact H).
      repeat split; lia. }
    split.
    { (* the z_stream *)
      unfold ZiBackStmtDP.zstrm_back_in_cells in ZC.
      apply rw_split1 in ZC. destruct ZC as (_ & ZC). apply rw_split1 in ZC. destruct ZC as (_ & ZC).
      apply rw_split1 in ZC. destruct ZC as (_ & ZC).
      apply (proj1 (Malloc_ifaceP.rw_cells_app _ _ _ [_; _; _; _] _)) in ZC. destruct ZC as (ZM & _).
      apply (rw_at _ _ (pv + 56)) in ZM; [| cbn; lia].
      assert (ZM' : rw_cells psegs M' (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 ZiStmtDP.P_FA_ZALLOC_HOOK'');
                                                C8 (Z_to_bv 64 ZiStmtDP.P_FA_ZFREE_HOOK''); C8 (Z_to_bv 64 0)]).
      { eapply (rw_cells_transport psegs W2 m M'); [exact ZM | exact MU2 | exact WM |].
        subst W2. cbn [disjoint_from cells_size csize]. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. repeat split; lia. }
      unfold ZiBackStmtDP.zstrm_back_cells.
      apply rw_join1; [exact J1|]. apply (rw_at _ (pv + 56)); [cbn; lia|].
      apply (proj2 (Malloc_ifaceP.rw_cells_app _ _ _ [_; _; _; _] _)). split; [exact ZM'|].
      apply (rw_at _ (pv + 88)); [cbn; lia| exact J2]. }
    split.
    { (* the window *)
      split; [| exact WWx]. split.
      - cbn [cells_wf cell_wf]. split; [| exact I]. unfold to_bytes, arr_slice. rewrite length_map, arr_slice_nat_length'.
        reflexivity.
      - cbn [cells_bytes cbytes]. rewrite app_nil_r.
        apply (cells1_bytes_at' M' w 32768 _ 32768); [| lia | lia | lia].
        destruct HM as [_ _ _ _ _ _ Mwin _ _ _ _ _ _ _ _ _ _ _ _ _ _].
        cbn [IbCtx6p.bc_W IbCtx6p.bc_WN] in Mwin.
        eapply (MemRel.cells_agree_out psegs _ Mp M'); [exact AGF | | cbn; lia | lia | lia | exact Mwin].
        intros x Hx. cbn [MemRel.in_franges]. lia. }
    split.
    { (* the ctx *)
      pose proof HM as HM'.
      destruct HM' as [_ _ _ _ _ _ _ _ _ _ Mctx _ _ _ _ _ _ _ _ _ _]. destruct Mctx as (CI0 & CI8 & CI12 & _).
      cbn [IbCtx6p.bc_CP IbCtx6p.bc_INP] in CI0, CI8, CI12.
      assert (CA : forall a n v, MemRel.cell DPImg.psegs Mp a n v -> cp <= a -> a + Z.of_nat n <= cp + 16 ->
                                 MemRel.cell DPImg.psegs M' a n v).
      { intros a n0 v0 H H1 H2. eapply (MemRel.cell_agree_out DPImg.psegs _ Mp M'); [exact AGF | | lia | lia | exact H].
        intros x Hx. cbn [MemRel.in_franges]. lia. }
      unfold ZiBackStmtDP.ibctx_cells in CC |- *.
      apply rw_split1 in CC. destruct CC as (_ & CC). apply rw_split1 in CC. destruct CC as (_ & CC).
      apply rw_split1 in CC. destruct CC as (_ & CC). apply rw_split1 in CC. destruct CC as (_ & CC).
      apply rw_split1 in CC. destruct CC as (_ & CC). apply rw_split1 in CC. destruct CC as (_ & CC).
      apply rw_split1 in CC. destruct CC as (CP & _).
      apply (rw_at _ _ (cp + 36)) in CP; [| cbn; lia].
      assert (CP' : rw_cells psegs M' (cp + 36) [C4 pad]).
      { eapply (rw_cells_transport psegs W2 m M'); [exact CP | exact MU2 | exact WM |].
        subst W2. cbn [disjoint_from cells_size csize]. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. repeat split; lia. }
      apply rw_join1; [apply rw8_of; [apply CA; [exact CI0 | lia | cbn; lia] | apply (wr_sub M' cp 48 0 8) in WCx; [rewrite Z.add_0_r in WCx; exact WCx | lia | lia | lia]]|].
      apply (rw_at _ (cp + 8)); [cbn; lia|].
      apply rw_join1; [apply rw4_of; [apply CA; [exact CI8 | lia | cbn; lia] | exact (wr_sub M' cp 48 8 4 WCx ltac:(lia) ltac:(lia) ltac:(lia))]|].
      apply (rw_at _ (cp + 12)); [cbn; lia|].
      apply rw_join1; [apply rw4_of; [apply CA; [exact CI12 | lia | cbn; lia] | exact (wr_sub M' cp 48 12 4 WCx ltac:(lia) ltac:(lia) ltac:(lia))]|].
      apply (rw_at _ (cp + 16)); [cbn; lia|].
      apply rw_join1; [apply rw8_of; [exact Ct | exact (wr_sub M' cp 48 16 8 WCx ltac:(lia) ltac:(lia) ltac:(lia))]|].
      apply (rw_at _ (cp + 24)); [cbn; lia|].
      apply rw_join1; [apply rw8_of; [exact Cc | exact (wr_sub M' cp 48 24 8 WCx ltac:(lia) ltac:(lia) ltac:(lia))]|].
      apply (rw_at _ (cp + 32)); [cbn; lia|].
      apply rw_join1; [apply rw4_of; [exact Cs | exact (wr_sub M' cp 48 32 4 WCx ltac:(lia) ltac:(lia) ltac:(lia))]|].
      apply (rw_at _ (cp + 36)); [cbn; lia|].
      apply rw_join1; [exact CP'|].
      apply (rw_at _ (cp + 40)); [cbn; lia|].
      apply rw8_of; [exact Ch | exact (wr_sub M' cp 48 40 8 WCx ltac:(lia) ltac:(lia) ltac:(lia))]. }
    split.
    { (* out()'s counters after inf_leave *)
      unfold ZiBackStmtDP.ibout_rng. unfold bl, InfBack.back_leave. cbv zeta.
      destruct (Z.ltb_spec (ir_left (w_r (InfBack.b_w b'))) (is_wsize (w_s (InfBack.b_w b')))) as [Lt|Ge].
      - destruct (Ocnt Lt) as (Ot & Oca).
        unfold ZArmsGen.ib_out. cbv zeta.
        rewrite zlength_slice0 by lia.
        pose proof (KitFacts.fnv_fold_range (arr_slice (is_window (w_s (InfBack.b_w b'))) 0
                      (is_wsize (w_s (InfBack.b_w b')) - ir_left (w_r (InfBack.b_w b'))))
                      (ZArmsGen.ibo_h (InfBack.b_o b')) Oh) as FH.
        unfold DslZlib.IB_OUT_MAX in *. unfold ZiBackStmtDP.WIN_P.
        destruct (_ <? _); cbn [InfBack.b_o ZArmsGen.ibo_total ZArmsGen.ibo_calls ZArmsGen.ibo_stopped ZArmsGen.ibo_h];
          change (Z.of_N DslZlib.SC_WIN) with 32768; repeat split; try lia.
      - assert (EL0 : ir_left (w_r (InfBack.b_w b')) = is_wsize (w_s (InfBack.b_w b'))) by lia.
        destruct (OL EL0) as (Ot & Oca). unfold DslZlib.IB_OUT_MAX in *.
        change (Z.of_N DslZlib.SC_WIN) with 32768. repeat split; lia. }
    split; [exact OWl|].
    intros j Hj. apply Owb.
  Qed.
End Post.
