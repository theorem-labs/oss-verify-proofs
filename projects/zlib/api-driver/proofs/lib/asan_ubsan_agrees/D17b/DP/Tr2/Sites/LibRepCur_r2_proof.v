(*                      for        (                   , RULING    ;       's Plan A of       ): PROOF of the theme file
                                (         , md5         ) at the concrete representation
   librep := Tr2/LibRepP.librepP srep_def srep_inf trep tfp, hp := hpP.
   Section = Tr2/LibRepP.v's Section LibRepP Variables and Hypotheses (l.638-671, word for word) PLUS the 11-15 srep-level
   hypotheses the 11-15 arms used for these facts (word for word, same names), each discharged at the composition's instance by
   its 11-15 prover:
     SREP_INF_CUR       (11-15 D17b/DP/Sp/P_syncO.v:117)     <- ZiLawsP.srep_inf_cur_ok (D17b/DP/Zi/ZiLawsP.v:181)
     SREP_INF_CUR_FRAME (11-15 D17b/DP/Sp/P_syncO.v:118-120) <- ZiLawsP.srep_inf_cur_frame_ok (ZiLawsP.v:186)
   ZRepLawsP.zs_curwP (11-15 D17b/DP/ZRepLawsP.v:113) is LibRepCurDef_r2.zs_curwR (the same text; ZRepLawsP is not built for r2);
   ZRepLawsP.cur_ivlP (ZRepLawsP.v:116) is restated below under its name.
   Theorems: LibRepCur_inf_cells_r2_ok : LibRepCur_inf_cells_r2_stmt (librepP ..) hpP and
   LibRepCur_inf_frame_r2_ok : LibRepCur_inf_frame_r2_stmt (librepP ..) hpP, over the Section above. The frame law rests on the
   shared core minvc_strm_write (lu_same for the slot, PA_supd.minvc_close_supd for the rest), also used by
   LibRepCurDef_r2_proof and LibRepCurInf_r2_proof.
   Print Assumptions of each theorem: the 13 PrimInt63 / PrimString / PrimArray names only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD ZLiftFacts LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_minv PA_supd.   (* qualified: pconsts_transport, minvc_close_supd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepCurDef_r2 LibRepCur_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** 11-15 ZRepLawsP.v:116, verbatim: the cursor bytes of the z_stream at [pv] *)
Definition cur_ivlP (pv a : Z) : Prop :=
  (pv + AddrP.o_z_stream__next_in <= a < pv + AddrP.o_z_stream__next_in + 8)
  \/ (pv + AddrP.o_z_stream__avail_in <= a < pv + AddrP.o_z_stream__avail_in + 4)
  \/ (pv + AddrP.o_z_stream__next_out <= a < pv + AddrP.o_z_stream__next_out + 8)
  \/ (pv + AddrP.o_z_stream__avail_out <= a < pv + AddrP.o_z_stream__avail_out + 4).

Section LibRepCurProof.
  Context {rc : runConstT}.
  (** Tr2/LibRepP.v l.638-671, word for word *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis trep_cells : forall m t LA HA, trep m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegs m (PDSL_STATICS + 40) cs.
  Hypothesis trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
      rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trep m t' LA HA.
  (** the 11-15 srep-level hypotheses of these facts (P_syncO.v:117-120), word for word *)
  Hypothesis SREP_INF_CUR : forall m L HA pv z st, srep_inf m L HA pv z st -> exists ni ai no ao : word, zs_curwR m pv ni ai no ao.
  Hypothesis SREP_INF_CUR_FRAME : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, (fp_strm pv a /\ ~ cur_ivlP pv a) \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) ->
      (exists ni ai no ao : word, zs_curwR m' pv ni ai no ao) -> srep_inf m' L HA pv z st.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  (** a library stream slot under the relation: its word is 16 into a non-scratch arena block (heap), the slot's srep *)
  Lemma slot_strm_minv : forall F d st m c slot o,
    pactx_ok F -> MemInvPc LIB hpP F d st m c -> (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some o ->
    lib_payload (Some o) = true ->
    exists LA LBL HA blk, librepPx srep_def srep_inf trep tfp m d (pws c) LA LBL HA /\ RHEAP st (ac_lb F ++ LA ++ LBL) m
      /\ In blk (pay_arena LA) /\ nthN slot (pws c) 0 = blk_addr blk + 16 /\ 16 + 112 <= blk_size blk
      /\ blk_addr blk + blk_size blk <= ATOP /\ 0 <= blk_addr blk
      /\ match o with
         | ZO_def z ds => srep_def m (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z ds
         | ZO_inf z s => srep_inf m (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z s
         | _ => True
         end.
  Proof.
    intros F d st m c slot o AOK MI SLT HPS LP.
    destruct MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [HA LRX] & _).
    pose proof (lux_slot_rep LRX (N.to_nat slot) ltac:(lia)) as SR. unfold slot_rep in SR.
    rewrite <- !nthN_i16 in SR. rewrite HPS in SR.
    destruct o as [bs|bs|z ds|z s]; cbn in LP; try discriminate LP.
    all: destruct SR as (_ & _ & (blk & INb & EPV & SZ) & SREP); change (Z.of_N SIZEOF_z_stream) with 112 in SZ.
    all: assert (INbL : In blk (ac_lb F ++ LA ++ LBL))
           by (apply in_or_app; right; apply in_or_app; left; apply in_lib_arena; exact (pay_arena_sub _ _ INb)).
    all: pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (R1 & R2 & R3 & R4 & R5).
    all: exists LA, LBL, HA, blk.
    all: split; [exact LRX|]; split; [exact HP|]; split; [exact INb|]; split; [exact EPV|].
    all: split; [lia|]; split; [lia|]; split; [lia| exact SREP].
  Qed.

  (** LibRepCur_r2's cells law at librepP *)
  Theorem LibRepCur_inf_cells_r2_ok : LibRepCur_inf_cells_r2_stmt LIB hpP.
  Proof.
    unfold LibRepCur_inf_cells_r2_stmt.
    intros F d st m c slot z ist AOK MI SLT HPS.
    destruct (slot_strm_minv F d st m c slot (ZO_inf z ist) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & SREP).
    destruct (SREP_INF_CUR _ _ _ _ _ _ SREP) as (ni & ai & no & ao & CNI & CAI & CNO & CAO).
    split; [lia|]. split; [lia|]. exists ni, ai. split; assumption.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** ** the frame core: a write confined to a library slot's z_stream    *)
  (* ------------------------------------------------------------------- *)
  (** two blocks of the heap list: the same block, or apart (RHEAP: distinct ids, disjoint blocks) *)
  Lemma heap_two_blocks : forall s L m b1 b2, RHEAP s L m -> In b1 L -> In b2 L ->
    b1 = b2 \/ blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
  Proof.
    intros s L m b1 b2 HP H1 H2.
    destruct (PA_minv.bptr_eq_dec (blk_id b1) (blk_id b2)) as [E|NE].
    - left. exact (PA_minv.nodup_map_inj blk_id L b1 b2 (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) H1 H2 E).
    - right. exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE).
  Qed.
  (** an arena block and a library block are apart *)
  Lemma la_lbl_apart : forall s LB LA LBL m b1 b2, RHEAP s (LB ++ LA ++ LBL) m -> In b1 LA -> In b2 LBL ->
    blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
  Proof.
    intros s LB LA LBL m b1 b2 HP H1 H2.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite map_app in ND. apply NoDup_app_remove_l in ND.
    pose proof (PA_minv.nodup_map_split blk_id LA LBL b1 b2 ND H1 H2) as NE.
    eapply RMalloc_ifaceP.RHEAP_blocks_disjoint_proof; [exact HP| | | exact NE];
      apply in_or_app; right; apply in_or_app; [left; exact H1| right; exact H2].
  Qed.
  (** (   , a list fact) *)
  Lemma set_nth_same {A} : forall (l : list A) i dflt, (i < length l)%nat -> set_nth i l (nth i l dflt) = l.
  Proof. induction l as [|x l IH]; intros [|i] dflt H; cbn in *; try lia; [reflexivity| f_equal; apply IH; lia]. Qed.

  (** the relation across a write confined to [pv, pv + 112) of a library slot's z_stream (pv = the slot's word), given the
      slot's representation at the new memory from the old one when the slot's own blocks are unchanged *)
  Lemma minvc_strm_write : forall F d st m m' c slot o W,
    pactx_ok F -> MemInvPc LIB hpP F d st m c -> (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some o ->
    lib_payload (Some o) = true ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    wbelow W (nthN slot (pws c) 0) (nthN slot (pws c) 0 + 112) ->
    (forall LBL HA, (forall a, fp_blks (bmap (d_blocks d) LBL) (obj_blks (Some o)) a -> m' (wa a) = m (wa a)) ->
       match o with
       | ZO_def z ds => srep_def m (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z ds -> srep_def m' (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z ds
       | ZO_inf z s => srep_inf m (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z s -> srep_inf m' (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z s
       | _ => True
       end) ->
    MemInvPc LIB hpP F d st m' c.
  Proof.
    intros F d st m m' c slot o W AOK MI SLT HPS LP MU WM MI' FW KS.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [HA LRX] & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (Hi : (N.to_nat slot < 16)%nat) by lia.
    assert (HPSi : h_p (nth (N.to_nat slot) (d_h d) h_empty) = Some o) by (rewrite <- nthN_i16; exact HPS).
    assert (PVi : nth (N.to_nat slot) (pws c) 0 = nthN slot (pws c) 0) by (rewrite <- nthN_i16; reflexivity).
    pose proof (lux_slot_rep LRX (N.to_nat slot) Hi) as SR0. unfold slot_rep in SR0. rewrite HPSi, PVi in SR0.
    set (pv := nthN slot (pws c) 0) in *.
    destruct SR0 as (HK & HPV & SR).
    (* the stream's arena block *)
    assert (BLK : exists blk, In blk (pay_arena LA) /\ pv = blk_addr blk + 16 /\ 16 + 112 <= blk_size blk).
    { destruct o as [bs|bs|z ds|z s]; cbn in LP; try discriminate LP; cbn in SR;
        destruct SR as ((blk & INb & EPV & SZ) & _); exists blk; change (Z.of_N SIZEOF_z_stream) with 112 in SZ; auto. }
    destruct BLK as (blk & INb & EPV & SZ).
    assert (INbA : In blk LA) by exact (in_lib_arena _ _ (pay_arena_sub _ _ INb)).
    assert (INbL : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INbA).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (R1 & R2 & R3 & R4 & R5).
    (* a write to an address outside [pv, pv + 112) is none *)
    assert (MUa : forall a, 0 <= a < 2^64 -> (a < pv \/ pv + 112 <= a) -> m' (wa a) = m (wa a)).
    { intros a Ra Oa. apply MU. rewrite wa_unsigned by lia. exact (wbelow_outside W pv (pv + 112) a FW Oa). }
    (* the slot's own blocks are unchanged *)
    assert (BLKS : forall a, fp_blks (bmap (d_blocks d) LBL) (obj_blks (Some o)) a -> m' (wa a) = m (wa a)).
    { intros a (b0 & blk0 & Hb0 & Hblk0 & R0). pose proof (bmap_In _ _ _ _ Hblk0) as INb0.
      assert (INb0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INb0).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb0L) as (D1 & D2 & D3 & D4 & D5).
      pose proof (la_lbl_apart _ _ _ _ _ blk blk0 HP INbA INb0) as AP.
      apply MUa; lia. }
    (* the representation at m': the slot re-filed with itself (lu_same), the other slots and the tables apart *)
    assert (LRX1 : librepPx srep_def srep_inf trep tfp m' (sd_h d (set_nth (N.to_nat slot) (d_h d) (nth (N.to_nat slot) (d_h d) h_empty)))
                     (set_nth (N.to_nat slot) (pws c) (nth (N.to_nat slot) (pws c) 0)) LA LBL HA).
    { apply (lu_same srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame
               m m' d (pws c) LA LBL HA (N.to_nat slot) (nth (N.to_nat slot) (d_h d) h_empty) (nth (N.to_nat slot) (pws c) 0)
               LRX Hi (Permutation_refl _)).
      - (* the tables and the other slots are unchanged *)
        intros a [Ha|[Ha|(j & Hj & NE & FPj)]].
        + apply MUa; unfold PDSL_STATICS in Ha; lia.
        + destruct (trep_fp _ _ _ _ _ (lux_trep LRX) Ha) as [IH|(b & Hb & Rb)].
          * apply MUa; unfold ihdr_range, PDSL_STATICS in IH; lia.
          * assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact (in_lib_arena _ _ Hb)).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (B1 & B2 & B3 & B4 & B5).
            apply MUa; [lia|].
            destruct (Z_lt_le_dec a pv) as [L1|L1]; [left; exact L1|]. destruct (Z_lt_le_dec a (pv + 112)) as [L2|L2]; [|right; exact L2].
            exfalso. apply (lux_strm_tfp LRX (N.to_nat slot) a Hi ltac:(rewrite HPSi; exact LP)); [| exact Ha].
            rewrite PVi. unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia.
        + pose proof (lux_slot_rep LRX j Hj) as (HKj & HPVj & SRj). hnf in FPj.
          assert (WJ : h_p (nth j (d_h d) h_empty) <> None -> nth j (pws c) 0 <> pv).
          { intros Oj. rewrite <- PVi.
            exact (lux_words_same srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX Hi ltac:(rewrite HPSi; discriminate) j Hj NE Oj). }
          revert FPj SRj WJ. destruct (h_p (nth j (d_h d) h_empty)) as [[bsj|bsj|zj dsj|zj sj]|]; intros FPj SRj WJ; [| | | | destruct FPj].
          1,2: destruct SRj as (_ & _ & (blkj & INbj & EPVj & SZj));
               assert (INbjL : In blkj (ac_lb F ++ LA ++ LBL))
                 by (apply in_or_app; right; apply in_or_app; left; exact (in_lib_arena _ _ (pay_arena_sub _ _ INbj)));
               pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbjL) as (C1 & C2 & C3 & C4 & C5);
               destruct (heap_two_blocks _ _ _ blkj blk HP INbjL INbL) as [E|D];
               [subst blkj; exfalso; apply (WJ ltac:(discriminate)); lia| apply MUa; lia].
          1,2: destruct SRj as ((blkj & INbj & EPVj & SZj) & _); change (Z.of_N SIZEOF_z_stream) with 112 in SZj;
               destruct FPj as [FS|(b0 & blk0 & Hb0 & Hblk0 & R0)];
               [ unfold fp_strm in FS; change (Z.of_N SIZEOF_z_stream) with 112 in FS;
                 assert (INbjL : In blkj (ac_lb F ++ LA ++ LBL))
                   by (apply in_or_app; right; apply in_or_app; left; exact (in_lib_arena _ _ (pay_arena_sub _ _ INbj)));
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbjL) as (C1 & C2 & C3 & C4 & C5);
                 destruct (heap_two_blocks _ _ _ blkj blk HP INbjL INbL) as [E|D];
                 [subst blkj; exfalso; apply (WJ ltac:(discriminate)); lia| apply MUa; lia]
               | pose proof (bmap_In _ _ _ _ Hblk0) as INb0;
                 assert (INb0L : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INb0);
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb0L) as (D1 & D2 & D3 & D4 & D5);
                 pose proof (la_lbl_apart _ _ _ _ _ blk blk0 HP INbA INb0) as AP;
                 apply MUa; lia ].
      - (* the slot itself at m' *)
        unfold slot_rep. rewrite HPSi, PVi. split; [exact HK|]. split; [exact HPV|].
        destruct o as [bs|bs|z ds|z s]; cbn in LP; try discriminate LP; cbn in SR, KS |- *; destruct SR as (IA & SREP).
        + split; [exact IA|]. exact (KS LBL HA BLKS SREP).
        + split; [exact IA|]. exact (KS LBL HA BLKS SREP).
      - intros _ a FS TF. exact (lux_strm_tfp LRX (N.to_nat slot) a Hi ltac:(rewrite HPSi; exact LP) FS TF).
      - intros _. exact (lux_words_same srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX Hi ltac:(rewrite HPSi; discriminate)).
      - exact (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX Hi).
      - hnf. rewrite HPSi. destruct o; try exact I; cbn in LP; discriminate LP.
      - hnf. rewrite HPSi. destruct o as [bs|bs|z ds|z s]; try exact I. exact (lux_slot_blk LRX (N.to_nat slot) z ds Hi HPSi). }
    rewrite (set_nth_same (d_h d)) in LRX1 by (rewrite (vw_h_len _ WF); exact Hi).
    rewrite (set_nth_same (pws c)) in LRX1 by (erewrite lux_ps16; [exact Hi| exact LRX]).
    replace (sd_h d (d_h d)) with d in LRX1 by (destruct d; reflexivity).
    (* the rest of the relation: PA_supd.minvc_close_supd with XL = blk's payload *)
    eapply (PA_supd.minvc_close_supd LIB hpP F d d st m m' (fun a => blk_addr blk + 16 <= a < blk_addr blk + blk_size blk) c c LA LBL errv);
      [ exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact AEF | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
      | exact UP | exact UR | exact SO | exact AOK | | | exact MI' | | | | | exists HA; exact LRX1 | | exact REL | exact WF
      | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | ].
    - (* rpres *)
      intros a Ra Hcl Hx. split; [| intros X; apply WM; exact X].
      apply MUa; [exact Ra|]. destruct (Z_lt_le_dec a pv) as [L1|L1]; [left; exact L1|]. right.
      destruct (Z_lt_le_dec a (pv + 112)) as [L2|L2]; [exfalso; apply Hx; right; cbv beta; lia| exact L2].
    - (* libdom *)
      intros a Ha. right. exists blk. split; [exact (pay_arena_sub _ _ INb)| cbv beta in Ha; lia].
    - (* the stack *)
      eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. eapply wbelow_disjoint; [exact FW| lia].
    - (* the heap *)
      eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact FW]. intros [l h] [F1 F2]. cbn [fst snd] in F1, F2. right; right. exists blk. split; [exact INbL|]. cbn. lia.
    - (* errno *)
      eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. eapply wbelow_disjoint; [exact FW|]. cbn. unfold RERRNO. lia.
    - (* the auxv cell *)
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact FW]. intros [l h] [F1 F2]. cbn [fst snd] in F1, F2 |- *. unfold RAUXV_CELL. lia.
    - (* V *)
      unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. eapply wbelow_disjoint; [exact FW|].
      rewrite vcells_size. unfold P_V_OFF. lia.
    - (* the constant band *)
      eapply PA_minv.pconsts_transport; [exact BAND| exact MU| exact WM| eapply wbelow_disjoint; [exact FW| unfold P_BAND_OFF; lia]
                                        | eapply wbelow_disjoint; [exact FW| unfold P_PRIME_OFF; lia]].
  Qed.

  (** LibRepCur_r2's frame law at librepP: the two cursor words next_in / avail_in written *)
  Theorem LibRepCur_inf_frame_r2_ok : LibRepCur_inf_frame_r2_stmt LIB hpP.
  Proof.
    unfold LibRepCur_inf_frame_r2_stmt.
    intros F d st m m' c slot z ist ni ai AOK MI SLT HPS MU WM MI' CNI CAI.
    destruct (slot_strm_minv F d st m c slot (ZO_inf z ist) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & _).
    pose proof ATOP_hi as AH.
    apply (minvc_strm_write F d st m m' c slot (ZO_inf z ist) _ AOK MI SLT HPS eq_refl MU WM MI').
    - unfold wbelow. repeat constructor; cbn; lia.
    - intros LBL' HA' BLKS SREPm.
      destruct (SREP_INF_CUR _ _ _ _ _ _ SREPm) as (ni0 & ai0 & no & ao & CNI0 & CAI0 & CNO & CAO).
      apply (SREP_INF_CUR_FRAME m m' _ HA' _ z ist SREPm).
      + intros a [[FS NC]|FB]; [| exact (BLKS a FB)].
        unfold fp_strm in FS. change (Z.of_N SIZEOF_z_stream) with 112 in FS.
        apply MU. rewrite wa_unsigned by lia. cbn [outside]. unfold cur_ivlP in NC. change AddrP.o_z_stream__next_in with 0 in NC.
        change AddrP.o_z_stream__avail_in with 8 in NC. split; [lia| exact I].
      + exists ni, ai, no, ao. unfold zs_curwR in *. split; [exact CNI|]. split; [exact CAI|]. split.
        * eapply rw_cells_transport; [exact CNO| exact MU| exact WM|]. cbn. change AddrP.o_z_stream__next_out with 24. lia.
        * eapply rw_cells_transport; [exact CAO| exact MU| exact WM|]. cbn. change AddrP.o_z_stream__avail_out with 32. lia.
  Qed.
End LibRepCurProof.
