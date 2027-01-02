(*         (Part D, ZD_P_SMALLS,           ): deflateTune / deflateSetHeader's statements (ZdStmt2DP) for
   ZdRepP.srep_def0, the twin of                (            's;                          ): the raw walks
   (ZdSmallRawP) + srep_def0's field facts (DS6p, through CellBridge) + the model, with the stores' effect on the
   representation moved by ZdFrameP. ZdLiftP carries each theorem to the twin srep_def. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdModelU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* image-free names, imported by name *)
Import ZdRawU(land3_mod4, dstatus_ok, dbound_fixed, dbound_store, dbound_res, dbound_res_tight, dbound_res_store,
  dbound_res_fixed, gz_strl, dwrap_hdr, sx32_add2_lo32, hcrc2, dwrap_nohdr, dwrap, dbound_bad).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRawP ZdRepP ZdSmallRawP ZdFrameP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     speed (             ,                 step 1): no zify_cheap_cleanup pass in lia *)

(*               (G08 speed,     ; proofs only, every statement unchanged): the 60-field splits carry each untouched
   struct field across the walk's write set W by the GAP of W it lies in: one disjointness fact per gap [S + g1, S + g2),
   proved once (gapd_s), and one closed boolean per field (cell_munch_gap_s / gap_cell_s), instead of three lia per field
   over the whole field (the splits cost 14.7 and 13.6 s u at zr13; 2.6 and 1.8 s u with a clear - alone) *)
Lemma dfrom_sub_gs : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; cbn [disjoint_from]; intros a n a' n' D H1 H2; [exact I|].
  destruct D as [D1 D2]. split; [lia| exact (IH _ _ _ _ D2 H1 H2)].
Qed.
Lemma cell_munch_gap_s : forall W (m m' : mem) S g1 g2 o w v,
  munch W m m' -> disjoint_from W (S + g1) (g2 - g1) -> 0 <= S -> S + 5968 <= 2^64 ->
  ((0 <=? g1) && (g2 <=? 5968) && (g1 <=? o) && (o + Z.of_nat w <=? g2))%bool = true ->
  MemRel.cell psegs m (S + o) w v -> MemRel.cell psegs m' (S + o) w v.
Proof.
  intros W m m' S g1 g2 o w v MU D SG0 SGH B C.
  rewrite !Bool.andb_true_iff, !Z.leb_le in B. destruct B as (((B1 & B2) & B3) & B4).
  eapply cell_munch; [exact C | exact MU | lia | lia |]. eapply dfrom_sub_gs; [exact D | lia | lia].
Qed.
(* the field-by-field update premise as ONE structural conjunction (computed by a single cbn), in place of fields_upd's
   nth_error premise, which the 60-way destruct recomputed for every field (quadratic in the field count) *)
Fixpoint fupd_all_s (m m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: vs1, v' :: vs1' =>
      (MemRel.cell psegs m (A + o) w v -> MemRel.cell psegs m' (A + o) w v') /\ fupd_all_s m m' A L' vs1 vs1'
  | _, _, _ => False
  end.
Lemma fields_upd_all_s : forall (m m' : mem) A L vs vs',
  MemRel.fields psegs m A L vs -> fupd_all_s m m' A L vs vs' -> MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' A L. induction L as [|[o w] L IH]; intros [|v vs] [|v' vs'] HF HU;
    cbn [MemRel.fields fupd_all_s] in HF, HU |- *; try contradiction; try exact I.
  destruct HF as (C & HF). destruct HU as (U & HU). split; [exact (U C)| exact (IH vs vs' HF HU)].
Qed.
Local Ltac gapd_s MU Sv g1 g2 prover :=
  lazymatch type of MU with munch ?W _ _ =>
    let G := fresh "GAP" in assert (G : disjoint_from W (Sv + g1) (g2 - g1)) by prover end.
Local Ltac gap_cell_s MU SG0 SGH C :=
  match goal with G : disjoint_from _ (_ + ?g1) (?g2 - _) |- _ =>
    apply (cell_munch_gap_s _ _ _ _ g1 g2 _ _ _ MU G SG0 SGH); [reflexivity | exact C] end.

(** a field's E1 cell as the walk's rw_cells: the cell (read) plus the struct's writability *)
Lemma cell_rw_C4 : forall (m : mem) a v S, MemRel.cell psegs m a 4 v -> wr_at psegs m S DS6p.ds6p_SIZE ->
  S <= a -> a + 4 <= S + DS6p.ds6p_SIZE -> 0 <= a ->
  rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v S C W H1 H2 H3. pose proof W as (WB0 & WB1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m a v C); unfold DS6p.ds6p_SIZE in *; lia|].
  cbn [cells_size csize]. apply (wr_at_sub m S DS6p.ds6p_SIZE); unfold DS6p.ds6p_SIZE in *; first [exact W | lia].
Qed.

(** the self block's interval is the second of strm_ivls *)
Lemma strm_ivls_self : forall L pv ds blk, L (ds_self_blk ds) = Some blk ->
  exists r, ZdStmt2DP.strm_ivls L pv ds = (pv, pv + ZdStmtDP.ZSTRM_SIZE) :: (blk_addr blk, blk_addr blk + blk_size blk) :: r.
Proof.
  intros L pv ds blk E. unfold ZdStmt2DP.strm_ivls, ZdStmt2DP.blk_ivls, LibInvD.def_blks. cbn [flat_map]. rewrite E.
  eexists. reflexivity.
Qed.

(** r5: the same for the write set of the calls that write only the state, blk_ivls *)
Lemma blk_ivls_self : forall L ds blk, L (ds_self_blk ds) = Some blk ->
  exists r, ZdStmt2DP.blk_ivls L (LibInvD.def_blks ds) = (blk_addr blk, blk_addr blk + blk_size blk) :: r.
Proof.
  intros L ds blk E. unfold ZdStmt2DP.blk_ivls, LibInvD.def_blks. cbn [flat_map]. rewrite E.
  eexists. reflexivity.
Qed.

(** the state struct is apart from the z_stream and from each of the four arrays (dsk_apart's pairs that involve it) *)
Lemma dsk_apart_struct : forall pv S p ds, dsk_apart pv S p ds ->
  (pv + 112 <= S \/ S + DS6p.ds6p_SIZE <= pv)
  /\ (S + DS6p.ds6p_SIZE <= DSLayout.p_window p \/ DSLayout.p_window p + arr_len (ds_window ds) <= S)
  /\ (S + DS6p.ds6p_SIZE <= DSLayout.p_prev p \/ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= S)
  /\ (S + DS6p.ds6p_SIZE <= DSLayout.p_head p \/ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= S)
  /\ (S + DS6p.ds6p_SIZE <= DSLayout.p_pending_buf p \/ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= S).
Proof.
  intros pv S p ds A. unfold dsk_apart in A. cbn [all_apart] in A. rewrite !Forall_cons_iff in A. cbn [fst snd] in A.
  cbv beta in A. destruct A as ((AZ & _) & ((AW & AP & AH & AB & _) & _)). cbn [fst snd] in *. repeat split; assumption.
Qed.

Section Small.

  Theorem deflateTune_stmtP0_holds : ZdStmt2DP.deflateTune_stmtP srep_def0.
  Proof.
    unfold ZdStmt2DP.deflateTune_stmtP, ZdStmt2DP.zd_pre, ZdStmt2DP.stk_apart, ZdStmt2DP.P_DEFLATETUNE.
    intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv good lazy nice
      chain z ds SR (MI & ST & LOSP & SP16 & RA2 & FRM) SA GR LZ NR CR _.   (* r17: the ranges *)
    destruct SR as (S & p & gh & SAt). pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof ZS as ZS0. pose proof RG as RG0.
    unfold zsrep, zsrep_hz in ZS. destruct ZS as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    unfold dsk_ranges in RG. pose proof (proj1 ST) as LO0.
    pose proof (DSLayout.dsl_strm _ _ _ _ _ _ _ _ SC) as CSTRM.
    pose proof (DSLayout.dsl_status _ _ _ _ _ _ _ _ SC) as CST.
    unfold DPImg.psegs in CSTRM, CST. rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CST.
    apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
    assert (ZAN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
    assert (ZFN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
    destruct BLK as ((blk & LB & SA0 & SR0) & BLK2). pose proof (strm_ivls_self L pv ds blk LB) as (r & ER).
    unfold HOOK_HDR, DS6p.ds6p_SIZE in SA0, SR0.
    destruct (deflateStateCheck ds) eqn:CHK.
    - (* rejected: Z_STREAM_ERROR, nothing written *)
      unfold deflateTune_m. rewrite CHK.
      assert (NOK : ~ dstatus_ok (ds_status ds)) by (intros H; apply deflateStateCheck_false in H; congruence).
      eapply evt_mono.
      + eapply (deflateTune_bad m F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
                  (Z_to_bv 64 chain) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 pv S (ds_status ds)).
        all: first [ exact (proj1 ZAL) | exact (proj1 ZFR) | exact (proj1 ZST) | eassumption | lia ].
      + intros ms' (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & E & FRM').
        unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', a1, a2, a3, a4, a5', a6', a7', t3', t4', t5', t6', fc', m.
        split; [exact E|]. unfold Z_STREAM_ERROR.
        repeat match goal with |- _ /\ _ => split end.
        all: first [ assumption | lia | apply munch_refl | apply wmono_refl
                   | exists S, p, gh; exact SAt0 ].
    - (* accepted *)
      pose proof (proj1 (deflateStateCheck_false ds) CHK) as SOK.
      unfold deflateTune_m. rewrite CHK.
      pose proof (DS6p.ds6p_max_chain_length _ _ _ _ SC) as F31.
      pose proof (DS6p.ds6p_max_lazy_match _ _ _ _ SC) as F32.
      pose proof (DS6p.ds6p_good_match _ _ _ _ SC) as F35.
      pose proof (DS6p.ds6p_nice_match _ _ _ _ SC) as F36.
      unfold DPImg.psegs in F31, F32, F35, F36.
      destruct WRb as (WS & WW & WP & WH & WB & WZ).
      apply cell_rw_C4 with (S := S) in F31; [|exact WS|lia|unfold DS6p.ds6p_SIZE; lia|lia].
      apply cell_rw_C4 with (S := S) in F32; [|exact WS|lia|unfold DS6p.ds6p_SIZE; lia|lia].
      apply cell_rw_C4 with (S := S) in F35; [|exact WS|lia|unfold DS6p.ds6p_SIZE; lia|lia].
      apply cell_rw_C4 with (S := S) in F36; [|exact WS|lia|unfold DS6p.ds6p_SIZE; lia|lia].
      eapply evt_mono.
      + eapply (deflateTune_raw m F fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  pv S (ds_status ds) good lazy nice chain).
        all: first [ exact (proj1 ZAL) | exact (proj1 ZFR) | exact (proj1 ZST) | eassumption | lia ].
      + intros ms' (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & E & FRM'
                    & MU & WM & MI' & HC' & HL' & HG' & HN').
        unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', a1, a2, a3, a4, a5', a6', a7', t3', t4', t5', t6', fc', m'.
        split; [exact E|]. split; [exact FRM'|]. split; [unfold Z_OK; lia|].
        (* the four fields lie in the self block, apart from the z_stream, the arrays and the free stack *)
        assert (MUw : munch (ZdStmt2DP.blk_ivls L (LibInvD.def_blks ds) ++ [(lo, bv_unsigned sp)]) m m').
        { destruct (blk_ivls_self L ds blk LB) as (rb & EB).
          eapply munch_weaken; [|exact MU]. rewrite EB. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (Hb & _). clear - Hb SA0 SR0. repeat split; lia. }
        split; [exact MUw|]. split; [exact WM|]. split; [exact MI'|].
        split.
        { rewrite ER in SA. inversion SA as [|? ? SAp SAr]. inversion SAr as [|? ? SAs _]. cbv beta in SAs. cbn [fst snd] in SAs.
          eapply stk_transport_disjoint; [exact ST | exact MU | exact WM | cbn [disjoint_from]].
          clear - SAs SA0 SR0 LOSP. repeat split; lia. }
        pose proof WW as (WW0 & WW1 & _). pose proof WP as (WP0 & WP1 & _).
        pose proof WH as (WH0 & WH1 & _). pose proof WB as (WB0 & WB1 & _).
        exists S, p, gh. unfold srep_at, srep_at_hz.
        split; [eapply zsrep_munch; [exact ZS0 | exact MU | exact WM | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (AZ & _); clear - AZ; unfold DS6p.ds6p_SIZE in AZ; repeat split; lia]|].
        split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
        split; [exact GZ|].
        split.
        { (*               (G08 speed,     ; proof only): the field update by fields_upd_all_s (one cbn computes the 60
             per-field implications) and the untouched fields by the write set's gaps; was fields_upd + a 60-way destruct with
             three lia per field over the whole context (14.7 s u at zr13) *)
          eapply fields_upd_all_s; [exact SC |].
          clear - MU HC' HL' HG' HN' S0 S8 SH.
          (* the walk's write set: the four tuned cells at S + 188 .. 196 and S + 204 .. 212; gaps [0,188) [196,204) [212,5968) *)
          assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
          gapd_s MU S 0 188 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
          gapd_s MU S 196 204 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
          gapd_s MU S 212 5968 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
          cbn -[MemRel.cell psegs]. repeat match goal with |- _ /\ _ => split end.
          all: first [ exact I | intros C;
                 first [ gap_cell_s MU SG0 SGH C
                       | apply (cell_mod m' _ 4 chain); [apply rw_C4_cell; exact HC' | change (2 ^ (8 * Z.of_nat 4)) with (2^32); rewrite wrap32_mod, Z.mod_mod by lia; reflexivity]
                       | apply (cell_mod m' _ 4 lazy); [apply rw_C4_cell; exact HL' | change (2 ^ (8 * Z.of_nat 4)) with (2^32); rewrite wrap32_mod, Z.mod_mod by lia; reflexivity]
                       | apply (cell_mod m' _ 4 good); [apply rw_C4_cell; exact HG' | change (2 ^ (8 * Z.of_nat 4)) with (2^32); rewrite wrap32_mod, Z.mod_mod by lia; reflexivity]
                       | apply rw_C4_cell; exact HN' ] ]. }
        split; [eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; lia | lia | unfold DS6p.ds6p_SIZE in *; lia]|].
        split; [exact TL|]. split; [exact RG0|]. split; [exact DZ|]. split; [exact DB8|].
        split; [assert (WA' : DS6p.ds6p_windowA m' p ds) by (eapply arr_munch; [exact WA | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & AW & _); clear - AW; unfold DS6p.ds6p_SIZE in AW; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact WA'|].
        split; [assert (PA' : DS6p.ds6p_prevA m' p ds) by (eapply arr_munch; [exact PA | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & _ & AP & _); clear - AP; unfold DS6p.ds6p_SIZE in AP; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact PA'|].
        split; [assert (HD' : DS6p.ds6p_headA m' p ds) by (eapply arr_munch; [exact HD | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & _ & _ & AH & _); clear - AH; unfold DS6p.ds6p_SIZE in AH; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact HD'|].
        split; [assert (PB' : DS6p.ds6p_pendA m' p ds) by (eapply arr_munch; [exact PB | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & _ & _ & _ & AB); clear - AB; unfold DS6p.ds6p_SIZE in AB; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact PB'|].
        (* (C) setter-chain cure, proof only (s5,           ): the block predicate over the tuned state is unfolded
           and split first; one `exact` of the nested pair against the folded predicate cost the kernel 9.6 s *)
        split; [unfold dsk_blocks_hz; split; [exact (ex_intro _ blk (conj LB (conj SA0 SR0))) | exact BLK2]|].
        split; [assert (WR' : dsk_wr m' ds S p) by (unfold dsk_wr; repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption); exact WR'|].
        exact (conj APt DIv).
  Qed.

  Theorem deflateSetHeader_stmtP0_holds : ZdStmt2DP.deflateSetHeader_stmtP srep_def0.
  Proof.
    unfold ZdStmt2DP.deflateSetHeader_stmtP, ZdStmt2DP.zd_pre, ZdStmt2DP.stk_apart, ZdStmt2DP.P_DEFLATESETHEADER.
    intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv hp hid
      z ds SR (MI & ST & LOSP & SP16 & RA2 & FRM) SA HID HAh HPR.
    destruct SR as (S & p & gh & SAt). pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof ZS as ZS0. pose proof RG as RG0.
    unfold zsrep, zsrep_hz in ZS. destruct ZS as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    unfold dsk_ranges in RG. pose proof (proj1 ST) as LO0.
    pose proof (DSLayout.dsl_strm _ _ _ _ _ _ _ _ SC) as CSTRM.
    pose proof (DSLayout.dsl_status _ _ _ _ _ _ _ _ SC) as CST.
    pose proof (DSLayout.dsl_wrap _ _ _ _ _ _ _ _ SC) as CWR.
    unfold DPImg.psegs in CSTRM, CST, CWR. rewrite PSTRM in CSTRM. cbn [ds_status ds_wrap set_gzhead] in CST, CWR.
    apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
    apply CellBridge.cell_ro_cells_C4 in CWR; [|lia|lia].
    assert (ZAN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
    assert (ZFN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
    destruct BLK as ((blk & LB & SA0 & SR0) & BLK2). pose proof (strm_ivls_self L pv ds blk LB) as (r & ER).
    unfold HOOK_HDR, DS6p.ds6p_SIZE in SA0, SR0.
    (* nothing written: the rejected status and the non-gzip wrapper *)
    assert (NOW : forall ms', dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m ms' ->
                  ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DP.blk_ivls L (LibInvD.def_blks ds)) m
                    Z_STREAM_ERROR (fun m' => srep_def0 m' L HA pv z ds) ms').
    { intros ms' (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & fc' & E & FRM').
      unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', fc', m.
      split; [exact E|]. unfold Z_STREAM_ERROR.
      repeat match goal with |- _ /\ _ => split end.
      all: first [ assumption | lia | apply munch_refl | apply wmono_refl | exists S, p, gh; exact SAt0 ]. }
    unfold deflateSetHeader_m.
    destruct (deflateStateCheck ds) eqn:CHK.
    - cbn [orb].
      assert (NOK : ~ dstatus_ok (ds_status ds)) by (intros H; apply deflateStateCheck_false in H; congruence).
      eapply evt_mono; [|exact NOW].
      eapply (deflateSetHeader_bad m F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 pv S (ds_status ds)).
      all: first [ exact (proj1 ZAL) | exact (proj1 ZFR) | exact (proj1 ZST) | eassumption | lia ].
    - cbn [orb].
      pose proof (proj1 (deflateStateCheck_false ds) CHK) as SOK.
      pose proof (MemRel.fields_nth _ _ _ _ _ 7 56 8%nat _ SC eq_refl eq_refl) as F7.
      unfold DPImg.psegs in F7. cbn [ds_gzhead set_gzhead] in F7.
      destruct WRb as (WS & WW & WP & WH & WB & WZ).
      assert (F7r : rw_cells psegs m (S + 56) [C8 (Z_to_bv 64 gh)]).
      { split; [apply (CellBridge.cell_ro_cells_C8 psegs m (S + 56) gh F7); lia|].
        cbn [cells_size csize]. apply (wr_at_sub m S DS6p.ds6p_SIZE); unfold DS6p.ds6p_SIZE; first [exact WS | lia]. }
      eapply evt_mono.
      + eapply (deflateSetHeader_raw m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  pv S (ds_status ds) (ds_wrap ds) hp).
        all: first [ exact (proj1 ZAL) | exact (proj1 ZFR) | exact (proj1 ZST) | exact F7r | eassumption | lia ].
      + intros ms' [(W2 & POST) | (W2 & POST)].
        2: { rewrite (proj2 (Z.eqb_neq (ds_wrap ds) 2) W2). cbn [negb]. exact (NOW ms' POST). }
        rewrite (proj2 (Z.eqb_eq (ds_wrap ds) 2) W2). cbn [negb].
        destruct POST as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & fc' & m' & E & FRM'
                          & MU & WM & MI' & HG').
        unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', fc', m'.
        split; [exact E|]. split; [exact FRM'|]. split; [unfold Z_OK; lia|].
        assert (MUw : munch (ZdStmt2DP.blk_ivls L (LibInvD.def_blks ds) ++ [(lo, bv_unsigned sp)]) m m').
        { destruct (blk_ivls_self L ds blk LB) as (rb & EB).
          eapply munch_weaken; [|exact MU]. rewrite EB. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (Hb & _). clear - Hb SA0 SR0. repeat split; lia. }
        split; [exact MUw|]. split; [exact WM|]. split; [exact MI'|].
        split.
        { rewrite ER in SA. inversion SA as [|? ? SAp SAr]. inversion SAr as [|? ? SAs _]. cbv beta in SAs. cbn [fst snd] in SAs.
          eapply stk_transport_disjoint; [exact ST | exact MU | exact WM | cbn [disjoint_from]].
          clear - SAs SA0 SR0 LOSP. repeat split; lia. }
        pose proof WW as (WW0 & WW1 & _). pose proof WP as (WP0 & WP1 & _).
        pose proof WH as (WH0 & WH1 & _). pose proof WB as (WB0 & WB1 & _).
        exists S, p, hp. unfold srep_at, srep_at_hz.
        split; [eapply zsrep_munch; [exact ZS0 | exact MU | exact WM | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (AZ & _); clear - AZ; unfold DS6p.ds6p_SIZE in AZ; repeat split; lia]|].
        split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
        split; [unfold gzh_addr; cbn [ds_gzhead set_gzhead]; rewrite (proj2 (Z.eqb_neq hid 0) ltac:(lia)); split; [exact HID| split; [exact HAh| lia]]|].
        split.
        { (*               (G08 speed,     ; proof only): as in deflateTune_stmtP0_holds (was 13.6 s u at zr13) *)
          eapply fields_upd_all_s; [exact SC |].
          clear - MU HG' S0 S8 SH.
          (* the walk's write set: the gzhead cell at S + 56 .. 64; gaps [0,56) [64,5968) *)
          assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
          gapd_s MU S 0 56 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
          gapd_s MU S 64 5968 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
          cbn -[MemRel.cell psegs]. repeat match goal with |- _ /\ _ => split end.
          all: first [ exact I | intros C; first [ gap_cell_s MU SG0 SGH C | apply rw_C8_cell; exact HG' ] ]. }
        split; [eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; lia | lia | unfold DS6p.ds6p_SIZE in *; lia]|].
        split; [exact TL|]. split; [exact RG0|]. split; [exact DZ|]. split; [exact DB8|].
        split; [assert (WA' : DS6p.ds6p_windowA m' p ds) by (eapply arr_munch; [exact WA | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & AW & _); clear - AW; unfold DS6p.ds6p_SIZE in AW; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact WA'|].
        split; [assert (PA' : DS6p.ds6p_prevA m' p ds) by (eapply arr_munch; [exact PA | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & _ & AP & _); clear - AP; unfold DS6p.ds6p_SIZE in AP; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact PA'|].
        split; [assert (HD' : DS6p.ds6p_headA m' p ds) by (eapply arr_munch; [exact HD | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & _ & _ & AH & _); clear - AH; unfold DS6p.ds6p_SIZE in AH; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact HD'|].
        split; [assert (PB' : DS6p.ds6p_pendA m' p ds) by (eapply arr_munch; [exact PB | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & _ & _ & _ & AB); clear - AB; unfold DS6p.ds6p_SIZE in AB; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact PB'|].
        split; [exact (conj (ex_intro _ blk (conj LB (conj SA0 SR0))) BLK2)|].
        split; [assert (WR' : dsk_wr m' ds S p) by (unfold dsk_wr; repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption); exact WR'|].
        exact (conj APt DIv).
  Qed.
End Small.
