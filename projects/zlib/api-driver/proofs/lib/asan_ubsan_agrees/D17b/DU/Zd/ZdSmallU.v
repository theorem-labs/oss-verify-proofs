(*              (Part D A-lib,           ): the small deflate calls' statements (ZdStmt2DU) for srep_def (ZdRepU):
   the raw walks (ZdSmallRawU) + srep_def's field facts (DS6u, through CellBridge) + the model, with the stores'
   effect on the representation moved by ZdFrameU. *)
(* r11 (E2a,           ): the theorems here are for ZdRepU.srep_def0, r10's exact form (renamed ..._stmtU0_...);
   ZdLiftU carries each to r11's twin srep_def. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU ZdRepU ZdSmallRawU ZdFrameU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** a field's E1 cell as the walk's rw_cells: the cell (read) plus the struct's writability *)
Lemma cell_rw_C4 : forall (m : mem) a v S, MemRel.cell psegs m a 4 v -> wr_at psegs m S DS6u.ds6u_SIZE ->
  S <= a -> a + 4 <= S + DS6u.ds6u_SIZE -> 0 <= a ->
  rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v S C W H1 H2 H3. pose proof W as (WB0 & WB1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m a v C); unfold DS6u.ds6u_SIZE in *; lia|].
  cbn [cells_size csize]. apply (wr_at_sub m S DS6u.ds6u_SIZE); unfold DS6u.ds6u_SIZE in *; first [exact W | lia].
Qed.

(** the self block's interval is the second of strm_ivls *)
Lemma strm_ivls_self : forall L pv ds blk, L (ds_self_blk ds) = Some blk ->
  exists r, ZdStmt2DU.strm_ivls L pv ds = (pv, pv + ZdStmtDU.ZSTRM_SIZE) :: (blk_addr blk, blk_addr blk + blk_size blk) :: r.
Proof.
  intros L pv ds blk E. unfold ZdStmt2DU.strm_ivls, ZdStmt2DU.blk_ivls, LibInvD.def_blks. cbn [flat_map]. rewrite E.
  eexists. reflexivity.
Qed.

(** r5: the same for the write set of the calls that write only the state, blk_ivls *)
Lemma blk_ivls_self : forall L ds blk, L (ds_self_blk ds) = Some blk ->
  exists r, ZdStmt2DU.blk_ivls L (LibInvD.def_blks ds) = (blk_addr blk, blk_addr blk + blk_size blk) :: r.
Proof.
  intros L ds blk E. unfold ZdStmt2DU.blk_ivls, LibInvD.def_blks. cbn [flat_map]. rewrite E.
  eexists. reflexivity.
Qed.

(** the state struct is apart from the z_stream and from each of the four arrays (dsk_apart's pairs that involve it) *)
Lemma dsk_apart_struct : forall pv S p ds, dsk_apart pv S p ds ->
  (pv + 112 <= S \/ S + DS6u.ds6u_SIZE <= pv)
  /\ (S + DS6u.ds6u_SIZE <= DSLayout.p_window p \/ DSLayout.p_window p + arr_len (ds_window ds) <= S)
  /\ (S + DS6u.ds6u_SIZE <= DSLayout.p_prev p \/ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= S)
  /\ (S + DS6u.ds6u_SIZE <= DSLayout.p_head p \/ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= S)
  /\ (S + DS6u.ds6u_SIZE <= DSLayout.p_pending_buf p \/ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= S).
Proof.
  intros pv S p ds A. unfold dsk_apart in A. cbn [all_apart] in A. rewrite !Forall_cons_iff in A. cbn [fst snd] in A.
  cbv beta in A. destruct A as ((AZ & _) & ((AW & AP & AH & AB & _) & _)). cbn [fst snd] in *. repeat split; assumption.
Qed.

Section Small.

  Theorem deflateTune_stmtU0_holds : ZdStmt2DU.deflateTune_stmtU srep_def0.
  Proof.
    unfold ZdStmt2DU.deflateTune_stmtU, ZdStmt2DU.zd_pre, ZdStmt2DU.stk_apart, ZdStmt2DU.U_DEFLATETUNE.
    intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv good lazy nice
      chain z ds SR (MI & ST & LOSP & SP16 & RA2 & FRM) SA GR LZ NR CR _.   (* r17: the ranges *)
    destruct SR as (S & p & gh & SAt). pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof ZS as ZS0. pose proof RG as RG0.
    unfold zsrep, zsrep_hz in ZS. destruct ZS as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    unfold dsk_ranges in RG. pose proof (proj1 ST) as LO0.
    pose proof (DSLayout.dsl_strm _ _ _ _ _ _ _ _ SC) as CSTRM.
    pose proof (DSLayout.dsl_status _ _ _ _ _ _ _ _ SC) as CST.
    unfold Segs6u.s6u_segs in CSTRM, CST. rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CST.
    apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
    assert (ZAN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
    assert (ZFN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
    destruct BLK as ((blk & LB & SA0 & SR0) & BLK2). pose proof (strm_ivls_self L pv ds blk LB) as (r & ER).
    unfold HookU.HOOK_HDR, DS6u.ds6u_SIZE in SA0, SR0.
    destruct (deflateStateCheck ds) eqn:CHK.
    - (* rejected: Z_STREAM_ERROR, nothing written *)
      unfold deflateTune_m. rewrite CHK.
      assert (NOK : ~ dstatus_ok (ds_status ds)) by (intros H; apply deflateStateCheck_false in H; congruence).
      eapply evt_mono.
      + eapply (deflateTune_bad m F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
                  (Z_to_bv 64 chain) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 pv S (ds_status ds)).
        all: first [ exact (proj1 ZAL) | exact (proj1 ZFR) | exact (proj1 ZST) | eassumption | lia ].
      + intros ms' (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & E & FRM').
        unfold ZdStmt2DU.zd_ret. exists t0', t1', t2', a1, a2, a3, a4, a5', a6', a7', t3', t4', t5', t6', fc', m.
        split; [exact E|]. unfold Z_STREAM_ERROR.
        repeat match goal with |- _ /\ _ => split end.
        all: first [ assumption | lia | apply munch_refl | apply wmono_refl
                   | exists S, p, gh; exact SAt0 ].
    - (* accepted *)
      pose proof (proj1 (deflateStateCheck_false ds) CHK) as SOK.
      unfold deflateTune_m. rewrite CHK.
      pose proof (DS6u.ds6u_max_chain_length _ _ _ _ SC) as F31.
      pose proof (DS6u.ds6u_max_lazy_match _ _ _ _ SC) as F32.
      pose proof (DS6u.ds6u_good_match _ _ _ _ SC) as F35.
      pose proof (DS6u.ds6u_nice_match _ _ _ _ SC) as F36.
      unfold Segs6u.s6u_segs in F31, F32, F35, F36.
      destruct WRb as (WS & WW & WP & WH & WB & WZ).
      apply cell_rw_C4 with (S := S) in F31; [|exact WS|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      apply cell_rw_C4 with (S := S) in F32; [|exact WS|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      apply cell_rw_C4 with (S := S) in F35; [|exact WS|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      apply cell_rw_C4 with (S := S) in F36; [|exact WS|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      eapply evt_mono.
      + eapply (deflateTune_raw m F fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  pv S (ds_status ds) good lazy nice chain).
        all: first [ exact (proj1 ZAL) | exact (proj1 ZFR) | exact (proj1 ZST) | eassumption | lia ].
      + intros ms' (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & E & FRM'
                    & MU & WM & MI' & HC' & HL' & HG' & HN').
        unfold ZdStmt2DU.zd_ret. exists t0', t1', t2', a1, a2, a3, a4, a5', a6', a7', t3', t4', t5', t6', fc', m'.
        split; [exact E|]. split; [exact FRM'|]. split; [unfold Z_OK; lia|].
        (* the four fields lie in the self block, apart from the z_stream, the arrays and the free stack *)
        assert (MUw : munch (ZdStmt2DU.blk_ivls L (LibInvD.def_blks ds) ++ [(lo, bv_unsigned sp)]) m m').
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
        split; [eapply zsrep_munch; [exact ZS0 | exact MU | exact WM | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (AZ & _); clear - AZ; unfold DS6u.ds6u_SIZE in AZ; repeat split; lia]|].
        split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
        split; [exact GZ|].
        split.
        { (*             speed (    ): the 60 field cases see only the facts they use (z14: 14.9 s u over the whole context) *)
          clear - SC MU HC' HL' HG' HN' S0 SH WS.
          eapply fields_upd; [exact SC | reflexivity |].
          intros k o w v v' HL HV HV' C.
          do 30 (destruct k as [|k];
                 [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
                   first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                         | apply (cell_mod m' _ 4 chain); [apply rw_C4_cell; exact HC' | change (2 ^ (8 * Z.of_nat 4)) with (2^32); rewrite wrap32_mod, Z.mod_mod by lia; reflexivity]
                         | apply (cell_mod m' _ 4 lazy); [apply rw_C4_cell; exact HL' | change (2 ^ (8 * Z.of_nat 4)) with (2^32); rewrite wrap32_mod, Z.mod_mod by lia; reflexivity]
                         | apply (cell_mod m' _ 4 good); [apply rw_C4_cell; exact HG' | change (2 ^ (8 * Z.of_nat 4)) with (2^32); rewrite wrap32_mod, Z.mod_mod by lia; reflexivity]
                         | apply rw_C4_cell; exact HN' ]
                 | ]).   (*             speed: do 60 as two sentences *)
          do 30 (destruct k as [|k];
                 [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
                   first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                         | apply (cell_mod m' _ 4 chain); [apply rw_C4_cell; exact HC' | change (2 ^ (8 * Z.of_nat 4)) with (2^32); rewrite wrap32_mod, Z.mod_mod by lia; reflexivity]
                         | apply (cell_mod m' _ 4 lazy); [apply rw_C4_cell; exact HL' | change (2 ^ (8 * Z.of_nat 4)) with (2^32); rewrite wrap32_mod, Z.mod_mod by lia; reflexivity]
                         | apply (cell_mod m' _ 4 good); [apply rw_C4_cell; exact HG' | change (2 ^ (8 * Z.of_nat 4)) with (2^32); rewrite wrap32_mod, Z.mod_mod by lia; reflexivity]
                         | apply rw_C4_cell; exact HN' ]
                 | ]).
          destruct k; cbn in HL; discriminate. }
        split; [eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; lia | lia | unfold DS6u.ds6u_SIZE in *; lia]|].
        split; [exact TL|]. split; [exact RG0|]. split; [exact DZ|]. split; [exact DB8|].
        split; [assert (WA' : DS6u.ds6u_windowA m' p ds) by (eapply arr_munch; [exact WA | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & AW & _); clear - AW; unfold DS6u.ds6u_SIZE in AW; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact WA'|].
        split; [assert (PA' : DS6u.ds6u_prevA m' p ds) by (eapply arr_munch; [exact PA | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & _ & AP & _); clear - AP; unfold DS6u.ds6u_SIZE in AP; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact PA'|].
        split; [assert (HD' : DS6u.ds6u_headA m' p ds) by (eapply arr_munch; [exact HD | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & _ & _ & AH & _); clear - AH; unfold DS6u.ds6u_SIZE in AH; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact HD'|].
        split; [assert (PB' : DS6u.ds6u_pendA m' p ds) by (eapply arr_munch; [exact PB | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & _ & _ & _ & AB); clear - AB; unfold DS6u.ds6u_SIZE in AB; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact PB'|].
        (* (C) setter-chain cure, proof only (s5,           ): the block predicate over the tuned state is unfolded
           and split first; one `exact` of the nested pair against the folded predicate cost the kernel 9.6 s *)
        split; [unfold dsk_blocks_hz; split; [exact (ex_intro _ blk (conj LB (conj SA0 SR0))) | exact BLK2]|].
        split; [assert (WR' : dsk_wr m' ds S p) by (unfold dsk_wr; repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption); exact WR'|].
        exact (conj APt DIv).
  Qed.

  Theorem deflateSetHeader_stmtU0_holds : ZdStmt2DU.deflateSetHeader_stmtU srep_def0.
  Proof.
    unfold ZdStmt2DU.deflateSetHeader_stmtU, ZdStmt2DU.zd_pre, ZdStmt2DU.stk_apart, ZdStmt2DU.U_DEFLATESETHEADER.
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
    unfold Segs6u.s6u_segs in CSTRM, CST, CWR. rewrite PSTRM in CSTRM. cbn [ds_status ds_wrap set_gzhead] in CST, CWR.
    apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
    apply CellBridge.cell_ro_cells_C4 in CWR; [|lia|lia].
    assert (ZAN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
    assert (ZFN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
    destruct BLK as ((blk & LB & SA0 & SR0) & BLK2). pose proof (strm_ivls_self L pv ds blk LB) as (r & ER).
    unfold HookU.HOOK_HDR, DS6u.ds6u_SIZE in SA0, SR0.
    (* nothing written: the rejected status and the non-gzip wrapper *)
    assert (NOW : forall ms', dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m ms' ->
                  ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DU.blk_ivls L (LibInvD.def_blks ds)) m
                    Z_STREAM_ERROR (fun m' => srep_def0 m' L HA pv z ds) ms').
    { intros ms' (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & fc' & E & FRM').
      unfold ZdStmt2DU.zd_ret. exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', fc', m.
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
      unfold Segs6u.s6u_segs in F7. cbn [ds_gzhead set_gzhead] in F7.
      destruct WRb as (WS & WW & WP & WH & WB & WZ).
      assert (F7r : rw_cells psegs m (S + 56) [C8 (Z_to_bv 64 gh)]).
      { split; [apply (CellBridge.cell_ro_cells_C8 psegs m (S + 56) gh F7); lia|].
        cbn [cells_size csize]. apply (wr_at_sub m S DS6u.ds6u_SIZE); unfold DS6u.ds6u_SIZE; first [exact WS | lia]. }
      eapply evt_mono.
      + eapply (deflateSetHeader_raw m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  pv S (ds_status ds) (ds_wrap ds) hp).
        all: first [ exact (proj1 ZAL) | exact (proj1 ZFR) | exact (proj1 ZST) | exact F7r | eassumption | lia ].
      + intros ms' [(W2 & POST) | (W2 & POST)].
        2: { rewrite (proj2 (Z.eqb_neq (ds_wrap ds) 2) W2). cbn [negb]. exact (NOW ms' POST). }
        rewrite (proj2 (Z.eqb_eq (ds_wrap ds) 2) W2). cbn [negb].
        destruct POST as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & fc' & m' & E & FRM'
                          & MU & WM & MI' & HG').
        unfold ZdStmt2DU.zd_ret. exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', fc', m'.
        split; [exact E|]. split; [exact FRM'|]. split; [unfold Z_OK; lia|].
        assert (MUw : munch (ZdStmt2DU.blk_ivls L (LibInvD.def_blks ds) ++ [(lo, bv_unsigned sp)]) m m').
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
        split; [eapply zsrep_munch; [exact ZS0 | exact MU | exact WM | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (AZ & _); clear - AZ; unfold DS6u.ds6u_SIZE in AZ; repeat split; lia]|].
        split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
        split; [unfold gzh_addr; cbn [ds_gzhead set_gzhead]; rewrite (proj2 (Z.eqb_neq hid 0) ltac:(lia)); split; [exact HID| split; [exact HAh| lia]]|].
        split.
        { (*             speed (    ): the 60 field cases see only the facts they use (z14: 15.4 s u over the whole context) *)
          clear - SC MU HG' S0 SH WS.
          eapply fields_upd; [exact SC | reflexivity |].
          intros k o w v v' HL HV HV' C.
          do 30 (destruct k as [|k];
                 [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
                   first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                         | apply rw_C8_cell; exact HG' ]
                 | ]).   (*             speed: do 60 as two sentences *)
          do 30 (destruct k as [|k];
                 [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
                   first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                         | apply rw_C8_cell; exact HG' ]
                 | ]).
          destruct k; cbn in HL; discriminate. }
        split; [eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; lia | lia | unfold DS6u.ds6u_SIZE in *; lia]|].
        split; [exact TL|]. split; [exact RG0|]. split; [exact DZ|]. split; [exact DB8|].
        split; [assert (WA' : DS6u.ds6u_windowA m' p ds) by (eapply arr_munch; [exact WA | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & AW & _); clear - AW; unfold DS6u.ds6u_SIZE in AW; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact WA'|].
        split; [assert (PA' : DS6u.ds6u_prevA m' p ds) by (eapply arr_munch; [exact PA | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & _ & AP & _); clear - AP; unfold DS6u.ds6u_SIZE in AP; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact PA'|].
        split; [assert (HD' : DS6u.ds6u_headA m' p ds) by (eapply arr_munch; [exact HD | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & _ & _ & AH & _); clear - AH; unfold DS6u.ds6u_SIZE in AH; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact HD'|].
        split; [assert (PB' : DS6u.ds6u_pendA m' p ds) by (eapply arr_munch; [exact PB | exact MU | cbn [disjoint_from]; destruct (dsk_apart_struct _ _ _ _ APt) as (_ & _ & _ & _ & AB); clear - AB; unfold DS6u.ds6u_SIZE in AB; repeat split; lia
                                  | lia | right; lia | reflexivity]); exact PB'|].
        split; [exact (conj (ex_intro _ blk (conj LB (conj SA0 SR0))) BLK2)|].
        split; [assert (WR' : dsk_wr m' ds S p) by (unfold dsk_wr; repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption); exact WR'|].
        exact (conj APt DIv).
  Qed.
End Small.
