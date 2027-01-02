(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.DeflDisp3G - the U twin (UBSan round-trip image RtImageU) of plain live                    (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * ZL2D6.DeflDisp3G — geometry unit (mmap-port's template r2) of live ZL2D6.DeflDisp3 (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live DeflDisp3 unchanged. *)
(*              ZL2D6 port (                     ) of live GzW/DeflDisp3.v md5                                  onto rt292 *)
(** * GzW.DeflDisp3: deflate()'s entry and status dispatch with GZIP_STATE (57) on gzio_fuzzer's image

    submission 5's [P.Zg_defl_entry.defl_entryg] and [P.Zg_defl.defl_dispg] take the statuses 42, 113 and 666; these
    add 57.  At the entry, deflateStateCheck accepts 57 through the same status bitmask as 113.  At the dispatch,
    57 is neither 42 nor 666 and reaches the GZIP_STATE test at         ([ZL2D6.DeflGzHdr.DKG3]). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DeflGzHdrG. (* its DKGG; live
  DeflGzHdr's DKG3 would clash with Z_defl_kitG's *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5V.U.Z_tr_bt_mid. (* mmap-port 1.4:
  rw_cells_split2, as the 1.4 base W5U Zg_defl_entry *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_kitG3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_defl_arms3G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section DISP3.
Variables (L : dlay) (WS HS LB : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.

(** deflate()'s entry (deflateStateCheck, the stream checks) at every geometry, U shape: GzUW UW_DeflDisp3's
    [defl_entryg3] at RT addresses (the 64-byte frame; s1 = strm from        ; the U-only premise next_in + avail_in
    <= the input's length), s3 free past the entry as in [Z_defl_kitG3]. *)
Lemma defl_entryg3G : forall (Q : machine_state -> Prop) (d : deflate_state) (flush : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  DREPG me L d -> dszG d WS HS LB -> dout me L rest0 (ds_strm d) -> Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat ->
  stk usegs me lo (bv_unsigned (r_sp r)) -> mem_inv usegs me ->
  (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666) -> 0 <= flush <= 5 ->
  0 <= cs_avail_in (ds_strm d) < 2^31 ->
  0 <= cs_next_in (ds_strm d) /\ cs_next_in (ds_strm d) + cs_avail_in (ds_strm d) <= zlength inp ->
  (ds_status d = 666 /\ flush <> 4 ->
   forall (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
     DINVG L WS HS LB rest0 lo r me (fst (err_return d Z_STREAM_ERROR)) m' ->
     evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 (wz (-2)) y13 y14
                          y15 y16 y17 y18 y19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r)
                          y28 y29 y30 y31) F (wz Z_DEFL_EPI) fc None m' (seg_rom usegs))) ->
  (~ (ds_status d = 666 /\ flush <> 4) ->
   forall (y1 y5 y6 y7 y12 y15 y16 y17 y19 y28 y29 y30 y31 : word) (m' : mem),
     DINVG L WS HS LB rest0 lo r me d m' ->
     evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_S L))
                          (wz (dl_S L)) (wz flush) y12 (wz (ds_status d)) (wz (cs_avail_in (ds_strm d))) y15 y16 y17
                          (r_s2 r) y19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r)
                          y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xec)%Z)) fc None m' (seg_rom usegs))) ->
  evt usegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                       (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                  F (wz Z_DEFLATE_PC) fc None me (seg_rom usegs)).
Proof using All.
  intros until t6. intros DR SZ DOUT ROOM STK MI HST HFL RAI RNI KERR KOK.
  pose proof DR as DR0.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_zs ZS. open_A GA.
  destruct (lgo_s _ _ _ _ LAY) as (BKs1 & BKs2 & BKs3 & BKs4). destruct (lgo_S _ _ _ _ LAY) as (BKS1 & BKS2 & BKS3).
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
    pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold Z_DEFLATE_PC. unfold Z_ZCALLOC, Z_ZCFREE in ZS. unfold Z_DEFL_EPI in KERR.
  pose proof (munch_refl (defl_WG L WS HS LB rest0 lo r) me) as MU. unfold defl_WG in MU. pose proof (wmono_refl usegs me) as WM.
  pose proof (munch_refl [(lo, bv_unsigned (r_sp r))] me) as MUf. pose proof (wmono_refl usegs me) as WMf.
  (* mmap-port 1.4 (as the 1.4 base W5U/U/Zg_defl_entry): DINVG's frame is the 7 saves at sp - 56 and its stack
     fact ends at sp - 56; take that part of the caller's stack before the frame is carved *)
  assert (SPL : lo <= bv_unsigned (r_sp r) + -56 <= bv_unsigned (r_sp r)) by lia.
  pose proof (proj1 (stk_split _ _ _ _ _ STK SPL)) as STK56.
  carve_frame 64%nat STK.
  do 8 zs. name_mem mP. (* mmap-port 1.4: the prologue saves ra, s0 .. s5 (7 stores; 1.3.1 also s6) *)
  assert (RST : 0 <= ds_status d < 1000) by lia.
  assert (RLP : relro_clean mP) by (apply (defl_relroG L WS HS LB inp rest0 lo r me CTX); unfold defl_WG; exact MU).
  destruct (errmsg_cells _ RLP) as [GOTE TABE]. unfold Z_GOT_ERRMSG in GOTE. unfold Z_ERRMSG, Z_ERRMSG_PTRS in TABE, GOTE. cbn [map] in TABE.
  assert (DRP : DREPG mP L d).
  { apply (DREPG_agree me mP L d DR0).
    - eapply ag_blocksG_munch; [exact LAY1| lia| lia| lia| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
    - apply (agree_on_of_munch [(lo, bv_unsigned (r_sp r))]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
  assert (DOUTP : dout mP L rest0 (ds_strm d)) by (apply (dout_munch _ me mP L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
  assert (FR2 : rw_cells usegs mP (bv_unsigned (r_sp r) + -56) (defl_frame r)).
  { eapply (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_tr_bt_mid.rw_cells_split2 mP _ [CB 8 _] (defl_frame r) (bv_unsigned (r_sp r) + -56) FR _)).
    all: cbn [cells_size]; lia. }
  zstep. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia; [exfalso; lia|].
  zstep. al8 (dl_S L). gT.
  zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; [exfalso; lia|].
  zs. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; [exfalso; lia|].
  zs. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia; [exfalso; lia|].
  zstep. al8 (dl_As L). gT.
  zs. zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia; [exfalso; lia|].
  zs.
  assert (C_DD4 : forall a14 a15 : word,
    evt usegs Q (MS (mkR (r_ra r) (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (r_s1 r) (wz (dl_S L)) (wz flush) (wz (-2)) (wz (ds_status d)) a14 a15 a6 a7
                     (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_deflate + 0x84)%Z)) fc None mP (seg_rom usegs))).
  { intros a14 a15. pose proof (unbox _ ROOM) as RM0.
    zstep. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia; [exfalso; lia|].
    zs. zstep. zstep. if_cases KNO; zify_cond KNO; rewrite ?unsigned_lit in KNO by lia; [exfalso; lia|].
    zs. zstep.
      assert (C_DF8 : forall a15' : word,
      evt usegs Q (MS (mkR (r_ra r) (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (wz (dl_S L)) (wz (dl_S L)) (wz flush) (wz (-2)) (wz (ds_status d)) (wz (cs_avail_in (ds_strm d))) a15' a6 a7
                       (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xa8)%Z)) fc None mP (seg_rom usegs))).
    { intros a15'. zstep. zstep.
      assert (SIP : DINVG L WS HS LB rest0 lo r me d mP).
      { split; [exact DRP|]. split; [exact SZ|]. split; [exact DOUTP|]. split; [exact ROOM|]. split; [first [exact FR2 | exact FR]|]. split; [first [exact STK56 | exact STK]|]. split; [exact MU|]. split; [exact WM| eassumption]. }
      if_cases KF4; zify_cond KF4; rewrite ?unsigned_lit in KF4 by lia.
      - eapply (KOK ltac:(lia)). exact SIP.
      - zstep. zstep. if_cases KS6; zify_cond KS6; rewrite ?unsigned_lit in KS6 by lia.
        + eapply (KOK ltac:(lia)). exact SIP.
        + 
          clear MUf WMf ZS GA. destruct DRP as [ZSP STP]. open_zs ZSP.
          pose proof (munch_refl [(dl_S L, dl_S L + 112)] mP) as MUg. pose proof (wmono_refl usegs mP) as WMg.
          zstep. zs. zstep. gT. zs. zs. name_mem mE. zstep.
          eapply (KERR ltac:(lia)).
          split; [split|].
          { unfold err_return, Z_STREAM_ERROR, MSG_ERR. cbn [fst]. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double].
            do 4 eexists. unfold zs_call_cells, zs_priv_cells. cbn [app]. dsred. close_cells ZSP. }
          { apply DSTxG_set_strm; [intros HB; exact HB|].
            apply (DSTG_agree mP mE L d STP). eapply ag_blocksG_munch; [exact LAY1| lia| lia| lia| exact MUg| exact WMg| | | | |]; cbn [disjoint_from]; slia. }
          { split; [unfold err_return; cbn [fst]; exact SZ|].
            split; [unfold err_return; cbn [fst]; dsred; apply (dout_munch _ mP mE L rest0 _ DOUTP ROOM MUg WMg); cbn [disjoint_from]; slia|].
            split; [unfold err_return; cbn [fst]; dsred; exact ROOM|].
            split; [first [exact FR2 | (eapply (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_tr_bt_mid.rw_cells_split2 _ _ [CB 8 _] (defl_frame r) (bv_unsigned (r_sp r) + -56) FR _)); cbn [cells_size]; lia)]|]. split; [first [exact STK56 | exact STK]|]. split; [exact MU|]. split; [exact WM| eassumption]. } }
    if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
    - apply C_DF8.
    - assert (PNI : 0 < dl_NI L + cs_next_in (ds_strm d) < 2^64) by lia.
      zs. zstep. if_cases KNI; zify_cond KNI; rewrite ?unsigned_lit in KNI by lia; [exfalso; lia|]. apply C_DF8. }
  clear KERR KOK.
  zstep. zstep. zstep.
  destruct HST as [E|[E|[E|E]]]; rewrite E in *.
  - 
    if_cases KS; zify_cond KS; [|exfalso; revert KS; vm_compute; intros KS; apply KS; reflexivity].
    zstep. zstep. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia; [exfalso; lia|].
    zstep. zstep. if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia; [|exfalso; lia].
    apply C_DD4.
  - (* 57: in the status bitmask (bit 0), as 113 *)
    if_cases KS; zify_cond KS; [exfalso; revert KS; vm_compute; intros KS; discriminate KS|].
    zstep. zs. zstep. zstep. zstep.
    if_cases KM; zify_cond KM; [exfalso; revert KM; vm_compute; intros KM; discriminate KM|].
    apply C_DD4.
  - 
    if_cases KS; zify_cond KS; [exfalso; revert KS; vm_compute; intros KS; discriminate KS|].
    zstep. zs. zstep. zstep. zstep.
    if_cases KM; zify_cond KM; [exfalso; revert KM; vm_compute; intros KM; discriminate KM|].
    apply C_DD4.
  - 
    if_cases KS; zify_cond KS; [|exfalso; revert KS; vm_compute; intros KS; apply KS; reflexivity].
    zstep. zstep. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia; [|exfalso; lia].
    apply C_DD4.
Unshelve. all: first [ (cbn [cells_size]; lia) | (simpl cells_size; lia) | (vm_compute cells_size; lia) | (unfold cells_size; simpl; lia) | lazymatch goal with |- ?g => fail 100 "SHELVED2" g end ]. (* mmap-port: the frame split's offset equation at the error close *)
Qed.

Variable flush : Z.
Hypothesis HFL : flush = 0 \/ flush = 4 \/ flush = 5.

(** the status dispatch with the GZIP_STATE arm, U shape (GzUW UW_DeflDisp3's [defl_dispg3] at RT addresses): 42 goes
    to the zlib header at        , 57 to the GZIP_STATE test ([DKGG],        ), 113 to the blocks at        , 666 to
            (avail_in = 0) or the buffer error *)
Lemma defl_dispg3G : forall (Q : machine_state -> Prop) (X : deflate_state),
  (ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  (ds_status X = 42 -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0x174)%Z) X) ->
  (ds_status X = 57 -> DKGG L WS HS LB flush rest0 lo r F fc me Q X) ->
  (ds_status X = 113 -> DKG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z) X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe3c)%Z) X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz (-5)) (fst (err_return X Z_BUF_ERROR))) ->
  DKBG3 L WS HS LB flush rest0 lo r F fc me Q X.
Proof using All.
  intros Q X HST RAI KH KG K90 K98 KERR. unfold DKBG3. intros until m'. intros DI.
  unfold deflR3, deflR, Z_DEFL_DISP.
  destruct HST as [E|[E|[E|E]]].
  - specialize (KH E). clear KG K90 K98 KERR. rewrite E. zs. zstep. closed_br.
    unfold DKSG3, deflR3, deflR in KH. eapply KH. exact DI.
  - specialize (KG E). clear KH K90 K98 KERR. unfold DKGG, deflR3, deflR in KG. rewrite E in KG |- *.
    zs. zstep. closed_br. zs. zstep. closed_br.
    eapply KG. exact DI.
  - specialize (K90 E). clear KH KG K98 KERR. rewrite E. zs. zstep. closed_br.
    zs. zstep. closed_br.
    zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zstep.
    unfold DKG3, deflR3, deflR in K90. eapply K90. exact DI.
  - specialize (K98 E). specialize (KERR E). clear KH KG K90. rewrite E. zs. zstep. closed_br.
    zs. zstep. closed_br.
    pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [ZS _]. open_zs ZS.
    zstep. zstep. if_cases KI; zify_cond KI; rewrite ?unsigned_lit in KI by lia; rewrite ?sx32_wz in KI by lia; rewrite ?unsigned_lit in KI by lia.
    + unfold DKSG3, deflR3, deflR in K98. eapply (K98 ltac:(lia)). exact DI0.
    + eapply (defl_buferrG3 L WS HS LB flush inp rest0 lo r F fc me CTX Q X (symaddr (Symbols.Ubsan.s_deflate + 0x168)%Z)); [right; left; reflexivity| exact DI0| apply KERR; lia].
Qed.
End DISP3.
