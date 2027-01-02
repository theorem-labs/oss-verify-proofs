(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D6.DeflDisp3G — geometry unit (mmap-port's template r2) of live ZL2D6.DeflDisp3 (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live DeflDisp3 unchanged. *)
(*              ZL2D6 port (                     ) of live GzW/DeflDisp3.v md5                                  onto rt292 *)
(** * GzW.DeflDisp3: deflate()'s entry and status dispatch with GZIP_STATE (57) on gzio_fuzzer's image
(* reloc_lits: moved to the unpatched link (inv3) *)

    submission 5's [P.Zg_defl_entry.defl_entryg] and [P.Zg_defl.defl_dispg] take the statuses 42, 113 and 666; these
    add 57.  At the entry, deflateStateCheck accepts 57 through the same status bitmask as 113.  At the dispatch,
    57 is neither 42 nor 666 and reaches the GZIP_STATE test at         ([ZL2D6.DeflGzHdr.DKG]). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.DeflGzHdrG. (* its DKGG; live
  DeflGzHdr's DKG would clash with Z_defl_kitG's *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_flushpendG.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section DISP3.
Variables (L : dlay) (WS HS LB : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.

(** [P.Zg_defl_entry.defl_entryg] with status 57 also accepted (its proof, with the 57 case added) *)
Lemma defl_entryg3G : forall (Q : machine_state -> Prop) (d : deflate_state) (flush : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  DREPG me L d -> dszG d WS HS LB -> dout me L rest0 (ds_strm d) -> Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat ->
  stk psegs me lo (bv_unsigned (r_sp r)) -> mem_inv psegs me ->
  (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666) -> 0 <= flush <= 5 ->
  0 <= cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_next_in (ds_strm d) <= zlength inp ->

  (ds_status d = 666 /\ flush <> 4 ->
   forall (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
     DINVG L WS HS LB rest0 lo r me (fst (err_return d Z_STREAM_ERROR)) m' ->
     evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 (wz (-2)) y13 y14 y15
                          y16 y17 y18 y19 y20 y21 y22 (r_s7 r) (r_s8 r)
                          (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz Z_DEFL_EPI) fc None m' (seg_rom psegs))) ->

  (~ (ds_status d = 666 /\ flush <> 4) ->
   forall (y1 y5 y6 y7 y9 y12 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     DINVG L WS HS LB rest0 lo r me d m' ->
     evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 (wz (dl_S L))
                          (wz flush) y12 (wz (ds_status d)) (wz (cs_avail_in (ds_strm d))) y15 y16 y17
                          (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                     F (wz (symaddr (Symbols.Plain.s_deflate + 0xc8)%Z)) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                       (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                  F (wz Z_DEFLATE_PC) fc None me (seg_rom psegs)).
Proof using L WS HS LB inp rest0 lo r F fc me CTX.
  intros until t6. intros DR SZ DOUT ROOM STK MI HST HFL RAI RNI KERR KOK.
  pose proof DR as DR0.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_zs ZS. open_A GA.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold Z_DEFLATE_PC. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  pose proof (munch_refl (defl_WG L WS HS LB rest0 lo r) me) as MU. unfold defl_WG in MU. pose proof (wmono_refl psegs me) as WM.
  pose proof (munch_refl [(lo, bv_unsigned (r_sp r))] me) as MUf. pose proof (wmono_refl psegs me) as WMf.
  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia; [exfalso; lia|].
  zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; [exfalso; lia|].
  zs. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; [exfalso; lia|].
  (* 1.4: a 64-byte frame, 8 saves (ra, s0..s6), as W5R Zg_defl_entryG at 1.4 *)
  carve_frame 64%nat STK.
  do 9 zs. name_mem mP.
  zs. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia; [exfalso; lia|].
  zs. zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia; [exfalso; lia|].
  assert (RST : 0 <= ds_status d < 1000) by lia.
  assert (RLP : relro_clean mP) by (apply (defl_relroG L WS HS LB inp rest0 lo r me CTX); unfold defl_WG; exact MU).
  destruct (errmsg_cells _ RLP) as [GOTE TABE]. unfold Z_GOT_ERRMSG in GOTE. unfold Z_ERRMSG, Z_ERRMSG_PTRS in TABE, GOTE.
  cbn [map] in TABE.

  assert (DRP : DREPG mP L d).
  { apply (DREPG_agree me mP L d DR0).
    - eapply ag_blocksG_munch; [exact LAY1| lia| lia| lia| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia.
    - apply (agree_on_of_munch [(lo, bv_unsigned (r_sp r))]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
  assert (DOUTP : dout mP L rest0 (ds_strm d))
    by (apply (dout_munch _ me mP L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).

  assert (C_AE4 : forall a14 a15 : word,
    evt psegs Q (MS (mkR (r_ra r) (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (r_s1 r) (wz (dl_S L))
                         (wz flush) (wz (-2)) (wz (ds_status d)) a14 a15 a6 a7
                     (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                    F (wz (symaddr (Symbols.Plain.s_deflate + 0x70)%Z)) fc None mP (seg_rom psegs))).
  { intros a14 a15. pose proof (unbox _ ROOM) as RM0.
    zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia; [exfalso; lia|].
    zs. zstep. if_cases KNO; zify_cond KNO; rewrite ?unsigned_lit in KNO by lia; [exfalso; lia|].
    zs. zstep.

    assert (C_B04 : forall a15' : word,
      evt psegs Q (MS (mkR (r_ra r) (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L)) (r_s1 r)
                           (wz (dl_S L)) (wz flush) (wz (-2)) (wz (ds_status d)) (wz (cs_avail_in (ds_strm d))) a15' a6 a7
                       (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                      F (wz (symaddr (Symbols.Plain.s_deflate + 0x90)%Z)) fc None mP (seg_rom psegs))).
    { intros a15'. zs. zstep.
      assert (SIP : DINVG L WS HS LB rest0 lo r me d mP).
      { split; [exact DRP|]. split; [exact SZ|]. split; [exact DOUTP|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
      if_cases KF4; zify_cond KF4; rewrite ?unsigned_lit in KF4 by lia.
      - eapply (KOK ltac:(lia)). exact SIP.
      - zs. zstep. if_cases KS6; zify_cond KS6; rewrite ?unsigned_lit in KS6 by lia.
        + eapply (KOK ltac:(lia)). exact SIP.
        + clear MUf WMf ZS GA. destruct DRP as [ZSP STP]. open_zs ZSP.
          pose proof (munch_refl [(dl_S L, dl_S L + 112)] mP) as MUg. pose proof (wmono_refl psegs mP) as WMg.
          zs. zs. zs. zs. name_mem mE. zs.
          eapply (KERR ltac:(lia)).
          split; [split|].
          { unfold err_return, Z_STREAM_ERROR, MSG_ERR. cbn [fst].
            cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double].
            do 4 eexists. unfold zs_call_cells, zs_priv_cells. cbn [app]. dsred. close_cells ZSP. }
          { apply DSTxG_set_strm; [intros HB; exact HB|].
            apply (DSTG_agree mP mE L d STP). eapply ag_blocksG_munch; [exact LAY1| lia| lia| lia| exact MUg| exact WMg| | | | |]; cbn [disjoint_from]; slia. }
          { split; [unfold err_return; cbn [fst]; exact SZ|].
            split; [unfold err_return; cbn [fst]; dsred; apply (dout_munch _ mP mE L rest0 _ DOUTP ROOM MUg WMg); cbn [disjoint_from]; slia|].
            split; [unfold err_return; cbn [fst]; dsred; exact ROOM|].
            split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. } }
    if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
    - apply C_B04.
    - (* port delta (rt292, W5R's input in one place): W5R's [Zg_defl_entry.defl_entryg] next_in test, no din_ptr *)
      zs. zstep. if_cases KNI; zify_cond KNI; rewrite ?unsigned_lit in KNI by lia; [exfalso; lia|]. apply C_B04. }
  clear KERR KOK.
  zs. zs. zs. zstep.
  destruct HST as [E|[E|[E|E]]]; rewrite E in *.
  - if_cases KS; zify_cond KS; [|exfalso; revert KS; vm_compute; intros KS; apply KS; reflexivity].
    zs. zstep. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia; [exfalso; lia|].
    zs. zstep. if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia; [|exfalso; lia].
    apply C_AE4.
  - (* 57: in the status bitmask (bit 0), as 113 *)
    if_cases KS; zify_cond KS; [exfalso; revert KS; vm_compute; intros KS; discriminate KS|].
    zs. zs. zs. zs. zstep.
    if_cases KM; zify_cond KM; [exfalso; revert KM; vm_compute; intros KM; discriminate KM|].
    apply C_AE4.
  - if_cases KS; zify_cond KS; [exfalso; revert KS; vm_compute; intros KS; discriminate KS|].
    zs. zs. zs. zs. zstep.
    if_cases KM; zify_cond KM; [exfalso; revert KM; vm_compute; intros KM; discriminate KM|].
    apply C_AE4.
  - if_cases KS; zify_cond KS; [|exfalso; revert KS; vm_compute; intros KS; apply KS; reflexivity].
    zs. zstep. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia; [|exfalso; lia].
    apply C_AE4.
Qed.

Variable flush : Z.
Hypothesis HFL : flush = 0 \/ flush = 4 \/ flush = 5.

(** [P.Zg_defl.defl_dispg] with the GZIP_STATE arm: status 57 goes to the test at         *)
Lemma defl_dispg3G : forall (Q : machine_state -> Prop) (X : deflate_state),
  (ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  (ds_status X = 42 -> DKHG L WS HS LB flush rest0 lo r F fc me Q X) ->
  (ds_status X = 57 -> DKGG L WS HS LB flush rest0 lo r F fc me Q X) ->
  (ds_status X = 113 -> DKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate + 0xcc4)%Z) X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> DKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate + 0xccc)%Z) X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz (-5)) (fst (err_return X Z_BUF_ERROR))) ->
  DKBG L WS HS LB flush rest0 lo r F fc me Q X.
Proof using L WS HS LB inp rest0 lo r F fc me CTX flush.
  intros Q X HST RAI KH KG K90 K98 KERR. unfold DKBG. intros until m'. intros DI.
  unfold deflR.
  destruct HST as [E|[E|[E|E]]].
  - specialize (KH E). clear KG K90 K98 KERR. rewrite E. zs. zstep. closed_br.
    unfold DKHG, deflR in KH. eapply KH. exact DI.
  - specialize (KG E). clear KH K90 K98 KERR. unfold DKGG, deflR in KG. rewrite E in KG |- *.
    zs. zstep. closed_br. zs. zstep. closed_br.
    eapply KG. exact DI.
  - specialize (K90 E). clear KH KG K98 KERR. rewrite E. zs. zstep. closed_br.
    zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs.
    unfold DKG, deflR in K90. eapply K90. exact DI.
  - specialize (K98 E). specialize (KERR E). clear KH KG K90. rewrite E. zs. zstep. closed_br.
    zs. zstep. closed_br.
    pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [ZS _]. open_zs ZS.
    zs. zstep. if_cases KI; zify_cond KI; rewrite ?unsigned_lit in KI by lia.
    + unfold DKG, deflR in K98. eapply (K98 ltac:(lia)). exact DI0.
    + eapply (defl_buferrG L WS HS LB inp rest0 lo r F fc me CTX Q X (symaddr (Symbols.Plain.s_deflate + 0x1b8)%Z)); [right; right; reflexivity| exact DI0| apply KERR; lia].
Qed.
End DISP3.
