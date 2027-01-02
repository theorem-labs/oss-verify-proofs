(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_sto_copyG.v md5                                 ; module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(** * W5R.P.Zg_sto_copyG — deflate_stored's window copy (the [left] bytes of the window to next_out) at every
      deflateInit2 geometry (mmap-port,           ; geometry pin, the stored family by hand; beside Zg_sto_copy, which is
      unchanged)

    Zg_sto_copy's walk over [sto_ctxG] / [STOINVG] / [KCOPYG] / [KRDOG]; [strstart] is below [2 * WS] and the window is
    [2 * WS] bytes.  [join_x21] is Zg_sto_copy's.  NEW. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5R/P/Zg_sto_copy.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_sto_copy.v md5                                  (base W5R/P/Zg_sto_copy.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_sto_copy.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 6c278ec573ac2c1b8ecfd55b68ba749d *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Zg_sto_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM
  ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6
  ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section COPYG.
Variables (L : dlay) (WS HS LB flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.

Definition KRDOG (Q : machine_state -> Prop) (pc : Z) (last : Z) (X5 : deflate_state) (n2 : Z) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush ai0 1 rest0 lo r me X5 m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 (wz n2) y10 y11 y12 y13 y14 y15 y16 y17 (wz last) y19 y20 y21 y22 y27 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom psegs)).

Variables (Q : machine_state -> Prop) (X X4 : deflate_state).
Let left := ds_strstart X - ds_block_start X.
Let len := sb_len X.
Let n1 := lc_len left len.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 2 * WS.
Hypothesis RLEN : 0 <= sb_len X <= 65535.
Hypothesis E4bs : ds_block_start X4 = ds_block_start X.
Hypothesis E4str : ds_strstart X4 = ds_strstart X.
Hypothesis RAO4 : 0 <= cs_avail_out (ds_strm X4) < 2^31.
Hypothesis RN1 : left <> 0 -> n1 <= cs_avail_out (ds_strm X4).
Hypothesis RM5 : Box (length (cs_out_rev (ds_strm (fst (st_copy X4 left len)))) <= length rest0)%nat.
Hypothesis KR : KRDOG Q Z_STO_RDO (sb_lastv X flush) (fst (st_copy X4 left len)) (snd (st_copy X4 left len)).
Hypothesis KR2 : KRDOG Q Z_STO_RDO2 (sb_lastv X flush) (fst (st_copy X4 left len)) (snd (st_copy X4 left len)).

Lemma sto_copyG : KCOPYG L WS HS LB flush ai0 rest0 lo r F fc me Q X X4.
Proof using KR KR2 RM5 RN1 RAO4 E4bs RLEN RSTR RBS n1 len left CTX inp.
  unfold KCOPYG. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & (j0 & FR) & STK & MU & WM & MI). unfold sto_frameG in FR. unfold Z_STO_COPY, stoR7.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  sto_geo DR SZ.
  destruct DR as [ZS ST]. pose proof (tcg_lay _ _ _ _ _ _ _ _ _ CTX) as LAY0. lay_openG LAY0.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_openG BEL'.
  pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  unfold KRDOG in KR, KR2.
  zstep. br_cases K.
  2:{
    assert (EL0 : left = 0) by (subst left; lia).
    unfold st_copy in KR2, RM5. replace (negb (left =? 0)) with false in KR2, RM5 by (rewrite EL0; reflexivity). cbn [fst snd] in KR2, RM5.
    zs. unfold stoR, stoR7 in KR2. eapply KR2. exact INV. }
  assert (NL0 : left <> 0) by (subst left; lia).
  unfold st_copy in KR, RM5. replace (negb (left =? 0)) with true in KR, RM5 by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact NL0). cbn [fst snd] in KR, RM5.
  pose proof (RN1 NL0) as RN.
  assert (RN1' : 0 <= n1 <= len /\ n1 <= left) by (subst n1 left len; unfold lc_len; destruct (Z.ltb_spec (sb_len X) (ds_strstart X - ds_block_start X)); lia).

  zs. zs. zstep. join_s3 (wz n1) (symaddr (Symbols.Plain.s_deflate_stored + 0x2b4)%Z).
  { if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
    - replace (wz n1) with (wz (sb_len X))
        by (f_equal; subst n1 left len; unfold lc_len; destruct (Z.ltb_spec (sb_len X) (ds_strstart X - ds_block_start X)); lia).
      apply evt_done. reflexivity.
    - zstep. replace (wz n1) with (wz (ds_strstart X - ds_block_start X))
        by (f_equal; subst n1 left len; unfold lc_len; destruct (Z.ltb_spec (sb_len X) (ds_strstart X - ds_block_start X)); lia).
      apply evt_done. reflexivity. }
  intros ms' ->.
  pose proof ST as ST0. open_DSTG ST. clear LAY. open_A GA. open_zs ZS. open_winG Gwin.
  unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X4) (unbox _ RM)) as OL.
  rewrite E4bs in GA.
  zstep. zstep. zstep. zstep. zstep. zstep. rewrite ?Z.mod_small by lia.

  remember (length (cs_out_rev (ds_strm X4))) as k eqn:Ek.
  assert (KL : (k + Z.to_nat n1 <= length rest0)%nat).
  { pose proof (unbox _ RM5) as R5. unfold st_lcopy in R5. dsred in R5. rewrite cs_emit_out_len, arr_slice_length', <- Ek in R5. lia. }
  pose proof (u8arr_sub_bytes _ (dl_Aw L) _ (Z.to_nat (ds_block_start X)) (Z.to_nat n1) Gwin ltac:(rewrite av8_length; lia)) as SRC.
  rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia.
  assert (LSRC : length (map (Z_to_bv 8) (arr_slice (ds_window X4) (ds_block_start X) n1)) = Z.to_nat n1) by (rewrite length_map; apply arr_slice_length').
  destruct (u8arr_split3 _ (dl_NO L) _ k (Z.to_nat n1) DOUT ltac:(rewrite OL; lia)) as (O1 & O2 & O3). clear DOUT.
  assert (LO1 : length (firstn k (outv rest0 (ds_strm X4))) = k) by (rewrite length_firstn, OL; lia).
  assert (LO3 : length (skipn (k + Z.to_nat n1) (outv rest0 (ds_strm X4))) = (length rest0 - (k + Z.to_nat n1))%nat) by (rewrite length_skipn, OL; lia).
  unfold slow_WG in MU.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (munch_refl [(dl_NO L, dl_NO L + Z.of_nat (length rest0)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] mc) as MUf;
    pose proof (wmono_refl psegs mc) as WMf end.
  zstep. call (memcpy_Z (dl_NO L + Z.of_nat k) (dl_Aw L + ds_block_start X) n1).
  1:{ exact SRC. } 1:{ exact LSRC. } 1:{ exact O2. } 1:{ zsepG. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
  pose proof (u8arr_join3k _ (dl_NO L) _ _ _ k (Z.to_nat n1) LO1 O1 PC O3) as OUT.
  fold (zb8 (arr_slice (ds_window X4) (ds_block_start X) n1)) in OUT.
  rewrite <- (arr_slice_length' (ds_window X4) (ds_block_start X) n1) in OUT. rewrite Ek in OUT.
  rewrite <- outv_emit in OUT by (rewrite <- Ek, arr_slice_length'; exact KL).
  assert (OL' : length (outv rest0 (cs_emit (ds_strm X4) (arr_slice (ds_window X4) (ds_block_start X) n1))) = length rest0).
  { apply outv_length. rewrite cs_emit_out_len, arr_slice_length', <- Ek. lia. }
  clear O1 O3 PC POST SRC LSRC LO1 LO3.
  do 14 zs.
  tr_groupsG MUf WMf. unfold stoR, stoR7 in KR. eapply KR.
  unfold st_lcopy. rewrite E4bs.
  split; [split|].
  - eexists _, _, _, _. unfold zs_call_cells, zs_priv_cells. cbn [app]. unfold cs_emit. dsred.
    rewrite ?rev_append_rev, ?length_app, ?length_rev, ?arr_slice_length', <- ?Ek. close_cells ZS.
  - constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | unfold dwinG; dsred; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact (stg_lay _ _ _ _ ST0) | exact GEO].
  - split; [exact SZ|]. split; [unfold dout; dsred; exact OUT|].
    split; [constructor; dsred; rewrite cs_emit_out_len, arr_slice_length', <- Ek; exact KL|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
Qed.
End COPYG.
