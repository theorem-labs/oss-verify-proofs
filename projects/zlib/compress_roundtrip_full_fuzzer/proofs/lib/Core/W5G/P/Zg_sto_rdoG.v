(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_sto_rdoG.v md5                                 ; wrap-2 edits merged from live W5G/P/Zg_sto_rdo.v md5                                  (base W5R/P/Zg_sto_rdo.v md5                                 ); module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(** * W5R.P.Zg_sto_rdoG — deflate_stored's direct read (read_buf straight into next_out, adler32) at every
      deflateInit2 geometry (mmap-port,           ; geometry pin, the stored family by hand; beside Zg_sto_rdo, which is
      unchanged)

    Zg_sto_rdo's walk over [sto_ctxG] / [STOINVG] / [KRDOG] / [KLATCHG]; the footprint is [slow_WG]'s.  The pure helpers
    ([din_bytes], [adler32_call], [set_x12], ...) are Zg_sto_rdo's.  NEW. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5R/P/Zg_sto_rdo.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_sto_rdo.v md5                                  (base W5R/P/Zg_sto_rdo.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                    md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_sto_rdo.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 152d0313a0dc53e0c54016bc79f2389e *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Zg_sto_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_rdo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_copyG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.ZChkAdl ubsan_halts.Z.AdlerModel
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4
  ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8
  ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2C.Crc32Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RDOG.
Variables (L : dlay) (WS HS LB flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HADL : adler32_stmt.

Definition KLATCHG (Q : machine_state -> Prop) (last : Z) (X6 : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush ai0 1 rest0 lo r me X6 m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (wz last) y19 y20 y21 y22 y27 y28 y29 y30 y31)
                    F (wz Z_STO_LATCH) fc None m' (seg_rom psegs)).

Variables (Q : machine_state -> Prop) (last : Z) (X5 : deflate_state) (n : Z).
Hypothesis TIE : din_tie inp X5.
Hypothesis HV5 : so_inv X5.
Hypothesis RWR : 0 <= ds_wrap X5 <= 2.
Hypothesis RAD : 1 <= ds_wrap X5 -> 0 <= cs_adler (ds_strm X5) < 2^64.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X5) < 2^31.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X5) < 2^31.
Hypothesis RNI : 0 <= cs_next_in (ds_strm X5).
Hypothesis RINL : cs_next_in (ds_strm X5) + cs_avail_in (ds_strm X5) <= zlength inp.
Hypothesis RTI : 0 <= cs_total_in (ds_strm X5) < 2^64.
Hypothesis RN : n = 0 \/ (0 < n <= cs_avail_in (ds_strm X5) /\ n <= cs_avail_out (ds_strm X5)).
Hypothesis RM6 : Box (length (cs_out_rev (ds_strm (st_rdo X5 n))) <= length rest0)%nat.
Hypothesis KL : KLATCHG Q last (st_rdo X5 n).

Lemma rdo_coreG : forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush ai0 1 rest0 lo r me X5 m' -> n <> 0 ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 (wz n) y10 y11 y12 y13 y14 y15 y16 y17 (wz last) y19 y20 y21 y22 y27 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Plain.s_deflate_stored + 0x30c)%Z)) fc None m' (seg_rom psegs)).
Proof using KL RM6 RN RTI RINL RNI RAO RAI RAD RWR HV5 TIE HADL CTX inp.
  intros until m'. intros INV NZ.
  pose proof INV as (DR & SZ & DOUT & RM & (j0 & FR) & STK & MU & WM & MI). unfold sto_frameG in FR. unfold stoR, stoR7.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  sto_geo DR SZ.
  destruct DR as [ZS ST]. pose proof (tcg_lay _ _ _ _ _ _ _ _ _ CTX) as LAY0. lay_openG LAY0.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_openG BEL'.
  pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  unfold KLATCHG in KL. destruct TIE as [TIE1 TIE2].
  assert (RNz : 0 <= n < 2^31) by lia.
  assert (RN' : 0 < n <= cs_avail_in (ds_strm X5) /\ n <= cs_avail_out (ds_strm X5)) by lia. clear RN.
  pose proof ST as ST0. open_DSTG ST. clear LAY. open_A GA. open_zs ZS.
  zstep. zs. zstep.

  zstep. br_cases K1; [exfalso; lia|]. zstep.
  zstep. zstep. br_cases K2; [exfalso; lia|].
  pose proof (sto_dinG _ _ _ _ _ _ _ _ _ CTX m' MU) as DIN.
  unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X5) (unbox _ RM)) as OL.
  remember (length (cs_out_rev (ds_strm X5))) as k eqn:Ek.
  remember (arr_slice (arr_of_list inp) (cs_next_in (ds_strm X5)) n) as l eqn:El.
  assert (Ll : length l = Z.to_nat n) by (rewrite El; apply arr_slice_length').
  assert (Bl : Forall (fun b => 0 <= b < 256) l).
  { rewrite El, <- TIE1. apply Forall_forall. apply (slice_input_bytes X5); [exact HV5| lia| rewrite TIE1, arr_len_of_list; lia]. }
  assert (KLn : (k + Z.to_nat n <= length rest0)%nat).
  { pose proof (unbox _ RM6) as R6. rewrite (st_rdo_eq X5 n) in R6 by lia. unfold st_rbfin, rb_mid in R6.
    destruct (ds_wrap X5 =? 1); [|destruct (ds_wrap X5 =? 2)]; dsred in R6; rewrite cs_emit_out_len, arr_slice_length' in R6; dsred in R6; lia. }
  pose proof (din_bytes m' L inp (cs_next_in (ds_strm X5)) n DIN ltac:(lia) ltac:(lia) ltac:(lia)) as SRC. rewrite <- El in SRC.
  assert (LSRC : length (zb8 l) = Z.to_nat n) by (rewrite zb8_length; exact Ll).
  destruct (u8arr_split3 _ (dl_NO L) _ k (Z.to_nat n) DOUT ltac:(rewrite OL; lia)) as (O1 & O2 & O3). clear DOUT.
  assert (LO1 : length (firstn k (outv rest0 (ds_strm X5))) = k) by (rewrite length_firstn, OL; lia).
  assert (LO3 : length (skipn (k + Z.to_nat n) (outv rest0 (ds_strm X5))) = (length rest0 - (k + Z.to_nat n))%nat) by (rewrite length_skipn, OL; lia).
  unfold slow_WG in MU.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (munch_refl [(lo, bv_unsigned (r_sp r) + -160); (dl_NO L, dl_NO L + Z.of_nat (length rest0)); (dl_S L, dl_S L + 112)] mc) as MUf;
    pose proof (wmono_refl psegs mc) as WMf end.
  zs. zstep. zs. zstep. zstep. rewrite ?Z.mod_small by lia. zstep. zstep.
  zstep. call (memcpy_Z (dl_NO L + Z.of_nat k) (dl_NI L + cs_next_in (ds_strm X5)) n).
  1:{ exact SRC. } 1:{ exact LSRC. } 1:{ exact O2. } 1:{ zsepG. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
  pose proof (u8arr_join3k _ (dl_NO L) _ _ _ k (Z.to_nat n) LO1 O1 PC O3) as OUT.
  pose proof (proj1 (u8arr_of_rw_cells psegs _ _ _ _ PC)) as BY.
  rewrite <- Ll in OUT. rewrite Ek in OUT.
  rewrite <- outv_emit in OUT by (rewrite <- Ek, Ll; exact KLn).
  assert (OL' : length (outv rest0 (cs_emit (ds_strm X5) l)) = length rest0).
  { apply outv_length. rewrite cs_emit_out_len, Ll, <- Ek. lia. }
  clear O1 O3 PC POST SRC LO1 LO3.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -160)) = bv_unsigned (r_sp r) + -160) by (apply unsigned_lit; lia).

  assert (KJ : forall (mA : mem) (adl : Z) (v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 : word),
    adl = (if ds_wrap X5 =? 1 then adler32_upd (cs_adler (ds_strm X5)) l
           else if ds_wrap X5 =? 2 then crc32_upd (cs_adler (ds_strm X5)) l else cs_adler (ds_strm X5)) ->
    rw_cells psegs mA (dl_S L)
      [C8 (wz (dl_NI L + cs_next_in (ds_strm X5))); C4 (wz (cs_avail_in (ds_strm X5) - n)); CB 4 zp1; C8 (wz (cs_total_in (ds_strm X5)));
       C8 (wz (dl_NO L + Z.of_nat k)); C4 (wz (cs_avail_out (ds_strm X5))); CB 4 zp2; C8 (wz (cs_total_out (ds_strm X5)));
       C8 (wz (msg_ptr (cs_msg (ds_strm X5)))); C8 (wz (dl_As L)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
       C4 (wz (cs_data_type (ds_strm X5))); CB 4 zp3; C8 (wz adl); C8 zresv] ->
    rw_cells psegs mA (dl_As L) (dsA_cells L X5 hA1 hA2 hA3 hA4 hA5) ->
    u8arr psegs mA (dl_NO L) (outv rest0 (cs_emit (ds_strm X5) l)) ->
    rw_cells psegs mA (bv_unsigned (r_sp r) + -160) (sto_frameG j0 flush ai0 1 WS LB r) -> stk psegs mA lo (bv_unsigned (r_sp r) + -160) ->
    munch [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + 2 * WS);
           (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS); (dl_Ab L, dl_Ab L + 4 * LB); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] me mA ->
    wmono psegs me mA ->
    munch [(lo, bv_unsigned (r_sp r) + -160); (dl_NO L, dl_NO L + Z.of_nat (length rest0)); (dl_S L, dl_S L + 112)] m' mA -> wmono psegs m' mA ->
    mem_inv psegs mA ->
    evt psegs Q
      (MS (stoR L r v1 v5 v6 v7 (wz n) v10 v11 v12 v13 v14 v15 v16 v17
               (wz last) (wz (dl_NO L + Z.of_nat k)) (wz n) (wz n) (wz (dl_S L)) y27 v28 v29 v30 v31)
          F (wz (symaddr (Symbols.Plain.s_deflate_stored + 0xb8)%Z)) fc None mA (seg_rom psegs))).
  { clear ZS GA OUT BY FR STK MU WM MUf WMf OL'. try clear MI0.
    intros mA adl v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 EADL ZS GA OUT FR STK MU WM MUf WMf MI.
    unfold sto_frameG in FR. unfold dsA_cells in GA. unfold stoR, stoR7.
    pose proof (outv_length rest0 (cs_emit (ds_strm X5) l) ltac:(rewrite cs_emit_out_len, Ll, <- Ek; lia)) as OL2.
    do 6 zs. zstep. do 11 zs. rewrite ?Z.mod_small by lia.
    tr_groupsG MUf WMf. eapply KL.
    rewrite (st_rdo_eq X5 n) by lia. unfold st_rbfin, rb_mid. cbv zeta. rewrite TIE1, <- El.
    destruct (ds_wrap X5 =? 1); [|destruct (ds_wrap X5 =? 2)]; subst adl.
    all: split; [split|];
    [ eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; unfold cs_emit; dsred;
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?Ll, <- ?Ek; close_cells ZS
    | constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact (stg_lay _ _ _ _ ST0) | exact GEO]
    | split; [exact SZ|]; split; [unfold dout; dsred; exact OUT|];
      split; [constructor; dsred; rewrite cs_emit_out_len, Ll; dsred; rewrite <- Ek; exact KLn|];
      split; [eexists; exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| assumption] ]. }

  zstep. zs. zstep. zstep. br_cases K3.
  { (* wrap 2: crc32(strm->adler, buf, len) at         *)
    zstep. zstep. zstep.
    assert (E12 : wz n = wz (Z.of_nat (length (zb8 l)))) by (rewrite zb8_length, Ll; f_equal; lia).
    set_x12 (wz (Z.of_nat (length (zb8 l)))) E12. clear E12.
    zstep. call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2C.Crc32Iface.crc32_callZ
      (cs_adler (ds_strm X5)) (dl_NO L + Z.of_nat k) lo (zb8 l)).
    1:{ apply RAD. lia. } 1:{ lia. } 1:{ rewrite zb8_length, Ll. lia. } 1:{ rewrite zb8_length, Ll. lia. } 1:{ exact BY. } 1:{ assumption. }
    1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite zb8_length, Ll. lia. } 1:{ vm_compute. reflexivity. }
    rewrite ESP in *.
    replace (crc32_upd (cs_adler (ds_strm X5)) (map (fun b : byte => bv_unsigned b) (zb8 l))) with (crc32_upd (cs_adler (ds_strm X5)) l)
      by (unfold zb8; rewrite
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2C.Crc32Iface.map_unsigned_bytes l Bl);
        reflexivity).
    zs. name_mem mE.
    apply (KJ mE (crc32_upd (cs_adler (ds_strm X5)) l));
      [replace (ds_wrap X5 =? 1) with false by (symmetry; apply Z.eqb_neq; lia);
       replace (ds_wrap X5 =? 2) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity
      | exact ZS| exact GA| exact OUT| exact FR| assumption| exact MU| exact WM| exact MUf| exact WMf| assumption]. }
  zstep. zstep. br_cases K4.
  -
    apply (KJ _ (cs_adler (ds_strm X5))); [replace (ds_wrap X5 =? 1) with false by (symmetry; apply Z.eqb_neq; exact K4);
                                           replace (ds_wrap X5 =? 2) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity
      | exact ZS| exact GA| exact OUT| exact FR| exact STK| exact MU| exact WM| exact MUf| exact WMf| assumption].
  -
    zstep. zstep. zstep.
    assert (E12 : wz n = wz (Z.of_nat (length (zb8 l)))) by (rewrite zb8_length, Ll; f_equal; lia).
    set_x12 (wz (Z.of_nat (length (zb8 l)))) E12. clear E12.
    zstep. call (adler32_call HADL (cs_adler (ds_strm X5)) (dl_NO L + Z.of_nat k) lo (zb8 l)).
    1:{ apply RAD. lia. } 1:{ lia. } 1:{ rewrite zb8_length, Ll. lia. } 1:{ rewrite zb8_length, Ll. lia. } 1:{ exact BY. } 1:{ assumption. }
    1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite zb8_length, Ll. lia. }
    rewrite ESP in *.
    replace (adler32_z_spec (cs_adler (ds_strm X5)) (dl_NO L + Z.of_nat k) (zb8 l)) with (adler32_upd (cs_adler (ds_strm X5)) l)
      by (symmetry; apply adler32_upd_spec; [pose proof (RAD ltac:(lia)); lia | lia | exact Bl]).
    zstep. zs. name_mem mE.
    apply (KJ mE (adler32_upd (cs_adler (ds_strm X5)) l)); [rewrite K4; reflexivity
      | exact ZS| exact GA| exact OUT| exact FR| assumption| exact MU| exact WM| exact MUf| exact WMf| assumption].
Qed.
Lemma sto_rdoG : KRDOG L WS HS LB flush ai0 rest0 lo r F fc me Q Z_STO_RDO last X5 n.
Proof using KL RM6 RN RTI RINL RNI RAO RAI RAD RWR HV5 TIE HADL CTX inp.
  unfold KRDOG. intros until m'. intros INV. pose proof KL as KL'. unfold KLATCHG in KL'. unfold Z_STO_RDO, stoR, stoR7.
  assert (RNz : 0 <= n < 2^31) by lia.
  zstep. br_cases K.
  - assert (En : n = 0) by lia. rewrite En, st_rdo_0 in KL'. unfold stoR, stoR7 in KL'. eapply KL'. exact INV.
  - eapply rdo_coreG; [exact INV| lia].
Qed.

Lemma sto_rdo2G : KRDOG L WS HS LB flush ai0 rest0 lo r F fc me Q Z_STO_RDO2 last X5 n.
Proof using KL RM6 RN RTI RINL RNI RAO RAI RAD RWR HV5 TIE HADL CTX inp.
  unfold KRDOG. intros until m'. intros INV. pose proof KL as KL'. unfold KLATCHG in KL'. unfold Z_STO_RDO2, stoR, stoR7.
  assert (RNz : 0 <= n < 2^31) by lia.
  zstep. br_cases K.
  - eapply rdo_coreG; [exact INV| lia].
  - zstep. assert (En : n = 0) by lia. rewrite En, st_rdo_0 in KL'. unfold stoR, stoR7 in KL'. eapply KL'. exact INV.
Qed.
End RDOG.
