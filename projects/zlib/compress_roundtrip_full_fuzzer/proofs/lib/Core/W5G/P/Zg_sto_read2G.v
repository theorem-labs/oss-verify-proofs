(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_sto_read2G.v md5                                 ; wrap-2 edits merged from live W5G/P/Zg_sto_read2.v md5                                  (base W5R/P/Zg_sto_read2.v md5                                 ); module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(** * W5R.P.Zg_sto_read2G — deflate_stored's final read into the window (read_buf, adler32, insert, the high-water
      mark) at every deflateInit2 geometry (mmap-port,           ; geometry pin, the stored family by hand; beside
      Zg_sto_read2, which is unchanged)

    Zg_sto_read2's walk over [sto_ctxG] / [STOINVG] / [KRD2G] / [KFING]: the window is [2 * ds_w_size] bytes and
    [have] is below [2 * WS - strstart] (old: 65536).  [join_x18] is Zg_sto_read2's.  NEW. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5R/P/Zg_sto_read2.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_sto_read2.v md5                                  (base W5R/P/Zg_sto_read2.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                      md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_sto_read2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt fd926ff425d860a2c2e1d063745529c3 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_sto_ole.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_rdo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_used.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_fill.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_read2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_fillG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.ZChkAdl ubsan_halts.Z.AdlerModel
  ubsan_halts.Z.RefDeflStored1 ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8 ubsan_halts.Z.RefDeflStored9
  ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2C.Crc32Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section READ2G.
Variables (L : dlay) (WS HS LB flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HADL : adler32_stmt.

Definition KFING (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush ai0 1 rest0 lo r me X m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 y9 y10 (wz (ds_strstart X)) y12 y13 y14 y15 (wz flush) y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31)
                    F (wz Z_STO_FINAL) fc None m' (seg_rom psegs)).

Lemma sto_hw2G : forall (Q : machine_state -> Prop) (Y : deflate_state)
    (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
  STOINVG L WS HS LB flush ai0 1 rest0 lo r me Y m' -> 0 <= ds_strstart Y < 2^32 -> 0 <= ds_high_water Y < 2^64 ->
  KFING Q (hw_st Y) ->
  evt psegs Q (MS (stoR L r y1 y5 y6 y7 y9 y10 (wz (ds_strstart Y)) y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y27 y28 y29 y30 y31)
                  F (wz Z_STO_FIN2) fc None m' (seg_rom psegs)).
Proof using CTX inp.
  intros until m'. intros INV RSTR RHW K.
  pose proof INV as (DR & SZ & DOUT & RM & (j0 & FR) & STK & MU & WM & MI). unfold sto_frameG in FR. unfold Z_STO_FIN2, stoR, stoR7.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  sto_geo DR SZ.
  destruct DR as [ZS ST]. pose proof (tcg_lay _ _ _ _ _ _ _ _ _ CTX) as LAY0. lay_openG LAY0.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. below_openG BEL.
  pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  pose proof ST as ST0. open_DSTG ST. clear LAY. open_D GD. unfold slow_WG in MU.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m') as MUf. pose proof (wmono_refl psegs m') as WMf.
  zstep. zstep. zstep. rewrite (Z.mod_small (ds_strstart Y)) by lia. zs. zstep. br_cases K1.
  -
    replace (wz (ds_strstart Y)) with (wz (ds_strstart (hw_st Y))) by (destruct (hw_st_facts Y) as (E & _); rewrite E; reflexivity).
    unfold KFING in K. eapply K.
    unfold hw_st. replace (ds_high_water Y <? ds_strstart Y) with false by (symmetry; apply Z.ltb_ge; exact K1).
    split; [split; [exact ZS|]|].
    { constructor; [exact GA| exact GB| exact GC| eexists _, _, _, _, _; exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact (stg_lay _ _ _ _ ST0)| exact GEO]. }
    split; [exact SZ|].
    split; [exact DOUT|]. split; [exact RM|]. split; [eexists; unfold sto_frameG; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
  - zs. name_mem mB.
    replace (wz (ds_strstart Y)) with (wz (ds_strstart (hw_st Y))) by (destruct (hw_st_facts Y) as (E & _); rewrite E; reflexivity).
    unfold KFING in K. eapply K.
    unfold hw_st. replace (ds_high_water Y <? ds_strstart Y) with true by (symmetry; apply Z.ltb_lt; exact K1).
    tr_groupsG MUf WMf.
    split; [split; [first [exact ZS| eapply dzs_munch; [exact ZS| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|]|].
    { constructor; [exact GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS| exact (stg_lay _ _ _ _ ST0)| exact GEO]. }
    split; [exact SZ|].
    split; [first [exact DOUT| eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|].
    split; [exact RM|]. split; [eexists; unfold sto_frameG; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
Qed.

Variables (Q : machine_state -> Prop) (X3 : deflate_state) (have : Z).
Let n := fmin have (cs_avail_in (ds_strm X3)).
Hypothesis HV3 : so_inv X3.
Hypothesis TIE : din_tie inp X3.
Hypothesis WS3 : ds_w_size X3 = WS.
Hypothesis RAI : cs_avail_in (ds_strm X3) < 2^31.
Hypothesis RHV : 0 <= have /\ ds_strstart X3 + have <= 2 * WS.
Hypothesis K : KFING Q (hw_st (st_fillw X3 n)).

Lemma sto_read2G : KRD2G L WS HS LB flush ai0 rest0 lo r F fc me Q X3 have.
Proof using K RHV RAI WS WS3 TIE HV3 n HADL CTX inp.
  unfold KRD2G. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & (j0 & FR) & STK & MU & WM & MI). unfold sto_frameG in FR. unfold Z_STO_RD2, stoR, stoR7.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  sto_geo DR SZ.
  destruct DR as [ZS ST]. pose proof (tcg_lay _ _ _ _ _ _ _ _ _ CTX) as LAY0. lay_openG LAY0.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_openG BEL'.
  pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  pose proof (vi_str _ HV3) as Vstr. pose proof (vi_bs _ HV3) as Vbs. pose proof (vi_ins _ HV3) as Vins. pose proof (vi_hw _ HV3) as Vhw.
  pose proof (vi_ni _ HV3) as Vni. pose proof (vi_inlen _ HV3) as Vinl. pose proof (vi_ai _ HV3) as Vai. pose proof (vi_wrap _ HV3) as Vwr.
  pose proof (vi_ad _ HV3) as Vad. pose proof (vi_ti _ HV3) as Vti.
  destruct TIE as [TIE1 TIE2]. rewrite TIE1, arr_len_of_list in Vinl. rewrite WS3 in Vstr, Vins.
  pose proof ST as ST0. open_DSTG ST. clear LAY. open_A GA. open_D GD. open_zs ZS. unfold slow_WG in MU. unfold KFING in K.
  zstep. zs.

  zstep. join_x18 (wz n) (symaddr (Symbols.Plain.s_deflate_stored + 0x578)%Z).
  { br_cases K1.
    - replace (wz n) with (wz have) by (f_equal; subst n; unfold fmin; destruct (Z.ltb_spec (cs_avail_in (ds_strm X3)) have); lia). apply evt_done. reflexivity.
    - zstep. replace (wz n) with (wz (cs_avail_in (ds_strm X3))) by (f_equal; subst n; unfold fmin; destruct (Z.ltb_spec (cs_avail_in (ds_strm X3)) have); lia).
      apply evt_done. reflexivity. }
  intros ms' ->.
  assert (RN : 0 <= n <= have /\ n <= cs_avail_in (ds_strm X3)) by (subst n; apply fmin_range; lia).
  zstep. br_cases K2.
  {
    assert (En : n = 0) by lia. rewrite En, st_fillw_0 in K.
    eapply (sto_hw2G Q X3); [exact INV| lia| lia| exact K]. }

  assert (RNp : 0 < n <= cs_avail_in (ds_strm X3)) by lia.
  pose proof (st_fillw_facts X3 n RNp) as [EFS EFH].
  pose proof (sto_dinG _ _ _ _ _ _ _ _ _ CTX m' MU) as DIN.
  unfold dout in DOUT. open_winG Gwin.
  remember (arr_slice (arr_of_list inp) (cs_next_in (ds_strm X3)) n) as l eqn:El.
  assert (Ll : length (zb8 l) = Z.to_nat n) by (rewrite zb8_length, El; apply arr_slice_length').
  assert (Bl : Forall (fun b => 0 <= b < 256) l).
  { rewrite El, <- TIE1. apply Forall_forall. apply (slice_input_bytes X3); [exact HV3| lia| rewrite TIE1, arr_len_of_list; lia]. }
  pose proof (din_bytes m' L inp (cs_next_in (ds_strm X3)) n DIN ltac:(lia) ltac:(lia) ltac:(lia)) as SRC. rewrite <- El in SRC.
  destruct (u8arr_split3 _ (dl_Aw L) _ (Z.to_nat (ds_strstart X3)) (Z.to_nat n) Gwin ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3). clear Gwin.
  rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia.
  assert (LO1 : length (firstn (Z.to_nat (ds_strstart X3)) (av8 (ds_window X3) (2 * ds_w_size X3))) = Z.to_nat (ds_strstart X3))
    by (rewrite length_firstn, av8_length; lia).
  assert (LO3 : length (skipn (Z.to_nat (ds_strstart X3) + Z.to_nat n) (av8 (ds_window X3) (2 * ds_w_size X3)))
                = (Z.to_nat (2 * ds_w_size X3) - (Z.to_nat (ds_strstart X3) + Z.to_nat n))%nat)
    by (rewrite length_skipn, av8_length; lia).
  pose proof (outv_length rest0 (ds_strm X3) (unbox _ RM)) as OL.
  pose proof (munch_refl [(lo, bv_unsigned (r_sp r) + -160); (dl_Aw L, dl_Aw L + 2 * WS); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m') as MUf.
  pose proof (wmono_refl psegs m') as WMf.
  zstep. zstep. zs. zs. zstep. zstep. rewrite (Z.mod_small (ds_strstart X3)) by lia. zstep. zstep. zstep. rewrite (Z.mod_small n) by lia. zstep. zstep.
  zstep. call (memcpy_Z (dl_Aw L + ds_strstart X3) (dl_NI L + cs_next_in (ds_strm X3)) n).
  1:{ exact SRC. } 1:{ exact Ll. } 1:{ exact O2. } 1:{ zsepG. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
  pose proof (u8arr_join3z _ (dl_Aw L) _ _ _ (ds_strstart X3) n ltac:(lia) ltac:(lia) LO1 O1 PC O3) as WIN.
  pose proof (proj1 (u8arr_of_rw_cells psegs _ _ _ _ PC)) as BY.
  unfold zb8 in WIN. rewrite El in WIN.
  rewrite (av8_blit' (ds_window X3) (arr_of_list inp) (2 * ds_w_size X3) (ds_strstart X3) (cs_next_in (ds_strm X3)) n) in WIN
    by (pose proof (lng_win _ LENS); lia).
  rewrite arr_blit_upd, <- El in WIN.
  pose proof (arr_len_blit (ds_window X3) (ds_strstart X3) (arr_of_list inp) (cs_next_in (ds_strm X3)) n) as LNW.
  rewrite arr_blit_upd, <- El, (lng_win _ LENS) in LNW.
  pose proof (av8_zlength (arr_upd (ds_window X3) (ds_strstart X3) l) (2 * ds_w_size X3) ltac:(lia)) as LWF.
  clear O1 O3 PC POST SRC LO1 LO3.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -160)) = bv_unsigned (r_sp r) + -160) by (apply unsigned_lit; lia).
  pose proof (ins_add_eq (ds_insert X3) n (ds_w_size X3) ltac:(lia) ltac:(lia) ltac:(lia)) as [EIA RIA].

  assert (KJ : forall (mA : mem) (adl : Z) (v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 : word),
    adl = (if ds_wrap X3 =? 1 then adler32_upd (cs_adler (ds_strm X3)) l
           else if ds_wrap X3 =? 2 then crc32_upd (cs_adler (ds_strm X3)) l else cs_adler (ds_strm X3)) ->
    rw_cells psegs mA (dl_S L)
      [C8 (wz (dl_NI L + cs_next_in (ds_strm X3))); C4 (wz (cs_avail_in (ds_strm X3) - n)); CB 4 zp1; C8 (wz (cs_total_in (ds_strm X3)));
       C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X3))))); C4 (wz (cs_avail_out (ds_strm X3))); CB 4 zp2; C8 (wz (cs_total_out (ds_strm X3)));
       C8 (wz (msg_ptr (cs_msg (ds_strm X3)))); C8 (wz (dl_As L)); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
       C4 (wz (cs_data_type (ds_strm X3))); CB 4 zp3; C8 (wz adl); C8 zresv] ->
    rw_cells psegs mA (dl_As L) (dsA_cells L X3 hA1 hA2 hA3 hA4 hA5) ->
    rw_cells psegs mA (dl_As L + 5881) (dsD_cells L X3 hD0 hD1 hD2 hD3 hD4) ->
    u8arr psegs mA (dl_Aw L) (av8 (arr_upd (ds_window X3) (ds_strstart X3) l) (2 * ds_w_size X3)) ->
    u8arr psegs mA (dl_NO L) (outv rest0 (ds_strm X3)) ->
    rw_cells psegs mA (bv_unsigned (r_sp r) + -160) (sto_frameG j0 flush ai0 1 WS LB r) -> stk psegs mA lo (bv_unsigned (r_sp r) + -160) ->
    munch [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + 2 * WS);
           (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS); (dl_Ab L, dl_Ab L + 4 * LB); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] me mA ->
    wmono psegs me mA ->
    munch [(lo, bv_unsigned (r_sp r) + -160); (dl_Aw L, dl_Aw L + 2 * WS); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m' mA ->
    wmono psegs m' mA -> mem_inv psegs mA ->
    evt psegs Q
      (MS (stoR L r v1 v5 v6 v7 (wz (dl_S L)) v10 v11 v12 v13 v14 v15 v16 v17
               (wz n) (wz n) (wz (dl_Aw L + ds_strstart X3)) y21 y22 y27 v28 v29 v30 v31)
          F (wz (symaddr (Symbols.Plain.s_deflate_stored + 0x5ec)%Z)) fc None mA (seg_rom psegs))).
  { clear ZS GA GD WIN BY FR STK MU WM MUf WMf DOUT. try clear MI0.
    intros mA adl v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 EADL ZS GA GD WIN DOUT FR STK MU WM MUf WMf MI.
    unfold sto_frameG in FR. unfold dsA_cells in GA. unfold dsD_cells in GD. unfold stoR, stoR7.
    do 12 zs.
    remember (if n <? ds_w_size X3 - ds_insert X3 then n else ds_w_size X3 - ds_insert X3) as mn eqn:Emn.
    zstep. join_x18 (wz mn) (symaddr (Symbols.Plain.s_deflate_stored + 0x624)%Z).
    { br_cases K3.
      - replace (wz mn) with (wz n) by (f_equal; rewrite Emn; destruct (Z.ltb_spec n (ds_w_size X3 - ds_insert X3)); lia). apply evt_done. reflexivity.
      - zstep. replace (wz mn) with (wz (ds_w_size X3 - ds_insert X3)) by (f_equal; rewrite Emn; destruct (Z.ltb_spec n (ds_w_size X3 - ds_insert X3)); lia).
        apply evt_done. reflexivity. }
    intros ms' ->.
    zs. zs. name_mem mB. tr_groupsG MUf WMf.
    replace (wz (ds_strstart X3 + n)) with (wz (ds_strstart (st_fillw X3 n))) by (rewrite EFS; reflexivity).
    eapply (sto_hw2G Q (st_fillw X3 n)); [| rewrite EFS; lia | rewrite EFH; lia | exact K].
    rewrite (st_fillw_eq X3 X3 n eq_refl RNp). unfold st_rbw, rbw_mid. cbv zeta. rewrite TIE1, <- El.
    destruct (ds_wrap X3 =? 1); [|destruct (ds_wrap X3 =? 2)]; subst adl.
    all: split; [split|];
    [ eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; dsred; close_cells ZS
    | constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | unfold dwinG; dsred; exact WIN| exact Gprev| exact Ghead| exact Gpend| | exact (stg_lay _ _ _ _ ST0)| exact GEO];
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
      constructor; dsred; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact LNW| exact l11| exact l12| exact l13]
    | split; [exact SZ|];
      split; [unfold dout; dsred; exact DOUT|];
      split; [constructor; dsred; exact (unbox _ RM)|];
      split; [eexists; exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| assumption] ]. }

  zstep. zs. zstep. zstep. br_cases K3.
  { (* wrap 2: crc32(strm->adler, buf, len) at         *)
    zstep. zstep. zstep.
    assert (E12 : wz n = wz (Z.of_nat (length (zb8 l)))) by (rewrite zb8_length, <- (zb8_length l), Ll; f_equal; lia).
    set_x12 (wz (Z.of_nat (length (zb8 l)))) E12. clear E12.
    zstep. call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2C.Crc32Iface.crc32_callZ
      (cs_adler (ds_strm X3)) (dl_Aw L + ds_strstart X3) lo (zb8 l)).
    1:{ apply Vad. lia. } 1:{ lia. } 1:{ rewrite Ll. lia. } 1:{ rewrite Ll. lia. } 1:{ exact BY. } 1:{ assumption. }
    1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite Ll. lia. } 1:{ vm_compute. reflexivity. }
    rewrite ESP in *.
    replace (crc32_upd (cs_adler (ds_strm X3)) (map (fun b : byte => bv_unsigned b) (zb8 l))) with (crc32_upd (cs_adler (ds_strm X3)) l)
      by (unfold zb8; rewrite
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2C.Crc32Iface.map_unsigned_bytes l Bl);
        reflexivity).
    zs. name_mem mE.
    apply (KJ mE (crc32_upd (cs_adler (ds_strm X3)) l));
      [replace (ds_wrap X3 =? 1) with false by (symmetry; apply Z.eqb_neq; lia);
       replace (ds_wrap X3 =? 2) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity
      | exact ZS| exact GA| exact GD| exact WIN| exact DOUT| exact FR| assumption| exact MU| exact WM| exact MUf| exact WMf| assumption]. }
  zstep. zstep. br_cases K4.
  -
    apply (KJ _ (cs_adler (ds_strm X3))); [replace (ds_wrap X3 =? 1) with false by (symmetry; apply Z.eqb_neq; exact K4);
                                           replace (ds_wrap X3 =? 2) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity
      | exact ZS| exact GA| exact GD| exact WIN| exact DOUT| exact FR| exact STK| exact MU| exact WM| exact MUf| exact WMf| assumption].
  -
    zstep. zstep. zstep.
    assert (E12 : wz n = wz (Z.of_nat (length (zb8 l)))) by (rewrite zb8_length, <- (zb8_length l), Ll; f_equal; lia).
    set_x12 (wz (Z.of_nat (length (zb8 l)))) E12. clear E12.
    zstep. call (adler32_call HADL (cs_adler (ds_strm X3)) (dl_Aw L + ds_strstart X3) lo (zb8 l)).
    1:{ apply Vad. lia. } 1:{ lia. } 1:{ rewrite Ll. lia. } 1:{ rewrite Ll. lia. } 1:{ exact BY. } 1:{ assumption. }
    1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite Ll. lia. }
    rewrite ESP in *.
    replace (adler32_z_spec (cs_adler (ds_strm X3)) (dl_Aw L + ds_strstart X3) (zb8 l)) with (adler32_upd (cs_adler (ds_strm X3)) l)
      by (symmetry; apply adler32_upd_spec; [pose proof (Vad ltac:(lia)); lia | lia | exact Bl]).
    zstep. zs. name_mem mE.
    apply (KJ mE (adler32_upd (cs_adler (ds_strm X3)) l)); [rewrite K4; reflexivity
      | exact ZS| exact GA| exact GD| exact WIN| exact DOUT| exact FR| assumption| exact MU| exact WM| exact MUf| exact WMf| assumption].
Qed.
End READ2G.
