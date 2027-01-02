(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                     md5                                  *)
(* w5u-carry (       ): U/Zg_sto_loop.v, source md5                                 , mover md5                                  *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import InitMem Z_kit Zg_sto_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_adler32 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_ole OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_head OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_emit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_copy OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_rdo OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fw_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_readbuf OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_readbuf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel ZChkAdl AdlerModel
     RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation psegs := RtImage.rt_psegs.
(* kr_t_Zg_sto_loop: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_EXIT1 : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x368)%Z).

Ltac mybdec := match goal with
 | |- context [?a <? ?b] => first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia) | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
 | |- context [?a =? ?b] => first [ replace (a =? b) with true by (symmetry; apply Z.eqb_eq; lia) | replace (a =? b) with false by (symmetry; apply Z.eqb_neq; lia) ]
 end.
Ltac ubx K := exfalso; revert K; do 8 (try mybdec); cbn [Z.b2z Z.lxor negb]; intro K; unfold bv_eqb in K; rewrite ?unsigned_lit in K by lia;
  first [ discriminate | lia | (apply K; reflexivity) ].
Ltac ubl K := exfalso; unfold bv_ltu in K; rewrite ?unsigned_lit in K by lia; apply Z.ltb_lt in K; lia.
Ltac ube K := exfalso; revert K; do 6 (try mybdec); cbn [Z.b2z Z.lxor]; rewrite ?unsigned_lit by lia; intro K; first [discriminate | lia].
Ltac ubg K := first [ ubl K | ube K | (let T := type of K in idtac "UBFAIL" T; fail 1) ].
Lemma my_x63 : forall b, 0 <= b < 2^63 -> (Z.lxor b 9223372036854775808 <? 9223372036854775808) = false.
Proof. intros b Hb. change 9223372036854775808 with (2^63). rewrite zg_xor63 by lia. apply Z.ltb_ge. lia. Qed.
Lemma my_slt : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> (Z.lxor a 9223372036854775808 <? Z.lxor b 9223372036854775808) = (a <? b).
Proof. intros a b Ha Hb. change 9223372036854775808 with (2^63). rewrite !zg_xor63 by lia.
  destruct (Z.ltb_spec a b); destruct (Z.ltb_spec (a + 2^63) (b + 2^63)); lia. Qed.

Section MYCOPY.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctx L inp rest0 lo r me.
Variables (Q : machine_state -> Prop) (X X4 : deflate_state).
Let left := ds_strstart X - ds_block_start X.
Let len := sb_len X.
Let n1 := lc_len left len.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 65536.
Hypothesis RLEN : 0 <= sb_len X <= 65535.
Hypothesis E4bs : ds_block_start X4 = ds_block_start X.
Hypothesis RAO4 : 0 <= cs_avail_out (ds_strm X4) < 2^31.
Hypothesis RN1 : left <> 0 -> n1 <= cs_avail_out (ds_strm X4).
Hypothesis RM5 : Box (length (cs_out_rev (ds_strm (fst (st_copy X4 left len)))) <= length rest0)%nat.
Hypothesis KR : KRDO L flush ai0 rest0 lo r F fc me Q (sb_lastv X flush) (fst (st_copy X4 left len)) (snd (st_copy X4 left len)).

Lemma my_sto_copy : KCOPY L flush ai0 rest0 lo r F fc me Q X X4.
Proof using KR RM5 RN1 RAO4 E4bs RLEN RSTR RBS n1 len left CTX inp.
  unfold KCOPY. intros until m'. intros INV.
  pose proof INV as (DR & DOUT & RM & FR & STK & MU & WM & MI). unfold sto_frame in FR. unfold Z_STO_COPY, stoR.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY.
  pose proof (tc_bel _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_open BEL'.
  pose proof (tc_io _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_open IO'.
  pose proof (lo_S _ (tc_lay _ _ _ _ _ _ CTX)) as [SPOS [SMOD _]].
  unfold KRDO in KR.
  zstep. br_cases K.
  { assert (EL0 : left = 0) by (subst left; rewrite ?unsigned_lit in K by lia; lia).
    unfold st_copy in KR, RM5. replace (negb (left =? 0)) with false in KR, RM5 by (rewrite EL0; reflexivity). cbn [fst snd] in KR, RM5.
    unfold stoR in KR. eapply KR. exact INV. }
  assert (NL0 : left <> 0) by (subst left; rewrite ?unsigned_lit in K by lia; lia).
  assert (RN1' : 0 <= n1 <= len /\ n1 <= left) by (subst n1 left len; unfold lc_len; destruct (Z.ltb_spec (sb_len X) (ds_strstart X - ds_block_start X)); lia).
  pose proof (RN1 NL0) as RN.
  open_DST ST. open_A GA. open_zs ZS. open_win Gwin.
  zstep. zstep. br_cases K1;
  [ replace (wz (sb_len X)) with (wz n1) by (f_equal; subst n1 left len; unfold lc_len; rewrite ?unsigned_lit in K1 by lia; destruct (Z.ltb_spec (sb_len X) (ds_strstart X - ds_block_start X)); lia)
  | zstep; replace (wz (ds_strstart X - ds_block_start X)) with (wz n1) by (f_equal; subst n1 left len; unfold lc_len; rewrite ?unsigned_lit in K1 by lia; destruct (Z.ltb_spec (sb_len X) (ds_strstart X - ds_block_start X)); lia) ].
  all: zs; zstep; br_cases K2; [exfalso; lia|].
  all: zstep; zstep; br_cases K3;
    [ exfalso; replace (Z.land (dl_S L) 7) with (dl_S L mod 8) in K3 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
      rewrite SMOD in K3; unfold bv_eqb in K3; apply K3; reflexivity |].
  all: zs; zs; zstep; zstep; zstep; zstep.
  all: br_cases K4; [ubx K4|].
  all: zstep; zstep; zstep; zstep; zstep.
  all: rewrite my_x63 by lia; br_cases K5; [ubx K5|].
  all: zstep; zstep.
  all: unfold dout in DOUT; pose proof (outv_length rest0 (ds_strm X4) (unbox _ RM)) as OL.
  all: remember (length (cs_out_rev (ds_strm X4))) as k eqn:Ek.
  all: assert (KL : (k + Z.to_nat n1 <= length rest0)%nat) by
   (pose proof (unbox _ RM5) as R5; unfold st_copy in R5; replace (negb (left =? 0)) with true in R5 by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact NL0); cbn [fst snd] in R5;
    unfold st_lcopy in R5; dsred in R5; rewrite cs_emit_out_len, arr_slice_length', <- Ek in R5; lia).
  all: pose proof (u8arr_sub_bytes _ (dl_Aw L) _ (Z.to_nat (ds_block_start X)) (Z.to_nat n1) Gwin ltac:(rewrite av8_length; lia)) as SRC.
  all: rewrite av8_slice in SRC by lia; rewrite Z2Nat.id in SRC by lia.
  all: assert (LSRC : length (map (Z_to_bv 8) (arr_slice (ds_window X4) (ds_block_start X) n1)) = Z.to_nat n1) by (rewrite length_map; apply arr_slice_length').
  all: destruct (u8arr_split3 _ (dl_NO L) _ k (Z.to_nat n1) DOUT ltac:(rewrite OL; lia)) as (O1 & O2 & O3); clear DOUT.
  all: assert (LO1 : length (firstn k (outv rest0 (ds_strm X4))) = k) by (rewrite length_firstn, OL; lia).
  all: assert (LO3 : length (skipn (k + Z.to_nat n1) (outv rest0 (ds_strm X4))) = (length rest0 - (k + Z.to_nat n1))%nat) by (rewrite length_skipn, OL; lia).
  all: unfold sto_W, slow_W in MU.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (munch_refl [(dl_NO L, dl_NO L + Z.of_nat (length rest0)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] mc) as MUf;
    pose proof (wmono_refl usegs mc) as WMf end.
  all: try replace (wz (ds_block_start X4 + dl_Aw L)) with (wz (dl_Aw L + ds_block_start X)) by (rewrite E4bs; f_equal; lia).
  all: zstep; call (memcpy_Z (dl_NO L + Z.of_nat k) (dl_Aw L + ds_block_start X) n1).
  all: try (exact SRC); try (exact LSRC); try (exact O2); try zsep; try eassumption; try lia.
  all: pose proof (u8arr_join3k _ (dl_NO L) _ _ _ k (Z.to_nat n1) LO1 O1 PC O3) as OUT.
  all: fold (zb8 (arr_slice (ds_window X4) (ds_block_start X) n1)) in OUT.
  all: rewrite <- (arr_slice_length' (ds_window X4) (ds_block_start X) n1) in OUT; rewrite Ek in OUT.
  all: rewrite <- outv_emit in OUT by (rewrite <- Ek, arr_slice_length'; exact KL).
  all: assert (OL' : length (outv rest0 (cs_emit (ds_strm X4) (arr_slice (ds_window X4) (ds_block_start X) n1))) = length rest0)
        by (apply outv_length; rewrite cs_emit_out_len, arr_slice_length', <- Ek; lia).
  all: clear O1 O3 PC POST SRC LSRC LO1 LO3.
  all: rewrite E4bs in GA.
  all: zs; zstep; br_cases K6; [exfalso; lia|].
  all: zstep; zstep; br_cases K7;
    [ exfalso; replace (Z.land (dl_S L) 7) with (dl_S L mod 8) in K7 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
      rewrite SMOD in K7; unfold bv_eqb in K7; apply K7; reflexivity |].
  all: zs; zstep; zstep; br_cases K8; [ubg K8|].
  all: zstep; zstep; zstep; zstep; br_cases K9; [ubg K9|].
  all: zs; zs; zs; zstep; zstep; zstep; zstep; zstep; zs; zs; zs; zstep.
  all: br_cases K10;
    [ exfalso; rewrite my_x63 in K10 by lia; rewrite my_slt in K10 by lia;
      replace (ds_block_start X + n1 <? ds_block_start X) with false in K10 by (symmetry; apply Z.ltb_ge; lia);
      cbn [Z.b2z] in K10; apply K10; reflexivity |].
  all: zs; zstep.
  all: assert (KRv : forall (v y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (m'' : mem),
      v = wz (sb_len X - n1) ->
      STOINV L flush rest0 lo r me (st_lcopy X4 n1) m'' ->
      evt usegs Q (MS (stoR L flush ai0 (sb_lastv X flush) r y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 v y20 y28 y29 y30 y31) F (wz Z_STO_RDO) fc None m'' (seg_rom usegs)))
     by (intros v z1 z5 z6 z7 z9 z10 z11 z12 z13 z14 z15 z16 z17 z20 z28 z29 z30 z31 m'' Ev Hinv; subst v; unfold st_copy in KR;
         replace (negb (left =? 0)) with true in KR by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact NL0); cbn [fst snd] in KR; eapply KR; exact Hinv).
  all: tr_groups MUf WMf.
  all: unfold Z_STO_RDO, stoR in KRv; eapply KRv;
   [ f_equal; rewrite bv_swrap32_id by lia; unfold bv_ltu in K1; rewrite ?unsigned_lit in K1 by lia;
     subst n1 left len; unfold lc_len in *; destruct (Z.ltb_spec (sb_len X) (ds_strstart X - ds_block_start X));
     first [lia | (apply Z.ltb_lt in K1; lia) | (apply Z.ltb_ge in K1; lia) | (apply Bool.negb_true_iff, Z.ltb_ge in K1; lia) | (apply Bool.negb_false_iff, Z.ltb_lt in K1; lia)] | ].
  all: unfold st_lcopy; rewrite E4bs.
  all: split; [split|].
  all: [> eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; unfold cs_emit; dsred;
    rewrite ?rev_append_rev, ?length_app, ?length_rev, ?arr_slice_length', <- ?Ek; close_cells ZS
  | constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | unfold dwin; dsred; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY]
  | split; [unfold dout; dsred; exact OUT|];
    split; [constructor; dsred; rewrite cs_emit_out_len, arr_slice_length', <- Ek; exact KL|];
    split; [exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| assumption]
  | eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; unfold cs_emit; dsred;
    rewrite ?rev_append_rev, ?length_app, ?length_rev, ?arr_slice_length', <- ?Ek; close_cells ZS
  | constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | unfold dwin; dsred; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY]
  | split; [unfold dout; dsred; exact OUT|];
    split; [constructor; dsred; rewrite cs_emit_out_len, arr_slice_length', <- Ek; exact KL|];
    split; [exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| assumption] ].
Qed.
End MYCOPY.

Section MYRDO.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctx L inp rest0 lo r me.
Hypothesis HADL : adler32_stmt.
Variables (Q : machine_state -> Prop) (last : Z) (X5 : deflate_state) (n : Z).
Hypothesis TIE : din_tie inp X5.
Hypothesis WRAP : ds_wrap X5 <> 2.
Hypothesis RWR : 0 <= ds_wrap X5 <= 2.
Hypothesis RAD : 1 <= ds_wrap X5 -> 0 <= cs_adler (ds_strm X5) < 2^64.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X5) < 2^31.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X5) < 2^31.
Hypothesis RNI : 0 <= cs_next_in (ds_strm X5).
Hypothesis RINL : cs_next_in (ds_strm X5) + cs_avail_in (ds_strm X5) <= zlength inp.
Hypothesis RTI : 0 <= cs_total_in (ds_strm X5) < 2^64.
Hypothesis RN : n = 0 \/ (0 < n <= cs_avail_in (ds_strm X5) /\ n <= cs_avail_out (ds_strm X5)).
Hypothesis RM6 : Box (length (cs_out_rev (ds_strm (st_rdo X5 n))) <= length rest0)%nat.
Hypothesis KL : KLATCH L flush ai0 rest0 lo r F fc me Q last (st_rdo X5 n).

Lemma my_sto_rdo : KRDO L flush ai0 rest0 lo r F fc me Q last X5 n.
Proof using KL RM6 RN RTI RINL RNI RAO RAI RAD RWR WRAP TIE HADL CTX inp.
  unfold KRDO. intros until m'. intros INV. pose proof KL as KL'. unfold KLATCH in KL'. unfold Z_STO_RDO, stoR.
  assert (RNz : 0 <= n < 2^31) by lia.
  zstep. br_cases K.
  { assert (En : n = 0) by (rewrite ?unsigned_lit in K by lia; lia). rewrite En, st_rdo_0 in KL'. unfold stoR in KL'. eapply KL'. exact INV. }
  assert (NZ : n <> 0) by (rewrite ?unsigned_lit in K by lia; lia).
  pose proof INV as (DR & DOUT & RM & FR & STK & MU & WM & MI).
  pose proof (sto_din _ _ _ _ _ _ CTX m' MU) as DIN.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (tc_sp16 _ _ _ _ _ _ CTX) as SP16.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (tc_bel _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_open BEL'.
  pose proof (tc_io _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_open IO'.
  pose proof (lo_S _ (tc_lay _ _ _ _ _ _ CTX)) as [SPOS [SMOD _]].
  pose proof DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY.
  open_DST ST. open_A GA. open_zs ZS.
  zs. zstep. br_cases K2; [exfalso; lia|].
  zstep. zstep. br_cases K3;
    [ exfalso; replace (Z.land (dl_S L) 7) with (dl_S L mod 8) in K3 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
      rewrite SMOD in K3; unfold bv_eqb in K3; apply K3; reflexivity |].
  zs. zstep. zstep.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -112)) = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
  pose proof (outv_length rest0 (ds_strm X5) (unbox _ RM)) as OL.
  assert (KLn : (length (cs_out_rev (ds_strm X5)) + Z.to_nat n <= length rest0)%nat).
  { pose proof (unbox _ RM6) as R6. rewrite (st_rdo_eq X5 n) in R6 by lia. unfold st_rbfin, rb_mid in R6.
    destruct (ds_wrap X5 =? 1); [|destruct (ds_wrap X5 =? 2)]; dsred in R6; rewrite cs_emit_out_len, arr_slice_length' in R6; dsred in R6; lia. }
  unfold sto_W, slow_W in MU.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (munch_refl [(lo, bv_unsigned (r_sp r) + -112); (dl_S L, dl_S L + 112); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] mc) as MUf;
    pose proof (wmono_refl usegs mc) as WMf end.
  rewrite <- ESP in MUf.
  unfold sto_frame in FR.
  call (read_buf_out_spec HADL L X5 inp rest0 lo n (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X5))))).
  all: try first [exact DR | exact DIN | exact TIE | exact DOUT | assumption | reflexivity | lia | (rewrite ESP; assumption) | (rewrite ESP; lia)
                 | (unfold Z_READBUF_STACK, Z_STORED_STACK in *; rewrite ESP; lia) | (rewrite ESP; unfold dlay_below; repeat split; lia) | eassumption].
  zs. zstep. br_cases K4; [exfalso; lia|].
  zstep. zstep. br_cases K5;
    [ exfalso; replace (Z.land (dl_S L) 7) with (dl_S L mod 8) in K5 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
      rewrite SMOD in K5; unfold bv_eqb in K5; apply K5; reflexivity |].
  assert (ERB : rb_len X5 n = n) by (unfold rb_len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm X5))); lia).
  repeat match goal with H : context [rb_len X5 n] |- _ => rewrite ERB in H end.
  try rewrite ERB.
  replace (n =? 0) with false in * by (symmetry; apply Z.eqb_neq; exact NZ).
  repeat match goal with H : context [if false then _ else _] |- _ => cbv iota in H end.
  match goal with H : context [rbo_zs] |- _ => destruct H as (q1 & q2 & q3 & qr & ZS2) end.
  unfold rbo_zs in ZS2.
  clear DOUT.
  first [ match goal with H : dout _ _ _ _ |- _ => rename H into OUT end
        | (match goal with H : _ |- _ => let T := type of H in lazymatch T with context [cs_emit] => idtac "HYP" H ":" T end; fail end)
        | (idtac "NOEMIT"; match goal with H : _ |- _ => let T := type of H in idtac "H" H ":" T; fail end) ].
  destruct TIE as [TIE1 TIE2].
  remember (arr_slice (cs_input (ds_strm X5)) (cs_next_in (ds_strm X5)) n) as l eqn:El.
  assert (Ll : length l = Z.to_nat n) by (rewrite El; apply arr_slice_length').
  remember (length (cs_out_rev (ds_strm X5))) as k eqn:Ek.
  cbv zeta in ZS2, OUT.
  lazymatch type of ZS2 with context [(?f X5 n =? 0)] =>
    assert (ERB2 : f X5 n = n) by (unfold f; cbv zeta; destruct (Z.ltb_spec n (cs_avail_in (ds_strm X5))); lia);
    rewrite ?ERB2 in ZS2, OUT end.
  try replace (n =? 0) with false in ZS2 by (symmetry; apply Z.eqb_neq; exact NZ).
  try replace (n =? 0) with false in OUT by (symmetry; apply Z.eqb_neq; exact NZ).
  cbv iota in ZS2, OUT.
  rewrite <- ?El in ZS2, OUT.
  unfold dout in OUT.
  assert (OL' : length (outv rest0 (cs_emit (ds_strm X5) l)) = length rest0) by (apply outv_length; rewrite cs_emit_out_len, Ll; lia).
  do 24 (try (let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_deflate_stored + 0xa4)%Z) in lazymatch goal with
    | |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => fail
    | _ => first [ (let KX := fresh "KB" in br_cases KX; [first [exfalso; lia | ubg KX] |]) | zs | zstep ]
    end)).
  (let symaddr_p2 := constr:(symaddr (Symbols.Ubsan.s_deflate_stored + 0xa4)%Z) in lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p2) _ _ _ _) => idtac | |- ?G => fail 0 "WALKSTOP" G end).
  tr_groups MUf WMf.
  unfold Z_STO_LATCH in KL'. unfold stoR in KL'. eapply KL'.
  pose proof RM6 as RM6'.
  rewrite (st_rdo_eq X5 n) in RM6' |- * by lia. unfold st_rbfin, rb_mid in RM6' |- *. cbv zeta in RM6' |- *.
  rewrite <- El in RM6' |- *.
  replace (ds_wrap X5 =? 2) with false in RM6' |- * by (symmetry; apply Z.eqb_neq; exact WRAP).
  unfold rbn_adler in ZS2. rewrite ?wz_wrap64_rb in ZS2.
  destruct (ds_wrap X5 =? 1).
  all: split; [split|].
  all: try solve [eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; unfold cs_emit; dsred;
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?Ll, <- ?Ek, ?wz_wrap64_rb; rewrite ?bv_swrap32_id by lia; close_cells ZS2].
  all: try solve [constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | first [exact Gwin | unfold dwin; dsred; exact Gwin]| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY]].
  all: lazymatch goal with |- dout _ _ _ _ /\ _ => idtac | |- ?G => let T := type of ZS2 in fail 0 "NOTREST" G "ZS2" T end.
  all: split; [first [exact OUT | (unfold dout, outv in *; lazymatch goal with |- context [cs_out_rev ?c] =>
          replace (cs_out_rev c) with (cs_out_rev (cs_emit (ds_strm X5) l)) by (first [reflexivity | unfold cs_emit; dsred; reflexivity]) end; exact OUT)
        | (lazymatch goal with |- ?G => let T := type of OUT in fail 1 "OUTG" G "OUTH" T end)]|].
  all: split; [first [exact RM6' | (constructor; dsred; pose proof (unbox _ RM6') as R6'; dsred in R6'; exact R6') | (lazymatch goal with |- ?G => let T := type of RM6' in fail 1 "RMG" G "RMH" T end)]|].
  all: split; [first [assumption | (unfold sto_frame; assumption) | (lazymatch goal with |- ?G => fail 1 "FRG" G end)]|].
  all: split; [first [assumption | (rewrite ESP in *; assumption) | (lazymatch goal with |- ?G => fail 1 "STKG" G end)]|].
  all: split; [first [assumption | (lazymatch goal with |- ?G => fail 1 "MUG" G end)]|].
  all: split; [first [assumption | (lazymatch goal with |- ?G => fail 1 "WMG" G end)]| first [assumption | (lazymatch goal with |- ?G => fail 1 "MIG" G end)]].
Qed.
End MYRDO.

Section LOOP.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctx L inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis HTSB : tr_stored_block_stmt.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HADL : adler32_stmt.
Hypothesis TIEB : Forall (fun b => 0 <= b < 256) inp.

Record TS (X : deflate_state) : Prop := mkTS {
  ts_ti : st_entry X;
  ts_ws : ds_w_size X = 32768;
  ts_lbs : ds_lit_bufsize X = 16384;
  ts_wrap : ds_wrap X <> 2;
  ts_inp : cs_input (ds_strm X) = arr_of_list inp;
  ts_ai : cs_avail_in (ds_strm X) < 2^31;
  ts_ao : cs_avail_out (ds_strm X) < 2^31 }.



Lemma sto_latch : forall (Q : machine_state -> Prop) (last : Z) (X6 : deflate_state),
  (last = 0 -> TK L flush ai0 0 rest0 lo r F fc me Q Z_STO_HEAD X6) ->
  (last = 1 -> TK10 L flush ai0 0 rest0 lo r F fc me Q Z_STO_BREAK (dl_S L) X6) ->
  0 <= last <= 1 ->
  KLATCH L flush ai0 rest0 lo r F fc me Q last X6.
Proof.
  intros Q last X6 KH KB RL. unfold KLATCH. intros until m'. intros INV.
  pose proof INV as (DR & DOUT & RM & FR & STK & MU & WM & MI). unfold Z_STO_LATCH, stoR.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  zstep. br_cases K.
  -
    destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY.
    pose proof (tc_bel _ _ _ _ _ _ CTX) as BEL. below_open BEL.
    open_DST ST. open_A GA.
    pose proof (munch_refl [(lo, bv_unsigned (r_sp r))] m') as MUf. pose proof (wmono_refl psegs m') as WMf. unfold sto_W, slow_W in MU.
    zstep. zs. name_mem mB.
    unfold TK10 in KB. eapply (KB ltac:(lia)).
    tr_groups MUf WMf.
    split; [split; [first [exact ZS| eapply dzs_munch; [exact ZS| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|]|].
    { constructor; [eexists _, _, _, _, _; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY]. }
    split; [first [exact DOUT| eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; pose proof (tc_io _ _ _ _ _ _ CTX) as IO; io_open IO; slia]]|].
    split; [exact RM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
  -
    subst last. unfold TK in KH. eapply (KH ltac:(lia)). exact INV.
Qed.

Lemma sto_loop : forall (f : nat) (Q : machine_state -> Prop) (X : deflate_state),
  TS X -> cs_avail_out (ds_strm X) + 1 <= Z.of_nat f ->
  Box (length (cs_out_rev (ds_strm (fst (deflate_stored_loop f X flush 32768)))) <= length rest0)%nat ->
  TK10 L flush ai0 (1 - snd (deflate_stored_loop f X flush 32768)) rest0 lo r F fc me Q Z_STO_BREAK (dl_S L) (fst (deflate_stored_loop f X flush 32768)) ->
  forall lz, TK L flush ai0 lz rest0 lo r F fc me Q Z_STO_HEAD X.
Proof using TIEB HADL HTFB HTSB HFL CTX.
  induction f as [|f IH]; intros Q X TSX FUEL RM KB.
  { exfalso. pose proof (se_ao _ (ts_ti _ TSX)). lia. }
  pose proof TSX as [TI WS LBS WRAP INP AI AO].
  pose proof TI as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_str _ HV) as Vstr.
  rewrite WS in Vstr. intros lz.
  rewrite sloop_S' in RM, KB.
  eapply (sto_head L flush ai0 inp rest0 lo r F fc me CTX HFL Q X); [exact Vbv| clear - Hao AO; lia| clear - Vai AI; lia| exact Vbs| clear - Vstr; lia| |].
  {   intros Hbr. rewrite Hbr in KB. cbv iota in KB. rewrite fst_pr, snd_pr in KB. exact KB. }
  intros Hbr. rewrite Hbr in RM, KB.
  assert (HH : sb_hdr X <= cs_avail_out (ds_strm X)).
  { unfold sb_broke in Hbr. apply Bool.orb_false_elim in Hbr. destruct Hbr as [Hbr' _]. apply Z.ltb_ge in Hbr'. exact Hbr'. }
  destruct (so_trip_ok_TI X flush 32768 TI ltac:(lia)) as [_ HT]. destruct (HT Hbr) as (EOK & COK & ROK & HVT). clear HT.
  pose proof (sb_left_eq X HV ltac:(lia)) as Eleft.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).

  (* the latch, once: both read_buf entries end there *)
  assert (KLT : KLATCH L flush ai0 rest0 lo r F fc me Q (sb_lastv X flush) (st_trip X flush)).
  { pose proof (trip_facts X flush TI ltac:(lia) HH) as T. cbv zeta in T. destruct T as (TI' & S' & BS' & IN' & AN' & AI' & AO' & OLAO' & BV').
    pose proof S' as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12). dsred in W4. dsred in W2. dsred in W11.
    pose proof (sb_lastv_range X flush) as Rlv.
    refine (sto_latch Q (sb_lastv X flush) (st_trip X flush) _ _ Rlv).
    -
      intros Hl0. rewrite Hl0 in RM, KB. change (0 =? 0) with true in RM, KB. cbv iota in RM, KB.
      assert (TS' : TS (st_trip X flush)).
      { constructor; [exact TI'| rewrite W4; exact WS| rewrite W2; exact LBS| rewrite W11; exact WRAP| rewrite IN'; exact INP| clear - AI AI'; lia| clear - AO AO'; lia]. }
      refine (IH Q (st_trip X flush) TS' ltac:(clear - FUEL AO'; lia) RM KB 0).
    -
      intros Hl1. rewrite Hl1 in KB. change (1 =? 0) with false in KB. cbv iota in KB. rewrite fst_pr, snd_pr in KB. change (1 - 1) with 0 in KB. exact KB. }

  pose proof (emit1_facts X flush TI HH) as E4. cbv zeta in E4. destruct E4 as (S4 & I4 & P4 & PO4 & BV4 & BB4 & AO4 & TO4 & OL4 & Hhr).
  pose proof S4 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12). pose proof I4 as (B1 & B2 & B3 & B4 & B5).
  assert (HV4 : so_inv (st_emit1 X flush)) by (apply (so_inv_transport X _ HV S4 I4 TO4); rewrite BV4; lia).

  unfold so_copy_ok in COK. cbv zeta in COK. rewrite Eleft in COK.
  unfold so_rdo_ok in ROK. cbv zeta in ROK. rewrite Eleft in ROK. destruct ROK as [_ ROK].
  pose proof (copy_facts (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X) HV4 ltac:(lia) ltac:(rewrite A5, A6; reflexivity) ltac:(lia)) as C5. cbv zeta in C5.
  destruct C5 as (HV5 & I5 & P5 & PO5 & BV5 & BB5 & AO5 & OL5 & Hn2 & Hz & Hnz & Hbs5 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
  pose proof I5 as (D1 & D2 & D3 & D4 & D5).

  assert (ETRIP : st_trip X flush = st_rdo (fst (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X)))
                                          (snd (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X)))).
  { unfold st_trip. rewrite Eleft. reflexivity. }

  assert (OLR : (length (cs_out_rev (ds_strm (st_trip X flush))) <= length rest0)%nat).
  { pose proof (unbox _ RM) as R. destruct (sb_lastv X flush =? 0); [| cbv iota in R; rewrite fst_pr in R; exact R].
    cbv iota in R. eapply Nat.le_trans; [apply ole_loop| exact R]. }
  rewrite ETRIP in OLR.
  assert (OLc : (length (cs_out_rev (ds_strm (fst (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X))))) <= length rest0)%nat)
    by (eapply Nat.le_trans; [apply ole_rdo| exact OLR]).
  assert (OLe : (length (cs_out_rev (ds_strm (st_emit1 X flush))) <= length rest0)%nat)
    by (eapply Nat.le_trans; [apply ole_copy| exact OLc]).
  assert (RAO : 0 <= cs_avail_out (ds_strm X) < 2^31) by (clear - Hao AO; lia).
  assert (RAI : 0 <= cs_avail_in (ds_strm X) < 2^31) by (clear - Vai AI; lia).
  assert (RSTR : ds_strstart X <= 65536) by (clear - Vstr; lia).
  refine (sto_emit L flush ai0 inp rest0 lo r F fc me CTX HFL HTSB HTFB Q X RAO RAI Vbs RSTR LBS HH EOK ltac:(constructor; exact OLe) _).
  assert (RAO4 : 0 <= cs_avail_out (ds_strm (st_emit1 X flush)) < 2^31) by (rewrite AO4; clear - RAO HH Hhr; lia).
  assert (RN1 : ds_strstart X - ds_block_start X <> 0 -> lc_len (ds_strstart X - ds_block_start X) (sb_len X) <= cs_avail_out (ds_strm (st_emit1 X flush))).
  { intros NL. destruct (COK NL) as (_ & _ & Hn1 & _). exact Hn1. }
  refine (my_sto_copy L flush ai0 inp rest0 lo r F fc me CTX Q X (st_emit1 X flush) Vbs RSTR RL1 A6 RAO4 RN1 ltac:(constructor; exact OLc) _).
  all: revert HV5 I5 P5 PO5 BV5 BB5 AO5 OL5 Hn2 Hz Hnz Hbs5 C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 D1 D2 D3 D4 D5 ROK ETRIP OLR OLc.
  all: generalize (snd (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X))) as n2.
  all: generalize (fst (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X))) as X5.
  all: intros X5 n2; intros.
  all: pose proof (vi_wrap _ HV5) as Vwr5; pose proof (vi_ad _ HV5) as Vad5; pose proof (vi_ni _ HV5) as Vni5; pose proof (vi_inlen _ HV5) as Vinl5.
  all: pose proof (vi_ti _ HV5) as Vti5; pose proof (vi_ai _ HV5) as Vai5.
  all: rewrite D3, B3, INP, arr_len_of_list in Vinl5.
  all: assert (TIE5 : din_tie inp X5) by (split; [rewrite D3, B3; exact INP| exact TIEB]).
  all: assert (WR5 : ds_wrap X5 <> 2) by (rewrite C10, A11; exact WRAP).
  all: assert (RAI5 : 0 <= cs_avail_in (ds_strm X5) < 2^31) by (rewrite D1, B1; clear - RAI; lia).
  all: assert (RAO5 : 0 <= cs_avail_out (ds_strm X5) < 2^31)
         by (rewrite AO5; destruct (Z.eq_dec (ds_strstart X - ds_block_start X) 0) as [E0|E0];
             [rewrite (Hz E0); clear - RAO4; lia
             | destruct (Hnz E0) as [En2 _]; pose proof (RN1 E0) as Hn1; clear - RAO4 En2 Hn1 Hn2 RL1; lia]).
  all: assert (RN : n2 = 0 \/ (0 < n2 <= cs_avail_in (ds_strm X5) /\ n2 <= cs_avail_out (ds_strm X5)))
         by (destruct (Z.eq_dec n2 0) as [En|En]; [left; exact En| right; exact (ROK En)]).
  refine (my_sto_rdo L flush ai0 inp rest0 lo r F fc me CTX HADL Q (sb_lastv X flush) X5 n2 TIE5 WR5 Vwr5 Vad5 RAI5 RAO5 Vni5 Vinl5 Vti5 RN ltac:(constructor; exact OLR) _).
    rewrite <- ETRIP. exact KLT.
Qed.
End LOOP.
