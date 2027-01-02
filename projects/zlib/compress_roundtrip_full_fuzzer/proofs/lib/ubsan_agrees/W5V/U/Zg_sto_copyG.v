(** * W5V.U.Zg_sto_copyG — U G copy of                     at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                     md5                                  *)
(* w5u-carry (       ): U/Zg_sto_copy.v, source md5                                 , mover md5                                  *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import InitMem Z_kit Zg_sto_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fw_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_slow_frameG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_headG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_emitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel
     RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_sto_copy: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_RDO : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x2ec)%Z).

Ltac join_x21G v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode ?A ?o1 (TNode ?B ?o5 (TNode (TNode TEmpty (Some _) TEmpty) ?o13 ?C))) None ?R) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut usegs (fun ms' => ms' = MS (TNode (TNode A o1 (TNode B o5 (TNode (TNode TEmpty (Some v) TEmpty) o13 C))) None R) F (wz pcj) fc None m rom))
  end.

Ltac join_x20G v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?Lt None (TNode (TNode ?A ?o4 (TNode (TNode TEmpty (Some _) TEmpty) ?o12 ?C)) ?o2 ?D)) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut usegs (fun ms' => ms' = MS (TNode Lt None (TNode (TNode A o4 (TNode (TNode TEmpty (Some v) TEmpty) o12 C)) o2 D)) F (wz pcj) fc None m rom))
  end.


Lemma lxor_sign_dsG : forall x, 0 <= x < 2^63 -> Z.lxor x 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x Hx.
  assert (Hb : Z.testbit x 63 = false).
  { destruct (Z.eq_dec x 0) as [->|Hz].
    - apply Z.testbit_0_l.
    - assert (H2 : 0 < x) by lia.
      assert (H3 : Z.log2 x < 63) by (apply Z.log2_lt_pow2; lia).
      apply Z.bits_above_log2; lia. }
  assert (HL : Z.land x 9223372036854775808 = 0).
  { apply Z.bits_inj_0. intro n.
    rewrite Z.land_spec. change 9223372036854775808 with (2^63).
    destruct (Z.eq_dec n 63) as [->|Hn].
    - rewrite Hb. reflexivity.
    - rewrite Z.pow2_bits_eqb by lia. rewrite (proj2 (Z.eqb_neq 63 n) (fun h => Hn (eq_sym h))), andb_false_r. reflexivity. }
  pose proof (Z.add_lxor_2land x 9223372036854775808) as E. rewrite HL in E. lia.
Qed.

Section COPY.
Variables (L : dlay) (WS HS LB : Z) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.

Definition KRDOG (Q : machine_state -> Prop) (last : Z) (X5 : deflate_state) (n2 : Z) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush rest0 lo r me X5 m' ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 last r y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (wz n2) y20 y28 y29 y30 y31)
                    F (wz Z_STO_RDO) fc None m' (seg_rom usegs)).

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
Hypothesis KR : KRDOG Q (sb_lastv X flush) (fst (st_copy X4 left len)) (snd (st_copy X4 left len)).

Lemma sto_copyG : KCOPYG L WS HS LB flush ai0 rest0 lo r F fc me Q X X4.
Proof using All.
  unfold KCOPYG. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & (j0 & FR) & STK & MU & WM & MI). sto_geo DR SZ. pose proof (conj j0 FR) as RW0. unfold sto_frame in FR. unfold Z_STO_COPY, stoRG.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_openG BEL'.
  pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  destruct (lgo_S _ _ _ _ LAY) as (_ & LSm & _). assert (AL : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  unfold KRDOG in KR.
  zstep. br_cases K.
  1:{
    assert (EL0 : left = 0) by (unfold left; lia).
    unfold st_copy in KR, RM5. replace (negb (left =? 0)) with false in KR, RM5 by (rewrite EL0; reflexivity). cbn [fst snd] in KR, RM5.
    unfold stoRG in KR. eapply KR. exact INV. }
  assert (NL0 : left <> 0) by (unfold left; lia).
  unfold st_copy in KR, RM5. replace (negb (left =? 0)) with true in KR, RM5 by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact NL0). cbn [fst snd] in KR, RM5.
  pose proof (RN1 NL0) as RN.
  assert (RN1' : 0 <= n1 <= len /\ n1 <= left) by (subst n1 left len; unfold lc_len; destruct (Z.ltb_spec (sb_len X) (ds_strstart X - ds_block_start X)); lia).

  zs. zs. join_x20G (wz n1) (symaddr (Symbols.Ubsan.s_deflate_stored + 0x240)%Z).
  { br_cases K2.
    - replace (wz n1) with (wz (sb_len X))
        by (f_equal; subst n1 left len; unfold lc_len; destruct (Z.ltb_spec (sb_len X) (ds_strstart X - ds_block_start X)); lia).
      apply evt_done. reflexivity.
    - zstep. replace (wz n1) with (wz (ds_strstart X - ds_block_start X))
        by (f_equal; subst n1 left len; unfold lc_len; destruct (Z.ltb_spec (sb_len X) (ds_strstart X - ds_block_start X)); lia).
      apply evt_done. reflexivity. }
  intros ms' ->.
  open_DSTG ST. open_A GA. open_zs ZS. open_winG Gwin.
  unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X4) (unbox _ RM)) as OL.
  rewrite E4bs in GA.
  zstep. zstep. br_cases K3.
  1:{ exfalso; lia. }
  zstep. zstep. br_cases K4.
  1:{ exfalso; exact (K4 AL). }
  zstep. zstep. zstep. zstep. zstep. rewrite ?Z.mod_small by lia.

  remember (length (cs_out_rev (ds_strm X4))) as k eqn:Ek.
  assert (KL : (k + Z.to_nat n1 <= length rest0)%nat).
  { pose proof (unbox _ RM5) as R5. unfold st_lcopy in R5. dsred in R5. rewrite cs_emit_out_len, arr_slice_length', <- Ek in R5. lia. }
  pose proof (u8arr_sub_bytes _ (dl_Aw L) _ (Z.to_nat (ds_block_start X)) (Z.to_nat n1) Gwin ltac:(rewrite av8_length; lia)) as SRC.
  rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia.
  assert (LSRC : length (map (Z_to_bv 8) (arr_slice (ds_window X4) (ds_block_start X) n1)) = Z.to_nat n1) by (rewrite length_map; apply arr_slice_length').
  destruct (u8arr_split3 _ (dl_NO L) _ k (Z.to_nat n1) DOUT ltac:(rewrite OL; lia)) as (O1 & O2 & O3). clear DOUT.
  assert (LO1 : length (firstn k (outv rest0 (ds_strm X4))) = k) by (rewrite length_firstn, OL; lia).
  assert (LO3 : length (skipn (k + Z.to_nat n1) (outv rest0 (ds_strm X4))) = (length rest0 - (k + Z.to_nat n1))%nat) by (rewrite length_skipn, OL; lia).
  unfold sto_WG, slow_WG in MU.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (munch_refl [(dl_NO L, dl_NO L + Z.of_nat (length rest0)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] mc) as MUf;
    pose proof (wmono_refl usegs mc) as WMf end.
  zstep. br_cases K5.
  1:{ exfalso; replace (0 <? dl_Aw L) with true in K5 by (symmetry; apply Z.ltb_lt; lia); replace (ds_block_start X + dl_Aw L <? 1) with false in K5 by (symmetry; apply Z.ltb_nlt; lia); cbn in K5; rewrite ?unsigned_lit in K5 by lia; lia. }
  zstep. zstep. zstep. zstep. zstep. br_cases K6.
  1:{ exfalso; replace (ds_block_start X + dl_Aw L <? dl_Aw L) with false in K6 by (symmetry; apply Z.ltb_nlt; lia); assert (LXA : Z.lxor (ds_block_start X) 9223372036854775808 = ds_block_start X + 9223372036854775808) by (apply lxor_sign_dsG; lia); replace (Z.lxor (ds_block_start X) 9223372036854775808 <? 9223372036854775808) with false in K6 by (rewrite LXA; symmetry; apply Z.ltb_nlt; lia); cbn in K6; rewrite ?unsigned_lit in K6 by lia; revert K6; vm_compute; intro H6; discriminate H6. }
  zstep. zstep. rewrite (Z.add_comm (ds_block_start X) (dl_Aw L)). zstep.
  call (memcpy_Z (dl_NO L + Z.of_nat k) (dl_Aw L + ds_block_start X) n1).
  1:{ exact SRC. }
  1:{ exact LSRC. }
  1:{ exact O2. }
  1:{ zsepG. }
  1:{ eassumption. }
  1:{ lia. }
  1:{ lia. }
  1:{ lia. }
  pose proof (u8arr_join3k _ (dl_NO L) _ _ _ k (Z.to_nat n1) LO1 O1 PC O3) as OUT.
  fold (zb8 (arr_slice (ds_window X4) (ds_block_start X) n1)) in OUT.
  rewrite <- (arr_slice_length' (ds_window X4) (ds_block_start X) n1) in OUT. rewrite Ek in OUT.
  rewrite <- outv_emit in OUT by (rewrite <- Ek, arr_slice_length'; exact KL).
  assert (OL' : length (outv rest0 (cs_emit (ds_strm X4) (arr_slice (ds_window X4) (ds_block_start X) n1))) = length rest0).
  { apply outv_length. rewrite cs_emit_out_len, arr_slice_length', <- Ek. lia. }
  clear O1 O3 PC POST SRC LSRC LO1 LO3.
  zstep. zstep. br_cases K7.
  1:{ exfalso; lia. }
  zstep. zstep. br_cases K8.
  1:{ exfalso; exact (K8 AL). }
  zstep. zstep. zstep. br_cases K9.
  1:{ exfalso; first [lia | let T := type of K9 in fail 0 "DBG" T]. }
  zstep. zstep. zstep. zstep. br_cases K10.
  1:{ exfalso; replace (0 <? dl_NO L + Z.of_nat k) with true in K10 by (symmetry; apply Z.ltb_lt; lia); replace (dl_NO L + Z.of_nat k + n1 <? 1) with false in K10 by (symmetry; apply Z.ltb_nlt; lia); revert K10; vm_compute; intro H10; discriminate H10. }
  do 12 zstep. br_cases K11.
  1:{ exfalso; rewrite (lxor_sign_dsG n1), (lxor_sign_dsG (ds_block_start X + n1)), (lxor_sign_dsG (ds_block_start X)) in K11 by lia.
      replace (n1 + 9223372036854775808 <? 9223372036854775808) with false in K11 by (symmetry; apply Z.ltb_nlt; lia).
      replace (ds_block_start X + n1 + 9223372036854775808 <? ds_block_start X + 9223372036854775808) with false in K11 by (symmetry; apply Z.ltb_nlt; lia).
      exact (K11 eq_refl). }
  zstep. zstep.
  tr_groupsG MUf WMf. unfold stoRG in KR. rewrite (Z_dkit.bv_swrap32_id (sb_len X - n1)) by (subst n1 left len; unfold lc_len in *; lia). eapply KR.
  unfold st_lcopy. rewrite E4bs.
  split; [split|].
  - eexists _, _, _, _. unfold zs_call_cells, zs_priv_cells. cbn [app]. unfold cs_emit. dsred.
    rewrite ?rev_append_rev, ?length_app, ?length_rev, ?arr_slice_length', <- ?Ek. close_cells ZS. rewrite (Z_dkit.sx32_wz (cs_avail_out (ds_strm X4))) by lia; rewrite unsigned_lit by lia; first [rewrite (Z_dkit.bv_swrap32_id (cs_avail_out (ds_strm X4) - n1)) by (pose proof (RN1 NL0); pose proof RN1'; pose proof RAO4; subst n1 left len; unfold lc_len in *; lia) | rewrite (Z_dkit.bv_swrap32_id (cs_avail_out (ds_strm X4) - lc_len left len)) by (pose proof (RN1 NL0); pose proof RN1'; pose proof RAO4; subst n1 left len; unfold lc_len in *; lia) | (let T := match goal with |- ?G => G end in fail 0 "DBG" T)]; reflexivity.
  - constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | unfold dwinG; dsred; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY | exact GEO].
  - split; [first [exact SZ | exact SZc | (unfold dszG in *; dsred; repeat split; lia)]|]. split; [unfold dout; dsred; exact OUT|].
    split; [constructor; dsred; rewrite cs_emit_out_len, arr_slice_length', <- Ek; exact KL|].
    split; [eapply rw_cells_transport; [exact RW0|exact MUf|exact WMf|cbn [disjoint_from]; assert (SZb : Z.of_nat (cells_size (sto_frame flush r)) = 112) by (unfold sto_frame; reflexivity); rewrite SZb; slia]|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
Qed.
End COPY.
