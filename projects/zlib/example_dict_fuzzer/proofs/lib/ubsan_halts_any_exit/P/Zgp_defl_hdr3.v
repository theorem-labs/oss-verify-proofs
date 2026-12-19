(* reloc-zl14c c2ad5e0c3a20883adbd0eed9fefa8213 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Adler Require ShortSourceUbsan.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.P Require Import Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.P Require Import Zp_defl_kit Zp_defl_arms Zp_defl_put4 Zp_flushpend.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition hflags3 (X : deflate_state) : Z :=
  if (2 <=? ds_strategy X) || (ds_level X <? 2) then 0 else if ds_level X <? 6 then 1 else if ds_level X =? 6 then 2 else 3.
Definition hb0 (f : Z) : Z := if f =? 0 then 1 else if f =? 1 then 94 else if f =? 2 then 156 else 218.
Definition hb1 (f : Z) : Z := if f =? 0 then 63 else if f =? 1 then 125 else if f =? 2 then 187 else 249.

Lemma hflags3_range : forall X, hflags3 X = 0 \/ hflags3 X = 1 \/ hflags3 X = 2 \/ hflags3 X = 3.
Proof. intros X. unfold hflags3. destruct (_ || _); [tauto|]. destruct (_ <? 6); [tauto|]. destruct (_ =? 6); tauto. Qed.

Lemma wbits_cases : forall w, 9 <= w <= 15 -> w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15.
Proof. intros w H. lia. Qed.

Ltac enum_wf WB HF :=
  let HF' := fresh "HF" in pose proof HF as HF';
  let E := fresh "Ewb" in let G := fresh "Ehf" in
  destruct (wbits_cases _ WB) as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite ?E;
  try apply Z_to_bv_eqm;
  destruct HF' as [G|[G|[G|G]]]; rewrite ?G; vm_compute; first [reflexivity | (split; [discriminate | reflexivity])].

Definition zh_hdr (wb f d : Z) : Z :=
  let h := Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (wb - 8) 4) 8) (Z.shiftl f 6) in
  if d =? 0 then h else Z.lor h PRESET_DICT.
Definition zh_full (wb f d : Z) : Z := zh_hdr wb f d + (31 - zh_hdr wb f d mod 31).
Definition zh_d (X : deflate_state) : Z := if ds_strstart X =? 0 then 0 else 1.

Lemma zhdr_eqp3 : forall s, 0 <= ds_strategy s <= 4 ->
  zhdr_st s =
  (let hf := zh_full (ds_w_bits s) (hflags3 s) (zh_d s) in
   let s2 := put_byte (put_byte s (Z.shiftr hf 8)) (Z.land hf 255) in
   let s3 := if ds_strstart s =? 0 then s2 else put_adler s2 in
   set_status (set_strm s3 (cset_adler (ds_strm s3) adler32_init)) BUSY_STATE).
Proof.
  intros s SG. unfold zhdr_st, zh_full, zh_hdr, zh_d. unfold Z_HUFFMAN_ONLY.
  replace (if (2 <=? ds_strategy s) || (ds_level s <? 2) then 0 else if ds_level s <? 6 then 1 else if ds_level s =? 6 then 2 else 3) with (hflags3 s) by reflexivity.
  cbv zeta. change (ds_strstart (putShortMSB s ?h)) with (ds_strstart s).
  destruct (ds_strstart s =? 0); cbn [negb Z.eqb]; cbv beta iota; unfold put_adler, putShortMSB; reflexivity.
Qed.

Section HDRG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.

Lemma defl_hdrg3 : forall (Q : machine_state -> Prop) (X : deflate_state),
  ds_wrap X = 1 -> 9 <= ds_w_bits X <= 15 -> 1 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  0 <= ds_strstart X < 2^31 -> 0 <= ds_pending X -> ds_pending X + 6 <= dl_lb L * 4 -> ds_lit_bufsize X = dl_lb L ->
  0 <= cs_adler (ds_strm X) < 2^64 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  fp_ok (zhdr_st X) -> ds_status (flush_pending (zhdr_st X)) = 113 -> 0 <= ds_pending (flush_pending (zhdr_st X)) < 2^64 ->
  Box (length (cs_out_rev (ds_strm (flush_pending (zhdr_st X)))) <= length rest0)%nat ->
  (ds_pending (flush_pending (zhdr_st X)) <> 0 -> DKL L flush rest0 lo r F fc me Q (flush_pending (zhdr_st X))) ->
  (ds_pending (flush_pending (zhdr_st X)) = 0 -> DK L flush rest0 lo r F fc me Q 0x17ca8 (flush_pending (zhdr_st X))) ->
  DKH L flush rest0 lo r F fc me Q X.
Proof.
  intros Q X WR WB LV SG RSS RP0 RP6 LBS RAD RAO FPOK STF RPF ROOMF KL K90.
  unfold DKH. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof (zhdr_eqp3 X SG) as EH. cbv zeta in EH.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_zs ZS. open_A GA. open_pend Gpend. pose proof (ln_pend _ _ LENS) as Lpend.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + dl_lb L * 4)] m') as MUf. pose proof (wmono_refl psegs m') as WMf.
  assert (RW : - 2^31 <= ds_wrap X < 2^31) by lia. assert (RWB : - 2^31 <= ds_w_bits X < 2^31) by lia.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.

  assert (C_D74 : forall (s3 : deflate_state) (z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31 : word) (mm : mem),
    zhdr_st X = set_status (set_strm s3 (cset_adler (ds_strm s3) adler32_init)) BUSY_STATE ->
    ds_lit_bufsize s3 = dl_lb L -> ds_strm s3 = ds_strm X ->
    DINV L rest0 lo r me s3 mm ->
    evt psegs Q (MS (deflR L flush r z1 z5 z6 z7 (wz (dl_S L)) z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31)
                    F (wz 0x172dc) fc None mm (seg_rom psegs))).
  { clear GA Gpend ZS FR STK MU WM MUf WMf DOUT ROOM GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS Lpend.
    intros s3 z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31 mm EH3 LBS3 ES3 (DR3 & DOUT3 & ROOM3 & FR3 & STK3 & MU3 & WM3 & MI3).
    destruct DR3 as [ZS3 ST3]. destruct ST3 as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS3 LAY3].
    open_zs ZS3. open_A GA.
    unfold deflR. unfold defl_frame in FR3. unfold defl_W in MU3.
    pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] mm) as MUf. pose proof (wmono_refl psegs mm) as WMf.
    do 5 zs.
    call (ShortSourceUbsan.adler32_null_spec).
    1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ eassumption. }
    do 5 zs.
    name_mem mC. tr_groups MUf WMf.
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    assert (DRH : DREP mC L (zhdr_st X)).
    { rewrite EH3. split.
      - dsred. do 4 eexists. unfold zs_call_cells, zs_priv_cells, adler32_init. cbn [app]. dsred. close_cells ZS3.
      - constructor; [do 5 eexists; unfold dsA_cells, BUSY_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS3 | exact LAY3]. }
    assert (DOH : dout mC L rest0 (ds_strm (zhdr_st X))).
    { rewrite EH3. dsred. apply (dout_munch _ mm mC L rest0 _ DOUT3 ROOM3 MUf WMf); cbn [disjoint_from]; slia. }
    clear ZS3 GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
    call (flush_pending_spec HTFB L (zhdr_st X) rest0 (zlength inp) lo).
    1:{ exact DRH. } 1:{ exact DOH. } 1:{ eassumption. } 1:{ rewrite ESP. exact STK3. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. unfold dlay_below. lia. }
    1:{ exact IO. } 1:{ exact FPOK. } 1:{ rewrite EH3. dsred. rewrite LBS3. reflexivity. } 1:{ rewrite EH3. dsred. rewrite ES3. exact RAO. }
    1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
    name_mem mD.
    lazymatch goal with H : stk psegs mD _ _ |- _ => rename H into STKF end. rewrite ESP in STKF.
    lazymatch goal with H : DREP mD L _ |- _ => rename H into DRF end.
    lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
    assert (DIF : DINV L rest0 lo r me (flush_pending (zhdr_st X)) mD).
    { split; [exact DRF|]. split; [exact DOF|]. split; [exact ROOMF|]. split; [exact FR3|]. split; [exact STKF|]. split; [exact MU3|]. split; [exact WM3| eassumption]. }
    destruct DRF as [_ STF']. destruct STF' as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
    assert (RSTF : - 2^31 <= ds_status (flush_pending (zhdr_st X)) < 2^31) by lia.
    zs. zstep. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
    - unfold DKL, deflR in KL. eapply (KL ltac:(lia)). exact DIF.
    - zs. rewrite STF. zs. zs.
      zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs. zstep. closed_br. zs.
      unfold DK, deflR in K90. eapply (K90 ltac:(lia)). exact DIF. }

  unfold zh_d in EH.
  assert (JN : forall (v14 : word),
    evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz (ds_w_bits X ≪ 12 + 18446744073709520896)) (wz (ds_pending X)) (wz (64 * hflags3 X)) v14 (wz 1) y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                    F (wz 0x171e0) fc None m' (seg_rom psegs))).
  { intros v14. unfold deflR.
    pose proof (hflags3_range X) as HF.
    replace (wz (ds_w_bits X ≪ 12 + 18446744073709520896)) with (wz (256 * (16 * ds_w_bits X - 120))) by (enum_wf WB HF).
    destruct (Z.eq_dec (ds_strstart X) 0) as [SS0|SSN].
    - replace (ds_strstart X =? 0) with true in EH by (symmetry; apply Z.eqb_eq; exact SS0).
      do 5 zs.
      rewrite SS0. do 6 zs. change (Z.b2z (0 <? 0)) with 0. zs.
      pb_store Gpend (ds_pending_buf X) (dl_lb L * 4) (dl_Ab L) (ds_pending X) (wrap8 (Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 0) 8)) ltac:(enum_wf WB HF).
      zs.

      replace (wz (Z.lor (Z.lor (64 * hflags3 X) (256 * (16 * ds_w_bits X - 120))) 0)) with (wz (zh_hdr (ds_w_bits X) (hflags3 X) 0)) by (enum_wf WB HF).
      remember (zh_hdr (ds_w_bits X) (hflags3 X) 0) as hv eqn:Ehv.
      assert (Rhv : 0 <= hv < 65536) by (subst hv; enum_wf WB HF).
      do 6 zs.
      remember (Z.shiftr (Z.modulo (Z.shiftr (Z.mul (Z.modulo (Z.shiftl hv 32) 18446744073709551616) 595056264183021568) 64) 18446744073709551616) 32) as tq eqn:Etq.
      assert (Rtq : 0 <= tq < 65536) by (subst tq hv; enum_wf WB HF).
      do 6 zs.
      remember (Z.shiftr (Z.modulo (Z.add (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.modulo (Z.sub hv tq) 18446744073709551616)) 1)) tq) 18446744073709551616) 4) as qq eqn:Eqq.
      assert (Rqq : 0 <= qq < 65536) by (subst qq tq hv; enum_wf WB HF).
      do 5 zs.
      replace (wz (Z.lxor (Z.lor (Z.modulo (bv_swrap 32 (Z.sub (Z.add hv qq) (Z.modulo (Z.shiftl qq 5) 18446744073709551616))) 18446744073709551616) hv) 31)) with (wz (zh_full (ds_w_bits X) (hflags3 X) 0)) by (subst qq tq hv; enum_wf WB HF).
      pb_store Gpend (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 0) 8))) (dl_lb L * 4) (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land (zh_full (ds_w_bits X) (hflags3 X) 0) 255)) ltac:(enum_wf WB HF).
      clear Rqq Eqq Rtq Etq Rhv Ehv.
      zs. rewrite SS0. zstep. closed_br.
      name_mem mB. tr_groups MUf WMf.
      eapply (C_D74 (put_byte (put_byte X (Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 0) 8)) (Z.land (zh_full (ds_w_bits X) (hflags3 X) 0) 255))); [exact EH| exact LBS| reflexivity|].
      split; [split; [ unfold put_byte; dsred; do 4 eexists; exact ZS
                     | unfold put_byte;
                       constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                                    | exact Gwin| exact Gprev| exact Ghead| unfold dpend; dsred; exact Gpend| close_lens_set LENS | exact LAY1] ]
             | split; [unfold put_byte; dsred; apply (dout_munch _ m' mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|];
               split; [unfold put_byte; dsred; exact ROOM|];
               split; [exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| eassumption] ].
    - replace (ds_strstart X =? 0) with false in EH by (symmetry; apply Z.eqb_neq; exact SSN).
      do 5 zs.
      do 6 zs. replace (0 <? ds_strstart X) with true by (symmetry; apply Z.ltb_lt; lia). change (Z.b2z true) with 1. zs.
      pb_store Gpend (ds_pending_buf X) (dl_lb L * 4) (dl_Ab L) (ds_pending X) (wrap8 (Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 1) 8)) ltac:(enum_wf WB HF).
      zs.

      replace (wz (Z.lor (Z.lor (64 * hflags3 X) (256 * (16 * ds_w_bits X - 120))) 32)) with (wz (zh_hdr (ds_w_bits X) (hflags3 X) 1)) by (enum_wf WB HF).
      remember (zh_hdr (ds_w_bits X) (hflags3 X) 1) as hv eqn:Ehv.
      assert (Rhv : 0 <= hv < 65536) by (subst hv; enum_wf WB HF).
      do 6 zs.
      remember (Z.shiftr (Z.modulo (Z.shiftr (Z.mul (Z.modulo (Z.shiftl hv 32) 18446744073709551616) 595056264183021568) 64) 18446744073709551616) 32) as tq eqn:Etq.
      assert (Rtq : 0 <= tq < 65536) by (subst tq hv; enum_wf WB HF).
      do 6 zs.
      remember (Z.shiftr (Z.modulo (Z.add (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.modulo (Z.sub hv tq) 18446744073709551616)) 1)) tq) 18446744073709551616) 4) as qq eqn:Eqq.
      assert (Rqq : 0 <= qq < 65536) by (subst qq tq hv; enum_wf WB HF).
      do 5 zs.
      replace (wz (Z.lxor (Z.lor (Z.modulo (bv_swrap 32 (Z.sub (Z.add hv qq) (Z.modulo (Z.shiftl qq 5) 18446744073709551616))) 18446744073709551616) hv) 31)) with (wz (zh_full (ds_w_bits X) (hflags3 X) 1)) by (subst qq tq hv; enum_wf WB HF).
      pb_store Gpend (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 1) 8))) (dl_lb L * 4) (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land (zh_full (ds_w_bits X) (hflags3 X) 1) 255)) ltac:(enum_wf WB HF).
      clear Rqq Eqq Rtq Etq Rhv Ehv.
      zs. zstep. if_cases KDI; zify_cond KDI; rewrite ?unsigned_lit in KDI by lia; [exfalso; lia|]. clear KDI.
      zs.
      name_mem mB. tr_groups MUf WMf.
      eapply (defl_put4 L flush inp rest0 lo r F fc me CTX Q (put_byte (put_byte X (Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 1) 8)) (Z.land (zh_full (ds_w_bits X) (hflags3 X) 1) 255)) 0x1726c); [left; reflexivity| | | | |];
        [ split; [split; [ unfold put_byte; dsred; do 4 eexists; exact ZS
                         | unfold put_byte;
                           constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                                        | exact Gwin| exact Gprev| exact Ghead| unfold dpend; dsred; exact Gpend| close_lens_set LENS | exact LAY1] ]
                 | split; [unfold put_byte; dsred; apply (dout_munch _ m' mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|];
                   split; [unfold put_byte; dsred; exact ROOM|];
                   split; [exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| eassumption] ]
        | unfold put_byte; dsred; lia
        | unfold put_byte; dsred; lia
        | unfold put_byte; dsred; exact RAD
        | intros z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31 mm DI4;
          eapply (C_D74 (put_adler (put_byte (put_byte X (Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 1) 8)) (Z.land (zh_full (ds_w_bits X) (hflags3 X) 1) 255)))); [exact EH| unfold put_adler, putShortMSB, put_byte; dsred; exact LBS| reflexivity| exact DI4] ]. }

  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia; [exfalso; lia|]. clear K1.
  zs. zs. zs. zs. zs. zs. zs. zstep. if_cases KSG; zify_cond KSG; rewrite ?signed_wz in KSG by lia.
  {
    zs.
    match goal with |- evt _ _ (MS (TNode (TNode _ _ (TNode _ _ (TNode _ (Some (wz ?c)) _))) None _) _ _ _ _ _ _) =>
      replace (wz c) with (wz (64 * hflags3 X))
        by (f_equal; unfold hflags3; destruct (Z.leb_spec 2 (ds_strategy X)); [cbn [orb]; lia| lia])
    end.
    apply JN. }
  zs. zs. zstep. if_cases KL2; zify_cond KL2; rewrite ?signed_wz in KL2 by lia.
  1: zs; zstep; if_cases KL6; zify_cond KL6; rewrite ?unsigned_lit in KL6 by lia.
  1: zstep; if_cases KE6; zify_cond KE6; rewrite ?unsigned_lit in KE6 by lia.

  1: zs; zs; zs. 2: zs; zs; zs; zs. 3: zs; zs. 4: zs.
  all: match goal with |- evt _ _ (MS (TNode (TNode _ _ (TNode _ _ (TNode _ (Some (wz ?c)) _))) None _) _ _ _ _ _ _) =>
         replace (wz c) with (wz (64 * hflags3 X))
           by (f_equal; unfold hflags3; destruct (Z.leb_spec 2 (ds_strategy X)); [lia|]; cbn [orb];
               destruct (Z.ltb_spec (ds_level X) 2); [lia|]; destruct (Z.ltb_spec (ds_level X) 6); [lia|]; destruct (Z.eqb_spec (ds_level X) 6); lia)
       end.
  all: apply JN.
Qed.
End HDRG.
