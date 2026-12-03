(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* w5u-carry (       ): U/Zg_slow_fbD.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_flushpend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_ukit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_fbA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe DeflateOverlay
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 RefDeflSafeLF RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_slow_fbD: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section SITE.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HTFBLK : tr_flush_block_stmtE.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFL : 0 <= flush <= 5.

Lemma slow_fbD : forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m : mem),
  SINV L flush rest0 lo r fj me X m ->
  flush_ok X 0 -> fb_entry X 0 -> ds_lit_bufsize X = 16384 -> ds_w_size X = 32768 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  SK L flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x8fc)%Z) (flush_block_only X 0) ->
  evt usegs Q (MS (slowR L flush r x1 x5 x6 x7 (wz (ds_strstart X)) x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x824)%Z)) fc None m (seg_rom usegs)).
Proof using HTFB HTFBLK CTX inp.
  intros until m. intros (DR & DOUT & _ & FR & STK & MU & WM & MI) FOK FBE LBS WSX RAO ROOM HK.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  apply box in SP16.
  assert (OL0 : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (pose proof (fbo_out_mono X 0); lia).
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL. clear OL0.
  apply box in ROOM.
  destruct (fbo_buf_ok X 0 FOK WSX) as (BOK & ELEN & EBP & EBN).
  destruct (flush_ok_fbo X 0 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DST ST. open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold slowR. unfold slow_frame in FR. unfold slow_W in MU.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  zs. zs.
  if_cases KB; zify_cond KB.
    - assert (NEG : ds_block_start X < 0) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      repeat (match goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => fail 1 | _ => zs end).
      assert (A0 : (9223372036854775808 <? Z.lxor (ds_block_start X mod 18446744073709551616) 9223372036854775808) = false).
      { change 9223372036854775808 with (2^63). rewrite zb_lxor_sign by lia. apply Z.ltb_ge. lia. }
      assert (B0 : (Z.lxor ((ds_strstart X - ds_block_start X mod 18446744073709551616) mod 18446744073709551616) 9223372036854775808 <? Z.lxor (ds_strstart X) 9223372036854775808) = false).
      { change 9223372036854775808 with (2^63). rewrite zb_lxor_sign, zb_lxor_sign by lia. apply Z.ltb_ge. lia. }
      rewrite A0, B0.
      replace (negb (bv_eqb (wz (Z.b2z false)) (wz (Z.b2z false)))) with false by reflexivity.
      do 1 zs. rewrite ?Z.mod_small by lia.
      replace (wz 0) with (wz (match fb_buf X with Some off => dl_Aw L + off | None => 0 end)) at 1 by (rewrite (EBN NEG); reflexivity).
      try (replace (wz (ds_strstart X - ds_block_start X mod 18446744073709551616)) with (wz (fb_len X))
        by (apply Z_to_bv_eqm; rewrite ELEN; Z.div_mod_to_equations; lia)).
      zs. zs.
      assert (RL : relro_clean m) by (apply (slow_relro L inp rest0 lo r me CTX); exact MU).
      assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
      unfold dout in DOUT.
      call (HTFBLK L X (fb_buf X) (fb_len X) 0 lo).
      1:{ exact DR0. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
      1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
      1:{ unfold dlay_below. lia. }
      1:{ exact BI. } 1:{ exact FBS. } 1:{ exact FBE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
      1:{ first [reflexivity | (f_equal; unfold fb_len; rewrite wrap64_id by lia; reflexivity) | (f_equal; unfold fb_len; rewrite wrap64_id by lia; lia)]. } 1:{ first [reflexivity | (f_equal; unfold fb_len; rewrite wrap64_id by lia; reflexivity) | (f_equal; unfold fb_len; rewrite wrap64_id by lia; lia)]. } 1:{ first [reflexivity | (f_equal; unfold fb_len; rewrite wrap64_id by lia; reflexivity) | (f_equal; unfold fb_len; rewrite wrap64_id by lia; lia)]. } 1:{ first [reflexivity | (f_equal; unfold fb_len; rewrite wrap64_id by lia; reflexivity) | (f_equal; unfold fb_len; rewrite wrap64_id by lia; lia)]. }
      name_mem mA. rewrite ESP in PC.
      change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in POST.
      destruct (tfb_keep X 0) as (E1 & _ & EO & EAO).
      remember (fbo1 X 0) as X1 eqn:EX1.
      assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
      assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
      assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
      clear DOUT OL.
      destruct POST as [ZS ST]. open_zs ZS.
      destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1]. open_A GA.
      pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
      do 4 zs. name_mem mB.
      tr_groups MUf WMf.
      remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
      assert (FX2 : X2 = fbo2 X 0) by (rewrite EX2, EX1; reflexivity).
      assert (ST2 : DST mB L X2).
      { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS1 | exact LAY1]. }
      destruct (fbo2_facts X 0 FOK LBS RAO) as (FF1 & FF2 & FF3 & FF4 & FF5 & FF6).
      rewrite <- FX2 in FF1, FF2, FF3.
      clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
      call (flush_pending_spec HTFB L X2 rest0 (zlength inp) lo).
      1:{ unfold DREP. split; [ rewrite EX2; unfold dzs; eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; close_cells ZS | exact ST2]. }
      1:{ rewrite EX2. unfold dout. exact DOUT1. }
      1:{ eassumption. }
      1:{ rewrite ESP. eassumption. }
      1:{ rewrite ESP. unfold Z_SLOW_STACK in LOsp. lia. }
      1:{ rewrite ESP. unfold dlay_below. lia. }
      1:{ exact IO. }
      1:{ exact FF1. }
      1:{ exact FF2. }
      1:{ exact FF3. }
      1:{ pose proof (unbox _ ROOM) as R0. rewrite fbo_fp, <- FX2 in R0. exact R0. }
      1:{ reflexivity. }
      eapply HK.
      unfold SINV.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      1:{ rewrite fbo_fp, <- FX2. exact PC0. }
      1:{ rewrite fbo_fp, <- FX2. exact POST. }
      1:{ apply box. exact (unbox _ ROOM). }
      1:{ exact FR. }
      1:{ rewrite ESP in PC. exact PC. }
      1:{ exact MU. }
      1:{ exact WM. }
      exact MI.
    - assert (POS : 0 <= ds_block_start X) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      repeat (match goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => fail 1 | _ => zs end).
      assert (BLF : bv_ltu (wz (dl_Aw L + Z.land (ds_block_start X) 4294967295)) (wz (dl_Aw L)) = false)
        by (assert (DW : 0 <= dl_Aw L < 2^62) by lia; assert (LA : 0 <= Z.land (ds_block_start X) 4294967295 < 2^32) by (replace 4294967295 with (Z.ones 32) by reflexivity; rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound (ds_block_start X) (2^32) ltac:(lia)); lia); unfold bv_ltu; rewrite !unsigned_lit_wrap; rewrite !Z.mod_small by lia; apply Z.ltb_ge; lia).
      rewrite BLF.
      do 1 zs.
      repeat (match goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => fail 1 | _ => zs end).
      assert (DW : 0 < dl_Aw L < 2^62) by lia.
      assert (LA : 0 <= Z.land (ds_block_start X) 4294967295 < 2^32) by (replace 4294967295 with (Z.ones 32) by reflexivity; rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound (ds_block_start X) (2^32) ltac:(lia)); lia).
      replace (0 <? dl_Aw L) with true by (symmetry; apply Z.ltb_lt; lia).
      replace ((dl_Aw L + Z.land (ds_block_start X) 4294967295) mod 18446744073709551616 <? 1) with false
        by (symmetry; apply Z.ltb_ge; rewrite Z.mod_small by lia; lia).
      replace (bv_eqb (wz (Z.lxor (Z.b2z true) (Z.b2z false))) (wz 0)) with false by reflexivity.
      do 1 zs.
      repeat (match goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => fail 1 | _ => zs end).
      assert (SB : 0 <= ds_block_start X < 2^63) by lia.
      assert (SS : 0 <= ds_strstart X - ds_block_start X < 2^63) by lia.
      assert (SS2 : 0 <= ds_strstart X < 2^63) by lia.
      assert (EQ : (9223372036854775808 <? Z.lxor (ds_block_start X) 9223372036854775808) = (Z.lxor (ds_strstart X - ds_block_start X) 9223372036854775808 <? Z.lxor (ds_strstart X) 9223372036854775808)).
      { change 9223372036854775808 with (2^63). rewrite (zb_lxor_pow2_small (ds_block_start X) 63) by lia. rewrite (zb_lxor_pow2_small (ds_strstart X - ds_block_start X) 63) by lia. rewrite (zb_lxor_pow2_small (ds_strstart X) 63) by lia. destruct (2^63 <? ds_block_start X + 2^63) eqn:E1; destruct (ds_strstart X - ds_block_start X + 2^63 <? ds_strstart X + 2^63) eqn:E2; try reflexivity; exfalso; first [apply Z.ltb_lt in E1 | apply Z.ltb_ge in E1]; first [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2]; lia. }
      rewrite EQ.
      replace (bv_eqb (wz (Z.b2z (Z.lxor (ds_strstart X - ds_block_start X) 9223372036854775808 <? Z.lxor (ds_strstart X) 9223372036854775808))) (wz (Z.b2z (Z.lxor (ds_strstart X - ds_block_start X) 9223372036854775808 <? Z.lxor (ds_strstart X) 9223372036854775808)))) with true by (unfold bv_eqb; symmetry; apply Z.eqb_refl).
      do 1 zs.
      replace (wz (dl_Aw L + Z.land (ds_block_start X) 4294967295)) with (wz (match fb_buf X with Some off => dl_Aw L + off | None => 0 end)) at 1 by (rewrite (EBP POS); fold (wrap32 (ds_block_start X)); rewrite wrap32_id by lia; reflexivity).
      try (replace (wz (ds_strstart X - ds_block_start X mod 18446744073709551616)) with (wz (fb_len X))
        by (apply Z_to_bv_eqm; rewrite ELEN; Z.div_mod_to_equations; lia)).
      zs. zs.
      assert (RL : relro_clean m) by (apply (slow_relro L inp rest0 lo r me CTX); exact MU).
      assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
      unfold dout in DOUT.
      call (HTFBLK L X (fb_buf X) (fb_len X) 0 lo).
      1:{ exact DR0. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
      1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
      1:{ unfold dlay_below. lia. }
      1:{ exact BI. } 1:{ exact FBS. } 1:{ exact FBE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
      1:{ first [reflexivity | (f_equal; unfold fb_len; rewrite wrap64_id by lia; reflexivity) | (f_equal; unfold fb_len; rewrite wrap64_id by lia; lia)]. } 1:{ first [reflexivity | (f_equal; unfold fb_len; rewrite wrap64_id by lia; reflexivity) | (f_equal; unfold fb_len; rewrite wrap64_id by lia; lia)]. } 1:{ first [reflexivity | (f_equal; unfold fb_len; rewrite wrap64_id by lia; reflexivity) | (f_equal; unfold fb_len; rewrite wrap64_id by lia; lia)]. } 1:{ first [reflexivity | (f_equal; unfold fb_len; rewrite wrap64_id by lia; reflexivity) | (f_equal; unfold fb_len; rewrite wrap64_id by lia; lia)]. }
      name_mem mA. rewrite ESP in PC.
      change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in POST.
      destruct (tfb_keep X 0) as (E1 & _ & EO & EAO).
      remember (fbo1 X 0) as X1 eqn:EX1.
      assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
      assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
      assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
      clear DOUT OL.
      destruct POST as [ZS ST]. open_zs ZS.
      destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1]. open_A GA.
      pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
      do 4 zs. name_mem mB.
      tr_groups MUf WMf.
      remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
      assert (FX2 : X2 = fbo2 X 0) by (rewrite EX2, EX1; reflexivity).
      assert (ST2 : DST mB L X2).
      { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS1 | exact LAY1]. }
      destruct (fbo2_facts X 0 FOK LBS RAO) as (FF1 & FF2 & FF3 & FF4 & FF5 & FF6).
      rewrite <- FX2 in FF1, FF2, FF3.
      clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
      call (flush_pending_spec HTFB L X2 rest0 (zlength inp) lo).
      1:{ unfold DREP. split; [ rewrite EX2; unfold dzs; eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; close_cells ZS | exact ST2]. }
      1:{ rewrite EX2. unfold dout. exact DOUT1. }
      1:{ eassumption. }
      1:{ rewrite ESP. eassumption. }
      1:{ rewrite ESP. unfold Z_SLOW_STACK in LOsp. lia. }
      1:{ rewrite ESP. unfold dlay_below. lia. }
      1:{ exact IO. }
      1:{ exact FF1. }
      1:{ exact FF2. }
      1:{ exact FF3. }
      1:{ pose proof (unbox _ ROOM) as R0. rewrite fbo_fp, <- FX2 in R0. exact R0. }
      1:{ reflexivity. }
      eapply HK.
      unfold SINV.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      1:{ rewrite fbo_fp, <- FX2. exact PC0. }
      1:{ rewrite fbo_fp, <- FX2. exact POST. }
      1:{ apply box. exact (unbox _ ROOM). }
      1:{ exact FR. }
      1:{ rewrite ESP in PC. exact PC. }
      1:{ exact MU. }
      1:{ exact WM. }
      exact MI.
Qed.
End SITE.
