(** * W5V.U.Z_slow_fbCG — U G copy of                    at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                    md5                                  *)
(* w5u-carry (       ): U/Z_slow_fbC.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_flushpendG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_fbAG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceGE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe DeflateOverlay
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 RefDeflSafeLF RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Z_slow_fbC: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section SITE.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFBLK : tr_flush_block_stmtEG.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH.

Lemma mi_munch_winG : forall (m m' : mem) (A n : Z), mem_inv usegs m -> wr_at usegs m A n -> munch [(A, A + n)] m m' -> wmono usegs m m' -> mem_inv usegs m'.
Proof.
  intros m m' A n MI WR MU WM. apply mem_inv_intro.
  - intros a Hs. eapply mem_inv_seg_below; [exact MI | exact Hs].
  - intros a b Hb.
    destruct (Z.lt_ge_cases (bv_unsigned a) A) as [Hl|Hl].
    + assert (OUT : outside [(A, A + n)] (bv_unsigned a)) by (cbn [outside]; split; [intro; lia | exact I]).
      rewrite (MU a OUT) in Hb.
      split; [eapply mem_inv_ro; [exact MI | exact Hb] | eapply mem_inv_ov_below; [exact MI | exact Hb]].
    + destruct (Z.lt_ge_cases (bv_unsigned a) (A + n)) as [Hh|Hh].
      * assert (Hn : (0 < n)%Z) by lia.
        assert (UT : (bv_unsigned a < UTOP)%Z).
        { assert (BB : (A + n <= UTOP)%Z) by (eapply wr_at_below; [exact MI | exact WR | exact Hn]). lia. }
        assert (WV : wview usegs m a <> None).
        { destruct WR as (Ha & Hl' & H). specialize (H (bv_unsigned a - A) ltac:(lia)).
          replace (A + (bv_unsigned a - A)) with (bv_unsigned a) in H by lia. rewrite <- (Z_to_bv_bv_unsigned a) at 1. exact H. }
        split; [| exact UT].
        destruct (m a) as [c|] eqn:Ea.
        -- eapply mem_inv_ro; [exact MI | exact Ea].
        -- eapply wview_not_ro; [exact WV | exact Ea].
      * assert (OUT : outside [(A, A + n)] (bv_unsigned a)) by (cbn [outside]; split; [intro; lia | exact I]).
        rewrite (MU a OUT) in Hb.
        split; [eapply mem_inv_ro; [exact MI | exact Hb] | eapply mem_inv_ov_below; [exact MI | exact Hb]].
Qed.
Lemma slow_fbCG : forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r fj me X m ->
  flush_ok X 1 -> fb_entry X 1 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 1))) <= length rest0)%nat ->
  SKG L WS HS LB flush rest0 lo r fj F fc me Q (symaddr (Symbols.Ubsan.s_deflate_slow + 0x894)%Z) (flush_block_only X 1) ->
  evt usegs Q (MS (slowR L flush r x1 x5 x6 x7 (wz (ds_strstart X)) x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x7dc)%Z)) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros (DR & SZ & DOUT & OLB & FR & STK & MU & WM & MI) FOK FE RAO ROOM HK. pose proof SZ as (WSX & HSX0 & LBS).
  unfold dout in DOUT.
  pose proof (outv_length rest0 (ds_strm X) (unbox _ OLB)) as OLX.
  pose proof (fbo2_factsG X 1 FOK RAO) as F2. destruct F2 as (FPK & LIT & AVL & SF2 & _ & OR2).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DSTG ST. pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  destruct (fbo_buf_okG X 1 WS FOK WSX ltac:(first [lia | (match goal with H : DREPG _ _ _ |- _ => pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 H))); lia end) | (match goal with H : geoG _ |- _ => pose proof (geoG_ranges _ H); lia end)])) as (BOK & ELEN & EBP & EBN).
  destruct (flush_ok_fboG X 1 LB FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
  assert (RL : relro_clean m) by (apply (slow_relroG L WS HS LB inp rest0 lo r me CTX); exact MU).
  do 2 zs.
  if_cases KB; zify_cond KB.
  - (* block_start < 0 : buf = NULL, path 1a5e0 *)
    assert (NEG : ds_block_start X < 0) by (rewrite ?unsigned_lit_wrap in KB; apply Z.leb_le in KB; lia).
    do 5 zs.
    if_cases K1.
    + exfalso. lazymatch goal with [ H : ?T |- _ ] => match T with context [Z.lxor] => zify_cond H; change 9223372036854775808 with (2^63) in H; rewrite ?zb_lxor_sign in H by lia; apply H end end.
      assert (E1 : (2 ^ 63 <? (ds_block_start X mod 18446744073709551616 + 2 ^ 63) mod 2 ^ 64) = false) by (apply Z.ltb_nlt; lia).
      assert (E2 : (((ds_strstart X - ds_block_start X mod 18446744073709551616) mod 18446744073709551616 + 2 ^ 63) mod 2 ^ 64 <? (ds_strstart X + 2 ^ 63) mod 2 ^ 64) = false) by (apply Z.ltb_nlt; lia).
      rewrite E1, E2. reflexivity.
    + do 3 zs.
      call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 1 lo).
      1:{ exact DR0. } 1:{ exact SZ. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_TRFB_STACK. lia. }
      1:{ rewrite ESP. lia. }
      1:{ rewrite ESP. unfold dlay_belowG in *. lia. }
      1:{ first [exact BI | (rewrite (Z.mul_comm 4 LB); exact BI) | (rewrite <- LBS, Z.mul_comm; exact BI) | (rewrite <- LBS; exact BI) | (rewrite (Z.mul_comm 4 LB), <- LBS; exact BI)]. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. }
      1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
      1:{ reflexivity. }
      1:{ rewrite (EBN NEG). reflexivity. }
      1:{ apply Z_to_bv_eqm; unfold fb_len, wrap64; change 18446744073709551615%Z with (Z.ones 64); rewrite Z.land_ones by lia; change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia. }
      1:{ reflexivity. }
      name_mem mA.
      change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in POST, PC0.
      pose proof (tfb_keep X 1) as (SS & LAq & EO & EAO).
      pose proof (fbo_eq X 1) as EFB.
      rename POST into SZ1. pose proof SZ1 as (SZw1 & SZh1 & SZl1). destruct PC0 as [ZS1 ST1]. open_zs ZS1. destruct ST1 as [GA1 GB1 GC1 GD1 Glt1 Gdt1 Gbt1 Gblc1 Gheap1 Gdep1 Gwin1 Gprev1 Ghead1 Gpend1 LENS1 LAY1 GEO1]. open_A GA1.
      assert (WRA : wr_at usegs mA (dl_As L) 212) by (pose proof (proj2 GA1) as W0; cbn [cells_size] in W0; exact W0).
      pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf.
      pose proof (wmono_refl usegs mA) as WMf.
      do 4 zs. name_mem mB.
      tr_groupsG MUf WMf.

      assert (MIB : mem_inv usegs mB) by exact MI0.
      assert (DOUTB : dout mB L rest0 (ds_strm (fbo2 X 1))) by (unfold dout, outv; rewrite SF2, OR2; exact DOUT).
      assert (ST2 : DSTG mB L (fbo2 X 1)).
      { unfold fbo2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA1| exact GB1| exact GC1| exact GD1| exact Glt1| exact Gdt1| exact Gbt1| exact Gblc1| exact Gheap1| exact Gdep1
                 | exact Gwin1| exact Gprev1| exact Ghead1| exact Gpend1| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
      assert (DR2 : DREPG mB L (fbo2 X 1)).
      { split; [ rewrite SF2; do 4 eexists; first [ exact ZS1 | (eapply rw_cells_sim; [exact ZS1| cells_sim_tac]) ] | exact ST2 ]. }
      clear MUf.
      call (flush_pending_specG HTFB L WS HS LB (fbo2 X 1) rest0 (zlength inp) lo).
      1:{ exact DR2. }
      1:{ first [exact SZ1 | (unfold fbo2; exact SZ1) | (unfold dszG in *; dsred; repeat split; lia)]. }
      1:{ exact DOUTB. }
      1:{ exact MIB. }
      1:{ exact PC. }
      1:{ rewrite ESP. lia. }
      1:{ rewrite ESP. unfold dlay_belowG in *. lia. }
      1:{ exact IO. }
      1:{ exact FPK. } 1:{ exact AVL. }
      1:{ rewrite <- (fbo_fpG X 1). exact ROOM. }
      1:{ reflexivity. }
      rewrite <- (fbo_fpG X 1) in POST.
      rewrite <- (fbo_fpG X 1) in PC0. rewrite <- (fbo_fpG X 1) in PC1.
      apply box in ROOM. rewrite ESP in PC.
      assert (SI : SINVG L WS HS LB flush rest0 lo r fj me (flush_block_only X 1) x44).
      { split; [exact PC0 |]. split; [exact PC1 |]. split; [exact POST |]. split; [exact ROOM |]. split; [exact FR |]. split; [exact PC |].
        split; [exact MU |]. split; [eassumption | exact MI]. }
      eapply HK. exact SI.
  - (* block_start >= 0 *)
    assert (POS : 0 <= ds_block_start X) by (rewrite ?unsigned_lit_wrap in KB; change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
    do 5 zs.
    if_cases K2.
    + zify_cond K2. exfalso.
      assert (LN : 0 <= Z.land (ds_block_start X) 4294967295) by (apply Z.land_nonneg; right; lia).
      assert (E32 : Z.land (ds_block_start X) 4294967295 = ds_block_start X mod 4294967296) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; reflexivity).
      assert (LU : Z.land (ds_block_start X) 4294967295 <= 4294967295) by (rewrite E32; pose proof (Z.mod_pos_bound (ds_block_start X) 4294967296 ltac:(lia)); lia).
      match goal with H : (((_ + _) mod _) < _)%Z |- _ => rewrite Z.mod_small in H by lia; lia end.
    + do 4 zs. if_cases K3.
      { exfalso.
        assert (LN3 : 0 <= Z.land (ds_block_start X) 4294967295) by (apply Z.land_nonneg; right; lia).
        assert (E32' : Z.land (ds_block_start X) 4294967295 = ds_block_start X mod 4294967296) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; reflexivity).
        assert (LU3 : Z.land (ds_block_start X) 4294967295 <= 4294967295) by (rewrite E32'; pose proof (Z.mod_pos_bound (ds_block_start X) 4294967296 ltac:(lia)); lia).
        assert (B1 : (0 <? dl_Aw L) = true) by (apply Z.ltb_lt; lia).
        assert (B2 : ((dl_Aw L + Z.land (ds_block_start X) 4294967295) mod 18446744073709551616 <? 1) = false) by (apply Z.ltb_nlt; rewrite Z.mod_small by lia; lia).
        rewrite B1, B2 in K3. vm_compute in K3. discriminate K3. }
      do 4 zs. if_cases K4.
      2: { exfalso. zify_cond K4. change 9223372036854775808 with (2^63) in *. rewrite ?zb_lxor_sign in * by lia.
           rewrite ?Z.mod_small in K4 by lia.
           destruct (2 ^ 63 <? ds_block_start X + 2 ^ 63) eqn:E1; destruct (ds_strstart X - ds_block_start X + 2 ^ 63 <? ds_strstart X + 2 ^ 63) eqn:E2;
           rewrite ?E1, ?E2 in K4; vm_compute in K4; try discriminate K4; lia. }
      1: { do 3 zs. lazymatch goal with |- evt _ _ (MS _ _ _ _ _ _ _) => idtac end.
        call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 1 lo).
        1:{ exact DR0. } 1:{ exact SZ. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
        1:{ rewrite ESP. unfold Z_TRFB_STACK. lia. }
        1:{ rewrite ESP. lia. }
        1:{ rewrite ESP. unfold dlay_belowG in *. lia. }
        1:{ first [exact BI | (rewrite (Z.mul_comm 4 LB); exact BI) | (rewrite <- LBS, Z.mul_comm; exact BI) | (rewrite <- LBS; exact BI) | (rewrite (Z.mul_comm 4 LB), <- LBS; exact BI)]. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. }
        1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
        1:{ reflexivity. }
        1:{ rewrite (EBP POS). fold (wrap32 (ds_block_start X)). rewrite wrap32_id by lia. reflexivity. }
        1:{ apply Z_to_bv_eqm; unfold fb_len, wrap64; change 18446744073709551615%Z with (Z.ones 64); rewrite Z.land_ones by lia; change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia. }
        1:{ reflexivity. }
        name_mem mA.
        change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in POST, PC0.
        pose proof (tfb_keep X 1) as (SS & LAq & EO & EAO).
        pose proof (fbo_eq X 1) as EFB.
        rename POST into SZ1. pose proof SZ1 as (SZw1 & SZh1 & SZl1). destruct PC0 as [ZS1 ST1]. open_zs ZS1. destruct ST1 as [GA1 GB1 GC1 GD1 Glt1 Gdt1 Gbt1 Gblc1 Gheap1 Gdep1 Gwin1 Gprev1 Ghead1 Gpend1 LENS1 LAY1 GEO1]. open_A GA1.
        assert (WRA : wr_at usegs mA (dl_As L) 212) by (pose proof (proj2 GA1) as W0; cbn [cells_size] in W0; exact W0).
        pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf.
        pose proof (wmono_refl usegs mA) as WMf.
        do 4 zs. name_mem mB.
        tr_groupsG MUf WMf.

        assert (MIB : mem_inv usegs mB) by exact MI0.
        assert (DOUTB : dout mB L rest0 (ds_strm (fbo2 X 1))) by (unfold dout, outv; rewrite SF2, OR2; exact DOUT).
        assert (ST2 : DSTG mB L (fbo2 X 1)).
        { unfold fbo2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA1| exact GB1| exact GC1| exact GD1| exact Glt1| exact Gdt1| exact Gbt1| exact Gblc1| exact Gheap1| exact Gdep1
                   | exact Gwin1| exact Gprev1| exact Ghead1| exact Gpend1| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
        assert (DR2 : DREPG mB L (fbo2 X 1)).
        { split; [ rewrite SF2; do 4 eexists; first [ exact ZS1 | (eapply rw_cells_sim; [exact ZS1| cells_sim_tac]) ] | exact ST2 ]. }
        clear MUf.
        call (flush_pending_specG HTFB L WS HS LB (fbo2 X 1) rest0 (zlength inp) lo).
        1:{ exact DR2. }
        1:{ first [exact SZ1 | (unfold fbo2; exact SZ1) | (unfold dszG in *; dsred; repeat split; lia)]. }
        1:{ exact DOUTB. }
        1:{ exact MIB. }
        1:{ exact PC. }
        1:{ rewrite ESP. lia. }
        1:{ rewrite ESP. unfold dlay_belowG in *. lia. }
        1:{ exact IO. }
        1:{ exact FPK. } 1:{ exact AVL. }
        1:{ rewrite <- (fbo_fpG X 1). exact ROOM. }
        1:{ reflexivity. }
        rewrite <- (fbo_fpG X 1) in POST.
        rewrite <- (fbo_fpG X 1) in PC0. rewrite <- (fbo_fpG X 1) in PC1.
        apply box in ROOM. rewrite ESP in PC.
        assert (SI : SINVG L WS HS LB flush rest0 lo r fj me (flush_block_only X 1) x44).
        { split; [exact PC0 |]. split; [exact PC1 |]. split; [exact POST |]. split; [exact ROOM |]. split; [exact FR |]. split; [exact PC |].
          split; [exact MU |]. split; [eassumption | exact MI]. }
        eapply HK. exact SI.
      }
Qed.
End SITE.
