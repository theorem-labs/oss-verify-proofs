(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Hf_fbG — deflate_huff's three FLUSH_BLOCK sites at every deflateInit2 geometry, on the UBSan
      round-trip image (                  , roots DRAFT; the U twins of plain ZL2D3/Hf_fbAG_v2 / Hf_fbBG_v2 /
      Hf_fbCG_v2, stated as their U siblings W5V/U/Zg_fast_fbAG / fbBG / fbCG are).

    UBSan code (w5u/startup-dis/all.dis); each site: block_start (s->window + block_start, UBSan checks; NULL when
    block_start < 0), stored_len = strstart - block_start (overflow checks), _tr_flush_block (       ) with last,
    block_start = strstart, then flush_pending (a CALL,        ):
      FBA         ..         (last 0; a0 = the new strstart, zero-extended), then AOUT        ;
      FBB         ..         (last 1, FINISH), then FINB        ;
      FBC         ..         (last 0, the end-of-input block), then FINC        .
    The sequences are deflate_fast's (FBA = fast's         ..) with permuted registers, so each proof is a PORT of
    the fast sibling once         accepts it.  Premises as the fast siblings' (flush_ok / fb_entry / avail_out / the
    output room); the entry registers are the loop's ([HKG]) except FBA's a0.  NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_gpureG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceGE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_kit2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma hfA_dsz_sbs : forall s v WS HS LB, dszG s WS HS LB -> dszG (set_block_start s v) WS HS LB.
Proof. intros s v WS HS LB (A & B & C). unfold dszG, set_block_start. cbn [ds_w_size ds_hash_size ds_lit_bufsize]. repeat split; assumption. Qed.

Lemma hfA_ltu_add_false : forall a b, 0 <= a -> 0 <= b -> a + b < 2 ^ 64 -> bv_ltu (wz (a + b)) (wz a) = false.
Proof.
  intros a b Ha Hb Hab. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia.
Qed.

Ltac hwk X := let x := eval cbv in X in
  repeat (lazymatch goal with
          | |- evt _ _ (MS _ _ (Z_to_bv 64 x) _ _ _ _) => fail
          | |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zs
          end).
Ltac hshow := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then ?a else ?b) _ _ _ _) => idtac "COND" c a b | |- evt _ _ (MS _ _ ?p _ _ _ _) => idtac "PC" p end.

Ltac hprint n := lazymatch n with O => idtac | S ?m => lazymatch goal with H : ?T |- _ => idtac H ":" T; revert H; hprint m; intro H end end.

Ltac hbr_true := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Section HSITE.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
  (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFBLK : tr_flush_block_stmtEG.
Hypothesis HTFB : tr_flush_bits_stmtG.

Local Notation HKq := (HKG L WS HS LB flush rest0 lo r fj F fc me).

Lemma huff_fbAG : forall (Q : machine_state -> Prop) (X : deflate_state),
  flush_ok X 0 -> fb_entry X 0 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  HKq Q Z_HUFF_AOUT (flush_block_only X 0) ->
  HKAG L WS HS LB flush rest0 lo r fj F fc me Q X.
Proof using All.
  intros Q X FOK FE RAO ROOM KA. unfold HKAG. intros until m'. intros (DR & SZ & DOUT & _ & FR & STK & MU & WM & MI).
  rename m' into m.
    pose proof CTX as CTXc. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  apply box in SP16.
  assert (OL0 : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (pose proof (fbo_out_mono X 0); lia).
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL. clear OL0.
  apply box in ROOM.
  pose proof SZ as SZc. destruct SZ as (SZw & SZh & LBS).
  pose proof DR as DR0. destruct DR as [ZS ST].
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS0 LAY0 GEO0].
  pose proof (geoG_ranges _ GEO0) as (Rgw & Rgh & Rgl).
  destruct (fbo_buf_okG X 0 WS FOK SZw ltac:(lia)) as (BOK & ELEN & EBP & EBN).
  destruct (flush_ok_fboG X 0 LB FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite SZw in Rss, Rla.
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold hufR. unfold huff_frame in FR. unfold slow_WG in MU.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  unfold Z_HUFF_AOUT, HKG, hufR in KA. unfold Z_HUFF_FBA.
  zs. zs.
  if_cases KB; zify_cond KB.
  - assert (NEG : ds_block_start X < 0) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1c4)%Z).
    try rewrite (Z.mod_small (ds_strstart X) 4294967296) by lia.
    rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia.
    gdecide_false.
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1c4)%Z). at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1c4)%Z).
    assert (RL : relro_clean m) by exact (slow_relroG _ _ _ _ _ _ _ _ _ CTXc _ MU).
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    unfold dout in DOUT.
    zs.
    call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 0 lo).
    1:{ exact DR0. } 1:{ exact SZc. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
    1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
    1:{ unfold dlay_belowG. lia. }
    1:{ replace (4 * LB) with (LB * 4) by lia. exact BI. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
    1:{ reflexivity. } 1:{ rewrite (EBN NEG). reflexivity. }
    1:{ apply Z_to_bv_eqm. rewrite ELEN. Z.div_mod_to_equations. lia. } 1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in POST.
    pose proof (fbo_eq X 0) as EFB.
    destruct (tfb_keep X 0) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 0) as ES.
    unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
    remember (fbo1 X 0) as X1 eqn:EX1.
    assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
    assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
    assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
    clear DOUT OL.
    rename POST into SZ1. match goal with H : DREPG _ _ _ |- _ => destruct H as [ZS ST] end.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ZS. rewrite <- EX1 in ZS. open_zs ZS.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ST. rewrite <- EX1 in ST.
    destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1]. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
    do 3 zs. name_mem mB.
    pose proof SZ1 as SZ1c. destruct SZ1 as (S1w & S1h & S1l). pose proof (lgo_sw _ _ _ _ LAY) as SWF. pose proof (lgo_wp _ _ _ _ LAY) as WPF. tr_groupsG MUf WMf.
    remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
    assert (ST2 : DSTG mB L X2).
    { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
    clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    assert (SZ2 : dszG X2 WS HS LB) by (rewrite EX2; apply hfA_dsz_sbs; exact SZ1c).
    pose proof SZ2 as (_ & _ & LB2).
    assert (FPEQ : flush_pending X2 = flush_block_only X 0) by (rewrite EFB; unfold flush_pending; reflexivity).
    zs.
    call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
    1:{ split; [| exact ST2]. rewrite EX2. do 4 eexists. exact ZS. }
    1:{ exact SZ2. }
    1:{ rewrite EX2. unfold dout. exact DOUT1. }
    1:{ eassumption. }
    1:{ rewrite ?ESP. eassumption. }
    1:{ rewrite ?ESP. lia. }
    1:{ unfold dlay_belowG. lia. }
    1:{ exact IO. }
    1:{ unfold DeflateSafe.fp_ok. cbv zeta.
        rewrite LB2. split; [first [exact BI9 | (replace (4 * LB) with (LB * 4) by lia; exact BI9) | (replace (LB * 4) with (4 * LB) by lia; exact BI9)]|]. split; [exact RP10|]. split; [first [exact PB10 | (replace (4 * LB) with (LB * 4) by lia; exact PB10) | (replace (LB * 4) with (4 * LB) by lia; exact PB10)]|]. split; [exact RPO10|].
        split; [exact RPOL| exact RTO]. }
    1:{ rewrite EX2. cbn [ds_strm set_block_start]. exact RAO1. }
    1:{ rewrite FPEQ. exact (unbox _ ROOM). }
    1:{ reflexivity. }
    name_mem mC.
    rewrite FPEQ in PC0, PC1, POST. rewrite ?ESP in PC.
    eapply KA.
    split; [exact PC0|]. split; [exact PC1|]. split; [exact POST|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| exact MI].
  - assert (POS : 0 <= ds_block_start X) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1c4)%Z).
    replace (Z.land (ds_block_start X) 4294967295) with (ds_block_start X)
      by (fold (wrap32 (ds_block_start X)); rewrite wrap32_id by lia; reflexivity).
    replace (bv_ltu (wz (dl_Aw L + ds_block_start X)) (wz (dl_Aw L))) with false by (symmetry; apply hfA_ltu_add_false; lia).
    cbv iota.
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1c4)%Z).
    assert (AWP : 0 < dl_Aw L) by lia.
    gdecide_false.
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1c4)%Z). hshow.
    try rewrite (Z.mod_small (ds_strstart X) 4294967296) by lia.
    rewrite (sub_guard_pos (ds_strstart X) (ds_block_start X)) by lia.
    hbr_true.
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1c4)%Z). at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1c4)%Z).
    assert (RL : relro_clean m) by exact (slow_relroG _ _ _ _ _ _ _ _ _ CTXc _ MU).
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    unfold dout in DOUT.
    zs.
    call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 0 lo).
    1:{ exact DR0. } 1:{ exact SZc. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
    1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
    1:{ unfold dlay_belowG. lia. }
    1:{ replace (4 * LB) with (LB * 4) by lia. exact BI. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
    1:{ reflexivity. } 1:{ rewrite (EBP POS). first [ reflexivity | rewrite wrap32_id by lia; reflexivity ]. }
    1:{ apply Z_to_bv_eqm. rewrite ELEN. Z.div_mod_to_equations. lia. } 1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in POST.
    pose proof (fbo_eq X 0) as EFB.
    destruct (tfb_keep X 0) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 0) as ES.
    unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
    remember (fbo1 X 0) as X1 eqn:EX1.
    assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
    assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
    assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
    clear DOUT OL.
    rename POST into SZ1. match goal with H : DREPG _ _ _ |- _ => destruct H as [ZS ST] end.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ZS. rewrite <- EX1 in ZS. open_zs ZS.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ST. rewrite <- EX1 in ST.
    destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1]. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
    do 3 zs. name_mem mB.
    pose proof SZ1 as SZ1c. destruct SZ1 as (S1w & S1h & S1l). pose proof (lgo_sw _ _ _ _ LAY) as SWF. pose proof (lgo_wp _ _ _ _ LAY) as WPF. tr_groupsG MUf WMf.
    remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
    assert (ST2 : DSTG mB L X2).
    { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
    clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    assert (SZ2 : dszG X2 WS HS LB) by (rewrite EX2; apply hfA_dsz_sbs; exact SZ1c).
    pose proof SZ2 as (_ & _ & LB2).
    assert (FPEQ : flush_pending X2 = flush_block_only X 0) by (rewrite EFB; unfold flush_pending; reflexivity).
    zs.
    call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
    1:{ split; [| exact ST2]. rewrite EX2. do 4 eexists. exact ZS. }
    1:{ exact SZ2. }
    1:{ rewrite EX2. unfold dout. exact DOUT1. }
    1:{ eassumption. }
    1:{ rewrite ?ESP. eassumption. }
    1:{ rewrite ?ESP. lia. }
    1:{ unfold dlay_belowG. lia. }
    1:{ exact IO. }
    1:{ unfold DeflateSafe.fp_ok. cbv zeta.
        rewrite LB2. split; [first [exact BI9 | (replace (4 * LB) with (LB * 4) by lia; exact BI9) | (replace (LB * 4) with (4 * LB) by lia; exact BI9)]|]. split; [exact RP10|]. split; [first [exact PB10 | (replace (4 * LB) with (LB * 4) by lia; exact PB10) | (replace (LB * 4) with (4 * LB) by lia; exact PB10)]|]. split; [exact RPO10|].
        split; [exact RPOL| exact RTO]. }
    1:{ rewrite EX2. cbn [ds_strm set_block_start]. exact RAO1. }
    1:{ rewrite FPEQ. exact (unbox _ ROOM). }
    1:{ reflexivity. }
    name_mem mC.
    rewrite FPEQ in PC0, PC1, POST. rewrite ?ESP in PC.
    eapply KA.
    split; [exact PC0|]. split; [exact PC1|]. split; [exact POST|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

Lemma huff_fbBG : forall (Q : machine_state -> Prop) (X : deflate_state),
  flush_ok X 1 -> fb_entry X 1 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 1))) <= length rest0)%nat ->
  HKq Q Z_HUFF_FINB (flush_block_only X 1) ->
  HKq Q Z_HUFF_FBB X.
Proof using All.
  intros Q X FOK FE RAO ROOM KA. unfold HKAG. intros until m'. intros (DR & SZ & DOUT & _ & FR & STK & MU & WM & MI).
  rename m' into m.
    pose proof CTX as CTXc. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  apply box in SP16.
  assert (OL0 : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (pose proof (fbo_out_mono X 1); lia).
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL. clear OL0.
  apply box in ROOM.
  pose proof SZ as SZc. destruct SZ as (SZw & SZh & LBS).
  pose proof DR as DR0. destruct DR as [ZS ST].
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS0 LAY0 GEO0].
  pose proof (geoG_ranges _ GEO0) as (Rgw & Rgh & Rgl).
  destruct (fbo_buf_okG X 1 WS FOK SZw ltac:(lia)) as (BOK & ELEN & EBP & EBN).
  destruct (flush_ok_fboG X 1 LB FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite SZw in Rss, Rla.
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold hufR. unfold huff_frame in FR. unfold slow_WG in MU.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  unfold Z_HUFF_FINB, HKG, hufR in KA. unfold Z_HUFF_FBB.
  zs. zs.
  if_cases KB; zify_cond KB.
  - assert (NEG : ds_block_start X < 0) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2b4)%Z).
    try rewrite (Z.mod_small (ds_strstart X) 4294967296) by lia.
    rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia.
    gdecide_false.
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2b4)%Z). at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2b4)%Z).
    assert (RL : relro_clean m) by exact (slow_relroG _ _ _ _ _ _ _ _ _ CTXc _ MU).
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    unfold dout in DOUT.
    zs.
    call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 1 lo).
    1:{ exact DR0. } 1:{ exact SZc. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
    1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
    1:{ unfold dlay_belowG. lia. }
    1:{ replace (4 * LB) with (LB * 4) by lia. exact BI. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
    1:{ reflexivity. } 1:{ rewrite (EBN NEG). reflexivity. }
    1:{ apply Z_to_bv_eqm. rewrite ELEN. Z.div_mod_to_equations. lia. } 1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in POST.
    pose proof (fbo_eq X 1) as EFB.
    destruct (tfb_keep X 1) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 1) as ES.
    unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
    remember (fbo1 X 1) as X1 eqn:EX1.
    assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
    assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
    assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
    clear DOUT OL.
    rename POST into SZ1. match goal with H : DREPG _ _ _ |- _ => destruct H as [ZS ST] end.
    change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in ZS. rewrite <- EX1 in ZS. open_zs ZS.
    change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in ST. rewrite <- EX1 in ST.
    destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1]. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
    do 3 zs. name_mem mB.
    pose proof SZ1 as SZ1c. destruct SZ1 as (S1w & S1h & S1l). pose proof (lgo_sw _ _ _ _ LAY) as SWF. pose proof (lgo_wp _ _ _ _ LAY) as WPF. tr_groupsG MUf WMf.
    remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
    assert (ST2 : DSTG mB L X2).
    { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
    clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    assert (SZ2 : dszG X2 WS HS LB) by (rewrite EX2; apply hfA_dsz_sbs; exact SZ1c).
    pose proof SZ2 as (_ & _ & LB2).
    assert (FPEQ : flush_pending X2 = flush_block_only X 1) by (rewrite EFB; unfold flush_pending; reflexivity).
    zs.
    call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
    1:{ split; [| exact ST2]. rewrite EX2. do 4 eexists. exact ZS. }
    1:{ exact SZ2. }
    1:{ rewrite EX2. unfold dout. exact DOUT1. }
    1:{ eassumption. }
    1:{ rewrite ?ESP. eassumption. }
    1:{ rewrite ?ESP. lia. }
    1:{ unfold dlay_belowG. lia. }
    1:{ exact IO. }
    1:{ unfold DeflateSafe.fp_ok. cbv zeta.
        rewrite LB2. split; [first [exact BI9 | (replace (4 * LB) with (LB * 4) by lia; exact BI9) | (replace (LB * 4) with (4 * LB) by lia; exact BI9)]|]. split; [exact RP10|]. split; [first [exact PB10 | (replace (4 * LB) with (LB * 4) by lia; exact PB10) | (replace (LB * 4) with (4 * LB) by lia; exact PB10)]|]. split; [exact RPO10|].
        split; [exact RPOL| exact RTO]. }
    1:{ rewrite EX2. cbn [ds_strm set_block_start]. exact RAO1. }
    1:{ rewrite FPEQ. exact (unbox _ ROOM). }
    1:{ reflexivity. }
    name_mem mC.
    rewrite FPEQ in PC0, PC1, POST. rewrite ?ESP in PC.
    eapply KA.
    split; [exact PC0|]. split; [exact PC1|]. split; [exact POST|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| exact MI].
  - assert (POS : 0 <= ds_block_start X) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2b4)%Z).
    replace (Z.land (ds_block_start X) 4294967295) with (ds_block_start X)
      by (fold (wrap32 (ds_block_start X)); rewrite wrap32_id by lia; reflexivity).
    replace (bv_ltu (wz (dl_Aw L + ds_block_start X)) (wz (dl_Aw L))) with false by (symmetry; apply hfA_ltu_add_false; lia).
    cbv iota.
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2b4)%Z).
    assert (AWP : 0 < dl_Aw L) by lia.
    gdecide_false.
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2b4)%Z). hshow.
    try rewrite (Z.mod_small (ds_strstart X) 4294967296) by lia.
    rewrite (sub_guard_pos (ds_strstart X) (ds_block_start X)) by lia.
    hbr_true.
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2b4)%Z). at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2b4)%Z).
    assert (RL : relro_clean m) by exact (slow_relroG _ _ _ _ _ _ _ _ _ CTXc _ MU).
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    unfold dout in DOUT.
    zs.
    call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 1 lo).
    1:{ exact DR0. } 1:{ exact SZc. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
    1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
    1:{ unfold dlay_belowG. lia. }
    1:{ replace (4 * LB) with (LB * 4) by lia. exact BI. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
    1:{ reflexivity. } 1:{ rewrite (EBP POS). first [ reflexivity | rewrite wrap32_id by lia; reflexivity ]. }
    1:{ apply Z_to_bv_eqm. rewrite ELEN. Z.div_mod_to_equations. lia. } 1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in POST.
    pose proof (fbo_eq X 1) as EFB.
    destruct (tfb_keep X 1) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 1) as ES.
    unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
    remember (fbo1 X 1) as X1 eqn:EX1.
    assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
    assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
    assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
    clear DOUT OL.
    rename POST into SZ1. match goal with H : DREPG _ _ _ |- _ => destruct H as [ZS ST] end.
    change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in ZS. rewrite <- EX1 in ZS. open_zs ZS.
    change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in ST. rewrite <- EX1 in ST.
    destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1]. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
    do 3 zs. name_mem mB.
    pose proof SZ1 as SZ1c. destruct SZ1 as (S1w & S1h & S1l). pose proof (lgo_sw _ _ _ _ LAY) as SWF. pose proof (lgo_wp _ _ _ _ LAY) as WPF. tr_groupsG MUf WMf.
    remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
    assert (ST2 : DSTG mB L X2).
    { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
    clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    assert (SZ2 : dszG X2 WS HS LB) by (rewrite EX2; apply hfA_dsz_sbs; exact SZ1c).
    pose proof SZ2 as (_ & _ & LB2).
    assert (FPEQ : flush_pending X2 = flush_block_only X 1) by (rewrite EFB; unfold flush_pending; reflexivity).
    zs.
    call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
    1:{ split; [| exact ST2]. rewrite EX2. do 4 eexists. exact ZS. }
    1:{ exact SZ2. }
    1:{ rewrite EX2. unfold dout. exact DOUT1. }
    1:{ eassumption. }
    1:{ rewrite ?ESP. eassumption. }
    1:{ rewrite ?ESP. lia. }
    1:{ unfold dlay_belowG. lia. }
    1:{ exact IO. }
    1:{ unfold DeflateSafe.fp_ok. cbv zeta.
        rewrite LB2. split; [first [exact BI9 | (replace (4 * LB) with (LB * 4) by lia; exact BI9) | (replace (LB * 4) with (4 * LB) by lia; exact BI9)]|]. split; [exact RP10|]. split; [first [exact PB10 | (replace (4 * LB) with (LB * 4) by lia; exact PB10) | (replace (LB * 4) with (4 * LB) by lia; exact PB10)]|]. split; [exact RPO10|].
        split; [exact RPOL| exact RTO]. }
    1:{ rewrite EX2. cbn [ds_strm set_block_start]. exact RAO1. }
    1:{ rewrite FPEQ. exact (unbox _ ROOM). }
    1:{ reflexivity. }
    name_mem mC.
    rewrite FPEQ in PC0, PC1, POST. rewrite ?ESP in PC.
    eapply KA.
    split; [exact PC0|]. split; [exact PC1|]. split; [exact POST|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

Lemma huff_fbCG : forall (Q : machine_state -> Prop) (X : deflate_state),
  flush_ok X 0 -> fb_entry X 0 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  HKq Q Z_HUFF_FINC (flush_block_only X 0) ->
  HKq Q Z_HUFF_FBC X.
Proof using All.
  intros Q X FOK FE RAO ROOM KA. unfold HKAG. intros until m'. intros (DR & SZ & DOUT & _ & FR & STK & MU & WM & MI).
  rename m' into m.
    pose proof CTX as CTXc. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  apply box in SP16.
  assert (OL0 : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (pose proof (fbo_out_mono X 0); lia).
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL. clear OL0.
  apply box in ROOM.
  pose proof SZ as SZc. destruct SZ as (SZw & SZh & LBS).
  pose proof DR as DR0. destruct DR as [ZS ST].
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS0 LAY0 GEO0].
  pose proof (geoG_ranges _ GEO0) as (Rgw & Rgh & Rgl).
  destruct (fbo_buf_okG X 0 WS FOK SZw ltac:(lia)) as (BOK & ELEN & EBP & EBN).
  destruct (flush_ok_fboG X 0 LB FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite SZw in Rss, Rla.
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold hufR. unfold huff_frame in FR. unfold slow_WG in MU.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  unfold Z_HUFF_FINC, HKG, hufR in KA. unfold Z_HUFF_FBC.
  zs. zs.
  if_cases KB; zify_cond KB.
  - assert (NEG : ds_block_start X < 0) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z).
    try rewrite (Z.mod_small (ds_strstart X) 4294967296) by lia.
    rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia.
    gdecide_false.
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z). at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z).
    assert (RL : relro_clean m) by exact (slow_relroG _ _ _ _ _ _ _ _ _ CTXc _ MU).
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    unfold dout in DOUT.
    zs.
    call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 0 lo).
    1:{ exact DR0. } 1:{ exact SZc. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
    1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
    1:{ unfold dlay_belowG. lia. }
    1:{ replace (4 * LB) with (LB * 4) by lia. exact BI. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
    1:{ reflexivity. } 1:{ rewrite (EBN NEG). reflexivity. }
    1:{ apply Z_to_bv_eqm. rewrite ELEN. Z.div_mod_to_equations. lia. } 1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in POST.
    pose proof (fbo_eq X 0) as EFB.
    destruct (tfb_keep X 0) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 0) as ES.
    unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
    remember (fbo1 X 0) as X1 eqn:EX1.
    assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
    assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
    assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
    clear DOUT OL.
    rename POST into SZ1. match goal with H : DREPG _ _ _ |- _ => destruct H as [ZS ST] end.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ZS. rewrite <- EX1 in ZS. open_zs ZS.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ST. rewrite <- EX1 in ST.
    destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1]. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
    do 3 zs. name_mem mB.
    pose proof SZ1 as SZ1c. destruct SZ1 as (S1w & S1h & S1l). pose proof (lgo_sw _ _ _ _ LAY) as SWF. pose proof (lgo_wp _ _ _ _ LAY) as WPF. tr_groupsG MUf WMf.
    remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
    assert (ST2 : DSTG mB L X2).
    { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
    clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    assert (SZ2 : dszG X2 WS HS LB) by (rewrite EX2; apply hfA_dsz_sbs; exact SZ1c).
    pose proof SZ2 as (_ & _ & LB2).
    assert (FPEQ : flush_pending X2 = flush_block_only X 0) by (rewrite EFB; unfold flush_pending; reflexivity).
    zs.
    call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
    1:{ split; [| exact ST2]. rewrite EX2. do 4 eexists. exact ZS. }
    1:{ exact SZ2. }
    1:{ rewrite EX2. unfold dout. exact DOUT1. }
    1:{ eassumption. }
    1:{ rewrite ?ESP. eassumption. }
    1:{ rewrite ?ESP. lia. }
    1:{ unfold dlay_belowG. lia. }
    1:{ exact IO. }
    1:{ unfold DeflateSafe.fp_ok. cbv zeta.
        rewrite LB2. split; [first [exact BI9 | (replace (4 * LB) with (LB * 4) by lia; exact BI9) | (replace (LB * 4) with (4 * LB) by lia; exact BI9)]|]. split; [exact RP10|]. split; [first [exact PB10 | (replace (4 * LB) with (LB * 4) by lia; exact PB10) | (replace (LB * 4) with (4 * LB) by lia; exact PB10)]|]. split; [exact RPO10|].
        split; [exact RPOL| exact RTO]. }
    1:{ rewrite EX2. cbn [ds_strm set_block_start]. exact RAO1. }
    1:{ rewrite FPEQ. exact (unbox _ ROOM). }
    1:{ reflexivity. }
    name_mem mC.
    rewrite FPEQ in PC0, PC1, POST. rewrite ?ESP in PC.
    eapply KA.
    split; [exact PC0|]. split; [exact PC1|]. split; [exact POST|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| exact MI].
  - assert (POS : 0 <= ds_block_start X) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z).
    replace (Z.land (ds_block_start X) 4294967295) with (ds_block_start X)
      by (fold (wrap32 (ds_block_start X)); rewrite wrap32_id by lia; reflexivity).
    replace (bv_ltu (wz (dl_Aw L + ds_block_start X)) (wz (dl_Aw L))) with false by (symmetry; apply hfA_ltu_add_false; lia).
    cbv iota.
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z).
    assert (AWP : 0 < dl_Aw L) by lia.
    gdecide_false.
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z). hshow.
    try rewrite (Z.mod_small (ds_strstart X) 4294967296) by lia.
    rewrite (sub_guard_pos (ds_strstart X) (ds_block_start X)) by lia.
    hbr_true.
    hwk (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z). at_pc (symaddr (Symbols.Ubsan.s_deflate_huff + 0x320)%Z).
    assert (RL : relro_clean m) by exact (slow_relroG _ _ _ _ _ _ _ _ _ CTXc _ MU).
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    unfold dout in DOUT.
    zs.
    call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 0 lo).
    1:{ exact DR0. } 1:{ exact SZc. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
    1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
    1:{ unfold dlay_belowG. lia. }
    1:{ replace (4 * LB) with (LB * 4) by lia. exact BI. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
    1:{ reflexivity. } 1:{ rewrite (EBP POS). first [ reflexivity | rewrite wrap32_id by lia; reflexivity ]. }
    1:{ apply Z_to_bv_eqm. rewrite ELEN. Z.div_mod_to_equations. lia. } 1:{ reflexivity. }
    name_mem mA. rewrite ESP in PC.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in POST.
    pose proof (fbo_eq X 0) as EFB.
    destruct (tfb_keep X 0) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 0) as ES.
    unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
    remember (fbo1 X 0) as X1 eqn:EX1.
    assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
    assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
    assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
    clear DOUT OL.
    rename POST into SZ1. match goal with H : DREPG _ _ _ |- _ => destruct H as [ZS ST] end.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ZS. rewrite <- EX1 in ZS. open_zs ZS.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ST. rewrite <- EX1 in ST.
    destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1]. open_A GA.
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
    do 3 zs. name_mem mB.
    pose proof SZ1 as SZ1c. destruct SZ1 as (S1w & S1h & S1l). pose proof (lgo_sw _ _ _ _ LAY) as SWF. pose proof (lgo_wp _ _ _ _ LAY) as WPF. tr_groupsG MUf WMf.
    remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
    assert (ST2 : DSTG mB L X2).
    { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
    clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    assert (SZ2 : dszG X2 WS HS LB) by (rewrite EX2; apply hfA_dsz_sbs; exact SZ1c).
    pose proof SZ2 as (_ & _ & LB2).
    assert (FPEQ : flush_pending X2 = flush_block_only X 0) by (rewrite EFB; unfold flush_pending; reflexivity).
    zs.
    call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
    1:{ split; [| exact ST2]. rewrite EX2. do 4 eexists. exact ZS. }
    1:{ exact SZ2. }
    1:{ rewrite EX2. unfold dout. exact DOUT1. }
    1:{ eassumption. }
    1:{ rewrite ?ESP. eassumption. }
    1:{ rewrite ?ESP. lia. }
    1:{ unfold dlay_belowG. lia. }
    1:{ exact IO. }
    1:{ unfold DeflateSafe.fp_ok. cbv zeta.
        rewrite LB2. split; [first [exact BI9 | (replace (4 * LB) with (LB * 4) by lia; exact BI9) | (replace (LB * 4) with (4 * LB) by lia; exact BI9)]|]. split; [exact RP10|]. split; [first [exact PB10 | (replace (4 * LB) with (LB * 4) by lia; exact PB10) | (replace (LB * 4) with (4 * LB) by lia; exact PB10)]|]. split; [exact RPO10|].
        split; [exact RPOL| exact RTO]. }
    1:{ rewrite EX2. cbn [ds_strm set_block_start]. exact RAO1. }
    1:{ rewrite FPEQ. exact (unbox _ ROOM). }
    1:{ reflexivity. }
    name_mem mC.
    rewrite FPEQ in PC0, PC1, POST. rewrite ?ESP in PC.
    eapply KA.
    split; [exact PC0|]. split; [exact PC1|]. split; [exact POST|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.
End HSITE.
