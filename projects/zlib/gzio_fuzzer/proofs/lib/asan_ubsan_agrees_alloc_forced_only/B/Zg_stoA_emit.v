(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_sto_emit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 127 of its 150 lines of code are new or changed and 133 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_stoA_emit.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path Z_dkit Zg_sto_head Zg_sto_emit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env ZA_trkit Z_trees_iface Z_defl_iface Z_defl_kitA Z_bkit Zg_defl_ifaceA Zg_stoA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require ZA_tremit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac pg := match goal with |- ?g => idtac g end.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.

Lemma srliw8' : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 8) = Z.shiftr x 8.
Proof.
  intros x Hx. assert (E : bv_wrap 32 x = x) by (apply bv_wrap_small; unfold bv_modulus; cbn; lia). rewrite E.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
  pose proof (Z.div_pos x 256 ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound x 256 x ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma patbA1 : forall len, 0 <= len < 2^31 -> bv_unsigned (wz (bv_swrap 32 (Z.shiftr (bv_wrap 32 len) 8))) mod 2^8 = wrap8 (Z.shiftr len 8) mod 2^8.
Proof. intros len H. rewrite srliw8' by lia. apply P.Zg_sto_emit.patb1. lia. Qed.
Lemma wrap32_lxor_ones : forall len, 0 <= len -> bv_wrap 32 (Z.lxor len 18446744073709551615) = wrap32 (Z.lnot len).
Proof.
  intros len H. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. rewrite wrap32_mod.
  change 4294967296 with (2^32). rewrite <- !Z.land_ones by lia. change 18446744073709551615 with (Z.ones 64).
  apply Z.bits_inj'; intros n Hn.
  rewrite !Z.land_spec, Z.lxor_spec, Z.lnot_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 32); destruct (Z.ltb_spec n 64); cbn [andb]; rewrite ?andb_false_r, ?andb_true_r, ?xorb_true_r; try reflexivity; lia.
Qed.
Lemma patbA3 : forall len, 0 <= len ->
  bv_unsigned (wz (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.lxor len 18446744073709551615)) 8))) mod 2^8 = wrap8 (Z.shiftr (wrap32 (Z.lnot len)) 8) mod 2^8.
Proof.
  intros len H. rewrite wrap32_lxor_ones by lia.
  assert (R : 0 <= wrap32 (Z.lnot len) < 2^32) by (rewrite wrap32_mod; apply Z.mod_pos_bound; lia).
  assert (E : bv_swrap 32 (Z.shiftr (wrap32 (Z.lnot len)) 8) = Z.shiftr (wrap32 (Z.lnot len)) 8).
  { apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
    change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
    pose proof (Z.div_pos (wrap32 (Z.lnot len)) 256 ltac:(lia) ltac:(lia)). pose proof (Z.div_lt_upper_bound (wrap32 (Z.lnot len)) 256 (2^24) ltac:(lia) ltac:(lia)). lia. }
  rewrite E. rewrite B.ZA_tremit.lo8_wz_wrap8; [reflexivity|].
  rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.div_pos (wrap32 (Z.lnot len)) (2^8) ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound (wrap32 (Z.lnot len)) (2^8) (wrap32 (Z.lnot len)) ltac:(lia) ltac:(lia)). lia.
Qed.

Section EMIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : sto_ctxB RT Σ0 L flush inp rest0 lo r me.
Let DI := SINV RT Σ0 L flush ai0 j0 rest0 lo r me.
Let fbw : word := wz (bv_unsigned (r_sp r) + -240).

Variables (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X X1 : deflate_state).
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 65536.
Hypothesis HH : sb_hdr X <= cs_avail_out (ds_strm X).
Hypothesis EX1 : X1 = tr_stored_block X None 0 (sb_lastv X flush).
Hypothesis RP1 : 4 <= ds_pending X1 <= 65536.
Let left := ds_strstart X - ds_block_start X.
Let last := sb_lastv X flush.
Let X2 := sb_patch X1 (sb_len X).

(* 1.4: no `sext.w s4,s6` before the call; the break flag s11 (x20 here) is still 1, left stays in s7 (x22). *)
Definition KFP1 : Prop := forall x11 x12 x13,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me ZA_FLUSH_PENDING Σ c Q (wz STB_FP1_RA) (wz (dl_S L)) x11 x12 x13
     (wz 65535) (wz 1) (wz last) (wz left) (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz (sb_len X)) X2.
Hypothesis KF : KFP1.

Lemma HGEOM : lo + 0x10180 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo.
Proof. pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (A1 & A2 & A3 & _). split; [exact A1| split; [exact A2| exact A3]]. Qed.

Lemma stoB_emit : forall x1 x10 x11 x12 x13,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me STB_TSB1_RA Σ c Q x1 x10 x11 x12 x13 (wz 65535) (wz 1) (wz last) (wz left) (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz (sb_len X)) X1.
Proof.
  intros. unfold KG. intros F fc. intros until m'. intros DI0. pose proof HGEOM as (LO & SPH & LOS).
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM). unfold stoB_spills, deflA_saved in FR. cbv zeta in FR. cbn [app] in FR.
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & Rb16 & Rb1) & (RS0 & RS8 & RS1 & RSt)). cbn [di_top haI] in RSt.
  pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'. unfold zlength in *.
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. pose proof (la_zb _ _ LAY) as SEPzb. pose proof (la_sb _ _ LAY) as SEPsb. pose proof (la_Sb _ _ LAY) as SEPSb.
  unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m') as MU. unfold deflA_W, slow_W in MU. pose proof (wmono_refl bsegs m') as WM.
  pose proof (sinv_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c X1 m' DI0) as AM. unfold deflA_W, slow_W in AM.
  pose proof (munch_refl [(dl_Ab L, dl_Ab L + 65536)] m') as MUf.
  pose proof DR as [ZS ST]. pose proof ST as ST0. open_DST ST. open_A GA. open_pend Gpend. pose proof (ln_pend _ LENS) as LNP. clear LAY0 || idtac.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  pose proof (sb_keep X None 0 last) as KK. cbv zeta in KK. rewrite <- EX1 in KK. destruct KK as (K1s & K1w & K1ws & K1hs & K1lbs & K1bs & K1str).
  unfold STB_TSB1_RA.

  zstep. zstep. zstep. slT. zstep. zstep. zstep. slT.
  zs. zs. zstep. zstep. gF. zstep. zstep. zstep. gX. gF.
  ck3. sl.
  pb_store Gpend (ds_pending_buf X1) 65536 (dl_Ab L) (ds_pending X1 - 4) (wrap8 (sb_len X)) ltac:(apply P.Zg_sto_emit.patb0).

  zstep. slT. zstep. slT.
  zs. zs. zstep. zstep. gF. zstep. zstep. zstep. gX. gF.
  ck3. sl. zstep.
  pb_store Gpend (arr_set (ds_pending_buf X1) (ds_pending X1 - 4) (wrap8 (sb_len X))) 65536 (dl_Ab L) (ds_pending X1 - 3) (wrap8 (Z.shiftr (sb_len X) 8)) ltac:(apply patbA1; lia).

  zstep. slT. zstep. slT.
  zs. zs. zstep. zstep. gF. zstep. zstep. zstep. gX. gF.
  ck3. sl. zstep.
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X1) (ds_pending X1 - 4) (wrap8 (sb_len X))) (ds_pending X1 - 3) (wrap8 (Z.shiftr (sb_len X) 8))) 65536 (dl_Ab L)
           (ds_pending X1 - 2) (wrap8 (Z.lnot (sb_len X))) ltac:(apply P.Zg_sto_emit.patb2; lia).

  zstep. sl. zstep. sl.
  zs. zs. zstep. zstep. gF. zstep. zstep. zstep. gX. gF.
  ck3. sl. zstep.
  pb_store Gpend (arr_set (arr_set (arr_set (ds_pending_buf X1) (ds_pending X1 - 4) (wrap8 (sb_len X))) (ds_pending X1 - 3) (wrap8 (Z.shiftr (sb_len X) 8))) (ds_pending X1 - 2) (wrap8 (Z.lnot (sb_len X))))
           65536 (dl_Ab L) (ds_pending X1 - 1) (wrap8 (Z.shiftr (wrap32 (Z.lnot (sb_len X))) 8)) ltac:(apply patbA3; lia).
  name_mem mB.

  (* 1.4: lbu / bnez / ld a0,0(s0) / jal flush_pending (the 1.3.1 `sext.w s4,s6` is gone) *)
  zstep. sl. zs.
  zstep.

  pose proof (sb_patch_keep X1 (sb_len X)) as KK. cbv zeta in KK. fold X2 in KK. destruct KK as (K2s & K2w & K2ws & K2hs & K2lbs & K2bs & K2str & K2p & K2wr & K2bv).
  assert (ES : ds_strm X2 = ds_strm X1) by exact K2s.
  assert (ST2 : DST haI bsegs mB L X2).
  { clear - ST0 MUf GA Gpend LENS LAY LNP SEPsb Rb0 Rb1 Rs0 Rs1 RP1.
    destruct ST0 as [_ GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead _ _ _].
    tr_groupsA MUf.
    unfold X2, sb_patch. cbv zeta.
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| unfold dpend; dsred; exact Gpend| | exact LAY].
    constructor; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| ].
    dsred. rewrite !arr_len_set. exact LNP. }
  assert (DI2 : DI Σ c X2 mB).
  { apply (sinv_silent RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c X1 m' mB X2 DI0 MU WM); [assumption| exact STK| exact ZSH| | | | exact FR].
    - split; [| exact ST2]. rewrite ES. clear - ZS MUf SEPSb. apply (dzs_munch haI bsegs m' mB L _ _ ZS MUf). cbn [disjoint_from]. lia.
    - rewrite ES. clear - DOUT ROOM MUf IO LO SPH. pose proof (io_ob _ _ _ _ _ _ IO) as S1. unfold apart in S1.
      apply (dout_agree bsegs m' mB L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ m' mB _ _ MUf); [pose proof (io_no _ _ _ _ _ _ IO); lia| pose proof (io_no _ _ _ _ _ _ IO); lia| cbn [disjoint_from]; lia].
    - rewrite ES. exact ROOM. }
  unfold KFP1, KG in KF. eapply KF. exact DI2.
Qed.
End EMIT.
