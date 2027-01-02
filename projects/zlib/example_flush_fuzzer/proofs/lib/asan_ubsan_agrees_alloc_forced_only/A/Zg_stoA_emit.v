(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: the lemmas E_INs, E_INb and stoA_emitA1, which no proof uses, are taken out;
   files that nothing here uses are no longer loaded; the faster step tactics of Lib/WalkMem.v are loaded. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Zg_sto_head Zg_sto_emit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS BitsModel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit Zlib_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface ZA_trkit ZA_tremit Z_slowA_pass Zg_defl_ifaceA Zg_stoA_defs Zg_stoA_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_ubsan_agrees_alloc_forced_only.Lib.WalkMem.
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
Local Ltac OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.
Local Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; pick_inside ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.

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
  rewrite E. rewrite lo8_wz_wrap8; [reflexivity|].
  rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.div_pos (wrap32 (Z.lnot len)) (2^8) ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound (wrap32 (Z.lnot len)) (2^8) (wrap32 (Z.lnot len)) ltac:(lia) ltac:(lia)). lia.
Qed.

Section EM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Variables (Σ : rts RT) (L : dlay) (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 1024 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis HFL : 0 <= flush <= 5.
Local Notation WI := (WINVS L flush used0 rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.

Variables (mb : mem) (X1 : deflate_state) (len left bs ss last : Z).
Let X2 := sb_patch X1 len.
Let X3 := tr_flush_bits X2.
Hypothesis RLEN : 0 <= len <= 65535.
Hypothesis RP1 : 4 <= ds_pending X1 <= 65536.
Hypothesis BI2 : BINV 65536 X2.
Hypothesis RPB3 : ds_pending X3 <= 65536.
Hypothesis RP3 : 0 <= ds_pending X3 /\ ds_pending X3 + 1 < 2^31.
Hypothesis RPO3 : 0 <= ds_pending_out X3 /\ ds_pending_out X3 + fp_len X3 <= 65536.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X1) < 2^31.

End EM.
