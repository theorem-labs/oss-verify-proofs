(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dkit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 146 of its 168 lines of code are new or changed and 338 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_defl_iface Z_slow_kit Zg_sto_head Zg_sto_emit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS BitsModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface ZA_trkit ZA_tremit Z_slowA_pass Zg_defl_ifaceA Zg_stoA_defs Zg_stoA_kit.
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
Local Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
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
Lemma E_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma E_INb : In (dl_Ab L, 65536) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.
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

(* the 1.4 re-walk (TSB1_RA 0x8b798 .. FB1_RA 0x8b8ac). The pre-state
   is head's KEMT register file after _tr_stored_block returns (s0 = last, s2 = len, s3 = left, s4 = flush,
   s5 = strstart, s6 = block_start, frame sp - 320). The four pending-byte stores go through slots 72 (s + 16) and
   64 (s + 40); the fourth one also saves len to slot 192. Before the flush_pending call (0x95608, TRFB) the code
   saves left to 168 and last to 200, moves s7 := s6 (block_start) and s2 := s5 (strstart), and loads s6 :=
   strm->state. *)
Lemma stoA_emitA1 : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X1 m j168 j192 j200 zp1 zp2 zp3 zresv ->
  evt asegs (fun ms => exists (m' : mem) (F' : bvmap 5 word) (fc' : bv 32) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 (wz last) (wz (dl_As L + 96)) y10 y11 y12 y13 y14 y15 y16 y17 (wz ss) (wz left) (wz flush) (wz ss)
                   (wz (dl_As L)) (wz bs) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_S L)) y28 y29 y30 y31)
              F' (wz STA_FB1_RA) fc' None m' (seg_rom asegs)
      /\ WI mb X3 m' (wz left) (wz len) (wz last) zp1 zp2 zp3 zresv)
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (wz last) (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 (wz len) (wz left) (wz flush) (wz ss) (wz bs)
             (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31)
        F (wz STA_TSB1_RA) fc None m (seg_rom asegs)).
Proof.
  intros until zresv. intros AM W. winv_intro W. unfold STA_TSB1_RA, STA_FB1_RA in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof E_INs as INs. pose proof E_INb as INb.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  pose proof (sb_patch_keep X1 len) as KK2. cbv zeta in KK2. fold X2 in KK2. destruct KK2 as (K2s & _ & _ & _ & _ & _ & _ & K2p & _ & _).
  pose proof (bits_keep X2) as KK3. cbv zeta in KK3. fold X3 in KK3. destruct KK3 as (K3s & _ & _ & _ & _ & _ & _ & _ & K3po).
  assert (ES : ds_strm X3 = ds_strm X1) by (rewrite K3s; exact K2s).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear OUT.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zS _ _ LAY) as QzS. pose proof (la_Sb _ _ LAY) as QSb. pose proof (la_zb _ _ LAY) as Qzb.
  pose proof (la_sb _ _ LAY) as Qsb. unfold apart, sh_apart in Qzs, QSs, QzS, QSb, Qzb, Qsb.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  pose proof (munch_refl [(lo, sp); (dl_Ab L, dl_Ab L + 65536)] m) as MUfP.
  open_DST ST. open_A GA. open_pend Gpend. pose proof (ln_pend _ LENS) as LNP.

  (* 0x8b798: ld a3,72(sp) (s + 16) + its shadow check; ld a4,64(sp) (s + 40) + its shadow check *)
  zstep. ck3. slT. zstep. ck3. slT.
  zstep. zstep. zstep. zstep. ck3. sl.
  pb_store Gpend (ds_pending_buf X1) 65536 (dl_Ab L) (ds_pending X1 - 4) (wrap8 len) ltac:(apply P.Zg_sto_emit.patb0).
  zstep. zstep. zstep. zstep. ck3. sl. zstep.
  pb_store Gpend (arr_set (ds_pending_buf X1) (ds_pending X1 - 4) (wrap8 len)) 65536 (dl_Ab L) (ds_pending X1 - 3) (wrap8 (Z.shiftr len 8)) ltac:(apply patbA1; lia).
  zstep. zstep. zstep. zstep. ck3. sl. zstep.
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X1) (ds_pending X1 - 4) (wrap8 len)) (ds_pending X1 - 3) (wrap8 (Z.shiftr len 8))) 65536 (dl_Ab L) (ds_pending X1 - 2)
    (wrap8 (Z.lnot len)) ltac:(apply P.Zg_sto_emit.patb2; lia).
  (* 1.4: sd s2,192(sp) (len to slot 192) sits between the check and srlw *)
  zstep. zstep. zstep. zstep. ck3. sl. zstep. zstep.
  pb_store Gpend (arr_set (arr_set (arr_set (ds_pending_buf X1) (ds_pending X1 - 4) (wrap8 len)) (ds_pending X1 - 3) (wrap8 (Z.shiftr len 8))) (ds_pending X1 - 2) (wrap8 (Z.lnot len)))
    65536 (dl_Ab L) (ds_pending X1 - 1) (wrap8 (Z.shiftr (wrap32 (Z.lnot len)) 8)) ltac:(apply patbA3; lia).

  zstep. slT. zstep.
  (* 1.4: add a0,s11,56 + its shadow check; mv s7,s6; mv s2,s5; sd s3,168(sp); sd s0,200(sp); ld s6,0(a0); mv a0,s6;
     jal. The two slot stores come after the pending stores, so the groups are carried to the call's memory. *)
  zstep. ck3. slT. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  tr_groupsA MUfP. clear MUfP.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST2 : DST haI asegs mm L X2) end.
  { subst X2. unfold sb_patch. cbv zeta.
    constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| unfold dpend; dsred; exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0]. }
  clear GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend. clear GA.
  call (TRFB Σ L X2 lo).
  1:{ exact ST2. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. } 1:{ exact LV. }
  1:{ rewrite EU. assumption. } 1:{ rewrite EU. unfold ZA_TRFBITS_STACK. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ exact BI2. } 1:{ exact RPB3. } 1:{ reflexivity. }
  fold X3 in POST. rewrite EU in PC. name_mem mC.
  pose proof IO as IO'. destruct IO' as [_ NO0 _ _ _ _ _ _ _ _ SEPos _ _ _ SEPob SEPoS _]. unfold apart in SEPos, SEPob, SEPoS.
  assert (OUT2 : dout asegs mC L rest0 (ds_strm X1))
    by (eapply dout_agree; [exact (unbox _ BOUT)| exact (unbox _ ROOM)|]; eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia]).
  apply evt_done. do 19 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact PC|]. split; [assumption|]. split; [exact FRL|].
  split; [exact POST|]. split; [rewrite ES; unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact ZS|].
  split; [rewrite ES; exact OUT2| rewrite ES; exact ROOM].
Qed.
End EM.
