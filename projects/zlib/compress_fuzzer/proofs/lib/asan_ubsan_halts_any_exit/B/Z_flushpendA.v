(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_flushpend.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 239 of its 263 lines of code are new or changed and 136 lines of the source are left out. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_flushpend.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz SendModel FillWinModel RefDeflFast1 RefDeflFastM DeflateSafe.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_bkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Import asan_ubsan_halts_any_exit.Lib.WalkMem.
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
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Ltac pg := match goal with |- ?g => idtac g end.

Definition fpA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section FP.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.

Section W.
Variables (Σ : rts RT) (L : dlay) (d : deflate_state) (rest0 : list byte) (nin lo sp : Z).
Variables (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let S := dl_S L.
Let WF := fp_W L rest0 lo sp.
Let WF2 := [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)].
Hypothesis LO : lo + 128 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L nin (Z.of_nat (length rest0)) lo.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis AM : forall m', munch WF me m' -> wmono bsegs me m' -> ART RT Σ m'.

Hypothesis FPOK : fp_ok d.
Hypothesis PBL : ds_lit_bufsize d * 4 = 65536.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm d) < 2^31.
Hypothesis ROOM : (length (cs_out_rev (ds_strm (flush_pending d))) <= length rest0)%nat.
Let d1 := tr_flush_bits d.
Let flen := fp_len d1.

Lemma W_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma W_INb : In (dl_Ab L, 65536) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.

Let SH40 : word := wz (Z.shiftr (dl_As L + 40) 3 + SHB).
Let SH32s : word := wz (Z.shiftr (S + 32) 3 + SHB).
Let SH24s : word := wz (Z.shiftr (S + 24) 3 + SHB).
Let SH32 : word := wz (Z.shiftr (dl_As L + 32) 3 + SHB).

Lemma fp_w1 : forall (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (zp1 zp2 zp3 : list byte) (zresv : word),
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me ->
  DST haI bsegs me L d -> rw_cells bsegs me S (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh bsegs me S 14 ->
  dout bsegs me L rest0 (ds_strm d) ->
  (* 1.4 DEV: B 1.4 flush_pending (0x8b4f0) keeps len, the 64-bit min(pending, avail_out), in s4 (1.3.1: the
     32-bit min in s11), the pending shadow address in s8 (1.3.1: a3, spilled to 0(sp)), pending_out's address in s5
     (1.3.1: s4), next_out's shadow in s11 (1.3.1: s8); a0 = avail_out (lwu); a1 / a3 are the callee's *)
  evt bsegs (fun ms => exists (m1 : mem) (j0 : list byte) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F' fc',
      ms = MS (mkR (wz 0x8b55c) (wz (sp + -112)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 40)) (wz (cs_avail_out (ds_strm d))) x11 x12 x13 x14 x15 x16 x17
                   (wz S) (wz (S + 32)) (wz flen) s5 s6 (wz SHB) SH40 SH32s s10 s11 x28 x29 x30 x31)
              F' (wz 0x8b5a0) fc' None m1 (seg_rom bsegs)
      /\ munch WF me m1 /\ wmono bsegs me m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -112)
      /\ rw_cells bsegs m1 (sp + -112) (CB 8 j0 :: fpA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bsegs m1 S (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) /\ zsh bsegs m1 S 14
      /\ DST haI bsegs m1 L d1 /\ dout bsegs m1 L rest0 (ds_strm d))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_FLUSH_PENDING) fc None me (seg_rom bsegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LOW LV AM FPOK PBL RAO ROOM.
  intros until zresv. intros STK MI CC ST ZS ZSH OUT. unfold ZA_FLUSH_PENDING, fpA_saved. subst S SH40 SH32s SH24s SH32.
  destruct FPOK as [BI FPK]. rewrite PBL in BI, FPK. cbv zeta in FPK. destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  pose proof (P.Z_flushpend.tr_flush_bits_strm d) as ES. fold d1 in ES, RPB, RP, RPO0, RPO1.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. io_openA IO.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_Sb _ _ LAY) as SEP2. pose proof (la_sb _ _ LAY) as SEP3. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zb _ _ LAY) as SEP5.
  pose proof (io_os _ _ _ _ _ IO) as SEP6. pose proof (io_ob _ _ _ _ _ IO) as SEP7. pose proof (io_oS _ _ _ _ _ IO) as SEP8. unfold apart, sh_apart in SEP1, SEP2, SEP3, SEP4, SEP5, SEP6, SEP7, SEP8.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof W_INs as INs. pose proof W_INb as INb.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  unfold dout in OUT. pose proof (u8arr_bound bsegs me _ _ OUT) as OB.
  assert (OL0 : (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { pose proof ROOM as RM. rewrite (flush_pending_eq d) in RM. cbv zeta in RM. fold d1 flen in RM.
    destruct (flen =? 0); [rewrite ES in RM; exact RM|].
    unfold fp_tail in RM. cbv zeta in RM. rewrite ES in RM.
    destruct (ds_pending d1 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev in RM; lia. }
  pose proof (outv_length rest0 (ds_strm d) OL0) as OL.
  pose proof (munch_refl WF me) as MU. pose proof (wmono_refl bsegs me) as WM. subst WF. unfold fp_W in MU, AM.
  pose proof (munch_refl [(lo, sp)] me) as MUf.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  carve_frame 112%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  do 14 zstep.

  gF. zstep. zstep. al8 (dl_S L). gF.

  zstep. zstep. clear G1. zstep.

  zstep. ck3. sl. zs. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST0 : DST haI bsegs mm L d) by (apply (DST_agree haI bsegs me mm L d ST); eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; lia) end.
  clear MUf ST.
  call (TRFB Σ L d lo).
  1:{ exact ST0. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. } 1:{ exact LV. }
  1:{ rewrite EU112. assumption. } 1:{ rewrite EU112. unfold ZA_TRFBITS_STACK. lia. } 1:{ rewrite EU112. unfold USTACK_TOP. lia. }
  1:{ exact BI. } 1:{ exact RPB. } 1:{ reflexivity. }
  fold d1 in POST. clear ST0. rewrite EU112 in PC.
  pose proof POST as ST1. open_DST POST. open_A GA.

  gF. zstep. al8 (dl_As L). gF.

  zstep. ck3. sl.
  zstep. ck3. zs. sl. (* 1.4: pending is read whole (ld s4), 1.3.1 read its low word (lw) *)
  zs.
  assert (EL : flen = if cs_avail_out (ds_strm d) <? ds_pending d1 then cs_avail_out (ds_strm d) else ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. reflexivity. }
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1) by (rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
  (* 1.4: bltu s4 (pending), a0 (avail_out) keeps pending when it is the smaller, else mv s4, a0 *)
  eapply (evt_cut bsegs (fun ms' => ms' = _)).
  { zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (cs_avail_out (ds_strm d) <? ds_pending d1) with false in EL by (symmetry; apply Z.ltb_ge; lia).
      replace (wz (ds_pending d1)) with (wz flen) by (f_equal; lia). apply evt_done. reflexivity.
    - zstep.
      replace (wz (cs_avail_out (ds_strm d))) with (wz flen)
        by (f_equal; destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
      apply evt_done. reflexivity. }
  intros ms' ->.
  apply evt_done. do 18 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact FR|].
  split; [exact ZS|]. split; [assumption|]. split; [exact ST1| exact OUT].
Qed.

Definition fpR (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x26 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -112)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 40)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (dl_S L)) (wz (dl_S L + 32))
      x20 x21 x22 (wz SHB) x24 SH32s x26 x27 x28 x29 x30 x31.

Definition fp_retA (ra : word) (m1 : mem) : machine_state -> Prop :=
  fun ms => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F' fc',
    ms = MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (ret_pc ra) fc' None m1 (seg_rom bsegs)
    /\ stk bsegs m1 lo sp.

Lemma fp_w1r : forall (ra x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (m1 : mem) (j0 : list byte),
  flen = 0 -> mem_inv bsegs m1 ->
  rw_cells bsegs m1 (sp + -112) (CB 8 j0 :: fpA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) -> stk bsegs m1 lo (sp + -112) ->
  evt bsegs (fp_retA ra m1)
    (MS (fpR (wz 0x8b55c) x5 x6 x7 (wz (cs_avail_out (ds_strm d))) x11 x12 x13 x14 x15 x16 x17 (wz flen) s5 s6 SH40 s10 s11 x28 x29 x30 x31) F (wz 0x8b5a0) fc None m1 (seg_rom bsegs)).
Proof using LO LOS SPH.
  clear ROOM AM LV LOW IO BEL FPOK PBL RAO. intros until j0. intros F0 MI FR STK. unfold fpR, fpA_saved in *. subst SH40 SH32s SH24s SH32. rewrite F0.
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; lia).
  zstep. if_true. do 14 zstep.
  release_frame FR STK sp. zstep.
  apply evt_done. unfold fp_retA. do 17 eexists. split; [reflexivity| exact STK].
Qed.

Lemma fp_w1m : forall (ra x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (m1 : mem) (j0 : list byte) (zp1 zp2 zp3 : list byte) (zresv : word)
    (h1 h2 h3 h4 h5 : list byte),
  0 < flen -> mem_inv bsegs m1 -> munch WF me m1 -> wmono bsegs me m1 -> stk bsegs m1 lo (sp + -112) ->
  rw_cells bsegs m1 (sp + -112) (CB 8 j0 :: fpA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells bsegs m1 (dl_S L) (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh bsegs m1 (dl_S L) 14 ->
  rw_cells bsegs m1 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5) -> DST haI bsegs m1 L d1 -> dout bsegs m1 L rest0 (ds_strm d) ->
  evt bsegs (fun ms => exists (m2 : mem) (x5' x6' x7' x14' x15' x16' x17' x28' x29' x30' x31' : word) F' fc',
      ms = MS (fpR (wz 0x8b5dc) x5' x6' x7' (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm d))))) (wz (dl_Ab L + ds_pending_out d1)) (wz flen) x13
                    x14' x15' x16' x17' (wz flen) (wz (dl_As L + 32)) (wz (dl_S L + 24)) SH40 SH32 SH24s x28' x29' x30' x31')
              F' (wz e_asan_memcpy) fc' None m2 (seg_rom bsegs)
      /\ munch WF me m2 /\ wmono bsegs me m2 /\ mem_inv bsegs m2 /\ stk bsegs m2 lo (sp + -112)
      /\ rw_cells bsegs m2 (sp + -112) (CB 8 j0 :: fpA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bsegs m2 (dl_S L) (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) /\ zsh bsegs m2 (dl_S L) 14
      /\ rw_cells bsegs m2 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5) /\ DST haI bsegs m2 L d1 /\ dout bsegs m2 L rest0 (ds_strm d))
    (MS (fpR (wz 0x8b55c) x5 x6 x7 (wz (cs_avail_out (ds_strm d))) x11 x12 x13 x14 x15 x16 x17 (wz flen) s5 s6 SH40 s10 s11 x28 x29 x30 x31) F (wz 0x8b5a0) fc None m1 (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LOW LV AM FPOK PBL RAO ROOM.
  intros until h5. intros F0 MI MU WM STK FR ZS ZSH GA ST OUT. unfold fpR, fpA_saved, e_asan_memcpy in *. subst SH40 SH32s SH24s SH32.
  destruct FPOK as [BI FPK]. rewrite PBL in BI, FPK. cbv zeta in FPK. destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  pose proof (P.Z_flushpend.tr_flush_bits_strm d) as ES. fold d1 in ES, RPB, RP, RPO0, RPO1.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. io_openA IO.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (io_os _ _ _ _ _ IO) as SEP6. pose proof (io_oS _ _ _ _ _ IO) as SEP8.
  unfold apart, sh_apart in SEP1, SEP4, SEP6, SEP8.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof W_INs as INs. pose proof W_INb as INb. subst WF. unfold fp_W in MU, AM.
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; lia).
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia. }
  unfold dout in OUT. pose proof (u8arr_bound bsegs m1 _ _ OUT) as OB.
  assert (OL0 : (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { pose proof ROOM as RM. rewrite (flush_pending_eq d) in RM. cbv zeta in RM. fold d1 flen in RM.
    destruct (flen =? 0); [rewrite ES in RM; exact RM|].
    unfold fp_tail in RM. cbv zeta in RM. rewrite ES in RM.
    destruct (ds_pending d1 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev in RM; lia. }
  pose proof (outv_length rest0 (ds_strm d) OL0) as OL.
  pose proof (munch_refl [(lo, sp)] m1) as MUf.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold dsA_cells in GA.
  zhide.
  zstep. brF.
  zstep. ck3. sl.
  (* 1.4: no spill of the pending shadow address to 0(sp) here (it stays in s8) *)
  zstep. ck3. sl.
  zs. zs. zstep. (* 1.4: mv a2, s4 (1.3.1 first zero-extended len into s5) *)
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST2 : DST haI bsegs mm L d1) by (apply (DST_agree haI bsegs m1 mm L d1 ST); eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; lia) end.
  apply evt_done. do 14 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact FR|].
  split; [unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haI]; exact ZS|]. split; [assumption|].
  split; [unfold dsA_cells; exact GA|]. split; [exact ST2| unfold dout; exact OUT].
Qed.

Lemma fp_w2 : forall (ra x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (me2 : mem) (j0 : list byte) (zp1 zp2 zp3 : list byte) (zresv : word)
    (h1 h2 h3 h4 h5 : list byte),
  0 < flen -> mem_inv bsegs me2 -> (forall m', munch WF2 me2 m' -> wmono bsegs me2 m' -> ART RT Σ m') ->
  rw_cells bsegs me2 (sp + -112) (CB 8 j0 :: fpA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) -> stk bsegs me2 lo (sp + -112) ->
  rw_cells bsegs me2 (dl_S L) (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh bsegs me2 (dl_S L) 14 ->
  rw_cells bsegs me2 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5) ->
  evt bsegs (fun ms => exists m3, fp_retA ra m3 ms /\ munch WF2 me2 m3 /\ wmono bsegs me2 m3 /\ mem_inv bsegs m3
      /\ rw_cells bsegs m3 (dl_S L) (zs_call_cells haI L (ds_strm (fp_tail d1 flen)) zp1 zp2 zp3 zresv) /\ zsh bsegs m3 (dl_S L) 14
      /\ (exists k1 k2 k3 k4 k5, rw_cells bsegs m3 (dl_As L) (dsA_cells L (fp_tail d1 flen) k1 k2 k3 k4 k5)))
    (MS (fpR (wz 0x8b5dc) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz flen) (wz (dl_As L + 32)) (wz (dl_S L + 24)) SH40 SH32 SH24s x28 x29 x30 x31)
        F (wz 0x8b5dc) fc None me2 (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LOW LV FPOK PBL RAO ROOM.
  intros until h5. intros F0 MI AM2 FR STK ZS ZSH GA. unfold fpR, fpA_saved in *. subst SH40 SH32s SH24s SH32.
  destruct FPOK as [BI FPK]. rewrite PBL in BI, FPK. cbv zeta in FPK. destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  pose proof (P.Z_flushpend.tr_flush_bits_strm d) as ES. fold d1 in ES, RPB, RP, RPO0, RPO1.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. io_openA IO.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof W_INs as INs. pose proof W_INb as INb. subst WF2.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia. }
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; lia).
  assert (OL0 : (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { pose proof ROOM as RM. rewrite (flush_pending_eq d) in RM. cbv zeta in RM. fold d1 flen in RM.
    destruct (flen =? 0); [rewrite ES in RM; exact RM|].
    unfold fp_tail in RM. cbv zeta in RM. rewrite ES in RM.
    destruct (ds_pending d1 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev in RM; lia. }
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2) as MU.
  pose proof (wmono_refl bsegs me2) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold dsA_cells in GA.
  zhide.

  zs. zstep. gF. gF. gF. zstep. sl. zs.

  zstep. sl. zs. zstep. gF. gF. gF. zstep. sl. zs.

  zstep. ck3. sl. zs. zs. zs.

  zstep. sl. zs. zs. zs.

  zstep. sl. zs. zs. zs. (* 1.4: lbu a0,0(s8); 1.3.1 first reloaded the shadow address from 0(sp) *)
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    do 14 zstep. release_frame FR STK sp. zstep.
    apply evt_done. eexists. split; [unfold fp_retA; do 17 eexists; split; [reflexivity| exact STK]|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite ES.
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
  -
    zstep. ck3. sl. zstep. sl. zs. zs.
    do 14 zstep. release_frame FR STK sp. zstep.
    apply evt_done. eexists. split; [unfold fp_retA; do 17 eexists; split; [reflexivity| exact STK]|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with true by (symmetry; apply Z.eqb_eq; lia). rewrite ES.
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
Qed.
End W.
End FP.
