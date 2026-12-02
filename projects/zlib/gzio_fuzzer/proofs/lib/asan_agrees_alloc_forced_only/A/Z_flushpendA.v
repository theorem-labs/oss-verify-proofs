(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/R_deallocate.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 239 of its 263 lines of code are new or changed and 375 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_flushpendA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_flushpend.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz SendModel FillWinModel RefDeflFast1 RefDeflFastM DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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

(** flush_pending no longer saves s10; sp+0 holds a junk word j0 *)
Definition fpA_saved (j0 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 j0; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma fpA_bytes_le_nonneg : forall bs : list byte, (0 <= bytes_le_to_Z bs)%Z.
Proof.
  induction bs as [|b r IH]; cbn [bytes_le_to_Z]; [lia|].
  pose proof (bv_unsigned_in_range 8 b) as HB. apply Z.lor_nonneg. split; [lia|]. apply Z.shiftl_nonneg. exact IH.
Qed.

Lemma fpA_rt_bytes : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b r IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (fpA_bytes_le_nonneg r) as HX. pose proof (bv_unsigned_in_range 8 b) as HB. unfold bv_modulus in HB.
  set (X := bytes_le_to_Z r) in *.
  assert (E : Z.lor (bv_unsigned b) (Z.shiftl X 8) = (bv_unsigned b + X * 2^8)%Z).
  { rewrite Z.shiftl_mul_pow2 by lia. symmetry. apply Z.add_nocarry_lor. apply Z.bits_inj'. intros n Hn.
    rewrite Z.land_spec, Z.bits_0. destruct (Z.ltb_spec n 8).
    - rewrite Z.mul_pow2_bits_low by lia. rewrite andb_false_r. reflexivity.
    - assert (Hb : Z.testbit (bv_unsigned b) n = false).
      { rewrite <- (Z.mod_small (bv_unsigned b) (2^8)) by lia. apply Z.mod_pow2_bits_high. lia. }
      rewrite Hb. reflexivity. }
  rewrite E. f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 (bv_unsigned b + X * 2^8)) with ((bv_unsigned b + X * 2^8) mod 2^8)%Z.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia.
  - rewrite Z.shiftr_div_pow2 by lia. rewrite Z.add_comm, Z.div_add_l by lia.
    rewrite (Z.div_small (bv_unsigned b)) by lia. rewrite Z.add_0_r. exact IH.
Qed.

Lemma fpA_rw_cells_CB8 : forall segs m A bs post, rw_cells segs m A (CB 8 bs :: post) -> exists j0, rw_cells segs m A (C8 j0 :: post).
Proof.
  intros segs m A bs post [[Hwf Hb] Hw]. exists (le_bytes_to_word bs).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in *. destruct Hwf as [Hl Hwf2].
  assert (HE : le8 (le_bytes_to_word bs) = bs).
  { unfold le8, word_to_le_bytes, le_bytes_to_word. rewrite Z_to_bv_unsigned.
    pose proof (Z_to_le_bytes_mod 8 (bytes_le_to_Z bs) 64 ltac:(lia)) as M. pose proof (fpA_rt_bytes bs) as R. rewrite Hl in R.
    etransitivity; [exact M | exact R]. }
  split; [split; [split; [exact I | exact Hwf2] | change (bytes_at segs m A (le8 (le_bytes_to_word bs) ++ cells_bytes post)); rewrite HE; exact Hb] | exact Hw].
Qed.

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
Hypothesis IO : dio_sep haI L nin (Z.of_nat (length rest0)) lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis AM : forall m', munch WF me m' -> wmono asegs me m' -> ART RT Σ m'.

Hypothesis FPOK : fp_ok d.
Hypothesis PBL : ds_lit_bufsize d * 4 = 65536.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm d) < 2^31.
Hypothesis ROOM : (length (cs_out_rev (ds_strm (flush_pending d))) <= length rest0)%nat.
Let d1 := tr_flush_bits d.
Let flen := fp_len d1.

Lemma W_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.
Lemma W_INb : In (dl_Ab L, 65536) (rt_live RT Σ). Proof using LV. apply LV. left. reflexivity. Qed.

Lemma fp_w1 : forall (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0) (zp1 zp2 zp3 : list byte) (zresv : word),
  stk asegs me lo sp -> mem_inv asegs me -> client_consts me ->
  DST haI asegs me L d -> rw_cells asegs me S (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh asegs me S 14 ->
  dout asegs me L rest0 (ds_strm d) ->
  evt asegs (fun ms => exists (m1 : mem) (j0 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F' (fc' : fcsr0),
      ms = MS (mkR (wz 0x921b0) (wz (sp + -96)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 40)) (wz (cs_avail_out (ds_strm d1))) x11 x12 x13 x14 x15 x16 x17
                   (wz (S + 32)) (wz flen) (wz S) s5 (wz SHB) (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (Z.shiftr (S + 32) 3 + SHB)) s9 s10 s11 x28 x29 x30 x31)
              F' (wz 0x921e8) fc' None m1 (seg_rom asegs)
      /\ munch WF me m1 /\ wmono asegs me m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -96)
      /\ rw_cells asegs m1 (sp + -96) (fpA_saved j0 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) /\ zsh asegs m1 S 14
      /\ DST haI asegs m1 L d1 /\ dout asegs m1 L rest0 (ds_strm d))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_FLUSH_PENDING) fc None me (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LOW LV AM FPOK PBL RAO ROOM.
  pose proof W_INs as INs. pose proof W_INb as INb.
  intros until zresv. intros STK MI CC ST ZS ZSH OUT. unfold ZA_FLUSH_PENDING, fpA_saved. subst S.
  destruct FPOK as [BI FPK]. rewrite PBL in BI, FPK. cbv zeta in FPK. destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  pose proof (P.Z_flushpend.tr_flush_bits_strm d) as ES. fold d1 in ES, RPB, RP, RPO0, RPO1.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. io_openA IO.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_Sb _ _ LAY) as SEP2. pose proof (la_sb _ _ LAY) as SEP3. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zb _ _ LAY) as SEP5.
  pose proof (io_os _ _ _ _ _ _ IO) as SEP6. pose proof (io_ob _ _ _ _ _ _ IO) as SEP7. pose proof (io_oS _ _ _ _ _ _ IO) as SEP8. unfold apart, sh_apart in SEP1, SEP2, SEP3, SEP4, SEP5, SEP6, SEP7, SEP8.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU96 : bv_unsigned (wz (sp + -96)) = sp + -96) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  unfold dout in OUT. pose proof (u8arr_bound asegs me _ _ OUT) as OB.
  assert (OL0 : (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { pose proof ROOM as RM. rewrite (flush_pending_eq d) in RM. cbv zeta in RM. fold d1 flen in RM.
    destruct (flen =? 0); [rewrite ES in RM; exact RM|].
    unfold fp_tail in RM. cbv zeta in RM. rewrite ES in RM.
    destruct (ds_pending d1 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev in RM; lia. }
  pose proof (outv_length rest0 (ds_strm d) OL0) as OL.
  pose proof (munch_refl WF me) as MU. pose proof (wmono_refl asegs me) as WM. subst WF. unfold fp_W in MU, AM.
  pose proof (munch_refl [(lo, sp)] me) as MUf.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  carve_frame 96%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 96 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  do 13 zstep.
  zstep. zstep. clear G1. zstep.
  zstep. zstep. ck3. brF. zs. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST0 : DST haI asegs mm L d) by (apply (DST_agree haI asegs me mm L d ST); eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; lia) end.
  clear MUf ST.
  call (TRFB Σ L d lo).
  1:{ exact ST0. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. } 1:{ exact LV. }
  1:{ rewrite EU96. assumption. } 1:{ rewrite EU96. unfold ZA_TRFBITS_STACK. lia. } 1:{ rewrite EU96. unfold USTACK_TOP. lia. }
  1:{ exact BI. } 1:{ exact RPB. } 1:{ reflexivity. }

  fold d1 in POST. clear ST0. rewrite EU96 in PC.
  pose proof POST as ST1. open_DST POST. open_A GA.
  zstep. ck3. sl.
  zstep. ck3. rd_lo4 GA 40%nat. zs. sl.
  zs.
  assert (EL : flen = if cs_avail_out (ds_strm d) <? ds_pending d1 then cs_avail_out (ds_strm d) else ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. reflexivity. }
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1) by (rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
  eapply (evt_cut asegs (fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F' (fc' : fcsr0),
      ms' = MS (mkR (wz 0x921b0) (wz (sp + -96)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 40)) (wz (cs_avail_out (ds_strm d1))) x11 x12 x13 x14 x15 x16 x17
                   (wz (dl_S L + 32)) (wz flen) (wz (dl_S L)) s5 (wz SHB) (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) s9 s10 s11 x28 x29 x30 x31)
              F' (wz 0x921e8) fc' None _ (seg_rom asegs))).
  { zstep. if_cases K; zify_cond K.
    - assert (HL : ds_pending d1 < cs_avail_out (ds_strm d)) by (clear EL; lia).
      assert (EL2 : (cs_avail_out (ds_strm d) <? ds_pending d1) = false) by (rewrite Z.ltb_ge; lia).
      rewrite EL2 in EL.
      apply evt_done. do 16 eexists. replace (wz flen) with (wz (ds_pending d1)) by (f_equal; lia). try rewrite ES. reflexivity.
    - assert (HL : cs_avail_out (ds_strm d) <= ds_pending d1) by (clear EL; lia).
      assert (EF : wz flen = wz (cs_avail_out (ds_strm d))) by (f_equal; rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
      zstep. apply evt_done. do 16 eexists. rewrite EF. try rewrite ES. reflexivity. }
  intros ms' (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & G' & gc' & ->).
  destruct (fpA_rw_cells_CB8 _ _ _ _ _ FR) as [j0' FR'].
  apply evt_done. do 18 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact FR'|].
  split; [exact ZS|]. split; [assumption|]. split; [exact ST1| exact OUT].
Qed.

Definition fpR (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x25 x26 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -96)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 40)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (dl_S L + 32)) x19
      (wz (dl_S L)) x21 (wz SHB) (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) x25 x26 s11 x28 x29 x30 x31.

Definition fp_retA (ra : word) (m1 : mem) : machine_state -> Prop :=
  fun ms => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F' (fc' : fcsr0),
    ms = MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (ret_pc ra) fc' None m1 (seg_rom asegs)
    /\ stk asegs m1 lo sp.

Lemma fp_w1r : forall (ra j0 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m1 : mem),
  flen = 0 -> mem_inv asegs m1 ->
  rw_cells asegs m1 (sp + -96) (fpA_saved j0 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) -> stk asegs m1 lo (sp + -96) ->
  evt asegs (fp_retA ra m1)
    (MS (fpR (wz 0x921b0) x5 x6 x7 (wz (cs_avail_out (ds_strm d1))) x11 x12 x13 x14 x15 x16 x17 (wz flen) s5 s9 s10 x28 x29 x30 x31) F (wz 0x921e8) fc None m1 (seg_rom asegs)).
Proof using LO LOS SPH.
  clear ROOM AM LV LOW IO BEL FPOK PBL RAO. intros until m1. intros F0 MI FR STK. unfold fpR, fpA_saved in *. rewrite F0.
  assert (EU96 : bv_unsigned (wz (sp + -96)) = sp + -96) by (apply unsigned_lit; lia).
  zstep. if_true. do 12 zstep.
  release_frame FR STK sp. zstep.
  apply evt_done. unfold fp_retA. do 17 eexists. split; [reflexivity| exact STK].
Qed.

Lemma fp_w1m : forall (ra x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m1 : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (h1 h2 h3 h4 h5 : list byte),
  0 < flen -> mem_inv asegs m1 -> munch WF me m1 -> wmono asegs me m1 ->
  rw_cells asegs m1 (dl_S L) (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh asegs m1 (dl_S L) 14 ->
  rw_cells asegs m1 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists (x5' x6' x7' x13' x14' x15' x16' x17' x28' x29' x30' x31' : word) F' (fc' : fcsr0),
      ms = MS (fpR (wz 0x92224) x5' x6' x7' (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm d))))) (wz (dl_Ab L + ds_pending_out d1)) (wz flen)
                    x13' x14' x15' x16' x17' (wz flen) (wz (dl_As L + 32)) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) s10 x28' x29' x30' x31')
              F' (wz e_asan_memcpy) fc' None m1 (seg_rom asegs))
    (MS (fpR (wz 0x921b0) x5 x6 x7 (wz (cs_avail_out (ds_strm d1))) x11 x12 x13 x14 x15 x16 x17 (wz flen) s5 s9 s10 x28 x29 x30 x31) F (wz 0x921e8) fc None m1 (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LOW LV AM FPOK PBL RAO ROOM.
  intros until h5. intros F0 MI MU WM ZS ZSH GA. unfold fpR, e_asan_memcpy in *.
  destruct FPOK as [BI FPK]. rewrite PBL in BI, FPK. cbv zeta in FPK. destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  pose proof (P.Z_flushpend.tr_flush_bits_strm d) as ES. fold d1 in ES, RPB, RP, RPO0, RPO1.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. io_openA IO.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof W_INs as INs. pose proof W_INb as INb. subst WF. unfold fp_W in MU, AM.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia. }
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold dsA_cells in GA.
  zstep. brF.
  zstep. ck3. sl. zstep. ck3. sl.
  zs. zs. zstep. zstep.
  rewrite ?Z.mod_small by lia.
  apply evt_done. do 14 eexists. reflexivity.
Qed.

Lemma fp_w2 : forall (ra j0 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (me2 : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (h1 h2 h3 h4 h5 : list byte),
  0 < flen -> mem_inv asegs me2 -> (forall m', munch WF2 me2 m' -> wmono asegs me2 m' -> ART RT Σ m') ->
  rw_cells asegs me2 (sp + -96) (fpA_saved j0 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) -> stk asegs me2 lo (sp + -96) ->
  rw_cells asegs me2 (dl_S L) (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh asegs me2 (dl_S L) 14 ->
  rw_cells asegs me2 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists m3, fp_retA ra m3 ms /\ munch WF2 me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3
      /\ rw_cells asegs m3 (dl_S L) (zs_call_cells haI L (ds_strm (fp_tail d1 flen)) zp1 zp2 zp3 zresv) /\ zsh asegs m3 (dl_S L) 14
      /\ (exists k1 k2 k3 k4 k5, rw_cells asegs m3 (dl_As L) (dsA_cells L (fp_tail d1 flen) k1 k2 k3 k4 k5)))
    (MS (fpR (wz 0x92224) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz flen) (wz (dl_As L + 32)) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) s10 x28 x29 x30 x31)
        F (wz 0x92224) fc None me2 (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LOW LV FPOK PBL RAO ROOM.
  intros until h5. intros F0 MI AM2 FR STK ZS ZSH GA. unfold fpR, fpA_saved in *.
  destruct FPOK as [BI FPK]. rewrite PBL in BI, FPK. cbv zeta in FPK. destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  pose proof (P.Z_flushpend.tr_flush_bits_strm d) as ES. fold d1 in ES, RPB, RP, RPO0, RPO1.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. io_openA IO.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof W_INs as INs. pose proof W_INb as INb. subst WF2.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia. }
  assert (EU96 : bv_unsigned (wz (sp + -96)) = sp + -96) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2) as MU.
  pose proof (wmono_refl asegs me2) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold dsA_cells in GA.
  zhide.
  zs. zs. zs. zs. zs. zs. zs.
  ck3. sl. zs. zs. zs.
  zstep. sl. zs. zs. zs.
  zstep. sl. zs. zs. zs.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    do 12 zstep. release_frame FR STK sp. zstep.
    apply evt_done. eexists. split; [unfold fp_retA; do 17 eexists; split; [reflexivity| exact STK]|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite ES.
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
  -
    zstep. ck3. sl. zstep. sl. zs. zs.
    do 12 zstep. release_frame FR STK sp. zstep.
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
