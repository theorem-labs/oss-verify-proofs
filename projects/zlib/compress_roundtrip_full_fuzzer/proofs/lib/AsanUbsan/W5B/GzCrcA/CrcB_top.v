(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/GzCrcA/CrcB_top.v from live:BOBGzCrcB/CrcB_top.v, source md5                                 , moved md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* reloc-p4gzb 31badbdcc6cd22ffebad22041508a033 *)
(** * GzCrcB.CrcB_top: crc32_z on gzio_fuzzer's ASan image, the assembled walk (gzio P2a) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBGzCrcB.CrcB_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcB_bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcB_last.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcB_mid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Local Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

(** the walk's ~crc (not, slli 32, srli 32) is the model's [crc_pre] *)
Lemma crc_pre_mach : forall c, 0 <= c < 2^64 -> Z.lxor c 18446744073709551615 mod 4294967296 =
  ubsan_halts.GzW.S1.cks.CkModel.crc_pre c.
Proof.
  intros c Hc. unfold ubsan_halts.GzW.S1.cks.CkModel.crc_pre, ubsan_halts.GzW.S1.cks.CkModel.M32. apply Z.bits_inj'.
    intros n Hn.
  change 4294967296 with (2^32). change 4294967295 with (Z.ones 32). change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_spec, Z.lnot_spec by lia. rewrite Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 32) as [H|H].
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.lxor_spec, Z.testbit_ones_nonneg by lia.
    replace (n <? 64) with true by (symmetry; apply Z.ltb_lt; lia). rewrite xorb_true_r, andb_true_r. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite andb_false_r. reflexivity.
Qed.

Lemma crc_bytes_range : forall bs c, 0 <= c < 2^32 -> 0 <= ubsan_halts.GzW.S1.cks.CkModel.crc_bytes c bs < 2^32.
Proof.
  induction bs as [|b bs IH]; intros c Hc; [exact Hc|].
  rewrite ubsan_halts.GzW.S1.cks.CkModel.crc_bytes_cons. apply IH. apply crc_byte_range. exact Hc.
Qed.

(** the braided middle's result ([crcB_mid]'s t6) is a CRC value *)
Lemma braid_mid_range : forall c (e : list byte), 0 <= c < 2^32 -> (20 <= length e)%nat ->
  0 <= ubsan_halts.GzW.S1.cks.CkModel.braid_last (ubsan_halts.GzW.S1.cks.CkModel.braid_state [c; 0; 0; 0; 0] (Z.to_nat
    (Z.of_nat (length e) / 20 - 1)) (map (fun b : byte => bv_unsigned b) e))
                     (ubsan_halts.GzW.S1.cks.CkModel.block (Z.to_nat (Z.of_nat (length e) / 20 - 1)) (map (fun b : byte
                       => bv_unsigned b) e)) < 2^32.
Proof.
  intros c e Hc Hl.
  assert (Hq : 1 <= Z.of_nat (length e) / 20 /\ 20 * (Z.of_nat (length e) / 20) <= Z.of_nat (length e))
    by (Z.div_mod_to_equations; lia).
  set (bs := map (fun b : byte => bv_unsigned b) e). set (i := Z.to_nat (Z.of_nat (length e) / 20 - 1)).
  assert (Hb : ubsan_halts.GzW.S1.cks.CkMathCrc.bytes bs) by apply bytes_map.
  assert (HL : (20 * S i <= length bs)%nat) by (unfold bs, i; rewrite length_map; lia).
  rewrite (ubsan_halts.GzW.S1.cks.CkMathCrc.braid_last_ok _ _ (ubsan_halts.GzW.S1.cks.CkModel.block i bs)
    (ubsan_halts.GzW.S1.cks.CkMathCrc.braid_state_ok i _ _ bs (ubsan_halts.GzW.S1.cks.CkMathCrc.lanes_ok_init c Hc) Hb
    ltac:(lia))
             (ubsan_halts.GzW.S1.cks.CkMathCrc.bytes_firstn _ _ (ubsan_halts.GzW.S1.cks.CkMathCrc.bytes_skipn _ _ Hb))
               (ubsan_halts.GzW.S1.cks.CkMathCrc.block_length i bs HL)).
  change (2^32) with 4294967296.
  apply ubsan_halts.GzW.S1.cks.CkXt.crc_fold_range; [apply ubsan_halts.GzW.S1.cks.CkXt.crc_fold_range; [exact Hc|] |];
    apply ubsan_halts.GzW.S1.cks.CkMathCrc.bytes_In.
  - apply ubsan_halts.GzW.S1.cks.CkMathCrc.bytes_firstn, Hb.
  - apply ubsan_halts.GzW.S1.cks.CkMathCrc.bytes_firstn, ubsan_halts.GzW.S1.cks.CkMathCrc.bytes_skipn, Hb.
Qed.

(** the epilogue at         (crc ^ 0xffffffff, the saved registers back, ret) and the post *)
Local Ltac crc_epi :=
  zstep; zstep; zstep;
  zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  lazymatch goal with FR : rw_cells _ _ (bv_unsigned ?sp + -144) _, STK : stk _ _ _ (bv_unsigned ?sp + -144) |- _ =>
    release_frame FR STK (bv_unsigned sp) end;
  zstep;
  apply evt_done; unfold crc32_z_postB; exn_15;
  split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption| eassumption].

Section TOP.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** From         (the CRC so far in a5, the bytes left at a1, their count in a2): the eight-byte loop, the tail
    loop, the epilogue, the post.  Both the short (< 23) and the braided path end here. *)
Lemma crcB_finish : forall (Σ : rts RT) (lo cc p : Z) (e : list byte) (mE m : mem)
    (ra gp tp t0 t1 t2 s0 s1 a0 a3 a4 a6 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (spe ra_ s0_ s1_ s2_ s3_ s4_ s5_ s6_ s7_ s8_ s9_ s10_ s11_ : word) (j40 : list byte) (F : bvmap 5 word) (fc : bv 32),
  ART RT Σ m -> mem_inv bosegs m -> shz_or RT Σ CRCB_CTAB 1024 ->
  0 <= cc < 2^32 -> 0 < p -> p + Z.of_nat (length e) < 2^47 ->
  bytes_at bosegs m p e -> acc bosegs m p (Z.of_nat (length e)) ->
  rw_cells bosegs m (bv_unsigned spe + -144)
    [CB 40 j40; C8 s11_; C8 s10_; C8 s9_; C8 s8_; C8 s7_; C8 s6_; C8 s5_; C8 s4_; C8 s3_; C8 s2_; C8 s1_; C8 s0_; C8 ra_] ->
  stk bosegs m lo (bv_unsigned spe + -144) -> 0 <= lo -> lo + 144 <= bv_unsigned spe -> bv_unsigned spe + 16 <= 2^47 ->
  munch [(lo, bv_unsigned spe)] mE m -> wmono bosegs mE m ->
  evt bosegs (crc32_z_postB ra_ spe gp tp s0_ s1_ s2_ s3_ s4_ s5_ s6_ s7_ s8_ s9_ s10_ s11_ F fc
               (Z.lxor (ubsan_halts.GzW.S1.cks.CkModel.crc_bytes cc (map (fun b : byte => bv_unsigned b) e))
                 ubsan_halts.GzW.S1.cks.CkModel.M32) lo mE)
      (MS (mkR ra (wz (bv_unsigned spe + -144)) gp tp t0 t1 t2 s0 s1 a0 (wz p) (wz (Z.of_nat (length e))) a3 a4
               (wz cc) a6 (wz SHB) (wz CRCB_CTAB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xb24))) fc None m (seg_rom bosegs)).
Proof using AF.
  intros until fc. intros HA MI ORc RC PP PH BY ACC FR STK LO0 LO TOP MU WM.
  assert (ESP : bv_unsigned (wz (bv_unsigned spe + -144)) = bv_unsigned spe + -144) by (apply unsigned_lit; lia).
  unfold CRCB_CTAB.
  zstep. zstep. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
  - (* fewer than 8: the tail loop only *)
    zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
    + (* none *)
      destruct e as [|? ?]; [|cbn in K0; lia]. cbn [map ubsan_halts.GzW.S1.cks.CkModel.crc_bytes fold_left].
      crc_epi.
    + zstep. zstep. replace (wz (-1)) with (wz M1) by (apply bv_eq; reflexivity). 
      eapply evt_cut;
        [ eapply (crcB_tail_loop RT AF Σ m HA MI ORc (length e - 1) p cc e); [lia| exact RC| exact PP| lia| exact BY| exact ACC] |].
      cbv beta. intros ms1 (a3' & a6' & ->).
      pose proof (crc_bytes_range (map (fun b : byte => bv_unsigned b) e) _ RC) as RF.
      crc_epi.
  - (* 8 or more: the eight-byte loop, then the tail *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    replace (SHB + Z.shiftr p 3) with (Z.shiftr (p + 0) 3 + SHB) by (rewrite Z.add_0_r; lia).
    assert (EN : length e = (8 * S (length e / 8 - 1) + length e mod 8)%nat).
    { pose proof (Nat.div_mod_eq (length e) 8) as E. assert (1 <= length e / 8)%nat by (apply Nat.div_le_lower_bound; lia). lia. }
    set (N := (8 * S (length e / 8 - 1))%nat).
    replace (ubsan_halts.GzW.S1.cks.CkModel.crc_bytes cc (map (fun b : byte => bv_unsigned b) e))
      with (ubsan_halts.GzW.S1.cks.CkModel.crc_bytes (ubsan_halts.GzW.S1.cks.CkModel.crc_bytes cc (map (fun b : byte =>
        bv_unsigned b) (firstn N e)))
                         (map (fun b : byte => bv_unsigned b) (skipn N e)))
      by (rewrite <- ubsan_halts.GzW.S1.cks.CkModel.crc_bytes_app, <- map_app, firstn_skipn; reflexivity).
    replace (wz (-1)) with (wz M1) by (apply bv_eq; reflexivity). replace (wz (-2)) with (wz M2) by (apply bv_eq; reflexivity). 
    eapply evt_cut;
      [ eapply (crcB_loop8 RT AF Σ m HA MI ORc (length e / 8 - 1) (length e mod 8) p 0 cc e);
        [exact EN| apply Nat.mod_upper_bound; lia| exact RC| exact PP| lia| lia| rewrite Z.add_0_r; exact BY| rewrite Z.add_0_r; exact ACC] |].
    cbv beta. intros ms1 (a0' & a3' & a4' & s0' & t5' & t6' & ->). fold N.
    set (c1 := ubsan_halts.GzW.S1.cks.CkModel.crc_bytes cc (map (fun b : byte => bv_unsigned b) (firstn N e))).
    zstep.
    pose proof (crc_bytes_range (map (fun b : byte => bv_unsigned b) (firstn N e)) _ RC) as RC1. fold c1 in RC1.
    zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
    + (* no tail *)
      rewrite (skipn_all2 e) by lia. cbn [map]. change (ubsan_halts.GzW.S1.cks.CkModel.crc_bytes c1 []) with c1.
      crc_epi.
    + (* the tail *)
      zstep. zstep.
      replace (length e mod 8)%nat with (length (skipn N e)) by (rewrite length_skipn; lia).
      pose proof BY as BY'. rewrite <- (firstn_skipn N e) in BY'.
      apply (proj1 (bytes_at_app bosegs m p (firstn N e) (skipn N e))) in BY'. destruct BY' as (_ & BYs).
      rewrite length_firstn in BYs. replace (p + Z.of_nat (Nat.min N (length e))) with (p + (0 + Z.of_nat N)) in BYs by lia.
      replace (wz (-1)) with (wz M1) by (apply bv_eq; reflexivity). 
      eapply evt_cut;
        [ eapply (crcB_tail_loop RT AF Σ m HA MI ORc (length (skipn N e) - 1) (p + (0 + Z.of_nat N)) c1 (skipn N e));
          [rewrite length_skipn; lia| exact RC1| lia| rewrite length_skipn; lia| exact BYs|] |].
      { exact (acc_sub bosegs m p (Z.of_nat (length e)) (p + (0 + Z.of_nat N)) (Z.of_nat (length (skipn N e))) ACC
                 ltac:(lia) ltac:(rewrite length_skipn; lia)). }
      cbv beta. intros ms2 (a3'' & a6'' & ->).
      pose proof (crc_bytes_range (map (fun b : byte => bv_unsigned b) (skipn N e)) _ RC1) as RF.
      crc_epi.
Qed.

(** after [crcB_mid] from P over e: the bytes past the blocks go to [crcB_finish] (RB: the middle's CRC range) *)
Local Ltac mid_tail Σ lo P e m AM :=
  cbv beta;
  let ms1 := fresh "ms1" in let a2' := fresh "a2'" in let m1 := fresh "m1" in let HM := fresh "HM" in
  intros ms1 (? & ? & ? & ? & ? & ? & ? & a2' & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?
              & m1 & HM);
  cbv zeta in HM;
  let A2 := fresh "A2" in let MU1 := fresh "MU1" in let WM1 := fresh "WM1" in let MI1 := fresh "MI1" in
  let STK1 := fresh "STK1" in let FR1 := fresh "FR1" in let BY1 := fresh "BY1" in let ACC1 := fresh "ACC1" in
  destruct HM as (-> & A2 & MU1 & WM1 & MI1 & STK1 & FR1 & BY1 & ACC1);
  let HA1 := fresh "HA1" in pose proof (AM m1 MU1 WM1) as HA1;
  let Hq := fresh "Hq" in
  assert (Hq : 1 <= Z.of_nat (length e) / 20 /\ 20 * (Z.of_nat (length e) / 20) <= Z.of_nat (length e))
    by (Z.div_mod_to_equations; lia);
  let Le := fresh "Le" in
  assert (Le : Z.of_nat (length (skipn (Z.to_nat (20 * (Z.of_nat (length e) / 20))) e))
               = Z.of_nat (length e) - 20 * (Z.of_nat (length e) / 20)) by (rewrite length_skipn; lia);
  replace a2' with (wz (Z.of_nat (length (skipn (Z.to_nat (20 * (Z.of_nat (length e) / 20))) e))))
    by (apply bv_eq; rewrite A2, unsigned_lit by lia; exact Le);
  rewrite <- Le in ACC1;
  unfold CRCB_LBX;
  eapply (crcB_finish Σ lo _ (P + 20 * (Z.of_nat (length e) / 20)) (skipn (Z.to_nat (20 * (Z.of_nat (length e) / 20))) e) m m1);
  try eassumption; lia.

Lemma crc32_z_specB : crc32_z_stmtB RT.
Proof using AF.
  unfold crc32_z_stmtB. intros until m. intros MI CC HA LOW STK LO TOP RC PB BH DJ BY ACC -> -> ->.
  unfold ZB_CRC32_Z, ZB_CRC32Z_STACK in *.
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp)] m) as MUf.
  assert (AM : forall m', munch [(lo, bv_unsigned sp)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| apply wclient_nil]. }
  pose proof (shz_or_lits RT AF Σ CRCB_CTAB 1024 1024 ltac:(do 15 right; left; reflexivity) ltac:(unfold CRCB_CTAB; lia)
                ltac:(reflexivity) ltac:(reflexivity) ltac:(lia)) as ORc.
  pose proof (shz_or_lits RT AF Σ CRCB_BTAB 4096 4096 ltac:(do 16 right; left; reflexivity) ltac:(unfold CRCB_BTAB; lia)
                ltac:(reflexivity) ltac:(reflexivity) ltac:(lia)) as ORb.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp + -144) by (apply unsigned_lit; lia).
  carve_frame 144%nat STK.
  (* the prologue: ra, s0..s11 saved *)
  zstep. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
  (* buf != NULL *)
  zstep. brF.
  zstep. zstep. clear G1. zstep. zstep. zstep. clear G2. zstep. zstep. zstep. zstep.
  (* the facts the loops take, on the memory after the prologue *)
  pose proof (AM m0 MU WM) as HA0.
  pose proof (acc_transport1 _ _ m m0 B (Z.of_nat (length d)) ACC MUf ltac:(lia) ltac:(lia)
                ltac:(unfold shad, SHB; Z.div_mod_to_equations; lia)) as ACC0.
  clear ACC.
  rewrite (crc_pre_mach crc RC).
  pose proof (ubsan_halts.GzW.S1.cks.CkMathCrc.crc_pre_range crc) as Rc0.
  (* the result is the braided model's *)
  rewrite <- crc32_spec_upd, <- (ubsan_halts.GzW.S1.cks.CkMathCrc.crc32_z_model_spec B crc (map (fun b : byte =>
    bv_unsigned b) d)) by apply bytes_map.
  unfold ubsan_halts.GzW.S1.cks.CkModel.crc32_z_model. cbv zeta.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* len < 23: the bytewise loops only *)
    replace (ubsan_halts.GzW.S1.cks.CkModel.Zlen (map (fun b : byte => bv_unsigned b) d) <? 23) with true
      by (symmetry; apply Z.ltb_lt; unfold ubsan_halts.GzW.S1.cks.CkModel.Zlen; rewrite length_map; lia).
    cbn [fst snd].
    eapply (crcB_finish Σ lo (ubsan_halts.GzW.S1.cks.CkModel.crc_pre crc) B d m m0); try eassumption; lia.
  - (* len >= 23: the alignment bytes, the braided blocks, the last block, then the bytewise loops *)
    replace (ubsan_halts.GzW.S1.cks.CkModel.Zlen (map (fun b : byte => bv_unsigned b) d) <? 23) with false
      by (symmetry; apply Z.ltb_ge; unfold ubsan_halts.GzW.S1.cks.CkModel.Zlen; rewrite length_map; lia).
    unfold ubsan_halts.GzW.S1.cks.CkModel.crc_braid_phase. cbv zeta. cbn [fst snd].
    zstep. rewrite (land3 B) by lia. zstep.
    if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by (Z.div_mod_to_equations; lia).
    + (* B is aligned: mv s6,a1, then the braided middle from B *)
      assert (A0 : ubsan_halts.GzW.S1.cks.CkModel.align4 B = 0) by (unfold ubsan_halts.GzW.S1.cks.CkModel.align4;
        rewrite KA; reflexivity).
      rewrite A0. change (Z.to_nat 0) with O. cbn [firstn skipn]. rewrite ubsan_halts.GzW.S1.cks.CkModel.crc_bytes_nil.
      rewrite !skipn_map. unfold ubsan_halts.GzW.S1.cks.CkModel.Zlen. rewrite !length_map.
      pose proof (braid_mid_range (ubsan_halts.GzW.S1.cks.CkModel.crc_pre crc) d Rc0 ltac:(lia)) as RB.
      zstep.
      eapply evt_cut;
        [ eapply (crcB_mid RT AF Σ lo B (ubsan_halts.GzW.S1.cks.CkModel.crc_pre crc) d m m0); try eassumption; lia |].
      mid_tail Σ lo B d m AM.
    + (* the alignment loop, then the braided middle from the aligned address *)
      zstep. zstep. zstep. zstep.
      assert (NA : 1 <= ubsan_halts.GzW.S1.cks.CkModel.align4 B <= 3) by (unfold ubsan_halts.GzW.S1.cks.CkModel.align4;
        Z.div_mod_to_equations; lia).
      set (j := (Z.to_nat (ubsan_halts.GzW.S1.cks.CkModel.align4 B) - 1)%nat).
      assert (EJ : Z.of_nat (S j) = ubsan_halts.GzW.S1.cks.CkModel.align4 B) by (unfold j; lia).
      assert (Ej : Z.to_nat (ubsan_halts.GzW.S1.cks.CkModel.align4 B) = S j) by (unfold j; lia).
      rewrite Ej. rewrite !skipn_map, !firstn_map. unfold ubsan_halts.GzW.S1.cks.CkModel.Zlen. rewrite !length_map.
      replace (wz (-1)) with (wz M1) by (apply bv_eq; reflexivity). 
      eapply evt_cut;
        [ eapply (crcB_align_loop RT AF Σ m0 HA0 MI ORc j B (ubsan_halts.GzW.S1.cks.CkModel.crc_pre crc) d);
          [rewrite EJ; reflexivity| lia| exact Rc0| exact PB| exact BH| exact BY| exact ACC0] |].
      cbv beta. intros ms1 ->. unfold CRCB_ALX.
      set (e := skipn (S j) d) in *.
      set (c1 := ubsan_halts.GzW.S1.cks.CkModel.crc_bytes (ubsan_halts.GzW.S1.cks.CkModel.crc_pre crc) (map (fun b :
        byte => bv_unsigned b) (firstn (S j) d))) in *.
      assert (Le : Z.of_nat (length e) = Z.of_nat (length d) - Z.of_nat (S j)) by (unfold e; rewrite length_skipn; lia).
      rewrite <- Le.
      pose proof (crc_bytes_range (map (fun b : byte => bv_unsigned b) (firstn (S j) d)) _ Rc0) as RC1. fold c1 in RC1.
      pose proof (bytes_at_skipn m0 B d (S j) ltac:(lia) BY) as BYe. fold e in BYe.
      pose proof (acc_sub bosegs m0 B (Z.of_nat (length d)) (B + Z.of_nat (S j)) (Z.of_nat (length e)) ACC0
                    ltac:(lia) ltac:(lia)) as ACCe.
      assert (P4 : (B + Z.of_nat (S j)) mod 4 = 0) by (rewrite EJ; unfold ubsan_halts.GzW.S1.cks.CkModel.align4;
        Z.div_mod_to_equations; lia).
      pose proof (braid_mid_range c1 e RC1 ltac:(lia)) as RB.
      eapply evt_cut;
        [ eapply (crcB_mid RT AF Σ lo (B + Z.of_nat (S j)) c1 e m m0); try eassumption; lia |].
      mid_tail Σ lo (B + Z.of_nat (S j)) e m AM.
Qed.

(** buf = NULL: the prologue, beqz a1 to li a0,0, the epilogue at         *)
Lemma crc32_z_null_specB : crc32_z_null_stmtB RT.
Proof using AF.
  unfold crc32_z_null_stmtB. intros until m. intros MI HA LOW STK LO TOP ->.
  unfold ZB_CRC32_Z, ZB_CRC32Z_STACK in *.
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp + -144) by (apply unsigned_lit; lia).
  carve_frame 144%nat STK.
  zstep. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
  zstep. brT.
  zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with FR : rw_cells _ _ (bv_unsigned ?sp + -144) _, STK : stk _ _ _ (bv_unsigned ?sp + -144) |- _ =>
    release_frame FR STK (bv_unsigned sp) end.
  zstep.
  apply evt_done; unfold crc32_z_postB; exn_15.
  split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption| eassumption].
Qed.
End TOP.
