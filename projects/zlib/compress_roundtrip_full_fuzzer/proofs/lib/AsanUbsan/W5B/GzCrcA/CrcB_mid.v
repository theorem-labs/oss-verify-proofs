(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/GzCrcA/CrcB_mid.v from live:BOBGzCrcB/CrcB_mid.v, source md5                                 , moved md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* reloc-p4gzb aa4762bfe3d501340cfbe8e7ab584c10 *)
(** * GzCrcB.CrcB_mid: crc32_z's braided middle on gzio_fuzzer's patched both image (H-both B2; from GzCrcA)

    From         (the buffer aligned, len >= 20 left) to        : blks = len / 20 (a multiply-high by
    0xcccccccccccccccd), then either the braided loop (blks >= 2: three frame spills, [crcB_braid_loop]) and its
    exit, or straight on (blks = 1); then word 0's check and [crcB_last].  The frame's low 40 bytes are one junk
    cell again at the end. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool Btauto.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBGzCrcB.CrcB_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcB_bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzCrcA.CrcA_lanes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcB_braid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcB_last.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Local Ltac sl := zstep; if_false.

(** the walk's multiply-high by 0xcccccccccccccccd and srli 4 is len / 20 *)
Lemma magic20 : forall x, 0 <= x < 2^64 ->
  Z.shiftr (Z.shiftr (x * 14757395258967641293) 64 mod 18446744073709551616) 4 = x / 20.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia.
  assert (Hd : 0 <= x * 14757395258967641293 / 2 ^ 64 < 2 ^ 64)
    by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  change 18446744073709551616 with (2 ^ 64). rewrite (Z.mod_small _ (2 ^ 64)) by exact Hd.
  rewrite Z.div_div by lia. change (2 ^ 64 * 2 ^ 4) with 295147905179352825856.
  pose proof (Z.div_mod x 20 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 20 ltac:(lia)) as Hr.
  set (q := x / 20) in *. set (r := x mod 20) in *.
  assert (Hq : 0 <= q) by (unfold q; apply Z.div_pos; lia).
  rewrite E.
  replace ((20 * q + r) * 14757395258967641293) with (q * 295147905179352825856 + (4 * q + r * 14757395258967641293)) by lia.
  rewrite Z.div_add_l by lia. rewrite (Z.div_small (4 * q + r * 14757395258967641293)) by lia. lia.
Qed.

Lemma bytes_map : forall d : list byte, ubsan_halts.GzW.S1.cks.CkMathCrc.bytes (map (fun b : byte => bv_unsigned b) d).
Proof.
  intros d. unfold ubsan_halts.GzW.S1.cks.CkMathCrc.bytes. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma bytes_at_skipn : forall m P (e : list byte) k, (k <= length e)%nat -> bytes_at bosegs m P e ->
  bytes_at bosegs m (P + Z.of_nat k) (skipn k e).
Proof.
  intros m P e k Hk BY. rewrite <- (firstn_skipn k e) in BY.
  apply (proj1 (bytes_at_app bosegs m P (firstn k e) (skipn k e))) in BY. destruct BY as (_ & BY).
  rewrite length_firstn, Nat.min_l in BY by lia. exact BY.
Qed.

Lemma bytes_at_firstn : forall m P (e : list byte) k, bytes_at bosegs m P e -> bytes_at bosegs m P (firstn k e).
Proof.
  intros m P e k BY. rewrite <- (firstn_skipn k e) in BY.
  apply (proj1 (bytes_at_app bosegs m P (firstn k e) (skipn k e))) in BY. destruct BY as (BY & _). exact BY.
Qed.

(** [CrcB_braid]'s word check (Local there) *)
Local Ltac az_sh4 ACC a g RS OK BB :=
  let b := fresh "b" in let SB := fresh "SB" in let OK0 := fresh "OK0" in let A4 := fresh "A4" in
  assert (A4 : (a + g) mod 4 = 0) by (apply al4_add; [assumption| reflexivity]);
  destruct (ACC (g + 3) ltac:(lia)) as (b & SB & OK0);
  replace (a + (g + 3)) with ((a + g) + 3) in SB, OK0 by lia;
  assert (BB : 0 <= bv_unsigned b < 8) by (pose proof (bv_unsigned_in_range 8 b); destruct OK0 as [?H|?H]; lia);
  assert (OK : bv_unsigned b = 0 \/ (0 < bv_unsigned b < 8 /\ (a + g) mod 8 + 3 < bv_unsigned b))
    by (destruct OK0 as [?H|?H]; [left; lia| right; split; [lia| rewrite <- (mod8_al4 (a + g) A4); lia]]);
  pose proof (u8ro_read bosegs _ _ [b] 0 b (Z_to_bv 64 (Z.shiftr (a + g) 3 + SHB)) SB eq_refl ltac:(lia)
                ltac:(unfold wa, shad; f_equal; rewrite (shr3_al4 (a + g) ltac:(lia) A4); lia)) as RS;
  clear SB OK0 A4.

(** a four-byte check ending in beqz (taken when the shadow is 0; else j to the second test) *)
Local Ltac sh_casesZ OK :=
  let G0 := fresh "G" in let G1 := fresh "G" in let G2 := fresh "G" in
  destruct OK as [G0 | [G1 G2]]; [ ifT; use_rest | ifF; zstep; zs; zs; zs; rewrite land7 by lia; ifT_s; use_rest ].

Definition CRCB_MID : Z := 0x95c18.

Local Ltac brFk := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia;
  rewrite ?bvu_neg in K by lia; [exfalso; lia | clear K].
Local Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
(** the last block's five pointer-overflow checks (li -k; bltu) *)
Local Ltac ovf5 := do 5 (zstep; zstep; brFk).

Section MID.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma crcB_mid : forall (Σ : rts RT) (lo P c1 : Z) (e : list byte) (mE m : mem)
    (ra gp tp t0 t1 t2 s0 s1 a0 a3 a4 a6 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (spe ra_ s0_ s1_ s2_ s3_ s4_ s5_ s6_ s7_ s8_ s9_ s10_ s11_ : word) (j40 : list byte) (F : bvmap 5 word) (fc : bv 32),
  (forall m', munch [(lo, bv_unsigned spe)] mE m' -> wmono bosegs mE m' -> ART RT Σ m') ->
  shz_or RT Σ CRCB_CTAB 1024 -> shz_or RT Σ CRCB_BTAB 4096 ->
  munch [(lo, bv_unsigned spe)] mE m -> wmono bosegs mE m -> mem_inv bosegs m ->
  0x7fff7f800000 <= lo -> lo + 144 <= bv_unsigned spe -> bv_unsigned spe + 16 <= 2^47 ->
  (20 <= length e)%nat -> 0 < P -> P mod 4 = 0 -> P + Z.of_nat (length e) < 2^47 ->
  (P + Z.of_nat (length e) <= lo \/ bv_unsigned spe <= P) -> 0 <= c1 < 2^32 ->
  bytes_at bosegs m P e -> acc bosegs m P (Z.of_nat (length e)) ->
  rw_cells bosegs m (bv_unsigned spe + -144)
    [CB 40 j40; C8 s11_; C8 s10_; C8 s9_; C8 s8_; C8 s7_; C8 s6_; C8 s5_; C8 s4_; C8 s3_; C8 s2_; C8 s1_; C8 s0_; C8 ra_] ->
  stk bosegs m lo (bv_unsigned spe + -144) ->
  evt bosegs (fun ms' => exists (ra' t0' t1' t2' s0' s1' a0' a2' a3' a4' a6' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' : word)
                               (j40' : list byte) (m' : mem),
      let blks := Z.of_nat (length e) / 20 in
      let bs1 := map (fun b : byte => bv_unsigned b) e in
      ms' = MS (mkR ra' (wz (bv_unsigned spe + -144)) gp tp t0' t1' t2' s0' s1' a0' (wz (P + 20 * blks)) a2' a3' a4'
                    (wz (ubsan_halts.GzW.S1.cks.CkModel.braid_last (ubsan_halts.GzW.S1.cks.CkModel.braid_state [c1; 0;
                      0; 0; 0] (Z.to_nat (blks - 1)) bs1) (ubsan_halts.GzW.S1.cks.CkModel.block (Z.to_nat (blks - 1))
                      bs1)))
                    a6' (wz SHB) (wz CRCB_CTAB) s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6')
               F (wz CRCB_LBX) fc None m' (seg_rom bosegs)
      /\ bv_unsigned a2' = Z.of_nat (length e) - 20 * blks
      /\ munch [(lo, bv_unsigned spe)] mE m' /\ wmono bosegs mE m' /\ mem_inv bosegs m'
      /\ stk bosegs m' lo (bv_unsigned spe + -144)
      /\ rw_cells bosegs m' (bv_unsigned spe + -144)
           [CB 40 j40'; C8 s11_; C8 s10_; C8 s9_; C8 s8_; C8 s7_; C8 s6_; C8 s5_; C8 s4_; C8 s3_; C8 s2_; C8 s1_; C8 s0_; C8 ra_]
      /\ bytes_at bosegs m' (P + 20 * blks) (skipn (Z.to_nat (20 * blks)) e)
      /\ acc bosegs m' (P + 20 * blks) (Z.of_nat (length e) - 20 * blks))
    (MS (mkR ra (wz (bv_unsigned spe + -144)) gp tp t0 t1 t2 s0 s1 a0 (wz P) (wz (Z.of_nat (length e))) a3 a4 (wz c1) a6
             (wz SHB) (wz CRCB_CTAB) s3 s4 s5 (wz P) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz CRCB_MID) fc None m (seg_rom bosegs)).
Proof using AF.
  intros until fc. intros AM ORc ORb MU WM MI LOW LO TOP LEN PP P4 PH DJ RC BY ACC FR STK.
  assert (ESP : bv_unsigned (wz (bv_unsigned spe + -144)) = bv_unsigned spe + -144) by (apply unsigned_lit; lia).
  pose proof FR as FR0. destruct FR0 as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as (WF & _).
  pose proof (munch_refl [(bv_unsigned spe + -144, bv_unsigned spe)] m) as MUf.
  unfold CRCB_MID, CRCB_LBX, CRCB_CTAB.
  (* blks = len / 20, kept at sp + 0 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (magic20 (Z.of_nat (length e))) by lia.
  set (len := Z.of_nat (length e)) in *.
  set (blks := len / 20).
  assert (Rb : 1 <= blks /\ 20 * blks <= len < 20 * blks + 20) by (unfold blks; Z.div_mod_to_equations; lia).
  zstep. zs. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - (* blks = 1: no braided loop *)
    assert (B1 : blks = 1) by lia.
    zstep. zstep. zstep. zstep.
    zstep. rewrite (land3 P) by lia. rewrite P4. sl.
    ovf5.
    pose proof (acc_transport1 _ _ m _ P len ACC MUf ltac:(lia) ltac:(lia)
                  ltac:(unfold shad, SHB; Z.div_mod_to_equations; lia)) as ACC0.
    pose proof (acc_sub bosegs _ P len P 20 ACC0 ltac:(lia) ltac:(lia)) as ACC20.
    zstep. zstep.
    let RS := fresh "RS" in let OK := fresh "OK" in let BB := fresh "BB" in
      az_sh4 ACC20 P 0 RS OK BB; rewrite ?Z.add_0_r in RS, OK;
      zstep; rewrite (sxb_small _) by lia; join 13 0x96274; [zstep; sh_cases4 OK| clear OK BB RS].
    pose proof (AM _ MU WM) as HA.
    pose proof (bytes_at_firstn _ P e 20 BY) as BY20.
    eapply evt_cut;
      [ eapply (crcB_last RT AF Σ _ HA MI ORc P len blks (firstn 20 e) (wz c1) (wz 0) (wz 0) (wz 0) (wz 0) c1 0 0 0 0) |].
    all: first [ (rewrite length_firstn; lia) | lia | exact P4 | (unfold lane; rewrite wz_mod32; apply Z.mod_small; lia)
               | exact BY20 | exact ACC20 | (rewrite ESP; exact FR) | idtac ].
    cbv beta. intros ms1 (t1' & a0' & a2' & a3' & a4' & -> & A2).
    pose proof (rw_cells_merge bosegs _ _ [] [C8 _; CB 32 _] _ FR) as FRm.
    cbn [app cells_size csize Nat.add] in FRm.
    apply evt_done. cbv zeta.
    replace (Z.to_nat (blks - 1)) with 0%nat by lia.
    cbn [ubsan_halts.GzW.S1.cks.CkModel.braid_state ubsan_halts.GzW.S1.cks.CkModel.braid_run
      ubsan_halts.GzW.S1.cks.CkModel.blocks_of ubsan_halts.GzW.S1.cks.CkModel.block Nat.mul skipn]. rewrite <-
      firstn_map.
    rewrite B1. exn_24. eexists. eexists.
    split; [reflexivity|].
    split; [rewrite A2, B1; rewrite Z.mod_small by lia; lia|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|]. split; [exact FRm|].
    split.
    + replace (Z.to_nat (20 * 1)) with 20%nat by reflexivity. replace (P + 20 * 1) with (P + Z.of_nat 20) by lia.
      apply bytes_at_skipn; [lia| exact BY].
    + exact (acc_sub bosegs _ P len (P + 20 * 1) (len - 20 * 1) ACC0 ltac:(lia) ltac:(lia)).
  - (* blks >= 2: the braided loop *)
    zstep. zstep. zstep. zstep.
    zstep. rewrite (land3 P) by lia. rewrite P4. zs.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zs.
    set (n := Z.to_nat (blks - 2)).
    set (k1 := (20 * S n)%nat).
    assert (Ek1 : Z.of_nat k1 = 20 * (blks - 1)) by (unfold k1, n; lia).
    pose proof (acc_transport1 _ _ m _ P len ACC MUf ltac:(lia) ltac:(lia)
                  ltac:(unfold shad, SHB; Z.div_mod_to_equations; lia)) as ACC0.
    pose proof (bytes_at_firstn _ _ _ 20 (bytes_at_skipn _ P e k1 ltac:(lia) BY)) as BYlast.
    pose proof (bytes_at_skipn _ P e (k1 + 20) ltac:(lia) BY) as BYrest.
    replace (blks + -1) with (Z.of_nat (S n)) by (unfold n; lia).
    (* the frame's 16 junk bytes at sp + 24 as the braid's two spill slots *)
    lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: CB 16 ?j :: ?rest) =>
      pose proof (rw_cells_split_CB bosegs _ _ [c0; c1; c2] 16 j rest [8%nat; 8%nat] FR eq_refl) as FRs end.
    cbn [app mk_CB_cells] in FRs. clear FR.
    pose proof FRs as FRs0. destruct FRs0 as [[WFs _] _]. cbn [cells_wf cell_wf] in WFs.
    eapply evt_cut;
      [ eapply (crcB_braid_loop RT AF Σ mE lo (bv_unsigned spe) AM ORb n P e (wz c1) (wz 0) (wz 0) (wz 0) (wz 0) c1 0 0 0 0) |].
    all: try (rewrite ESP).
    all: try lia.
    all: try (unfold lane; rewrite wz_mod32; apply Z.mod_small; lia).
    all: try eassumption.
    all: try (destruct WFs as (_ & _ & _ & ?W1 & ?W2 & _); first [exact W1 | exact W2]).
    cbv beta. intros ms1 (L0' & L1' & L2' & L3' & L4' & ra' & t0' & t1' & s0' & s1' & a0' & a4' & s7' & s8' & s9' & s10' & s11'
                          & t3' & t5' & t6' & j24' & j32' & m1 & -> & MUs & WMs & MU1 & WM1 & MI1 & J24' & J32' & FR1 & LN).
    cbv zeta in LN. rewrite ?ESP in MUs. rewrite ?ESP in FR1.
    unfold CRCB_BRX, CRCB_CTAB, CRCB_BTAB.
    clear FRs MU WM MI.
    lazymatch type of MUs with munch _ ?ma ?mc =>
      pose proof (bytes_at_transport bosegs _ ma mc _ _ BYlast MUs
                    ltac:(cbn [disjoint_from]; rewrite length_firstn, length_skipn; split; [lia| exact I])) as BYlast1;
      pose proof (bytes_at_transport bosegs _ ma mc _ _ BYrest MUs
                    ltac:(cbn [disjoint_from]; rewrite length_skipn; split; [lia| exact I])) as BYrest1;
      pose proof (acc_transport1 _ _ ma mc P len ACC0 MUs ltac:(lia) ltac:(lia)
                    ltac:(unfold shad, SHB; Z.div_mod_to_equations; lia)) as ACC1;
      transport_after_call_fast bosegs ma mc MUs WMs end.
    try clear BYlast. try clear BYrest. rename BYlast1 into BYlast. rename BYrest1 into BYrest.
    destruct (ubsan_halts.GzW.S1.cks.CkMathCrc.braid_state_ok (S n) [c1; 0; 0; 0; 0] c1 (map (fun b : byte =>
      bv_unsigned b) e) (ubsan_halts.GzW.S1.cks.CkMathCrc.lanes_ok_init c1 RC)
                (bytes_map e) ltac:(rewrite length_map; lia)) as (l0 & l1 & l2 & l3 & l4 & ECS & Rl0 & Rl1 & Rl2 & Rl3 & Rl4 & _).
    rewrite ECS in LN. cbn [nth] in LN. destruct LN as (HL0 & HL1 & HL2 & HL3 & HL4).
    pose proof (AM m1 MU1 WM1) as HA1.
    (* the braid's exit: the last block's address (aligned), the pointer checks, word 0's check *)
    replace (P + 20 * Z.of_nat (S n)) with (P + Z.of_nat k1) by lia.
    zstep.
    replace (P + blks * 20 + -20) with (P + Z.of_nat k1) by lia.
    assert (Q4 : (P + Z.of_nat k1) mod 4 = 0)
      by (apply al4_add; [exact P4| rewrite Ek1; replace (20 * (blks - 1)) with ((5 * (blks - 1)) * 4) by lia; apply Z.mod_mul; lia]).
    zstep. rewrite (land3 (P + Z.of_nat k1)) by lia. rewrite Q4.
    zstep. brT.
    ovf5.
    pose proof (acc_sub bosegs m1 P len (P + Z.of_nat k1) 20 ACC1 ltac:(lia) ltac:(lia)) as ACCq.
    zstep. zstep.
    let RS := fresh "RS" in let OK := fresh "OK" in let BB := fresh "BB" in
      az_sh4 ACCq (P + Z.of_nat k1) 0 RS OK BB; rewrite ?Z.add_0_r in RS, OK;
      zstep; rewrite (sxb_small _) by lia; join 13 0x96274; [zstep; sh_cases4 OK| clear OK BB RS].
    eapply evt_cut;
      [ eapply (crcB_last RT AF Σ m1 HA1 MI1 ORc (P + Z.of_nat k1) len blks (firstn 20 (skipn k1 e)) L0' L1' L2' L3' L4' l0 l1 l2 l3 l4) |].
    all: first [ (rewrite length_firstn, length_skipn; lia) | lia | exact Q4 | exact HL0 | exact HL1 | exact HL2 | exact HL3
               | exact HL4 | exact BYlast | exact ACCq | exact FR1 | (rewrite ESP; exact FR1) | idtac ].
    cbv beta. intros ms2 (t1'' & a0'' & a2'' & a3'' & a4'' & -> & A2).
    pose proof (rw_cells_merge bosegs m1 _ [] [C8 _; C8 _; C8 _; CB 8 _; CB 8 _] _ FR1) as FRm.
    cbn [app cells_size csize Nat.add] in FRm.
    replace (P + Z.of_nat k1 + 20) with (P + 20 * blks) by lia.
    apply evt_done. cbv zeta.
    replace (Z.to_nat (blks - 1)) with (S n) by (unfold n; lia).
    rewrite ECS. rewrite <- firstn_map, <- skipn_map.
    exn_24. eexists. exists m1.
    split; [reflexivity|].
    split; [rewrite A2; rewrite Z.mod_small by lia; lia|].
    split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact STK|]. split; [exact FRm|].
    split.
    + replace (Z.to_nat (20 * blks)) with (k1 + 20)%nat by (unfold k1, n; lia).
      replace (P + 20 * blks) with (P + Z.of_nat (k1 + 20)) by lia. exact BYrest.
    + exact (acc_sub bosegs m1 P len (P + 20 * blks) (len - 20 * blks) ACC1 ltac:(lia) ltac:(lia)).
Qed.
End MID.
