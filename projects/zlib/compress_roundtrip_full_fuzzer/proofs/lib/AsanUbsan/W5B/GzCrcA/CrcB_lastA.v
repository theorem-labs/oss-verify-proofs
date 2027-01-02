(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/GzCrcA/CrcB_lastA.v from live:BOBGzCrcB/CrcB_lastA.v, source md5                                 , moved md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* reloc-p4gzb 857cd73cefbc9d6678b91340272fe15a *)
(** * GzCrcB.CrcB_lastA: crc32_z's last braided block, words 0-2, on gzio_fuzzer's ASan image (gzio P2a)

    The first half of [CrcB_last] (split at the five-minute rule: the whole walk took 294 s on t33).  From        
    (word 0's check passed) to        , word 2's check passed and its running value [A] in a2, with
    [A mod 2^32 = last_x2 ..] (the braid's x2: lanes 0-2 and words 0-2 folded through crc_word).  The lemmas and the
    crc_word / word-transition tactics both halves share live here ([last_cstep], [last_wtrans]).  No stores. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
(* w5b-carry P4: the RT text's asegs notation dropped *)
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

Lemma tab_rdy : forall m y, mem_inv bosegs m ->
  ov_read_bytes bosegs m (wa (136192 + 4 * Z.land y 255)) 4 = Some (le4 (wz (ubsan_halts.GzW.S1.cks.CkTables.ctab
    (Z.land y 255)))).
Proof.
  intros m y MI. pose proof (land255_range y) as R.
  apply (ZA_trrod.u32ro_read m CRCB_CTAB ctab_ws _ _ _ (rod_ctab m MI) (ctab_nth _ R) ltac:(lia)).
  unfold CRCB_CTAB. reflexivity.
Qed.

Lemma swrap32_mod32 : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  Z.div_mod_to_equations. lia.
Qed.

Lemma srl8_small : forall y, 0 <= y < 2^32 -> bv_swrap 32 (Z.shiftr y 8) mod 18446744073709551616 = Z.shiftr y 8.
Proof.
  intros y Hy. pose proof (shiftr8_range y Hy) as R.
  assert (R' : 0 <= Z.shiftr y 8 < 2^24)
    by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite bv_swrap_small by (change (bv_half_modulus 32) with 2147483648; lia). apply Z.mod_small. lia.
Qed.

Lemma crc_word1_range : forall y, 0 <= y < 2^32 -> 0 <= ubsan_halts.GzW.S1.cks.CkModel.crc_word1 y < 2^32.
Proof. intros y Hy. unfold ubsan_halts.GzW.S1.cks.CkModel.crc_word1. apply lxor32_range; [apply shiftr8_range; exact Hy|
  apply ctab_range]. Qed.

(** a crc_word step (zext.b; slli 2; add; the entry's zero shadow; lw; srliw 8; xor) from the running value A
    (A mod 2^32 = y) to A' (A' mod 2^32 = crc_word1 y) *)
Ltac last_cstep A MA y A' RA' MA' y' Ry' :=
  zstep; zstep; zstep;
  rewrite (land_mod32 A 255) by lia; rewrite MA, shl2;
  pose proof (land255_range y); pose proof (ctab_range (Z.land y 255));
  lazymatch goal with MI : mem_inv bosegs ?mm |- _ => pose proof (tab_rdy mm y MI) end;
  zstep; zstep; zstep; sl;
  zstep; zstep; zstep;
  change (bv_wrap 32 A) with (A mod 2^32); rewrite MA, (srl8_small y) by lia;
  try rewrite (Z.lxor_comm (bv_unsigned (sx32 (wz (ubsan_halts.GzW.S1.cks.CkTables.ctab (Z.land y 255))))) (Z.shiftr y
    8));
  let EA := fresh "EA" in
  remember (Z.lxor (Z.shiftr y 8) (bv_unsigned (sx32 (wz (ubsan_halts.GzW.S1.cks.CkTables.ctab (Z.land y 255)))))) as A'
    eqn:EA;
  assert (RA' : 0 <= A' < 2^64)
    by (subst A'; apply lxor_range; [lia| pose proof (shiftr8_range y); lia| apply bv_unsigned_in_range]);
  assert (MA' : A' mod 2^32 = ubsan_halts.GzW.S1.cks.CkModel.crc_word1 y)
    by (subst A'; rewrite lxor_mod32, sx32_mod32, wz_mod32; pose proof (shiftr8_range y);
        rewrite !Z.mod_small by (try apply ctab_range; lia); reflexivity);
  clear EA; set (y' := ubsan_halts.GzW.S1.cks.CkModel.crc_word1 y) in MA';
  assert (Ry' : 0 <= y' < 2^32) by (unfold y'; apply crc_word1_range; lia).

(** [CrcB_braid]'s word check (Local there) *)
Ltac last_az_sh4 ACC a g RS OK BB :=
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

(** word j's last crc_word step's index and entry, word j+1's check (join on register n at PC), and the fold
    into x(j+1) = (crc(j+1) ^ word(j+1)) ^ crc_word x(j) *)
Ltac last_wtrans A3 MA3 y3 ACC q g n PC W L c w HL An RAn MAn :=
  zstep; zstep; zstep;
  rewrite (land_mod32 A3 255) by lia; rewrite MA3, shl2;
  pose proof (land255_range y3); pose proof (ctab_range (Z.land y3 255));
  lazymatch goal with MI : mem_inv bosegs ?mm |- _ => pose proof (tab_rdy mm y3 MI) end;
  zstep; zstep; zstep; sl;
  zstep; zstep; zstep;
  let RS := fresh "RS" in let OK := fresh "OK" in let BB := fresh "BB" in
  last_az_sh4 ACC q g RS OK BB;
  zstep; rewrite (sxb_small _) by lia;
  zstep;
  join n PC; [zstep; sh_cases4 OK| clear OK BB RS];
  zstep; zstep; zstep; zstep; zstep;
  change (bv_wrap 32 A3) with (A3 mod 2^32); rewrite MA3, (srl8_small y3) by lia;
  try replace (Z.lxor (Z.lxor (Z.lxor (Z.shiftr y3 8) (bv_unsigned L)) (bv_unsigned (sx32 W)))
                      (bv_unsigned (sx32 (wz (ubsan_halts.GzW.S1.cks.CkTables.ctab (Z.land y3 255))))))
    with (Z.lxor (Z.lxor (bv_unsigned (sx32 (wz (ubsan_halts.GzW.S1.cks.CkTables.ctab (Z.land y3 255))))) (bv_unsigned
      L))
                 (Z.lxor (bv_unsigned (sx32 W)) (Z.shiftr y3 8)))
    by (apply Z.bits_inj'; intros ?bit ?Hbit; rewrite !Z.lxor_spec; btauto);
  let EA := fresh "EA" in
  remember (Z.lxor (Z.lxor (bv_unsigned (sx32 (wz (ubsan_halts.GzW.S1.cks.CkTables.ctab (Z.land y3 255))))) (bv_unsigned
    L))
                   (Z.lxor (bv_unsigned (sx32 W)) (Z.shiftr y3 8))) as An eqn:EA;
  assert (RAn : 0 <= An < 2^64)
    by (subst An; apply lxor_range; [lia| apply lxor_range; [lia| apply bv_unsigned_in_range| apply bv_unsigned_in_range]|
                                          apply lxor_range; [lia| apply bv_unsigned_in_range| pose proof (shiftr8_range y3); lia]]);
  assert (MAn : An mod 2^32 = Z.lxor (Z.lxor c w) (ubsan_halts.GzW.S1.cks.CkModel.crc_word1 y3))
    by (subst An; rewrite !lxor_mod32, !sx32_mod32, wz_mod32, w4_mod32, HL; fold w; pose proof (shiftr8_range y3);
        rewrite !(Z.mod_small (ubsan_halts.GzW.S1.cks.CkTables.ctab _)), (Z.mod_small (Z.shiftr y3 8)) by (try apply
          ctab_range; lia);
        unfold ubsan_halts.GzW.S1.cks.CkModel.crc_word1; apply Z.bits_inj'; intros ?bit ?Hbit; rewrite !Z.lxor_spec;
          btauto);
  clear EA.


Definition CRCB_LB : Z := 0x96274.
Definition CRCB_LBM : Z := (symaddr (Symbols.AsanUbsan.s_crc32_z + 0x8f0)).
Definition CRCB_LBX : Z := (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xb24)).

(** The braid's running value after lanes 0-2 and words 0-2 ([ubsan_halts.GzW.S1.cks.CkModel.braid_last]'s third [r]
    before its last crc_word), and what words 3-4 make of it. *)
Definition last_x2 (c0 c1 c2 : Z) (bs : list Z) : Z :=
  match ubsan_halts.GzW.S1.cks.CkModel.words_le bs with
  | w0 :: w1 :: w2 :: _ => Z.lxor (Z.lxor c2 w2) (ubsan_halts.GzW.S1.cks.CkModel.crc_word (Z.lxor (Z.lxor c1 w1)
    (ubsan_halts.GzW.S1.cks.CkModel.crc_word (Z.lxor c0 w0))))
  | _ => 0
  end.
Definition last_tail (x2 c3 c4 : Z) (bs : list Z) : Z :=
  match ubsan_halts.GzW.S1.cks.CkModel.words_le bs with
  | _ :: _ :: _ :: w3 :: w4 :: _ => ubsan_halts.GzW.S1.cks.CkModel.crc_word (Z.lxor (Z.lxor c4 w4)
    (ubsan_halts.GzW.S1.cks.CkModel.crc_word (Z.lxor (Z.lxor c3 w3) (ubsan_halts.GzW.S1.cks.CkModel.crc_word x2))))
  | _ => 0
  end.

Section LASTA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (m : mem).
Hypothesis HA : ART RT Σ m.
Hypothesis MI : mem_inv bosegs m.
Hypothesis ORc : shz_or RT Σ CRCB_CTAB 1024.

Lemma crcB_last1 : forall (q : Z) (blk : list byte) (L0 L1 L2 L3 L4 : word) (c0 c1 c2 c3 c4 : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 s3 s6 s7 s8 s9 s10 s11 t3 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  length blk = 20%nat -> 0 < q -> q mod 4 = 0 -> q + 20 < 2^47 ->
  lane L0 c0 -> lane L1 c1 -> lane L2 c2 -> lane L3 c3 -> lane L4 c4 ->
  bytes_at bosegs m q blk -> acc bosegs m q 20 ->
  evt bosegs (fun ms' => exists (t1' a0' a4' a5' : word) (A : Z),
      ms' = MS (mkR ra sp gp tp t0 t1' t2 s0 s1 a0' (wz q) a2 (wz A) a4' a5' L4 (wz SHB) (wz CRCB_CTAB)
                    s3 L2 L1 s6 s7 s8 s9 s10 s11 t3 L3 t5 t6)
               F (wz CRCB_LBM) fc None m (seg_rom bosegs)
      /\ 0 <= A < 2^64 /\ A mod 2^32 = last_x2 c0 c1 c2 (map (fun b : byte => bv_unsigned b) blk))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz q) a2 a3 a4 L0 L4 (wz SHB) (wz CRCB_CTAB)
             s3 L2 L1 s6 s7 s8 s9 s10 s11 t3 L3 t5 t6)
        F (wz CRCB_LB) fc None m (seg_rom bosegs)).
Proof using AF HA MI ORc.
  intros until fc. intros LEN PQ Q4 QH HL0 HL1 HL2 HL3 HL4 BY ACC.
  unfold CRCB_LB, CRCB_LBM, CRCB_CTAB.
  pose proof ORc as ORc'. unfold CRCB_CTAB in ORc'.
  destruct blk as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 [|b17 [|b18 [|b19 [|? ?]]]]]]]]]]]]]]]]]]]]];
    try (cbn [length] in LEN; lia).
  pose proof (bytes_at_ov_read bosegs m q _ 0 4 BY ltac:(cbn; lia)) as RW0.
  pose proof (bytes_at_ov_read bosegs m q _ 4 4 BY ltac:(cbn; lia)) as RW1.
  pose proof (bytes_at_ov_read bosegs m q _ 8 4 BY ltac:(cbn; lia)) as RW2.
  pose proof (bytes_at_ov_read bosegs m q _ 12 4 BY ltac:(cbn; lia)) as RW3.
  pose proof (bytes_at_ov_read bosegs m q _ 16 4 BY ltac:(cbn; lia)) as RW4.
  cbn [firstn skipn Z.of_nat Pos.of_succ_nat Pos.succ] in RW0, RW1, RW2, RW3, RW4.
  rewrite Z.add_0_r in RW0.
  change (Z.of_nat 4) with 4 in RW1. change (Z.of_nat 8) with 8 in RW2.
  change (Z.of_nat 12) with 12 in RW3. change (Z.of_nat 16) with 16 in RW4.
  rewrite <- le4_w4 in RW0, RW1, RW2, RW3, RW4.
  set (w0 := ubsan_halts.GzW.S1.cks.CkModel.wle (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3)).
  set (w1 := ubsan_halts.GzW.S1.cks.CkModel.wle (bv_unsigned b4) (bv_unsigned b5) (bv_unsigned b6) (bv_unsigned b7)).
  set (w2 := ubsan_halts.GzW.S1.cks.CkModel.wle (bv_unsigned b8) (bv_unsigned b9) (bv_unsigned b10) (bv_unsigned b11)).
  set (w3 := ubsan_halts.GzW.S1.cks.CkModel.wle (bv_unsigned b12) (bv_unsigned b13) (bv_unsigned b14) (bv_unsigned
    b15)).
  set (w4' := ubsan_halts.GzW.S1.cks.CkModel.wle (bv_unsigned b16) (bv_unsigned b17) (bv_unsigned b18) (bv_unsigned
    b19)).
  unfold lane in HL0, HL1, HL2, HL3, HL4.
  (* word 0: x0 = crc0 ^ word0, the first crc_word step *)
  zstep. zstep.
  remember (Z.lxor (bv_unsigned (sx32 (w4 b0 b1 b2 b3))) (bv_unsigned L0)) as A00 eqn:EA.
  assert (RA00 : 0 <= A00 < 2^64) by (subst A00; apply lxor_range; [lia| apply bv_unsigned_in_range| apply bv_unsigned_in_range]).
  assert (MA00 : A00 mod 2^32 = Z.lxor c0 w0) by (subst A00; rewrite lxor_mod32, sx32_mod32, w4_mod32, HL0; apply Z.lxor_comm).
  clear EA. set (x0 := Z.lxor c0 w0) in MA00.
  assert (Rc0 : 0 <= c0 < 2^32) by (rewrite <- HL0; apply Z.mod_pos_bound; lia).
  assert (Rc1 : 0 <= c1 < 2^32) by (rewrite <- HL1; apply Z.mod_pos_bound; lia).
  assert (Rc2 : 0 <= c2 < 2^32) by (rewrite <- HL2; apply Z.mod_pos_bound; lia).
  assert (Rc3 : 0 <= c3 < 2^32) by (rewrite <- HL3; apply Z.mod_pos_bound; lia).
  assert (Rc4 : 0 <= c4 < 2^32) by (rewrite <- HL4; apply Z.mod_pos_bound; lia).
  assert (Rw0 : 0 <= w0 < 2^32) by (unfold w0; rewrite <- w4_mod32; apply Z.mod_pos_bound; lia).
  assert (Rw1 : 0 <= w1 < 2^32) by (unfold w1; rewrite <- w4_mod32; apply Z.mod_pos_bound; lia).
  assert (Rw2 : 0 <= w2 < 2^32) by (unfold w2; rewrite <- w4_mod32; apply Z.mod_pos_bound; lia).
  assert (Rw3 : 0 <= w3 < 2^32) by (unfold w3; rewrite <- w4_mod32; apply Z.mod_pos_bound; lia).
  assert (Rw4 : 0 <= w4' < 2^32) by (unfold w4'; rewrite <- w4_mod32; apply Z.mod_pos_bound; lia).
  assert (Rx0 : 0 <= x0 < 2^32) by (unfold x0; apply lxor32_range; lia).
  last_cstep A00 MA00 x0 A01 RA01 MA01 y01 Ry01.
  last_cstep A01 MA01 y01 A02 RA02 MA02 y02 Ry02.
  last_cstep A02 MA02 y02 A03 RA03 MA03 y03 Ry03.
  last_wtrans A03 MA03 y03 ACC q 4 6 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0x81c)) (w4 b4 b5 b6 b7) L1 c1 w1 HL1 A10
    RA10 MA10.
  set (x1 := Z.lxor (Z.lxor c1 w1) (ubsan_halts.GzW.S1.cks.CkModel.crc_word1 y03)) in MA10.
  assert (Rx1 : 0 <= x1 < 2^32) by (unfold x1; apply lxor32_range; [apply lxor32_range; lia| apply crc_word1_range; lia]).
  last_cstep A10 MA10 x1 A11 RA11 MA11 y11 Ry11.
  last_cstep A11 MA11 y11 A12 RA12 MA12 y12 Ry12.
  last_cstep A12 MA12 y12 A13 RA13 MA13 y13 Ry13.
  last_wtrans A13 MA13 y13 ACC q 8 6 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0x8dc)) (w4 b8 b9 b10 b11) L2 c2 w2 HL2 A20
    RA20 MA20.
  set (x2 := Z.lxor (Z.lxor c2 w2) (ubsan_halts.GzW.S1.cks.CkModel.crc_word1 y13)) in MA20.
  assert (Rx2 : 0 <= x2 < 2^32) by (unfold x2; apply lxor32_range; [apply lxor32_range; lia| apply crc_word1_range; lia]).
  (* x2, folded through the walk's names *)
  apply evt_done. exn_4. exists A20. split; [reflexivity|]. split; [exact RA20|].
  transitivity x2; [exact MA20|]. unfold last_x2. cbn [ubsan_halts.GzW.S1.cks.CkModel.words_le map]. fold w0 w1 w2.
    unfold ubsan_halts.GzW.S1.cks.CkModel.crc_word.
  fold x0 y01 y02 y03 x1 y11 y12 y13. reflexivity.
Qed.
End LASTA.
