(* W5W (                  , the UBSan bridge: the U crc32 contract): live GzUW/UCrc_braid.v md5                                  (gzio UBSan) moved to ZL2W/RtImageU by                   (crc32_z code -0x1c8c, tables -0x288, U framework -> its W5V / W5U twins) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(** * GzUW.UCrc_braid — crc32_z's braided loop on gzio_fuzzer's patched UBSan link (U-B2, learnings-courier,
              )

    The loop at         runs blks - 1 times over five words a turn (crc0..crc4 in a4, t1, a7, a6, a5), each word's
    lane through the four braid tables (bases s2..s5).  Words are lw (sign extended), so the walk keeps each lane
    only modulo 2^32 ([lane]).  Each turn first checks the word pointer: misaligned (t3, set once before the loop)
    or wrapping at +4..+20 (beq/bltu to the trap); under [p mod 4 = 0] and [p + len < 2^63] none is taken.  No
    stores and no stack access: the memory is fixed.  GzCrcA.CrcA_braid is the ASan twin. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Btauto.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW Require Import UCrc_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** lane j's x register (word ^ crc) as an atom X: its range, and its low half is the model's x *)
Local Ltac xrem W L c w X RX MX HL :=
  let EX := fresh "EX" in
  remember (Z.lxor (bv_unsigned (sx32 W)) (bv_unsigned L)) as X eqn:EX;
  assert (RX : 0 <= X < 2^64) by (subst X; apply lxor_range; [lia| apply bv_unsigned_in_range| apply bv_unsigned_in_range]);
  assert (MX : X mod 2^32 = Z.lxor c w) by (subst X; rewrite lxor_mod32, sx32_mod32, w4_mod32, HL; apply Z.lxor_comm);
  clear EX.

(** byte k's index of lane x, made the model's (the walk's address is then the table base + 4 i) *)
Local Ltac ix0 X MX := rewrite (land_mod32 X 255) by lia; rewrite MX.
Local Ltac ix1 X MX := rewrite (idx6 X), (land_shiftr_mod32 X 8 255) by (cbn; lia); rewrite MX.
Local Ltac ix2 X MX := rewrite (idx14 X), (land_shiftr_mod32 X 16 255) by (cbn; lia); rewrite MX.
Local Ltac ix3 X MX c w :=
  change (bv_wrap 32 X) with (X mod 2^32); rewrite MX;
  rewrite (idx24 (Z.lxor c w)) by (apply lxor32_range; lia).

(** one table load (lw): its read posed just before the step and dropped after, so the load's search meets it
    first (a read met later costs a failed [word_eq_tac] per candidate: 37-42 s for eight loads) *)
Local Ltac bld k i base :=
  lazymatch goal with MI : mem_inv usegs ?mm |- _ =>
    let RD := fresh "RD" in
    pose proof (btab_rd mm k i (base + 4 * i) MI ltac:(lia) (land255_range _) ltac:(unfold CRCU_BTAB; lia)) as RD;
    zstep; clear RD end.
Local Ltac b0ld c w := bld 0 (Z.land (Z.lxor c w) 255) (symaddr Symbols.Ubsan.s_crc_braid_table).
Local Ltac b1ld c w := bld 1 (Z.land (Z.shiftr (Z.lxor c w) 8) 255) (symaddr (Symbols.Ubsan.s_crc_braid_table + 0x400)%Z).
Local Ltac b2ld c w := bld 2 (Z.land (Z.shiftr (Z.lxor c w) 16) 255) (symaddr (Symbols.Ubsan.s_crc_braid_table + 0x800)%Z).
Local Ltac b3ld c w := bld 3 (Z.land (Z.shiftr (Z.lxor c w) 24) 255) (symaddr (Symbols.Ubsan.s_crc_braid_table + 0xc00)%Z).

(** a new lane register's low half is braid1 of the old lane and word: push mod 2^32 to the four entries *)
Local Ltac lane_close :=
  unfold lane; unfold CM.braid1; cbv zeta;
  repeat first [ rewrite wz_mod32 | rewrite sx32_mod32 | rewrite lxor_mod32 ];
  rewrite ?(Z.mod_small (CT.btab _ _)) by (apply btab_range);
  apply Z.bits_inj'; intros ?n ?Hn; rewrite !Z.lxor_spec; btauto.

Definition CRCU_BR : Z := (symaddr (Symbols.Ubsan.s_crc32_z + 0x134)%Z).
Definition CRCU_BRX : Z := (symaddr (Symbols.Ubsan.s_crc32_z + 0x304)%Z).

Lemma crcU_braid_loop : forall (n : nat) (p : Z) (bs : list byte) (L0 L1 L2 L3 L4 : word) (c0 c1 c2 c3 c4 : Z)
    (ra sp gp tp t0 a0 a2 a3 s6 s7 s8 s9 s10 s11 t4 t5 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  (20 * S n <= length bs)%nat -> 0 < p -> p mod 4 = 0 -> p + Z.of_nat (length bs) < 2^63 ->
  lane L0 c0 -> lane L1 c1 -> lane L2 c2 -> lane L3 c3 -> lane L4 c4 ->
  mem_inv usegs m -> bytes_at usegs m p bs ->
  evt usegs (fun ms' => exists (L0' L1' L2' L3' L4' ra' t2' a3' s6' s7' s8' s9' s10' s11' t4' t5' : word),
      ms' = MS (mkR ra' sp gp tp t0 L1' t2' (wz (-17)) (wz (-21)) a0 (wz (p + 20 * Z.of_nat (S n))) a2 a3' L0' L4' L3' L2'
                    (wz CRCU_BTAB) (wz (symaddr (Symbols.Ubsan.s_crc_braid_table + 0x400)%Z)) (wz (symaddr (Symbols.Ubsan.s_crc_braid_table + 0x800)%Z)) (wz (symaddr (Symbols.Ubsan.s_crc_braid_table + 0xc00)%Z)) s6' s7' s8' s9' s10' s11' (wz 0) t4' t5' (wz (-13)))
               F (wz CRCU_BRX) fc None m (seg_rom usegs)
      /\ (let cs := CM.braid_state [c0; c1; c2; c3; c4] (S n) (map (fun b : byte => bv_unsigned b) bs) in
          lane L0' (nth 0 cs 0) /\ lane L1' (nth 1 cs 0) /\ lane L2' (nth 2 cs 0) /\ lane L3' (nth 3 cs 0) /\ lane L4' (nth 4 cs 0)))
    (MS (mkR ra sp gp tp t0 L1 (wz (Z.of_nat (S n))) (wz (-17)) (wz (-21)) a0 (wz p) a2 a3 L0 L4 L3 L2
             (wz CRCU_BTAB) (wz (symaddr (Symbols.Ubsan.s_crc_braid_table + 0x400)%Z)) (wz (symaddr (Symbols.Ubsan.s_crc_braid_table + 0x800)%Z)) (wz (symaddr (Symbols.Ubsan.s_crc_braid_table + 0xc00)%Z)) s6 s7 s8 s9 s10 s11 (wz 0) t4 t5 (wz (-13)))
        F (wz CRCU_BR) fc None m (seg_rom usegs)).
Proof.
  intros n. induction n as [n IH] using lt_wf_ind. intros until m.
  intros LEN PP P4 PH HL0 HL1 HL2 HL3 HL4 MI BY.
  unfold CRCU_BR, CRCU_BRX, CRCU_BTAB.
  destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 [|b17 [|b18 [|b19 rest]]]]]]]]]]]]]]]]]]]];
    try (cbn [length] in LEN; lia).
  cbn [length] in LEN, PH |- *.
  set (blk := [b0; b1; b2; b3; b4; b5; b6; b7; b8; b9; b10; b11; b12; b13; b14; b15; b16; b17; b18; b19]).
  apply (proj1 (bytes_at_app usegs m p blk rest)) in BY. destruct BY as (BY20 & BYr).
  (* the five words' reads, the first load's last (the load's search meets the most recent first) *)
  pose proof (bytes_at_ov_read usegs m p blk 16 4 BY20 ltac:(cbn; lia)) as RW4.
  pose proof (bytes_at_ov_read usegs m p blk 12 4 BY20 ltac:(cbn; lia)) as RW3.
  pose proof (bytes_at_ov_read usegs m p blk 8 4 BY20 ltac:(cbn; lia)) as RW2.
  pose proof (bytes_at_ov_read usegs m p blk 4 4 BY20 ltac:(cbn; lia)) as RW1.
  pose proof (bytes_at_ov_read usegs m p blk 0 4 BY20 ltac:(cbn; lia)) as RW0.
  cbn [blk firstn skipn Z.of_nat Pos.of_succ_nat Pos.succ] in RW0, RW1, RW2, RW3, RW4.
  rewrite Z.add_0_r in RW0.
  change (Z.of_nat 4) with 4 in RW1. change (Z.of_nat 8) with 8 in RW2.
  change (Z.of_nat 12) with 12 in RW3. change (Z.of_nat 16) with 16 in RW4.
  rewrite <- le4_w4 in RW0, RW1, RW2, RW3, RW4.
  set (w0 := CM.wle (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3)).
  set (w1 := CM.wle (bv_unsigned b4) (bv_unsigned b5) (bv_unsigned b6) (bv_unsigned b7)).
  set (w2 := CM.wle (bv_unsigned b8) (bv_unsigned b9) (bv_unsigned b10) (bv_unsigned b11)).
  set (w3 := CM.wle (bv_unsigned b12) (bv_unsigned b13) (bv_unsigned b14) (bv_unsigned b15)).
  set (w4' := CM.wle (bv_unsigned b16) (bv_unsigned b17) (bv_unsigned b18) (bv_unsigned b19)).
  unfold lane in HL0, HL1, HL2, HL3, HL4.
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
  (* the alignment check and the five wrap checks *)
  do 8 (ustep CRCU_TRAP).
  (* the five words, the count (no step below needs [zs]'s rewrites: the loads are sign-extended entries) *)
  zstep. clear RW0. zstep. clear RW1. zstep. clear RW2. zstep. clear RW3. zstep. clear RW4. zstep.
  (* each lane's x = word ^ crc *)
  zstep. zstep. zstep. zstep. zstep.
  xrem (w4 b0 b1 b2 b3) L0 c0 w0 X0 RX0 MX0 HL0.
  xrem (w4 b4 b5 b6 b7) L1 c1 w1 X1 RX1 MX1 HL1.
  xrem (w4 b8 b9 b10 b11) L2 c2 w2 X2 RX2 MX2 HL2.
  xrem (w4 b12 b13 b14 b15) L3 c3 w3 X3 RX3 MX3 HL3.
  xrem (w4 b16 b17 b18 b19) L4 c4 w4' X4 RX4 MX4 HL4.
  (* byte 0 of every lane, byte 1 of lanes 0-2: their addresses, then the eight loads in the code's order *)
  do 26 zstep.
  rewrite !shl2.
  ix0 X0 MX0. ix0 X1 MX1. ix0 X2 MX2. ix0 X3 MX3. ix0 X4 MX4. ix1 X0 MX0. ix1 X1 MX1. ix1 X2 MX2.
  b0ld c4 w4'. b1ld c0 w0. b0ld c0 w0. b0ld c1 w1. b0ld c2 w2. b0ld c3 w3. b1ld c1 w1. b1ld c2 w2.
  (* byte 1 of lanes 3-4, byte 2 of lanes 0-1 *)
  do 14 zstep.
  ix1 X3 MX3. ix1 X4 MX4. ix2 X0 MX0. ix2 X1 MX1.
  b1ld c3 w3. b1ld c4 w4'. b2ld c0 w0. b2ld c1 w1.
  (* byte 2 of lanes 2-4, byte 3 of every lane *)
  do 25 zstep.
  ix2 X2 MX2. ix2 X3 MX3. ix2 X4 MX4.
  ix3 X0 MX0 c0 w0. ix3 X1 MX1 c1 w1. ix3 X2 MX2 c2 w2. ix3 X3 MX3 c3 w3. ix3 X4 MX4 c4 w4'.
  b2ld c2 w2. b2ld c3 w3. b2ld c4 w4'. b3ld c0 w0. b3ld c1 w1. b3ld c2 w2. b3ld c3 w3. b3ld c4 w4'.
  (* the lanes' xors, the pointer *)
  do 10 zstep. zstep.
  rewrite CC.braid_state_S_front. cbn [firstn skipn map].
  cbn [CM.braid_step map combine CM.words_le fst snd]. fold w0 w1 w2 w3 w4'.
  zstep. br_cases K.
  - (* another turn *)
    destruct n as [|n']; [exfalso; lia|].
    replace (Z.of_nat (S (S n')) + -1) with (Z.of_nat (S n')) by lia.
    replace (p + 20 * Z.of_nat (S (S n'))) with (p + 20 + 20 * Z.of_nat (S n')) by lia.
    eapply evt_mono.
    + eapply (IH n' ltac:(lia) (p + 20) rest _ _ _ _ _ (CM.braid1 c0 w0) (CM.braid1 c1 w1) (CM.braid1 c2 w2)
                 (CM.braid1 c3 w3) (CM.braid1 c4 w4')); try (lane_close).
      all: try lia.
      * exact MI.
      * replace (p + 20) with (p + Z.of_nat (length blk)) by (unfold blk; cbn; lia). exact BYr.
    + cbv beta. intros ms' HPOST. cbv zeta in HPOST.
      destruct HPOST as (L0'' & L1'' & L2'' & L3'' & L4'' & ra' & t2' & a3' & s6' & s7' & s8' & s9' & s10' & s11' & t4' & t5'
                         & -> & LN).
      exists L0'', L1'', L2'', L3'', L4'', ra', t2', a3', s6', s7', s8', s9', s10', s11', t4', t5'.
      split; [reflexivity|]. cbv zeta. exact LN.
  - (* the last turn: out *)
    destruct n as [|n']; [|exfalso; lia].
    change (Z.of_nat 1) with 1. replace (p + 20 * 1) with (p + 20) by lia.
    apply evt_done. cbv zeta.
    do 16 eexists.
    split; [reflexivity|].
    cbn [CM.braid_state CM.braid_run CM.blocks_of nth].
    repeat split; lane_close.
Qed.
