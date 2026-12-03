(* W5W (                  , the UBSan bridge: the U crc32 contract): live GzUW/UCrc_last.v md5                                  (gzio UBSan) moved to ZL2W/RtImageU by                   (crc32_z code -0x1c8c, tables -0x288, U framework -> its W5V / W5U twins) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(** * GzUW.UCrc_last — crc32_z's last braided block on gzio_fuzzer's patched UBSan link (U-B2, learnings-courier,
              )

    From         (the block's alignment checked) to        : the five wrap checks, then the five words folded
    through crc_word one byte at a time (zext.b; slli 2; add; lw; srliw 8; xor), each word's lane and word xored in
    at its last byte; the result is [CM.braid_last] of the lanes.  The count left (len - 20 blks, blks spilled at
    0(sp)) goes to a2.  No stores.  The walk keeps each running value [A] only modulo 2^32 (the entries are lw:
    sign extended), as                     (the ASan twin) does; the running value is read off a3 ([rem13]). *)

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

(** register a3 (x13) of the bvmap tree *)
Local Ltac get_x13 R := lazymatch R with TNode (TNode _ (Some _) (TNode _ (Some _) (TNode _ (Some ?v) _))) None _ => v end.
Local Ltac rem13 A' :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    let v := get_x13 R in lazymatch v with Z_to_bv _ ?E =>
      let EA := fresh "EA" in remember E as A' eqn:EA end end.

(** a running value's range (xors of 64-bit values and of y >> 8) *)
Local Ltac rng64 :=
  repeat match goal with
  | |- 0 <= Z.lxor _ _ < 2^64 => apply lxor_range; [lia| |]
  | |- 0 <= bv_unsigned _ < 2^64 => apply bv_unsigned_in_range
  | |- 0 <= Z.shiftr ?y 8 < 2^64 => pose proof (shiftr8_range y ltac:(lia)); lia
  end.

(** a running value's low 32 bits: push mod 2^32 to the atoms (lanes, words, entries, y >> 8), then bits *)
Local Ltac m32 W0 W1 W2 W3 W4 :=
  repeat first [ rewrite lxor_mod32 | rewrite sx32_mod32 | rewrite wz_mod32 | rewrite w4_mod32 ];
  repeat match goal with H : bv_unsigned ?L mod 2^32 = _ |- context [bv_unsigned ?L mod 2^32] => rewrite H end;
  rewrite ?(Z.mod_small (CT.ctab _)) by (apply ctab_range);
  repeat match goal with |- context [Z.shiftr ?y 8 mod 2^32] =>
    rewrite (Z.mod_small (Z.shiftr y 8)) by (apply shiftr8_range; lia) end;
  fold W0 W1 W2 W3 W4; unfold CM.crc_word1;
  apply Z.bits_inj'; intros ?n ?Hn; rewrite !Z.lxor_spec; btauto.

(** crc_table's entry (lw) for the running value y: its read posed just before the step, dropped after *)
Local Ltac tab_ld y :=
  lazymatch goal with MI : mem_inv usegs ?mm |- _ =>
    let RD := fresh "RD" in let R1 := fresh "R" in let R2 := fresh "R" in
    pose proof (land255_range y) as R1; pose proof (ctab_range (Z.land y 255)) as R2;
    pose proof (ctab_rd mm (Z.land y 255) ((symaddr Symbols.Ubsan.s_crc_table) + 4 * Z.land y 255) MI R1 ltac:(unfold CRCU_CTAB; lia)) as RD;
    zstep; clear RD end.

(** zext.b; slli 2; add: the entry's address from A (A mod 2^32 = y) *)
Local Ltac ix_a A MA := zstep; zstep; zstep; rewrite (land_mod32 A 255) by lia; rewrite MA, shl2.
(** after the srliw 8 of A and the xor that reads it: y >> 8 *)
Local Ltac sr_a A MA y := change (bv_wrap 32 A) with (A mod 2^32); rewrite MA, (srl8_small y) by lia.

(** one crc_word step from A (A mod 2^32 = y) to A' (A' mod 2^32 = crc_word1 y = y'); [mid] runs between the
    entry's load and the srliw *)
Ltac lstep_mid W0 W1 W2 W3 W4 A MA y A' RA' MA' y' Ry' mid :=
  ix_a A MA; tab_ld y; mid; zstep; zstep; sr_a A MA y;
  rem13 A';
  assert (RA' : 0 <= A' < 2^64) by (subst A'; rng64);
  assert (MA' : A' mod 2^32 = CM.crc_word1 y) by (subst A'; m32 W0 W1 W2 W3 W4);
  set (y' := CM.crc_word1 y) in MA';
  assert (Ry' : 0 <= y' < 2^32) by (unfold y'; apply crc_word1_range; lia).
Ltac lstep W0 W1 W2 W3 W4 A MA y A' RA' MA' y' Ry' := lstep_mid W0 W1 W2 W3 W4 A MA y A' RA' MA' y' Ry' idtac.

(** a word's last step and the next word's start: A' mod 2^32 = (c ^ w) ^ crc_word1 y (the srliw, xor lane, xor
    word, xor entry) *)
Ltac ltrans W0 W1 W2 W3 W4 A MA y c w A' RA' MA' :=
  ix_a A MA; tab_ld y; zstep; zstep; zstep; zstep; sr_a A MA y;
  rem13 A';
  assert (RA' : 0 <= A' < 2^64) by (subst A'; rng64);
  assert (MA' : A' mod 2^32 = Z.lxor (Z.lxor c w) (CM.crc_word1 y)) by (subst A'; m32 W0 W1 W2 W3 W4).

Definition CRCU_LB : Z := (symaddr (Symbols.Ubsan.s_crc32_z + 0x32c)%Z).
Definition CRCU_LBX : Z := (symaddr (Symbols.Ubsan.s_crc32_z + 0x580)%Z).

Section LAST.
Variable m : mem.
Hypothesis MI : mem_inv usegs m.

Lemma crcU_last : forall (q T2 blks : Z) (blk : list byte) (L0 L1 L2 L3 L4 : word) (c0 c1 c2 c3 c4 : Z) (sv : list cell)
    (ra sp gp tp t0 t2 s0 s1 a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  length blk = 20%nat -> 0 < q -> q mod 4 = 0 -> q + 20 < 2^63 -> 0 <= T2 < 2^64 -> 0 <= blks < 2^64 ->
  lane L0 c0 -> lane L1 c1 -> lane L2 c2 -> lane L3 c3 -> lane L4 c4 ->
  bytes_at usegs m q blk -> rw_cells usegs m (bv_unsigned sp) (C8 (wz blks) :: sv) ->
  evt usegs (fun ms' => exists (t0' t2' a2' a3' a5' a6' t3' t4' : word),
      ms' = MS (mkR ra sp gp tp t0' L1 t2' s0 s1 (wz CRCU_CTAB) (wz (q + 20)) a2' a3'
                    (wz (CM.braid_last [c0; c1; c2; c3; c4] (map (fun b : byte => bv_unsigned b) blk))) a5' a6' L2
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5 t6)
               F (wz CRCU_LBX) fc None m (seg_rom usegs)
      /\ bv_unsigned a2' = (T2 + blks * -20) mod 2^64)
    (MS (mkR ra sp gp tp t0 L1 t2 s0 s1 (wz CRCU_CTAB) (wz q) (wz T2) a3 L0 L4 L3 L2
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz CRCU_LB) fc None m (seg_rom usegs)).
Proof using MI.
  intros until fc. intros LEN PQ Q4 QH RT2 RB HL0 HL1 HL2 HL3 HL4 BY FR.
  unfold CRCU_LB, CRCU_LBX, CRCU_CTAB.
  destruct blk as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 [|b17 [|b18 [|b19 [|? ?]]]]]]]]]]]]]]]]]]]]];
    try (cbn [length] in LEN; lia).
  (* the word reads, the first load's last *)
  pose proof (bytes_at_ov_read usegs m q _ 12 4 BY ltac:(cbn; lia)) as RW3.
  pose proof (bytes_at_ov_read usegs m q _ 8 4 BY ltac:(cbn; lia)) as RW2.
  pose proof (bytes_at_ov_read usegs m q _ 4 4 BY ltac:(cbn; lia)) as RW1.
  pose proof (bytes_at_ov_read usegs m q _ 0 4 BY ltac:(cbn; lia)) as RW0.
  cbn [firstn skipn Z.of_nat Pos.of_succ_nat Pos.succ] in RW0, RW1, RW2, RW3.
  rewrite Z.add_0_r in RW0.
  change (Z.of_nat 4) with 4 in RW1. change (Z.of_nat 8) with 8 in RW2. change (Z.of_nat 12) with 12 in RW3.
  rewrite <- le4_w4 in RW0, RW1, RW2, RW3.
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
  (* the five wrap checks, words 0-3 *)
  do 10 (ustep CRCU_TRAP).
  zstep. clear RW0. zstep. clear RW1. zstep. clear RW2. zstep. clear RW3.
  (* word 0: x0 = word0 ^ crc0 *)
  zstep. rem13 A00.
  assert (RA00 : 0 <= A00 < 2^64) by (subst A00; rng64).
  assert (MA00 : A00 mod 2^32 = Z.lxor c0 w0) by (subst A00; m32 w0 w1 w2 w3 w4').
  set (x0 := Z.lxor c0 w0) in MA00.
  assert (Rx0 : 0 <= x0 < 2^32) by (unfold x0; apply lxor32_range; lia).
  lstep w0 w1 w2 w3 w4' A00 MA00 x0 A01 RA01 MA01 y01 Ry01.
  lstep w0 w1 w2 w3 w4' A01 MA01 y01 A02 RA02 MA02 y02 Ry02.
  lstep w0 w1 w2 w3 w4' A02 MA02 y02 A03 RA03 MA03 y03 Ry03.
  ltrans w0 w1 w2 w3 w4' A03 MA03 y03 c1 w1 A10 RA10 MA10.
  set (x1 := Z.lxor (Z.lxor c1 w1) (CM.crc_word1 y03)) in MA10.
  assert (Rx1 : 0 <= x1 < 2^32) by (unfold x1; apply lxor32_range; [apply lxor32_range; lia| apply crc_word1_range; lia]).
  lstep w0 w1 w2 w3 w4' A10 MA10 x1 A11 RA11 MA11 y11 Ry11.
  lstep w0 w1 w2 w3 w4' A11 MA11 y11 A12 RA12 MA12 y12 Ry12.
  lstep w0 w1 w2 w3 w4' A12 MA12 y12 A13 RA13 MA13 y13 Ry13.
  ltrans w0 w1 w2 w3 w4' A13 MA13 y13 c2 w2 A20 RA20 MA20.
  set (x2 := Z.lxor (Z.lxor c2 w2) (CM.crc_word1 y13)) in MA20.
  assert (Rx2 : 0 <= x2 < 2^32) by (unfold x2; apply lxor32_range; [apply lxor32_range; lia| apply crc_word1_range; lia]).
  lstep w0 w1 w2 w3 w4' A20 MA20 x2 A21 RA21 MA21 y21 Ry21.
  lstep w0 w1 w2 w3 w4' A21 MA21 y21 A22 RA22 MA22 y22 Ry22.
  lstep w0 w1 w2 w3 w4' A22 MA22 y22 A23 RA23 MA23 y23 Ry23.
  ltrans w0 w1 w2 w3 w4' A23 MA23 y23 c3 w3 A30 RA30 MA30.
  set (x3 := Z.lxor (Z.lxor c3 w3) (CM.crc_word1 y23)) in MA30.
  assert (Rx3 : 0 <= x3 < 2^32) by (unfold x3; apply lxor32_range; [apply lxor32_range; lia| apply crc_word1_range; lia]).
  lstep w0 w1 w2 w3 w4' A30 MA30 x3 A31 RA31 MA31 y31 Ry31.
  lstep w0 w1 w2 w3 w4' A31 MA31 y31 A32 RA32 MA32 y32 Ry32.
  (* word 3's third step loads word 4 (into a6) between the entry and the shift *)
  pose proof (bytes_at_ov_read usegs m q _ 16 4 BY ltac:(cbn; lia)) as RW4.
  cbn [firstn skipn Z.of_nat Pos.of_succ_nat Pos.succ] in RW4. change (Z.of_nat 16) with 16 in RW4.
  rewrite <- le4_w4 in RW4.
  lstep_mid w0 w1 w2 w3 w4' A32 MA32 y32 A33 RA33 MA33 y33 Ry33 ltac:(zstep; clear RW4).
  ltrans w0 w1 w2 w3 w4' A33 MA33 y33 c4 w4' A40 RA40 MA40.
  set (x4 := Z.lxor (Z.lxor c4 w4') (CM.crc_word1 y33)) in MA40.
  assert (Rx4 : 0 <= x4 < 2^32) by (unfold x4; apply lxor32_range; [apply lxor32_range; lia| apply crc_word1_range; lia]).
  lstep w0 w1 w2 w3 w4' A40 MA40 x4 A41 RA41 MA41 y41 Ry41.
  lstep w0 w1 w2 w3 w4' A41 MA41 y41 A42 RA42 MA42 y42 Ry42.
  (* word 4's third step: li a5, -20 between the entry and the shift *)
  (* (a bare [ltac:(zstep)] argument runs at the call, before the entry's address: hence the [idtac;]) *)
  lstep_mid w0 w1 w2 w3 w4' A42 MA42 y42 A43 RA43 MA43 y43 Ry43 ltac:(idtac; zstep).
  (* the last step: lwu the entry, blks back from the frame, the count, the CRC, the pointer *)
  ix_a A43 MA43.
  pose proof (land255_range y43) as R43. pose proof (ctab_range (Z.land y43 255)) as T43.
  pose proof (ctab_rd m (Z.land y43 255) ((symaddr Symbols.Ubsan.s_crc_table) + 4 * Z.land y43 255) MI R43 ltac:(unfold CRCU_CTAB; lia)) as RD43.
  zs. clear RD43.
  zstep. zstep. zstep. zstep. zstep.
  sr_a A43 MA43 y43.
  zstep.
  replace (Z.lxor (CT.ctab (Z.land y43 255)) (Z.shiftr y43 8)) with (CM.crc_word1 y43)
    by (unfold CM.crc_word1; apply Z.lxor_comm).
  (* the model's braid_last, folded through the walk's names *)
  assert (EBL : CM.braid_last [c0; c1; c2; c3; c4]
                  (map (fun b : byte => bv_unsigned b) [b0; b1; b2; b3; b4; b5; b6; b7; b8; b9; b10; b11; b12; b13; b14; b15; b16; b17; b18; b19])
                = CM.crc_word1 y43).
  { cbn [CM.braid_last CM.words_le map]. fold w0 w1 w2 w3 w4'. unfold CM.crc_word.
    fold x0 y01 y02 y03 x1 y11 y12 y13 x2 y21 y22 y23 x3 y31 y32 y33 x4 y41 y42 y43. reflexivity. }
  rewrite EBL.
  apply evt_done. do 8 eexists. split; [reflexivity|].
  rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?z) with (z mod 2^64).
  replace (blks * 18446744073709551596 + T2) with ((T2 + blks * -20) + blks * 2^64) by lia.
  apply Z.mod_add. lia.
Qed.
End LAST.
