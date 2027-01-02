(* W5W (                  , the UBSan bridge: the U crc32 contract): live GzUW/UCrc_bytes.v md5                                  (gzio UBSan) moved to ZL2W/RtImageU by                   (crc32_z code -0x1c8c, tables -0x288, U framework -> its W5V / W5U twins) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(** * GzUW.UCrc_bytes — crc32_z's bytewise loops on gzio_fuzzer's patched UBSan link (U-B2, learnings-courier,
              )

    The tail loop (one byte a turn,        , with its set-up at        ), the eight-byte loop (       ) and the
    alignment loop (       ).  None stores, so the memory is fixed.  Each pointer increment's wrap check (beq to the
    trap at        ) is false under [p + len < 2^63] ([ustep]); each crc_table entry is read from the image
    ([ctab_rd]).  GzCrcA.CrcA_bytes is the ASan twin; the UBSan code differs (no shadow checks, other registers). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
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

(** one byte's CRC step, from its [xor] with the CRC to the CRC's update (xor; zext.b; slli 2; add; lwu; then k
    more instructions, the last two of the CRC's being srli 8 and xor): the entry read from the image, and the new
    CRC named [c'] *)
Ltac zs_n n := lazymatch n with O => idtac | S ?k => zs; zs_n k end.
Ltac cstep_k MI b c c' RC' n :=
  zs; zs; zs; zs;
  let ix := constr:(Z.land (Z.lxor (bv_unsigned b) c) 255) in
  let Rix := fresh "Rix" in let Rt := fresh "Rt" in let RDt := fresh "RDt" in
  pose proof (land255_range (Z.lxor (bv_unsigned b) c)) as Rix;
  pose proof (ctab_range ix) as Rt;
  pose proof (ctab_rd _ ix ((symaddr Symbols.Ubsan.s_crc_table) + Z.shiftl ix 2) MI Rix ltac:(rewrite shl2; unfold CRCU_CTAB; lia)) as RDt;
  zs; zs_n n;
  change (Z.lxor (Z.shiftr c 8) (CT.ctab ix)) with (CM.crc_byte c (bv_unsigned b));
  set (c' := CM.crc_byte c (bv_unsigned b));
  assert (RC' : 0 <= c' < 2^32) by (subst c'; apply crc_byte_range; lia);
  clear Rix Rt RDt.
Ltac cstep MI b c c' RC' := cstep_k MI b c c' RC' 2%nat.
Ltac cstep3 MI b c c' RC' := cstep_k MI b c c' RC' 3%nat.
Ltac cstep4 MI b c c' RC' := cstep_k MI b c c' RC' 4%nat.

Definition CRCU_TL : Z := (symaddr (Symbols.Ubsan.s_crc32_z + 0x700)%Z).
Definition CRCU_TLS : Z := (symaddr (Symbols.Ubsan.s_crc32_z + 0x6e0)%Z).
Definition CRCU_TLX : Z := (symaddr (Symbols.Ubsan.s_crc32_z + 0x730)%Z).
Definition CRCU_L8 : Z := (symaddr (Symbols.Ubsan.s_crc32_z + 0x594)%Z).
Definition CRCU_AL : Z := (symaddr (Symbols.Ubsan.s_crc32_z + 0x74)%Z).
Definition CRCU_ALX : Z := (symaddr (Symbols.Ubsan.s_crc32_z + 0xc8)%Z).

Section BYTES.
Variable m : mem.
Hypothesis MI : mem_inv usegs m.

(** The tail loop: a1 = the byte, a2 = the end, a4 = the CRC *)
Lemma crcU_tail_loop : forall (n : nat) (p c e : Z) (bs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  length bs = S n -> e = p + Z.of_nat (length bs) -> 0 <= c < 2^32 -> 0 < p -> p + Z.of_nat (length bs) < 2^63 ->
  bytes_at usegs m p bs ->
  evt usegs (fun ms' => exists a5',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz CRCU_CTAB) (wz e) (wz e) (wz (-1))
                    (wz (CM.crc_bytes c (map (fun b : byte => bv_unsigned b) bs))) a5' (wz e) a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz CRCU_TLX) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz CRCU_CTAB) (wz p) (wz e) (wz (-1)) (wz c) a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz CRCU_TL) fc None m (seg_rom usegs)).
Proof using MI.
  intros n. induction n as [n IH] using lt_wf_ind. intros p c e bs; intros until fc; intros LEN HE RC PP PH BY.
  destruct bs as [|b bs']; [discriminate|]. cbn [length] in LEN. injection LEN as LEN.
  apply (proj1 (bytes_at_app usegs m p [b] bs')) in BY. destruct BY as (BY1 & BY2).
  pose proof (u8ro_read usegs m p [b] 0 b (wa (p + 0)) BY1 eq_refl ltac:(lia) eq_refl) as RD.
  replace (p + 0) with p in RD by lia.
  pose proof (bv_unsigned_in_range 8 b) as Rb. change (bv_modulus 8) with 256 in Rb.
  cbn [length] in PH, HE |- *.
  unfold CRCU_TL, CRCU_TLX, CRCU_CTAB.
  ustep CRCU_TRAP. zs. cbv beta.
  cstep3 MI b c c1 RC1.
  zs. clear RD.
  cbn [map]. rewrite CM.crc_bytes_cons. fold c1.
  destruct bs' as [|b2 bs2].
  - (* the last byte: out *)
    cbn [length] in *. replace e with (p + 1) in * by lia.
    zs. br_false.
    apply evt_done. eexists. cbn [map]. rewrite CM.crc_bytes_nil. reflexivity.
  - (* more bytes: round again *)
    cbn [length] in *.
    zs. br_true.
    eapply (IH (length bs2) ltac:(lia) (p + 1) c1 e (b2 :: bs2)); [reflexivity| cbn [length]; lia| exact RC1| lia| cbn [length]; lia| exact BY2].
Qed.

(** From        : the count in a2 ([beqz] to the end), the end pointer, then the loop *)
Lemma crcU_tail : forall (p c : Z) (bs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  0 <= c < 2^32 -> 0 < p -> p + Z.of_nat (length bs) < 2^63 -> bytes_at usegs m p bs ->
  evt usegs (fun ms' => exists a1' a2' a3' a5' a6',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz CRCU_CTAB) a1' a2' a3'
                    (wz (CM.crc_bytes c (map (fun b : byte => bv_unsigned b) bs))) a5' a6' a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz CRCU_TLX) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz CRCU_CTAB) (wz p) (wz (Z.of_nat (length bs))) a3 (wz c) a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz CRCU_TLS) fc None m (seg_rom usegs)).
Proof using MI.
  intros until fc. intros RC PP PH BY.
  unfold CRCU_TLS, CRCU_TLX, CRCU_CTAB.
  destruct bs as [|b bs'].
  - cbn [length Z.of_nat]. zs. br_true.
    apply evt_done. do 5 eexists. cbn [map]. rewrite CM.crc_bytes_nil. reflexivity.
  - cbn [length] in PH |- *.
    zs. br_false.
    zs. rewrite (zb_lxor_ones p) by lia.
    zs. zs. br_false.
    zs. zs. zs. zs.
    eapply evt_cut.
    { eapply (crcU_tail_loop (length bs') p c _ (b :: bs')); [reflexivity| cbn [length]; lia| exact RC| exact PP| cbn [length]; lia| exact BY]. }
    intros ms' (a5' & ->). apply evt_done. do 5 eexists. reflexivity.
Qed.

(** The eight-byte loop: a1 = the bytes, a2 = the count, a4 = the CRC, a7 = the turn's start *)
Lemma crcU_loop8 : forall (k r : nat) (p c : Z) (bs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  length bs = (8 * S k + r)%nat -> (r < 8)%nat -> 0 <= c < 2^32 -> 0 < p -> p + Z.of_nat (length bs) < 2^63 ->
  bytes_at usegs m p bs ->
  evt usegs (fun ms' => exists t0' t1' t2' t3' a7',
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz CRCU_CTAB) (wz (p + Z.of_nat (8 * S k))) (wz (Z.of_nat r)) (wz (-1))
                    (wz (CM.crc_bytes c (map (fun b : byte => bv_unsigned b) (firstn (8 * S k) bs)))) (wz (-2)) (wz 7) a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4 t5 t6)
               F (wz CRCU_TLS) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz CRCU_CTAB) (wz p) (wz (Z.of_nat (length bs))) (wz (-1)) (wz c) (wz (-2)) (wz 7) a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz CRCU_L8) fc None m (seg_rom usegs)).
Proof using MI.
  intros k. induction k as [k IH] using lt_wf_ind. intros r p c bs; intros until fc; intros LEN Hr RC PP PH BY.
  destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 rest]]]]]]]]; try (cbn [length] in LEN; lia).
  cbn [length] in LEN, PH |- *.
  unfold CRCU_L8, CRCU_TLS, CRCU_CTAB.
  apply (proj1 (bytes_at_app usegs m p [b0; b1; b2; b3; b4; b5; b6; b7] rest)) in BY. destruct BY as (BY8 & BYr).
  pose proof (u8ro_read usegs m p _ 0 b0 (wa (p + 0)) BY8 eq_refl ltac:(lia) eq_refl) as RD0.
  pose proof (u8ro_read usegs m p _ 1 b1 (wa (p + 1)) BY8 eq_refl ltac:(lia) eq_refl) as RD1.
  pose proof (u8ro_read usegs m p _ 2 b2 (wa (p + 2)) BY8 eq_refl ltac:(lia) eq_refl) as RD2.
  pose proof (u8ro_read usegs m p _ 3 b3 (wa (p + 3)) BY8 eq_refl ltac:(lia) eq_refl) as RD3.
  pose proof (u8ro_read usegs m p _ 4 b4 (wa (p + 4)) BY8 eq_refl ltac:(lia) eq_refl) as RD4.
  pose proof (u8ro_read usegs m p _ 5 b5 (wa (p + 5)) BY8 eq_refl ltac:(lia) eq_refl) as RD5.
  pose proof (u8ro_read usegs m p _ 6 b6 (wa (p + 6)) BY8 eq_refl ltac:(lia) eq_refl) as RD6.
  pose proof (u8ro_read usegs m p _ 7 b7 (wa (p + 7)) BY8 eq_refl ltac:(lia) eq_refl) as RD7.
  rewrite Z.add_0_r in RD0.
  pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1.
  pose proof (bv_unsigned_in_range 8 b2) as R2. pose proof (bv_unsigned_in_range 8 b3) as R3.
  pose proof (bv_unsigned_in_range 8 b4) as R4. pose proof (bv_unsigned_in_range 8 b5) as R5.
  pose proof (bv_unsigned_in_range 8 b6) as R6. pose proof (bv_unsigned_in_range 8 b7) as R7.
  change (bv_modulus 8) with 256 in R0, R1, R2, R3, R4, R5, R6, R7.
  (* the eight wrap checks *)
  do 15 (ustep CRCU_TRAP).
  (* bytes 0..3 *)
  zs. zs. zs. zs. cbv beta.
  cstep MI b0 c c1 RC1. cstep MI b1 c1 c2 RC2. cstep MI b2 c2 c3 RC3. cstep MI b3 c3 c4 RC4.
  (* bytes 4..7; the count between byte 7's entry and its CRC update *)
  zs. zs. zs. zs. cbv beta.
  cstep MI b4 c4 c5 RC5. cstep MI b5 c5 c6 RC6. cstep MI b6 c6 c7 RC7. cstep3 MI b7 c7 c8 RC8.
  zs.
  replace (Z.of_nat (S (S (S (S (S (S (S (S (length rest))))))))) + -8) with (Z.of_nat (length rest)) by lia.
  destruct k as [|k'].
  - (* out: the count is below eight *)
    zs. br_false. zs.
    replace (p + Z.of_nat (8 * 1)) with (p + 8) by lia.
    replace (Z.of_nat (length rest)) with (Z.of_nat r) by lia.
    apply evt_done. do 5 eexists.
    cbn [Nat.mul Nat.add firstn map]. rewrite !CM.crc_bytes_cons, CM.crc_bytes_nil. reflexivity.
  - (* another eight *)
    zs. br_true.
    replace (8 * S (S k'))%nat with (8 + 8 * S k')%nat by lia.
    replace (p + Z.of_nat (8 + 8 * S k')) with (p + 8 + Z.of_nat (8 * S k')) by lia.
    cbn [Nat.add firstn map]. rewrite !CM.crc_bytes_cons.
    eapply (IH k' ltac:(lia) r (p + 8) c8 rest); [lia| lia| exact RC8| lia| lia|].
    replace (p + 8) with (p + Z.of_nat (length [b0; b1; b2; b3; b4; b5; b6; b7])) by (cbn; lia). exact BYr.
Qed.

(** The alignment loop (len >= 23): a7 = t0 = the byte, a6 = the count, a5 = 1, a4 = the CRC; S j bytes to the
    next four-byte boundary *)
Lemma crcU_align_loop : forall (j : nat) (p c n : Z) (bs : list byte)
    (ra sp gp tp t1 t2 s0 s1 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  Z.of_nat (S j) = (4 - p mod 4) mod 4 -> (S j < length bs)%nat -> n = Z.of_nat (length bs) -> 0 <= c < 2^32 -> 0 < p ->
  p + n < 2^63 -> bytes_at usegs m p bs ->
  evt usegs (fun ms' => exists t1',
      ms' = MS (mkR ra sp gp tp (wz (p + Z.of_nat (S j))) t1' t2 s0 s1 (wz CRCU_CTAB) (wz (p + Z.of_nat (S j)))
                    (wz (n - Z.of_nat (S j))) (wz (-1)) (wz (CM.crc_bytes c (map (fun b : byte => bv_unsigned b) (firstn (S j) bs))))
                    (wz 1) (wz (n - Z.of_nat (S j))) (wz (p + Z.of_nat (S j)))
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz CRCU_ALX) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp (wz p) t1 t2 s0 s1 (wz CRCU_CTAB) a1 a2 (wz (-1)) (wz c) (wz 1) (wz n) (wz p)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz CRCU_AL) fc None m (seg_rom usegs)).
Proof using MI.
  intros j. induction j as [j IH] using lt_wf_ind. intros p c n bs; intros until fc; intros NA LEN HN RC PP PH BY.
  destruct bs as [|b bs']; [cbn in LEN; lia|]. cbn [length] in LEN, HN.
  apply (proj1 (bytes_at_app usegs m p [b] bs')) in BY. destruct BY as (BY1 & BY2).
  pose proof (u8ro_read usegs m p [b] 0 b (wa (p + 0)) BY1 eq_refl ltac:(lia) eq_refl) as RD.
  replace (p + 0) with p in RD by lia.
  pose proof (bv_unsigned_in_range 8 b) as Rb. change (bv_modulus 8) with 256 in Rb.
  unfold CRCU_AL, CRCU_ALX, CRCU_CTAB.
  ustep CRCU_TRAP. zs. cbv beta.
  cstep4 MI b c c1 RC1.
  zs. clear RD.
  (* len was not 1 *)
  zs. br_false.
  zs. rewrite (land3 (p + 1)) by lia.
  zs. zs.
  zs. br_cases K.
  - (* not yet aligned: round again *)
    destruct j as [|j']; [exfalso; Z.div_mod_to_equations; lia|].
    replace (p + Z.of_nat (S (S j'))) with (p + 1 + Z.of_nat (S j')) by lia.
    replace (n - Z.of_nat (S (S j'))) with (n + -1 - Z.of_nat (S j')) by lia.
    cbn [firstn map]. rewrite CM.crc_bytes_cons. fold c1.
    eapply (IH j' ltac:(lia) (p + 1) c1 (n + -1) bs'); [Z.div_mod_to_equations; lia| lia| lia| exact RC1| lia| lia|].
    replace (p + 1) with (p + Z.of_nat (length [b])) by (cbn; lia). exact BY2.
  - (* aligned: out *)
    assert (Ej : j = 0%nat) by (Z.div_mod_to_equations; lia). subst j.
    zs.
    replace (p + Z.of_nat 1) with (p + 1) by lia. replace (n - Z.of_nat 1) with (n + -1) by lia.
    apply evt_done. eexists.
    cbn [firstn map]. rewrite CM.crc_bytes_cons, CM.crc_bytes_nil. reflexivity.
Qed.
End BYTES.
