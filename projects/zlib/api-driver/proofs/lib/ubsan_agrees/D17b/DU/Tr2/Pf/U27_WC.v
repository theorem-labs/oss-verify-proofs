(*                       arm 27 (mutate) on r2 UBSAN, walk part C: the return point of dsl_zalloc target_run+0x2004:
   refused (a0 = 0) -> the skip join target_run+0x2928; granted -> memcpy (ra target_run+0x2020), the length / mask
   arithmetic, the edit (mode 0: flip one byte; mode 2: dsl_fill, ra target_run+0x28b8; mode 1: none), the kind string, to
   the call of dsl_note (ra target_run+0x28f4). Route: 11-15 plain D17b/DP/Sp/P_tr_M.v tr_M34 / tr_M5 (w2 source) with the
   r2 UBSan code (memcpy and dsl_fill called; their specs are the built       D17b/DU/F_memcpy.memcpy_spec and
   D17b/DU/Sp/H_fill.dsl_fill_spec). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ByteFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_WA U27_WB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P27_RET_ZALLOC : Z := (addr! (AddrU.f_target_run + 0x2004)).
Definition P27_RA_NOTE : Z := (addr! (AddrU.f_target_run + 0x28f4)).
Definition U_DSL_NOTE27 : Z := AddrU.f_dsl_note.
Definition P27_FMT : Z := AddrU.a_target_run_86.    (** "mutate kind=%s mode=%u src=%lu off=%lu len=%lu mask=%02x\n" *)
Definition P27_STR_ZBUF : Z := AddrU.a_target_run_65.
Definition P27_STR_RAW : Z := AddrU.a_target_run_85.
Definition kstr27 (kf : Z) : Z := if kf =? 0 then P27_STR_RAW else P27_STR_ZBUF.

(** memcpy over Z (the 11-15 plain P_tr_M.v:437-460 memcpy_postZ / memcpy_specZ, here over the built       DU
    F_memcpy.memcpy_spec; same names, RULING    ) *)
Definition memcpy_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst src len : Z) (bs : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' dst [CB (Z.to_nat len) bs] /\ bytes_at psegs m' src bs.

Lemma memcpy_specZ : forall (dst src len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (bs junk : list byte),
  0 <= dst -> dst + len < 2^64 -> 0 <= src -> src + len < 2^64 -> 0 <= len ->
  bytes_at psegs m src bs -> length bs = Z.to_nat len -> rw_cells psegs m dst [CB (Z.to_nat len) junk] ->
  (src + len <= dst \/ dst + len <= src) -> mem_inv psegs m ->
  evt psegs (memcpy_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst src len bs m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_memcpy) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 DL S0 SL L0 SRC LEN DST SEP MI.
  pose proof (F_memcpy.memcpy_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m bs junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit src) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]|].
  cbv beta. intros ms' PO. unfold F_memcpy.memcpy_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit src) in PO by lia. exact PO.
Qed.

(** 11-15 P_tr_M.v:557 (RULING      same name, local) *)
Lemma le1_lit : forall v, 0 <= v < 2^64 -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof. intros v Hv. unfold le1. rewrite unsigned_lit by lia. reflexivity. Qed.

(** H_fill.dsl_fill_spec with its footprint [fillW] written out (the [call] tactic compares footprints by [lia]) *)
Definition dsl_fill_postU (x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (vA : Z) (v : vmc) (Q n : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegs)
    /\ munch [(vA + 168, vA + 176); (Q, Q + n)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (set_rng v (fb_last (Z.to_nat n) (mv_rng v)))
    /\ rw_cells psegs m' Q [CB (Z.to_nat n) (map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng v)))].

Lemma dsl_fill_specU : forall (vA : Z) (v : vmc) (Q n : Z) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> vmc_wf v -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 ->
  rw_cells psegs m Q [CB (Z.to_nat n) junk] -> 0 <= n -> 0 < Q -> (Q + n <= vA \/ vA + VSIZE <= Q) -> mem_inv psegs m ->
  evt psegs (dsl_fill_postU x1 x2 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc vA v Q n m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 Q) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_FILL) fc None m (seg_rom psegs)).
Proof.
  intros. eapply evt_mono; [eapply dsl_fill_spec; eassumption|]. cbv beta. intros ms' P. exact P.
Qed.

(** the note's "len" argument: the clamped fill length in mode 2, else 0 (11-15 UBSan U_tr_M5.v:33 m5_len, same name) *)
Definition m5_len (mode lenv : Z) : Z := if mode =? 2 then lenv else 0.
Lemma m5_len_eq : forall mode lenv, 0 <= mode < 3 -> 0 <= lenv < 2^64 ->
  Z.land ((Z.b2z (0 <? (mode + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) lenv = m5_len mode lenv.
Proof.
  intros mode lenv HM HL. unfold m5_len.
  assert (E : mode = 0 \/ mode = 1 \/ mode = 2) by lia.
  destruct E as [-> | [-> | ->]].
  - reflexivity.
  - reflexivity.
  - replace ((Z.b2z (0 <? (2 + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) with (Z.ones 64) by reflexivity.
    change (if 2 =? 2 then lenv else 0) with lenv.
    rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. exact HL.
Qed.
Definition P27_NOTE_TAIL : Z := (addr! (AddrU.f_target_run + 0x28c4)).

(** target_run+0x28c4 .. the call of dsl_note: a4 = sn, a6 = len or 0, a1 = the format, a0 = &V, a3 = mode, a5 = off, a7 = mask *)
Lemma tr_C_note : forall (Q : machine_state -> Prop) (SPF n mode lenS : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x26 x27 x28 x29 x30 x31 : word),
  SPF + 1312 <= 2^64 -> 0 <= SPF -> 0 <= mode < 3 -> 0 <= lenS < 2^64 ->
  rw_cells psegs m (SPF + 264) [C8 (Z_to_bv 64 n)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_NOTE) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 P27_FMT) x12
                       (Z_to_bv 64 mode) (Z_to_bv 64 n) x9 (Z_to_bv 64 (m5_len mode lenS)) x18
                       x18 (Z_to_bv 64 lenS) x20 x21 x22 (Z_to_bv 64 mode) x24 (Z_to_bv 64 (SPF + P_VH_END)) x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 U_DSL_NOTE27) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 lenS) x20 x21 x22 (Z_to_bv 64 mode) x24 (Z_to_bv 64 (SPF + P_VH_END)) x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_NOTE_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SPB SP0 MR LR C264 K. unfold P27_NOTE_TAIL, P27_RA_NOTE, P27_FMT, U_DSL_NOTE27, P_VH_END in *.
  do 12 zstep.
  rewrite m5_len_eq by lia. exact K.
Qed.

(** target_run+0x2080 (after a flip or no edit): beqz s4 -> +0x28bc (a2 = "raw") | +0x2084 (a2 = "zbuf"; j +0x28c4) *)
Lemma tr_C_k80 : forall (Q : machine_state -> Prop) (SPF kf : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= kf < 2 ->
  (forall y10 : word, evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 y10 x11 (Z_to_bv 64 (kstr27 kf)) x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 kf) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_NOTE_TAIL) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 kf) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2080))) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros KR K. unfold P27_NOTE_TAIL, kstr27, P27_STR_RAW, P27_STR_ZBUF in *.
  zstep. destruct (Z.eq_dec kf 0) as [K0|K1].
  - br_t B. clear B. subst kf. cbn [Z.eqb] in K. zstep. zstep. apply K.
  - br_f B. clear B. replace (kf =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact K1). zstep. zstep. zstep. apply K.
Qed.

(** target_run+0x28b8 (after dsl_fill): bnez s4 -> +0x2084 (a2 = "zbuf"; j +0x28c4) | +0x28bc (a2 = "raw") *)
Lemma tr_C_kb8 : forall (Q : machine_state -> Prop) (SPF kf : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= kf < 2 ->
  (forall y10 : word, evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 y10 x11 (Z_to_bv 64 (kstr27 kf)) x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 kf) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_NOTE_TAIL) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 kf) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x28b8))) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros KR K. unfold P27_NOTE_TAIL, kstr27, P27_STR_RAW, P27_STR_ZBUF in *.
  zstep. destruct (Z.eq_dec kf 0) as [K0|K1].
  - br_f B. clear B. subst kf. cbn [Z.eqb] in K. zstep. zstep. apply K.
  - br_t B. clear B. replace (kf =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact K1). zstep. zstep. zstep. apply K.
Qed.

Section WC.
  (** dsl_zalloc refused: beqz a0 -> j +0x2928 *)
  Lemma tr_C0 : forall (Q : machine_state -> Prop) (SPF : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                         x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P27_SKIP) fc None m (seg_rom psegs)) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                         x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P27_RET_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold P27_RET_ZALLOC, P27_SKIP in *.
    zstep. br_t B. clear B. exact K.
  Qed.

  (** clang's "1 + byte % 255" through the band-C constant 0xff80 (SPF+56) *)
  Lemma mask_eq : forall c4, 0 <= c4 < 256 ->
    bv_swrap 32 (Z.land ((c4 + Z.land ((Z.b2z (c4 mod 65536 <? 255) + -1) mod 18446744073709551616) 65281) mod 18446744073709551616) 65535 + 1)
    = 1 + c4 mod 255.
  Proof.
    intros c4 H. rewrite (Z.mod_small c4 65536) by lia.
    destruct (Z.ltb_spec c4 255) as [L|L].
    - cbn [Z.b2z]. change ((1 + -1) mod 18446744073709551616) with 0. rewrite Z.land_0_l, Z.add_0_r.
      rewrite (Z.mod_small c4 18446744073709551616) by lia.
      change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. rewrite (Z.mod_small c4 (2 ^ 16)) by lia.
      rewrite swrap32_id by lia. rewrite (Z.mod_small c4 255) by lia. lia.
    - assert (E : c4 = 255) by lia. subst c4. reflexivity.
  Qed.

  Lemma skipn_nth_cons : forall {A} (l : list A) i d, (i < length l)%nat -> skipn i l = nth i l d :: skipn (S i) l.
  Proof.
    intros A l. induction l as [|x l IH]; intros i d H; cbn in H; [lia|].
    destruct i as [|i]; [reflexivity|]. cbn [skipn nth]. apply IH. lia.
  Qed.

  (** a byte cell cut in three, and glued back *)
  Lemma cb_split3 : forall m A (bs : list byte) (a b c : nat), length bs = (a + b + c)%nat ->
    rw_cells psegs m A [CB (a + b + c) bs] ->
    rw_cells psegs m A [CB a (firstn a bs)] /\ rw_cells psegs m (A + Z.of_nat a) [CB b (firstn b (skipn a bs))]
    /\ rw_cells psegs m (A + Z.of_nat a + Z.of_nat b) [CB c (skipn b (skipn a bs))].
  Proof.
    intros m A bs a b c L H.
    apply (rw_cells_split_CB psegs m A [] (a + b + c) bs [] [a; b; c]) in H; [| cbn; lia].
    cbn [app mk_CB_cells] in H.
    rewrite (firstn_all2 (n := c) (skipn b (skipn a bs))) in H by (rewrite !length_skipn; lia).
    apply (proj1 (rw_cells_app psegs m A [CB a (firstn a bs)] _)) in H. destruct H as [H1 H23].
    cbn [cells_size csize] in H23. rewrite Nat.add_0_r in H23.
    apply (proj1 (rw_cells_app psegs m _ [CB b (firstn b (skipn a bs))] _)) in H23. destruct H23 as [H2 H3].
    cbn [cells_size csize] in H3. rewrite Nat.add_0_r in H3.
    split; [exact H1|]. split; [exact H2| exact H3].
  Qed.

  Lemma cb_merge3 : forall m A (x y z : list byte) (a b c : nat),
    rw_cells psegs m A [CB a x] -> rw_cells psegs m (A + Z.of_nat a) [CB b y] -> rw_cells psegs m (A + Z.of_nat a + Z.of_nat b) [CB c z] ->
    rw_cells psegs m A [CB (a + b + c) (x ++ y ++ z)].
  Proof.
    intros m A x y z a b c H1 H2 H3.
    assert (L1 : length x = a) by (destruct H1 as [[W _] _]; cbn in W; tauto).
    assert (L2 : length y = b) by (destruct H2 as [[W _] _]; cbn in W; tauto).
    assert (L3 : length z = c) by (destruct H3 as [[W _] _]; cbn in W; tauto).
    assert (H23 : rw_cells psegs m (A + Z.of_nat a) ([CB b y] ++ [CB c z])).
    { apply (proj2 (rw_cells_app psegs m _ [CB b y] [CB c z])). split; [exact H2|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H3. }
    assert (H123 : rw_cells psegs m A ([CB a x] ++ [CB b y; CB c z])).
    { apply (proj2 (rw_cells_app psegs m A [CB a x] _)). split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H23. }
    eapply rw_cells_recast; [exact H123| | |].
    - cbn. rewrite !length_app. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
    - cbn [cells_size csize app]. lia.
  Qed.

  Lemma cb_split3Z : forall m A (bs : list byte) (a b c : Z), 0 <= a -> 0 <= b -> 0 <= c -> length bs = Z.to_nat (a + b + c) ->
    rw_cells psegs m A [CB (Z.to_nat (a + b + c)) bs] ->
    rw_cells psegs m A [CB (Z.to_nat a) (firstn (Z.to_nat a) bs)] /\ rw_cells psegs m (A + a) [CB (Z.to_nat b) (firstn (Z.to_nat b) (skipn (Z.to_nat a) bs))]
    /\ rw_cells psegs m (A + a + b) [CB (Z.to_nat c) (skipn (Z.to_nat b) (skipn (Z.to_nat a) bs))].
  Proof.
    intros m A bs a b c Ha Hb Hc L H.
    assert (E : Z.to_nat (a + b + c) = (Z.to_nat a + Z.to_nat b + Z.to_nat c)%nat) by lia.
    rewrite E in H, L. destruct (cb_split3 m A bs _ _ _ L H) as (H1 & H2 & H3).
    rewrite Z2Nat.id in H2, H3 by lia. rewrite Z2Nat.id in H3 by lia.
    split; [exact H1|]. split; [exact H2| exact H3].
  Qed.

  Lemma cb_merge3Z : forall m A (x y z : list byte) (a b c : Z), 0 <= a -> 0 <= b -> 0 <= c ->
    rw_cells psegs m A [CB (Z.to_nat a) x] -> rw_cells psegs m (A + a) [CB (Z.to_nat b) y] -> rw_cells psegs m (A + a + b) [CB (Z.to_nat c) z] ->
    rw_cells psegs m A [CB (Z.to_nat (a + b + c)) (x ++ y ++ z)].
  Proof.
    intros m A x y z a b c Ha Hb Hc H1 H2 H3.
    replace (Z.to_nat (a + b + c)) with (Z.to_nat a + Z.to_nat b + Z.to_nat c)%nat by lia.
    apply cb_merge3; [exact H1| rewrite Z2Nat.id by lia; exact H2| rewrite !Z2Nat.id by lia; exact H3].
  Qed.

  (** the copy after the edit (mode 0: one byte flipped by [mask]; mode 2: [lenc] filler bytes from the rng at [off]; mode 1: none) *)
  Definition out27 (mode off mask lenc rng : Z) (srcb : list byte) : list byte :=
    if mode =? 0 then upd srcb (Z.to_nat off) (Z_to_bv 8 (Z.lxor (bv_unsigned (nth (Z.to_nat off) srcb (Z_to_bv 8 0))) mask))
    else if mode =? 2 then firstn (Z.to_nat off) srcb ++ map (Z_to_bv 8) (fb_list (Z.to_nat lenc) rng) ++ skipn (Z.to_nat lenc) (skipn (Z.to_nat off) srcb)
    else srcb.

  Lemma tr_C1 : forall (Q : machine_state -> Prop) (SPF lo : Z) (w : vmc) (payload : list byte)
      (n p off newn mode c2 c3 c4 kf C : Z) (srcb junk : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
    0 <= lo -> lo + 32 <= SPF -> SPF + 1312 <= 2^64 ->
    VAT psegs m (SPF + 504) w -> u8ro psegs m (mv_prog w) payload -> mem_inv psegs m -> u8_pre (SPF + 504) w payload ->
    stk psegs m lo SPF -> mv_prog w + mv_prog_len w <= lo ->
    rw_cells psegs m (SPF + 264) [C8 (Z_to_bv 64 n)] -> rw_cells psegs m (SPF + 88) [C8 (Z_to_bv 64 n)] ->
    rw_cells psegs m (SPF + 48) (const_cellsC SPF) ->
    0 < n < 2^64 -> 0 < p < 2^64 -> 0 <= off < n -> 1 <= newn <= 65536 -> newn <= n -> (mode = 1 \/ newn = n) -> 0 <= mode < 3 ->
    (mode <> 1 -> off < newn) ->
    0 <= c2 < 256 -> 0 <= c3 < 256 -> 0 <= c4 < 256 -> 0 <= kf < 2 ->
    0 < C -> C + newn <= lo -> (C + newn <= mv_prog w \/ mv_prog w + mv_prog_len w <= C) ->
    rw_cells psegs m C [CB (Z.to_nat newn) junk] -> bytes_at psegs m p srcb -> length srcb = Z.to_nat newn ->
    (p + newn <= C \/ C + newn <= p) -> p + newn <= lo ->
    let l16m := (c2 + 256 * c3) mod n in let len := l16m + 1 in
    let lenc := if l16m <? n - off then len else n - off in
    let lenS := if mode =? 2 then lenc else len in
    let mask := 1 + c4 mod 255 in
    let w' := if mode =? 2 then set_rng w (fb_last (Z.to_nat lenc) (mv_rng w)) else w in
    (forall (m' : word -> option byte) (y5 y6 y7 y28 y29 y30 y31 : word),
       VAT psegs m' (SPF + 504) w' -> u8ro psegs m' (mv_prog w) payload -> mem_inv psegs m' -> stk psegs m' lo SPF ->
       rw_cells psegs m' (SPF + 264) [C8 (Z_to_bv 64 n)] -> rw_cells psegs m' (SPF + 88) [C8 (Z_to_bv 64 n)] ->
       rw_cells psegs m' (SPF + 48) (const_cellsC SPF) ->
       rw_cells psegs m' C [CB (Z.to_nat newn) (out27 mode off mask lenc (mv_rng w) srcb)] -> bytes_at psegs m' p srcb ->
       munch [(SPF + 504 + 168, SPF + 504 + 176); (C, C + newn)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_NOTE) (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 newn) (Z_to_bv 64 off)
                            (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 P27_FMT) (Z_to_bv 64 (kstr27 kf)) (Z_to_bv 64 mode) (Z_to_bv 64 n)
                            (Z_to_bv 64 off) (Z_to_bv 64 (m5_len mode lenS)) (Z_to_bv 64 mask)
                            (Z_to_bv 64 mask) (Z_to_bv 64 lenS) (Z_to_bv 64 kf) (Z_to_bv 64 c4) (Z_to_bv 64 c3) (Z_to_bv 64 mode) (Z_to_bv 64 n)
                            (Z_to_bv 64 (SPF + P_VH_END)) (Z_to_bv 64 C) x27 y28 y29 y30 y31)
                       F (Z_to_bv 64 U_DSL_NOTE27) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 newn) (Z_to_bv 64 off) (Z_to_bv 64 C) x11 x12 x13 x14 x15 x16 x17
                         (Z_to_bv 64 p) (Z_to_bv 64 c2) (Z_to_bv 64 kf) (Z_to_bv 64 c4) (Z_to_bv 64 c3) (Z_to_bv 64 mode) (Z_to_bv 64 n)
                         (Z_to_bv 64 (SPF + P_VH_END)) (Z_to_bv 64 2) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 P27_RET_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LO0 LOS SPB V PB MI PRE ST SEP C264 C88 BC NR PR OFR NNR NNN MNN MDR OFN C2R C3R C4R KFR CP CLO CPG CC SB SL SPC PLO.
    cbv zeta. intros KN.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEPV). unfold VSIZE in *.
    pose proof (munch_refl [(SPF + 504 + 168, SPF + 504 + 176); (C, C + newn)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    unfold P_VH_END, P27_RET_ZALLOC, const_cellsC, P_VH_OFF in *.
    vat_open V.
    (* beqz a0 (no) ; mv s10,a0 ; beqz s0 (no) ; mv a0,s10 ; mv a1,s2 ; mv a2,s0 ; jal memcpy *)
    zstep. br_f B. clear B. zstep. zstep. br_f B. clear B. zstep. zstep. zstep. zstep.
    call (memcpy_specZ C p newn); [lia| lia| lia| lia| lia| exact SB| exact SL| exact CC| lia| exact MI|].
    canon.
    lazymatch goal with H : rw_cells psegs _ C [CB (Z.to_nat newn) srcb] |- _ => rename H into CPY end.
    (* the length / mask arithmetic, then beq s7,2 *)
    do 9 zstep.
    do 8 zstep.
    rewrite (swrap32_id (Z.shiftl c3 8)) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    rewrite (Z.mod_small (Z.shiftl c3 8)) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    rewrite (Z.lor_comm (Z.shiftl c3 8) c2), (lor_shiftl8_add c2 c3) by lia.
    rewrite remu_lit by lia.
    pose proof (Z.mod_pos_bound (c2 + 256 * c3) n ltac:(lia)) as LR.
    rewrite (unsigned_lit ((c2 + 256 * c3) mod n)) by lia.
    rewrite (mask_eq c4 C4R).
    pose proof (Z.mod_pos_bound c4 255 ltac:(lia)) as MKR.
    remember ((c2 + 256 * c3) mod n) as l16m eqn:EL16.
    remember (1 + c4 mod 255) as mask eqn:EMASK.
    try rewrite <- EL16 in KN. try rewrite <- EMASK in KN.
    destruct (Z.eq_dec mode 2) as [M2|M2].
    - (* fill: beq s7,2 -> +0x2890 *)
      br_t B. clear B.
      assert (NEQ : newn = n) by (destruct MNN; lia). subst newn.
      replace (mode =? 2) with true in KN by (symmetry; apply Z.eqb_eq; exact M2).
      replace (mode =? 0) with false in KN by (symmetry; apply Z.eqb_neq; lia).
      remember (if l16m <? n - off then l16m + 1 else n - off) as lenc eqn:ELC.
      assert (LCR : 1 <= lenc <= n - off) by (rewrite ELC; destruct (Z.ltb_spec l16m (n - off)); lia).
      (* equations with mod / if leave the context: every later lia (the call transports) would carry them *)
      clear EL16 EMASK MKR.
      (* not a1,s10 ; bltu a1,s1 (no) ; ld a1,88(sp) ; sub a1,a1,s1 ; bltu a0,a1 *)
      zstep. rewrite (lxor_ones64 C) by lia. zstep. br_f B. clear B. zstep. zstep. mod_smalls. zstep.
      destruct (Z_lt_le_dec l16m (n - off)) as [LT|GE];
        [ br_t B; clear B;
          replace (Z_to_bv 64 (l16m + 1)) with (Z_to_bv 64 lenc) by (f_equal; rewrite ELC; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity)
        | br_f B; clear B; zstep;
          replace (Z_to_bv 64 (n - off)) with (Z_to_bv 64 lenc) by (f_equal; rewrite ELC; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity) ].
      all: (* add a1,s10,s1 ; addi a0,sp,504 ; mv a2,s3 ; jal dsl_fill *)
        zstep; zstep; zstep; zstep.
      all: replace (Z.to_nat n) with (Z.to_nat (off + lenc + (n - off - lenc))) in CPY, SL by (f_equal; lia).
      all: destruct (cb_split3Z _ C srcb off lenc (n - off - lenc) ltac:(lia) ltac:(lia) ltac:(lia) SL CPY) as (P1 & P2 & P3); clear CPY.
      all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V0 : VAT psegs mx (SPF + 504) w) by (vat_close; exact V) end.
      (* the facts the fill overwrites leave the context before the call (the [call] transport would try them by lia) *)
      all: clear V; lazymatch type of P2 with ?T => assert (P2i : id T) by exact P2 end; clear P2.
      all: call (dsl_fill_specU (SPF + 504) w (C + off) lenc (firstn (Z.to_nat lenc) (skipn (Z.to_nat off) srcb)));
             [exact V0| exact WF| exact AL| lia| unfold VSIZE; lia| exact P2i| lia| lia| unfold VSIZE; lia| exact MIc|].
      all: clear P2i.
      all: canon.
      all: lazymatch goal with H : rw_cells psegs _ _ [CB _ (map (Z_to_bv 8) _)] |- _ => rename H into P2' end.
      all: pose proof (cb_merge3Z _ C _ _ _ off lenc (n - off - lenc) ltac:(lia) ltac:(lia) ltac:(lia) P1 P2' P3) as CPY'.
      all: replace (Z.to_nat (off + lenc + (n - off - lenc))) with (Z.to_nat n) in CPY' by (f_equal; lia).
      all: eapply tr_C_kb8; [exact KFR|]; intros y10.
      all: eapply tr_C_note; [lia| lia| lia| lia| exact C264|].
      all: eapply KN; [exact Vc| exact PBc| exact MIc| exact STc| exact C264| exact C88| exact BC| unfold out27; rewrite M2; exact CPY'| exact SB| exact MU| exact WM].
    - destruct (Z.eq_dec mode 0) as [M0|M0].
      + (* flip: beq (no) ; bnez s7 (no) ; not a0,s10 ; bltu a0,s1 (no) ; add a0,s10,s1 ; lbu ; xor ; sb *)
        br_f B. clear B. zstep. br_f B. clear B.
        zstep. rewrite (lxor_ones64 C) by lia. zstep. br_f B. clear B. zstep.
        assert (NEQ : newn = n) by (destruct MNN; lia). subst newn.
        replace (mode =? 2) with false in KN by (symmetry; apply Z.eqb_neq; exact M2).
        replace (mode =? 0) with true in KN by (symmetry; apply Z.eqb_eq; exact M0).
        assert (MKR' : 1 <= mask <= 255) by lia.
        clear EL16 EMASK MKR.
        pose proof (u8arr_of_rw_cells _ _ _ _ _ CPY) as DA.
        destruct (nth_error_in srcb off ltac:(lia) ltac:(lia)) as (bb & NB & ZB).
        pose proof (u8arr_read psegs _ C srcb off bb (wa (C + off)) DA NB ltac:(lia) eq_refl) as RD.
        zstep. cbn beta.
        zstep.
        pose proof (u8arr_store_ok psegs _ _ _ off (wa (C + off)) DA ltac:(lia) eq_refl) as SOK.
        pose proof (bv_unsigned_in_range 8 bb) as BBR. unfold bv_modulus in BBR. cbn in BBR.
        pose proof (lxor_byte (bv_unsigned bb) mask ltac:(lia) ltac:(lia)) as XR.
        zstep. rewrite le1_lit by lia.
        pose proof (u8arr_write psegs _ _ _ off (Z_to_bv 8 (Z.lxor (bv_unsigned bb) mask)) DA ltac:(lia)) as DA2. clear DA CPY RD. store_done.
        pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as CPY. rewrite upd_length, SL in CPY. clear DA2.
        eapply tr_C_k80; [exact KFR|]. intros y10.
        eapply tr_C_note; [lia| lia| lia| lia| exact C264|].
        eapply KN; [vat_close; exact V| exact PBc| exact MIc| exact STc| exact C264| exact C88| exact BC| | exact SB| exact MU| exact WM].
        unfold out27. rewrite M0. cbn [Z.eqb]. rewrite (nth_error_nth _ _ _ NB). exact CPY.
      + (* no edit (truncate): beq (no) ; bnez s7 (yes) -> +0x2080 *)
        br_f B. clear B. zstep. br_t B. clear B.
        replace (mode =? 2) with false in KN by (symmetry; apply Z.eqb_neq; exact M2).
        replace (mode =? 0) with false in KN by (symmetry; apply Z.eqb_neq; exact M0).
        eapply tr_C_k80; [exact KFR|]. intros y10.
        eapply tr_C_note; [lia| lia| lia| lia| exact C264|].
        eapply KN; [vat_close; exact V| exact PBc| exact MIc| exact STc| exact C264| exact C88| exact BC| | exact SB| exact MU| exact WM].
        unfold out27. rewrite (proj2 (Z.eqb_neq mode 0) M0), (proj2 (Z.eqb_neq mode 2) M2). exact CPY.
  Qed.
End WC.
