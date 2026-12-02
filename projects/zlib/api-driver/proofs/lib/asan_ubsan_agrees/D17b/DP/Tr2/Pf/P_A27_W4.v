(*                       arm 27 (mutate) on r2 PLAIN, walk part 4.                                       (w2 source) mbyte /
   xs_eq / fillw / le1_lit / tr_fill_loop (l.534-611) and clamp_len / flip_at / m5_out / str_of_kf / a6_magic_* / tr_M5
   (l.616-763). r2 offsets: mode dispatch target_run+0x29e8; flip +0x29fc..+0x2a0c; mode 2 clamp +0x3428..+0x3438; fill loop
   head +0x3444, exit +0x3484 (= the note-args tail); [jal dsl_note] +0x34c0 (ra +0x34c4). The fill loop's register roles are
   the 11-15 ones (a0 = j, a1 = D, a2 = rng / byte, a4 = temp, s11 = n). The mutate scratch words are at SPF+56/64/72
   (11-15: +72/80/88); V's rng word at SPF+688 (V+168). Strings by r2 AddrP name: fmt a_target_run_85, "zbuf"
   a_target_run_83, "raw" a_target_run_84. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_mut_lib P_tr_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A27_W1 P_A27_W2 P_A27_W3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P27_RA_NOTE : Z := (addr! (AddrP.f_target_run + 0x34c4)).   (** ra of [jal dsl_note] *)
Definition P27_FILL : Z := (addr! (AddrP.f_target_run + 0x3444)).      (** the fill loop head *)
Definition P27_NTAIL : Z := (addr! (AddrP.f_target_run + 0x3484)).     (** the note-args tail *)
Definition P_DSL_NOTE' : Z := AddrP.f_dsl_note.
Definition P_FMT_MUTATE : Z := AddrP.a_target_run_85.   (** "mutate kind=%s mode=%u src=%lu off=%lu len=%lu mask=%02x\n" *)
(** P_STR_ZBUF / P_STR_RAW (AddrP a_target_run_83 / _84), mbyte, xs_eq, fillw (+ length / range), le1_lit, clamp_len, flip_at,
    m5_out, str_of_kf, a6_magic_ne / _eq:          's       Tr2/Sp/P_tr_M (   ) *)

Local Ltac unf := unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P_VH_OFF, P_VH_END, P27_RA_MEMCPY, P27_RA_NOTE, P27_FILL, P27_NTAIL, P_DSL_NOTE' in *.

(* ====================================================================== *)
(** ** the fill loop (mode 2): q[off+j] = (byte)(dsl_rand() >> 24), j < n; rng in V+168 *)
(* ====================================================================== *)
Lemma land_ones64L : forall x, Z.land x 18446744073709551615 = x mod 18446744073709551616.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.

(** xs_eq as the w2 stepper renders it (mod 2^64 for the shift) *)
Lemma xs_eq2 : forall x,
  Z.lxor (Z.shiftr (Z.lxor (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25 mod 18446744073709551616) (Z.lxor (Z.shiftr x 12) x)) 27)
         (Z.lxor (Z.shiftl (Z.lxor (Z.shiftr x 12) x) 25 mod 18446744073709551616) (Z.lxor (Z.shiftr x 12) x))
  = DslState.xorshift_next x.
Proof. intros x. rewrite <- xs_eq. rewrite !land_ones64L. reflexivity. Qed.

Lemma mbyte_mod : forall x, Z.shiftr ((x * 1332534557) mod 18446744073709551616) 24 = mbyte x.
Proof. intros x. unfold mbyte. rewrite land_ones64L. reflexivity. Qed.

Lemma tr_fill_loop_r2 : forall (k : nat) (Q : machine_state -> Prop) (SPF P D j n : Z) (bs : list byte) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  rw_cells psegs m P [CB (length bs) bs] -> 0 < P -> P + zlength bs <= SPF -> P <= D -> D + n <= P + zlength bs ->
  0 <= j < n -> Z.of_nat k = n - j ->
  (forall (m' : word -> option byte) (y12 y14 : word),
     let '(bs', x') := fillw k (D - P + j) (mv_rng v) bs in
     VAT psegs m' (SPF + 520) (set_rng v x') -> rw_cells psegs m' P [CB (length bs) bs'] ->
     munch [(P, P + zlength bs); (SPF + 520 + 168, SPF + 520 + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) (Z_to_bv 64 D) y12 x13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 n) x28 x29 x30 x31)
                    F (Z_to_bv 64 P27_NTAIL) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 j) (Z_to_bv 64 D) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 n) x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_FILL) fc None m (seg_rom psegs)).
Proof.
  induction k as [|k IH]; intros until x31; intros SP0 SPB V WF MI BS P0 PS PD DN JR KE K; [lia|].
  pose proof (wf_rng v WF) as RR. unfold zu64 in RR. unf.
  pose proof (munch_refl [(P, P + zlength bs); (SPF + 520 + 168, SPF + 520 + 176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold zlength in *.
  vat_open V.
  (* ld rng ; srli ; xor ; slli ; xor ; srli ; xor ; lui ; addi ; sd rng ; mul ; add ; srli ; addi j+1 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite xs_eq.
  pose proof (xorshift_next_range (mv_rng v) RR) as XR. set (x' := DslState.xorshift_next (mv_rng v)) in *.
  zstep. zstep. zstep. zstep. zstep.
  first [change (Z.shiftr (Z.land (x' * 1332534557) 18446744073709551615) 24) with (mbyte x')| rewrite mbyte_mod].
  assert (MBR : 0 <= mbyte x' < 2^64).
  { unfold mbyte. rewrite land_ones64'. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.mod_pos_bound (x' * 1332534557) (2^64) ltac:(lia)).
    split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  (* sb byte -> D + j : a symbolic-index store into the payload array *)
  pose proof (u8arr_of_rw_cells _ _ _ _ _ BS) as DA.
  pose proof (u8arr_store_ok psegs _ _ _ (D - P + j) (wa (D + j)) DA ltac:(lia) ltac:(f_equal; lia)) as SOK.
  zstep. rewrite le1_lit by lia. replace (D + j) with (P + (D - P + j)) by lia.
  pose proof (u8arr_write psegs _ _ _ (D - P + j) (Z_to_bv 8 (mbyte x')) DA ltac:(lia)) as DA2. clear DA BS. store_done.
  pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as BS. rewrite upd_length in BS. clear DA2.
  (* bne j+1,n *)
  zstep. destruct (Z.eq_dec (j + 1) n) as [EJ|NJ].
  - br_f Br. clear Br. assert (k = 0%nat) by lia. subst k. cbn [fillw] in K. rewrite EJ.
    eapply K; [unfold set_rng; vat_close; exact V| exact BS| exact MU| exact WM| exact MI].
  - br_t Br. clear Br.
    eapply (IH Q SPF P D (j + 1) n (upd bs (Z.to_nat (D - P + j)) (Z_to_bv 8 (mbyte x'))) (set_rng v x')); try first [exact MI| lia].
    + unfold set_rng. vat_close. exact V.
    + destruct WF; split; cbn; try assumption; unfold zu64; lia.
    + rewrite upd_length. exact BS.
    + rewrite upd_length. lia.
    + rewrite upd_length. lia.
    + intros m' y12 y14. rewrite upd_length. cbn [fillw] in K. fold x' in K. specialize (K m' y12 y14). cbn [mv_rng set_rng].
      replace (D - P + (j + 1)) with (D - P + j + 1) by lia.
      destruct (fillw k (D - P + j + 1) x' (upd bs (Z.to_nat (D - P + j)) (Z_to_bv 8 (mbyte x')))) as [bs' x''] eqn:EF.
      intros V' BS' MU' WM' MI'. eapply K; [| exact BS'| | | exact MI'].
      * unfold set_rng in V' |- *. vmcbn_in V'. exact V'.
      * eapply munch_trans; [exact MU| exact MU'].
      * eapply wmono_trans; [exact WM| exact WM'].
Qed.

(* ====================================================================== *)
(** ** M5: target_run+0x29e8 -> the note call: mode 0 flips copy[off] ^= mask | mode 2 clamps len and fills | mode 1 nothing *)
(* ====================================================================== *)
(** a6_magic_ne / _eq as the w2 stepper renders them (mod 2^64) *)
Lemma a6_magic_ne2 : forall mode l, 0 <= mode < 256 -> mode <> 2 -> 0 <= l < 2^64 ->
  Z.land ((Z.b2z (0 <? (mode + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) l = 0.
Proof. intros mode l HM NE HL. rewrite <- !land_ones64L. apply a6_magic_ne; assumption. Qed.
Lemma a6_magic_eq2 : forall l, 0 <= l < 2^64 ->
  Z.land ((Z.b2z (0 <? (2 + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) l = l.
Proof. intros l HL. rewrite <- !land_ones64L. apply a6_magic_eq; assumption. Qed.

Lemma lxor_byte' : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.lxor a b < 256.
Proof.   (* = DslSpec/ByteFacts.lxor_byte (image-free; this file does not build against       yet) *)
  intros a b Ha Hb. split; [apply Z.lxor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|NE]; [lia|].
  assert (Hl : Z.log2 (Z.lxor a b) <= Z.max (Z.log2 a) (Z.log2 b)) by (apply Z.log2_lxor; lia).
  assert (Z.log2 a < 8) by (destruct (Z.eq_dec a 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
  assert (Z.log2 b < 8) by (destruct (Z.eq_dec b 0) as [->|]; [cbn; lia| apply Z.log2_lt_pow2; lia]).
  change 256 with (2^8). apply Z.log2_lt_pow2; [pose proof (Z.lxor_nonneg a b); lia| lia].
Qed.

Lemma tr_M5_r2 : forall (Q : machine_state -> Prop) (SPF kf kind p sn mode mask off newn len A : Z) (v : vmc) (cp : list byte) (w1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  rw_cells psegs m (SPF + 56) [C8 w1; C8 (Z_to_bv 64 mask); C8 (Z_to_bv 64 mode)] ->
  rw_cells psegs m (A + 16) [CB (length cp) cp] -> Z.of_nat (length cp) = newn -> 0 < A -> A + 16 + newn <= SPF ->
  0 <= kf < 2 -> 0 <= kind < 256 -> 0 <= p < 2^64 -> 0 < sn <= 65536 -> 0 <= mode < 3 -> 1 <= mask < 256 -> 0 <= off < sn -> 0 <= newn <= 65536 ->
  1 <= len <= sn -> (mode <> 1 -> newn = sn) ->
  (forall (m' : word -> option byte) (y5 y6 y7 y28 y29 y30 y31 : word),
     let '(cp', x', lenr) := m5_out mode off mask len sn (mv_rng v) cp in
     VAT psegs m' (SPF + 520) (set_rng v x') -> rw_cells psegs m' (A + 16) [CB (length cp) cp'] ->
     rw_cells psegs m' (SPF + 56) [C8 w1; C8 (Z_to_bv 64 mask); C8 (Z_to_bv 64 mode)] ->
     munch [(A + 16, A + 16 + newn); (SPF + 520 + 168, SPF + 520 + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_NOTE) (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 kf) (Z_to_bv 64 (len - 1))
                          (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_MUTATE) (Z_to_bv 64 (str_of_kf kf)) (Z_to_bv 64 mode) (Z_to_bv 64 sn) (Z_to_bv 64 off)
                          (Z_to_bv 64 (if mode =? 2 then lenr else 0)) (Z_to_bv 64 mask)
                          (Z_to_bv 64 newn) (Z_to_bv 64 kind) (Z_to_bv 64 sn) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 off) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 A) (Z_to_bv 64 P_FNV_BASIS)
                          (Z_to_bv 64 p) (Z_to_bv 64 lenr) y28 y29 y30 y31)
                    F (Z_to_bv 64 P_DSL_NOTE') fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_MEMCPY) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) (Z_to_bv 64 (len - 1)) (Z_to_bv 64 (A + 16)) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 newn) (Z_to_bv 64 kind) (Z_to_bv 64 sn) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 off) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 A) (Z_to_bv 64 P_FNV_BASIS)
                       (Z_to_bv 64 p) (Z_to_bv 64 len) x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_RA_MEMCPY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI SV CP CL A0 AS KFR KIR PR SNR MR MKR OFR NR LR NSN K. unf.
  pose proof (wf_rng v WF) as RR. unfold zu64 in RR.
  pose proof (munch_refl [(A + 16, A + 16 + newn); (SPF + 520 + 168, SPF + 520 + 176)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold m5_out in K.
  (* the note-args tail from target_run+0x3484, common to all modes *)
  assert (TAIL : forall (m' : word -> option byte) (cp' : list byte) (x' lenr : Z) (y10 y11 y12 y14 : word),
    (forall (y5 y6 y7 y28 y29 y30 y31 : word),
       VAT psegs m' (SPF + 520) (set_rng v x') -> rw_cells psegs m' (A + 16) [CB (length cp) cp'] ->
       rw_cells psegs m' (SPF + 56) [C8 w1; C8 (Z_to_bv 64 mask); C8 (Z_to_bv 64 mode)] ->
       munch [(A + 16, A + 16 + newn); (SPF + 520 + 168, SPF + 520 + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x34c4))) (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 kf) (Z_to_bv 64 (len - 1))
                            (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_MUTATE) (Z_to_bv 64 (str_of_kf kf)) (Z_to_bv 64 mode) (Z_to_bv 64 sn) (Z_to_bv 64 off)
                            (Z_to_bv 64 (if mode =? 2 then lenr else 0)) (Z_to_bv 64 mask)
                            (Z_to_bv 64 newn) (Z_to_bv 64 kind) (Z_to_bv 64 sn) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 off) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 A) (Z_to_bv 64 P_FNV_BASIS)
                            (Z_to_bv 64 p) (Z_to_bv 64 lenr) y28 y29 y30 y31)
                      F (Z_to_bv 64 AddrP.f_dsl_note) fc None m' (seg_rom psegs))) ->
    0 <= lenr < 2^64 ->
    VAT psegs m' (SPF + 520) (set_rng v x') -> rw_cells psegs m' (A + 16) [CB (length cp) cp'] ->
    rw_cells psegs m' (SPF + 56) [C8 w1; C8 (Z_to_bv 64 mask); C8 (Z_to_bv 64 mode)] ->
    munch [(A + 16, A + 16 + newn); (SPF + 520 + 168, SPF + 520 + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x29e8))) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) (Z_to_bv 64 (len - 1)) y10 y11 y12 (Z_to_bv 64 mode) y14 x15 x16 (Z_to_bv 64 mask)
                         (Z_to_bv 64 newn) (Z_to_bv 64 kind) (Z_to_bv 64 sn) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 off) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 A) (Z_to_bv 64 P_FNV_BASIS)
                         (Z_to_bv 64 p) (Z_to_bv 64 lenr) x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3484))) fc None m' (seg_rom psegs))).
  { intros m' cp' x' lenr y10 y11 y12 y14 KK LRR V' CP' SV' MU' WM' MI'. unfold P_FMT_MUTATE, str_of_kf, P_STR_RAW, P_STR_ZBUF in *.
    (* beqz kf -> raw | zbuf ; auipc/addi str *)
    zstep. destruct (Z.eq_dec kf 0) as [K0|K1].
    - br_t Br. clear Br. zstep. zstep. subst kf. rewrite Z.eqb_refl in KK.
      (* addi a0 = mode-2 ; snez ; addi -1 ; and a6 ; auipc ; addi fmt ; addi a0 ; mv a4 ; mv a5 ; jal note *)
      zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec mode 2) as [M2|MN2].
      + subst mode. first [rewrite a6_magic_eq by lia| rewrite a6_magic_eq2 by lia]. rewrite Z.eqb_refl in KK.
        zstep. zstep. zstep. zstep. zstep. zstep. eapply KK; [exact V'| exact CP'| exact SV'| exact MU'| exact WM'| exact MI'].
      + first [rewrite a6_magic_ne by lia| rewrite a6_magic_ne2 by lia]. rewrite (proj2 (Z.eqb_neq mode 2) MN2) in KK.
        zstep. zstep. zstep. zstep. zstep. zstep. eapply KK; [exact V'| exact CP'| exact SV'| exact MU'| exact WM'| exact MI'].
    - br_f Br. clear Br. zstep. zstep. zstep. rewrite (proj2 (Z.eqb_neq kf 0) K1) in KK.
      zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec mode 2) as [M2|MN2].
      + subst mode. first [rewrite a6_magic_eq by lia| rewrite a6_magic_eq2 by lia]. rewrite Z.eqb_refl in KK.
        zstep. zstep. zstep. zstep. zstep. zstep. eapply KK; [exact V'| exact CP'| exact SV'| exact MU'| exact WM'| exact MI'].
      + first [rewrite a6_magic_ne by lia| rewrite a6_magic_ne2 by lia]. rewrite (proj2 (Z.eqb_neq mode 2) MN2) in KK.
        zstep. zstep. zstep. zstep. zstep. zstep. eapply KK; [exact V'| exact CP'| exact SV'| exact MU'| exact WM'| exact MI']. }
  (* li a0,2 ; ld a3,72 (mode) ; beq mode,2 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec mode 2) as [M2|MN2].
  - br_t Br. clear Br. subst mode. rewrite Z.eqb_refl in K, TAIL. specialize (NSN ltac:(lia)). symmetry in NSN. subst sn.
    (* +0x3428: sub a0 = sn - off ; ld a7,64 (mask) ; bltu len-1, sn-off *)
    zstep. zstep. zstep.
    assert (JC : forall l', l' = clamp_len len newn off ->
      evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x29e8))) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 kf) (Z_to_bv 64 (len - 1)) (Z_to_bv 64 (newn + - off)) x11 x12 (Z_to_bv 64 2) x14 x15 x16 (Z_to_bv 64 mask)
                         (Z_to_bv 64 newn) (Z_to_bv 64 kind) (Z_to_bv 64 newn) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 off) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 A) (Z_to_bv 64 P_FNV_BASIS)
                         (Z_to_bv 64 p) (Z_to_bv 64 l') x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3438))) fc None m (seg_rom psegs))).
    2:{ unfold clamp_len in JC. destruct (Z.ltb_spec (len - 1) (newn - off)) as [LT|GE].
        - br_t Br. clear Br. apply JC. lia.
        - br_f Br. clear Br. (* mv s11,a0 *) zstep. apply JC. lia. }
    intros l' EL'. assert (LB : 0 <= l' /\ off + l' <= newn /\ l' <= len) by (rewrite EL'; unfold clamp_len; destruct (Z.ltb_spec (len - 1) (newn - off)); lia).
    rewrite <- EL' in K.
    (* beqz l' -> tail *)
    zstep. destruct (Z.eq_dec l' 0) as [L0|LN0].
    + br_t Br. clear Br. rewrite L0 in K. rewrite L0. rewrite Z.eqb_refl in K.
      eapply (TAIL m cp (mv_rng v) 0); [intros; eapply K; eassumption| lia| | exact CP| exact SV| exact MU| exact WM| exact MI].
      replace (set_rng v (mv_rng v)) with v by (destruct v; reflexivity). exact V.
    + br_f Br. clear Br. rewrite (proj2 (Z.eqb_neq l' 0) LN0) in K.
      (* li a0,0 ; add a1 = copy + off ; the fill loop *)
      zstep. zstep.
      eapply (tr_fill_loop_r2 (Z.to_nat l') Q SPF (A + 16) (A + 16 + off) 0 l' cp v m F fc); try first [exact V| exact WF| exact MI| exact CP| lia].
      { unfold zlength. lia. } { unfold zlength. lia. }
      intros m' y12 y14. replace (A + 16 + off - (A + 16) + 0) with off by lia.
      destruct (fillw (Z.to_nat l') off (mv_rng v) cp) as [cp' x'] eqn:EF.
      intros V' CP' MU' WM' MI'.
      eapply (TAIL m' cp' x' l'); [intros; eapply K; eassumption| lia| exact V'| exact CP'| | | exact WM'| exact MI'].
      * eapply rw_cells_transport; [exact SV| exact MU'| exact WM'| cbn; unfold zlength; lia].
      * eapply munch_weaken; [| exact MU']. unfold sub_fp, zlength. cbn. intros a Ha. lia.
  - br_f Br. clear Br. rewrite (proj2 (Z.eqb_neq mode 2) MN2) in K, TAIL.
    (* ld a7,64 (mask) ; bnez mode -> tail (mode 1) *)
    zstep. zstep. destruct (Z.eq_dec mode 0) as [M0|M1].
    + br_f Br. clear Br. subst mode. cbn [Z.eqb] in K. specialize (NSN ltac:(lia)). symmetry in NSN. subst sn.
      (* add a0 = copy + off ; lbu ; xor ; sb ; j tail *)
      zstep.
      pose proof (u8arr_of_rw_cells _ _ _ _ _ CP) as DA.
      destruct (nth_error_in cp off ltac:(lia) ltac:(unfold zlength; lia)) as (bb & NB & ZB).
      pose proof (u8arr_read psegs _ (A + 16) cp off bb (wa (A + 16 + off)) DA NB ltac:(lia) eq_refl) as RD.
      zstep. cbn beta.
      zstep.
      pose proof (u8arr_store_ok psegs _ _ _ off (wa (A + 16 + off)) DA ltac:(lia) eq_refl) as SOK.
      pose proof (bv_unsigned_in_range 8 bb) as BBR. unfold bv_modulus in BBR. cbn in BBR.
      pose proof (lxor_byte' (bv_unsigned bb) mask ltac:(lia) ltac:(lia)) as XR.
      vat_open V. zstep. rewrite le1_lit by lia.
      pose proof (u8arr_write psegs _ _ _ off (Z_to_bv 8 (Z.lxor (bv_unsigned bb) mask)) DA ltac:(lia)) as DA2. clear DA CP RD. store_done.
      pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as CP. rewrite upd_length in CP. clear DA2.
      (* j tail *) zstep.
      eapply (TAIL _ (flip_at cp off mask) (mv_rng v) len); [intros; eapply K; eassumption| lia| | | exact SV| exact MU| exact WM| exact MI].
      * replace (set_rng v (mv_rng v)) with v by (destruct v; reflexivity). vat_close. exact V.
      * unfold flip_at. rewrite (nth_error_nth _ _ _ NB). exact CP.
    + br_t Br. clear Br. assert (M1' : mode = 1) by lia. subst mode. cbn [Z.eqb] in K.
      eapply (TAIL m cp (mv_rng v) len); [intros; eapply K; eassumption| lia| | exact CP| exact SV| exact MU| exact WM| exact MI].
      replace (set_rng v (mv_rng v)) with v by (destruct v; reflexivity). exact V.
Qed.
