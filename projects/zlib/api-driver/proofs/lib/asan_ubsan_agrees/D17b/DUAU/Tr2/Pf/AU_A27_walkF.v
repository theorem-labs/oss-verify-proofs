(*                      (             ,       any free AU_A<k>): the machine pieces of ARM 27 (OP_MUTATE) inlined in target_run on
   the r2 ASAN+UBSAN pin (            api-driver.asan-ubsan, lps         ), in the footprint model (LibA.ExecF.evtF,
   DUA/Sp/FpKitA), between the calls. Route: the 11-15 Both/DUA/Sp/A27_segA.v (a27A_s1 .. a27A_h;                      ,
   RULING     ) carried to the r2 AU code by symbol plus offset. WALK FIRST: the proof of AU_A27 waits on the AU proof library.
   What the r2 AU code changes against the 11-15 cut (each read on           dis/target_run.au.dis):
   - dsl_step is inlined: the arm runs from op-table word 27 (+0x8d0) to the accounting tail's rc clamp (+0x35e4,
     sites/au/acct_tailK_r2 tail_clamp_r2_stmt); the frame slots are s1 = sp = SB (ArmStmtA's ac_s1 F = ac_sp F): the length
     word n at SB+504 (A_SCR4, dsl_hget's out cell), kf at SB+160, kind at SB+168, the op at SB+360, the two length bytes at
     SB+152 / SB+144, off at SB+232 (A_SCR2), the shadow offset at SB+392 (ASpFrame.ta_shoff), 0xff80 at SB+88;
   - the two dsl_u16 of 11-15 are inlined as pairs of dsl_u8 (off: lo, hi; len: lo, hi), so six dsl_u8 calls;
   - UBSan trap form: n <> 0 before each remu (+0x944, +0x96c), copy + off does not wrap (+0x2a28, +0x3448): each to the one
     `unimp` (+0x3df4), walked NOT taken;
   - ONE inline shadow check (mode 0's flip of copy[off], +0x2a30 .. +0x2a44, the partial granule out of line at +0x3a04).
   Pieces (symbol + offset):
     au27_e    +0x8d0   dsl_flag(V)
     au27_k    +0x8d8   s8 := kf ; s2 := kind = 1 + kf ; dsl_u8(V)
     au27_h    +0x8ec   s5 := b ; n := 0 (SB+504) ; dsl_hget(V, kind, &n)
     au27_t    +0x904   s4 := 2 ; src = NULL or n = 0 -> +0x34ec ; s3 := src
     au27_sp   +0x920   kf, kind, op into SB+160, +168, +360 ; dsl_u8(V)
     au27_u1   +0x934   s8 := off_lo ; dsl_u8(V)
     au27_u2   +0x940   s6 := n (UBSan n <> 0) ; s9 := off_hi ; dsl_u8(V)
     au27_u3   +0x958   len_lo into SB+152 ; dsl_u8(V)
     au27_u4   +0x964   s2 := n (UBSan) ; len_hi into SB+144 ; s8 := mode = b mod 3 ; s6 := off = o16 mod n ; dsl_u8(V)
     au27_m    +0x9a4   s9 := mb ; off into SB+232 ; mode 1: s5 := max(off, 1), s6 := op, +0x29a8 | else +0x2998
     au27_n    +0x2998  s5 := n ; s6 := op ; n > 65536 -> +0x34ec | +0x29a8
     au27_z    +0x29a8  dsl_zalloc(V, newn)
     au27_zr   +0x29b4  copy = NULL -> +0x34ec ; s4 := copy ; __asan_memcpy(copy, src, newn)
     au27_x    +0x29d0  s2 := len = 1 + l16 mod n ; s3 := mask = 1 + mb mod 255 ; mode 2 -> +0x3440 | 1 -> +0x346c | 0 -> +0x2a20
     au27_x0   +0x2a20  mode 0: UBSan ; the byte's shadow check ; copy[off] ^= mask ; +0x3468
     au27_f2   +0x3440  mode 2: UBSan ; len' = min(len, newn - off) ; dsl_fill(V, copy + off, len')
     au27_j8   +0x3468  s6 := op (SB+360)
     au27_note +0x346c  dsl_note(V, fmt, kind's string, mode, n, off, mode = 2 ? len : 0, mask)
     au27_rep  +0x34b8  dsl_report(V, "  out", 0, copy, newn)
     au27_hput +0x34d4  dsl_hput(V, kind, copy, newn)
     au27_ok   +0x34e8  s4 := 0 ; then au27_skip's code
     au27_skip +0x34ec  s5 := SB+368 ; s8 := 1 ; j +0x35e4 (the tail's rc clamp)
   Strings by content (                             ): the note's format = AddrAU.d___str__77, "zbuf" = d___str__78, "raw" =
   d___str__79, "  out" = d___str__40. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** r2 ASan+UBSan code points of arm 27 (symbol + offset)              *)
(* ===================================================================== *)
Definition P27_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x8d0)).       (** = ArmStmtA.A_ARM_ENTRY 27 *)
Definition P27_RET_FLAG : Z := (addr! (AddrAU.f_target_run + 0x8d8)).
Definition P27_RET_U8A : Z := (addr! (AddrAU.f_target_run + 0x8ec)).
Definition P27_RET_HGET : Z := (addr! (AddrAU.f_target_run + 0x904)).
Definition P27_SPILL : Z := (addr! (AddrAU.f_target_run + 0x920)).
Definition P27_RET_U1 : Z := (addr! (AddrAU.f_target_run + 0x934)).
Definition P27_RET_U2 : Z := (addr! (AddrAU.f_target_run + 0x940)).
Definition P27_RET_U3 : Z := (addr! (AddrAU.f_target_run + 0x958)).
Definition P27_RET_U4 : Z := (addr! (AddrAU.f_target_run + 0x964)).
Definition P27_RET_U5 : Z := (addr! (AddrAU.f_target_run + 0x9a4)).
Definition P27_NN : Z := (addr! (AddrAU.f_target_run + 0x2998)).
Definition P27_ZA : Z := (addr! (AddrAU.f_target_run + 0x29a8)).
Definition P27_RET_ZA : Z := (addr! (AddrAU.f_target_run + 0x29b4)).
Definition P27_RET_MC : Z := (addr! (AddrAU.f_target_run + 0x29d0)).
Definition P27_FLIP : Z := (addr! (AddrAU.f_target_run + 0x2a20)).
Definition P27_FILL : Z := (addr! (AddrAU.f_target_run + 0x3440)).
Definition P27_RET_FILL : Z := (addr! (AddrAU.f_target_run + 0x3468)).
Definition P27_J : Z := (addr! (AddrAU.f_target_run + 0x346c)).
Definition P27_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x34b8)).
Definition P27_RET_REP : Z := (addr! (AddrAU.f_target_run + 0x34d4)).
Definition P27_RET_HPUT : Z := (addr! (AddrAU.f_target_run + 0x34e8)).
Definition P27_SKIP : Z := (addr! (AddrAU.f_target_run + 0x34ec)).
Definition P27_ACCT : Z := (addr! (AddrAU.f_target_run + 0x35e4)).      (** = acct_tailK_r2.A_TAIL_CLAMP *)
Definition P27_FMT : Z := AddrAU.d___str__77.    (** "mutate kind=%s mode=%u src=%lu off=%lu len=%lu mask=%02x\n" *)
Definition P27_ZBUF : Z := AddrAU.d___str__78.   (** "zbuf" *)
Definition P27_RAW : Z := AddrAU.d___str__79.    (** "raw" *)
Definition P27_OUT : Z := AddrAU.d___str__40.    (** "  out" *)

(* ===================================================================== *)
(** ** small facts (   )                                                 *)
(* ===================================================================== *)
Lemma au27_sw32 : forall y, -2^31 <= y < 2^31 -> bv_swrap 32 y = y.
Proof.
  intros y H. unfold bv_swrap, bv_wrap.
  assert (E1 : bv_modulus 32 = 2^32) by reflexivity. assert (E2 : bv_half_modulus 32 = 2^31) by reflexivity.
  rewrite E1, E2. rewrite Z.mod_small by lia. lia.
Qed.
Lemma au27_lorA : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (bv_swrap 32 (Z.shiftl hi 8) mod 18446744073709551616) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite au27_sw32 by lia. rewrite Z.mod_small by lia. apply lor_bytes; lia.
Qed.
(** the partial-granule check (x & 7) < k, as blt sees it (r2 DUA/Tr2/Sp/ASegKitA.lts_land7, restated) *)
Lemma au27_lts_land7 : forall x k, 0 <= x < 2 ^ 64 -> 1 <= k <= 7 -> x mod 8 < k ->
  bv_lts (Z_to_bv 64 (Z.land x 7)) (Z_to_bv 64 k) = true.
Proof.
  intros x k Hx Hk Hm. unfold bv_lts.
  assert (E : Z.land x 7 = x mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  rewrite E.
  assert (U1 : bv_unsigned (Z_to_bv 64 (x mod 8)) = x mod 8)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; Z.div_mod_to_equations; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.
(** lb of a shadow byte k (0 <= k < 128) leaves k (r2 ASegKitA.sxb_small, restated) *)
Lemma au27_sxb_small : forall k, 0 <= k < 128 -> sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.
(** sb's stored byte (r2 ShadowKitA.le1_Z, restated) *)
Lemma au27_le1_Z : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

(** remu on literal words (11-15 A27_segA.remu_lit27, restated) *)
Lemma au27_remu : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
  mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
  apply bv_eq. rewrite bv_modu_unsigned, !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by lia.
  reflexivity.
Qed.

(** the note's len argument a6 = (snez(mode - 2) - 1) & len (11-15 A27_segA.a6_eq27, restated) *)
Lemma au27_a6 : forall mode s5v, 0 <= mode <= 2 -> 0 <= s5v < 2^64 ->
  Z.land ((Z.b2z (0 <? (mode + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) s5v
  = (if mode =? 2 then s5v else 0).
Proof.
  intros mode s5v M S. assert (MC : mode = 0 \/ mode = 1 \/ mode = 2) by lia.
  destruct MC as [-> | [-> | ->]].
  - replace ((Z.b2z (0 <? (0 + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) with 0 by reflexivity.
    rewrite Z.land_0_l. reflexivity.
  - replace ((Z.b2z (0 <? (1 + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) with 0 by reflexivity.
    rewrite Z.land_0_l. reflexivity.
  - replace ((Z.b2z (0 <? (2 + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) with (Z.ones 64)
      by reflexivity.
    rewrite Z.land_comm, Z.land_ones by lia. exact (Z.mod_small s5v (2 ^ 64) S).
Qed.

(** diagnostic only (fails): the register file and pc of an evtF goal *)
Ltac au27_probe tag :=
  idtac "AU27-PROBE"; idtac tag;
  lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end; fail 1.

(** a register holding a function [g x] of the byte [x] (not [x] itself) equal to [t x] on all 256 bytes: rewrite it to [t x] *)
Ltac au27_byte_fix x t :=
  lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with x => fail | _ => idtac end;
      lazymatch e with context [x] => idtac end;
      let f := eval pattern x in e in
      lazymatch f with ?g _ =>
        let H := fresh "H27" in
        pose proof (byte_cases (fun a => Z.eqb (g a) (t a)) ltac:(vm_compute; reflexivity) x ltac:(lia)) as H;
        cbv beta in H; apply Z.eqb_eq in H; rewrite H; clear H
      end
    end
  end.

(* ===================================================================== *)
(** ** the pieces                                                        *)
(* ===================================================================== *)
Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (** [au27_e] +0x8d0: dsl_flag(V) *)
  Lemma au27_e : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_flag) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_ENTRY) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P27_ENTRY, P27_RET_FLAG in *. zstep. zstep. exact K. Qed.

  (** [au27_k] +0x8d8: s8 := kf ; s2 := kind = 1 + (kf <> 0) ; dsl_u8(V) *)
  Lemma au27_k : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V fl : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (fl = 0 \/ fl = 1) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_U8A) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              (wz (1 + fl)) x19 x20 x21 x22 x23 (wz fl) x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz fl) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_RET_FLAG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros FL K. unfold P27_RET_FLAG, P27_RET_U8A in *.
    (* mv s8,a0 ; snez a0,a0 ; add s2,a0,1 ; mv a0,s10 ; jal dsl_u8 *)
    destruct FL as [->| ->]; do 5 zstep; first [ exact K | au27_probe 1 ].
  Qed.

  (** [au27_h] +0x8ec: s5 := b ; n := 0 (SB + 504) ; dsl_hget(V, kind, &n) *)
  Lemma au27_h : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V kd : Z) (b w0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 504) [C8 w0] -> LibA.ExecF.rng RNG (SB + 504) 8 ->
    (forall m', munch [(SB + 504, SB + 512)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SB + 504) [C8 (wz 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_HGET) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) (wz kd) (wz (SB + 504)) x13 x14 x15 x16 x17
                                 (wz kd) x19 x20 b x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_hget) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) b x11 x12 x13 x14 x15 x16 x17
                              (wz kd) x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_RET_U8A) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C504 R504 K. unfold P27_RET_U8A, P27_RET_HGET in *.
    pose proof (munch_refl [(SB + 504, SB + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv s5,a0 ; sd zero,504(s1) ; add a2,s1,504 ; mv a0,s10 ; mv a1,s2 ; jal dsl_hget *)
    do 6 zstep.
    first [ eapply K; eassumption | au27_probe 2 ].
  Qed.

  (** [au27_t] +0x904: s4 := 2 ; src = NULL -> +0x34ec ; s3 := src ; a0 := n ; n = 0 -> +0x34ec | +0x920 *)
  Lemma au27_t : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB src n : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= src < 2^64 -> 0 <= n < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 504) [C8 (wz n)] -> LibA.ExecF.rng RNG (SB + 504) 8 ->
    (src = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz src) x11 x12 x13 x14 x15 x16 x17
                                          x18 x19 (wz 2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                     F (wz P27_SKIP) fc None m (seg_rom psegs))) ->
    (src <> 0 -> n = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz n) x11 x12 x13 x14 x15 x16 x17
                                          x18 (wz src) (wz 2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                     F (wz P27_SKIP) fc None m (seg_rom psegs))) ->
    (src <> 0 -> n <> 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz n) x11 x12 x13 x14 x15 x16 x17
                                          x18 (wz src) (wz 2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                     F (wz P27_SPILL) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz src) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P27_RET_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB SR NR MI C504 R504 KS KN KG. unfold P27_RET_HGET, P27_SKIP, P27_SPILL in *.
    (* li s4,2 ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec src 0) as [S0|S1].
    - subst src. brF_f B. try clear B. (* j +0x34ec *) zstep. exact (KS eq_refl).
    - brF_t B. try clear B.
      (* mv s3,a0 ; ld a0,504(s1) ; bnez a0 *)
      zstep. zstep. zstep.
      destruct (Z.eq_dec n 0) as [N0|N1].
      + subst n. brF_f B. try clear B. zstep. first [ exact (KN S1 eq_refl) | au27_probe 3 ].
      + brF_t B. try clear B. first [ exact (KG S1 N1) | au27_probe 4 ].
  Qed.

  (** [au27_sp] +0x920: kf, kind, op into SB + 160, + 168, + 360 ; dsl_u8(V) *)
  Lemma au27_sp : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V : Z) (w160 w168 w360 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 160) [C8 w160] -> rw_cells psegs m (SB + 168) [C8 w168] -> rw_cells psegs m (SB + 360) [C8 w360] ->
    LibA.ExecF.rng RNG (SB + 160) 16 -> LibA.ExecF.rng RNG (SB + 360) 8 ->
    (forall m', munch [(SB + 160, SB + 168); (SB + 168, SB + 176); (SB + 360, SB + 368)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 160) [C8 x24] -> rw_cells psegs m' (SB + 168) [C8 x18] -> rw_cells psegs m' (SB + 360) [C8 x22] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_U1) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_SPILL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C160 C168 C360 R160 R360 K. unfold P27_SPILL, P27_RET_U1 in *.
    pose proof (munch_refl [(SB + 160, SB + 168); (SB + 168, SB + 176); (SB + 360, SB + 368)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sd s8,160(s1) ; sd s2,168(s1) ; sd s6,360(s1) ; mv a0,s10 ; jal dsl_u8 *)
    do 5 zstep.
    first [ eapply K; eassumption | au27_probe 5 ].
  Qed.

  (** [au27_u1] +0x934: s8 := off_lo ; dsl_u8(V) *)
  Lemma au27_u1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (a : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_U2) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 a x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_RET_U1) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P27_RET_U1, P27_RET_U2 in *. zstep. zstep. zstep. exact K. Qed.

  (** [au27_u2] +0x940: s6 := n (UBSan: n <> 0) ; s9 := off_hi ; dsl_u8(V) *)
  Lemma au27_u2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V n : Z) (a : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < n < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 504) [C8 (wz n)] -> LibA.ExecF.rng RNG (SB + 504) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_U3) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz n) x23 x24 a (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_RET_U2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB NR MI C504 R504 K. unfold P27_RET_U2, P27_RET_U3 in *.
    (* ld s6,504(s1) ; bnez s6 (the UBSan trap otherwise) *)
    zstep. zstep. brF_t B. try clear B.
    (* mv s9,a0 ; mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep. zstep. first [ exact K | au27_probe 6 ].
  Qed.

  (** [au27_u3] +0x958: len_lo into SB + 152 ; dsl_u8(V) *)
  Lemma au27_u3 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V : Z) (a w0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 152) [C8 w0] -> LibA.ExecF.rng RNG (SB + 152) 8 ->
    (forall m', munch [(SB + 152, SB + 160)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SB + 152) [C8 a] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_U4) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_RET_U3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C152 R152 K. unfold P27_RET_U3, P27_RET_U4 in *.
    pose proof (munch_refl [(SB + 152, SB + 160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd a0,152(s1) ; mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep. zstep. first [ eapply K; eassumption | au27_probe 7 ].
  Qed.

  (** [au27_u4] +0x964: s2 := n (UBSan: n <> 0) ; len_hi into SB + 144 ; s8 := mode = b mod 3 (the rodata reciprocal) ;
      s6 := off = (lo + 256 hi) mod n ; dsl_u8(V) *)
  Lemma au27_u4 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V n b lo hi : Z) (a w0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < n < 2^64 -> 0 <= b < 256 -> 0 <= lo < 256 -> 0 <= hi < 256 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 504) [C8 (wz n)] -> rw_cells psegs m (SB + 144) [C8 w0] ->
    LibA.ExecF.rng RNG (SB + 504) 8 -> LibA.ExecF.rng RNG (SB + 144) 8 ->
    LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (forall m' (z11 z12 z13 : word), munch [(SB + 144, SB + 152)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 144) [C8 a] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_U5) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) z11 z12 z13 x14 x15 x16 x17
                                 (wz n) x19 x20 (wz b) (wz ((lo + 256 * hi) mod n)) x23 (wz (b mod 3)) (wz hi) (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz b) (wz n) x23 (wz lo) (wz hi) (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_RET_U4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB NR BR LR HR MI C504 C144 R504 R144 RIMG K. unfold P27_RET_U4, P27_RET_U5 in *.
    pose proof (munch_refl [(SB + 144, SB + 152)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld s2,504(s1) ; sd a0,144(s1) ; bnez s2 (the UBSan trap otherwise) *)
    zstep. zstep. zstep. brF_t B. try clear B.
    (* auipc a0 ; ld a0,232(a0) ; zext.b a1,s5 ; sllw a2,s9,8 ; or a2,a2,s8 ; mulhu a0,a1,a0 ; sll a3,a0,1 ; sub a1,a1,a0 ;
       sub s8,a1,a3 ; remu s6,a2,s6 ; mv a0,s10 ; jal dsl_u8 *)
    do 12 zstep.
    rewrite ?(au27_lorA lo hi) by lia.
    first [ au27_byte_fix b (fun x => x mod 3) | au27_probe 8 ].
    rewrite (au27_remu (lo + 256 * hi) n) by lia.
    first [ eapply K; eassumption | au27_probe 9 ].
  Qed.

  (** [au27_m] +0x9a4: s9 := mb ; off into SB + 232 ; mode 1: s5 := max(off, 1), s6 := op, +0x29a8 | else +0x2998 *)
  Lemma au27_m : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB md off : Z) (a w0 wop : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= md <= 2 -> 0 <= off < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 232) [C8 w0] -> rw_cells psegs m (SB + 360) [C8 wop] ->
    LibA.ExecF.rng RNG (SB + 232) 8 -> LibA.ExecF.rng RNG (SB + 360) 8 ->
    (md = 1 -> forall m', munch [(SB + 232, SB + 240)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SB + 232) [C8 (wz off)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) a (wz 1) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (if off =? 0 then 1 else off)) wop x23 (wz md) a x26 x27 x28 x29 x30 x31)
                            F (wz P27_ZA) fc None m' (seg_rom psegs))) ->
    (md <> 1 -> forall m', munch [(SB + 232, SB + 240)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SB + 232) [C8 (wz off)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) a (wz 1) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz off) x23 (wz md) a x26 x27 x28 x29 x30 x31)
                            F (wz P27_NN) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) a x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz off) x23 (wz md) x25 x26 x27 x28 x29 x30 x31)
                         F (wz P27_RET_U5) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MR OR MI C232 C360 R232 R360 K1 K0. unfold P27_RET_U5, P27_ZA, P27_NN in *.
    pose proof (munch_refl [(SB + 232, SB + 240)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* li a1,1 ; mv s9,a0 ; sd s6,232(s1) ; beq s8,a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec md 1) as [M1|M1].
    - subst md. brF_t B. try clear B.
      (* seqz s5,s6 ; add s5,s6,s5 ; ld s6,360(s1) ; j +0x29a8 *)
      zstep. zstep. zstep. zstep.
      replace (off + Z.b2z (off <? 1)) with (if off =? 0 then 1 else off)
        by (destruct (Z.eqb_spec off 0) as [->|NE]; [reflexivity| destruct (Z.ltb_spec off 1); cbn [Z.b2z]; lia]).
      first [ eapply K1; [reflexivity| eassumption ..] | au27_probe 10 ].
    - brF_f B. try clear B. (* j +0x2998 *) zstep.
      first [ eapply K0; [exact M1| eassumption ..] | au27_probe 11 ].
  Qed.

  (** [au27_n] +0x2998: s5 := n ; s6 := op ; n > 65536 -> +0x34ec | +0x29a8 *)
  Lemma au27_n : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB n : Z) (wop : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= n < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 504) [C8 (wz n)] -> rw_cells psegs m (SB + 360) [C8 wop] ->
    LibA.ExecF.rng RNG (SB + 504) 8 -> LibA.ExecF.rng RNG (SB + 360) 8 ->
    (65536 < n -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz 65536) x11 x12 x13 x14 x15 x16 x17
                                            x18 x19 x20 (wz n) wop x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                       F (wz P27_SKIP) fc None m (seg_rom psegs))) ->
    (n <= 65536 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz 65536) x11 x12 x13 x14 x15 x16 x17
                                            x18 x19 x20 (wz n) wop x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                       F (wz P27_ZA) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P27_NN) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB NR MI C504 C360 R504 R360 KB KO. unfold P27_NN, P27_SKIP, P27_ZA in *.
    (* ld s5,504(s1) ; lui a0,0x10 ; ld s6,360(s1) ; bltu a0,s5 *)
    zstep. zstep. zstep. zstep.
    destruct (Z_lt_le_dec 65536 n) as [NB|NO].
    - brF_t B. try clear B. first [ exact (KB NB) | au27_probe 12 ].
    - brF_f B. try clear B. first [ exact (KO NO) | au27_probe 13 ].
  Qed.

  (** [au27_z] +0x29a8: dsl_zalloc(V, newn) *)
  Lemma au27_z : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z) (nn : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_ZA) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) nn x12 x13 x14 x15 x16 x17
                              x18 x19 x20 nn x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_zalloc) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 nn x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_ZA) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold P27_ZA, P27_RET_ZA in *. zstep. zstep. zstep. exact K. Qed.

  (** [au27_zr] +0x29b4: copy = NULL -> +0x34ec ; s4 := copy ; __asan_memcpy(copy, src, newn) (newn > 0) *)
  Lemma au27_zr : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (dst nn : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= dst < 2^64 -> 0 < nn < 2^64 ->
    (dst = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz dst) x11 x12 x13 x14 x15 x16 x17
                                          x18 x19 x20 (wz nn) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                     F (wz P27_SKIP) fc None m (seg_rom psegs))) ->
    (dst <> 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_MC) x2 x3 x4 x5 x6 x7 x8 x9 (wz dst) x19 (wz nn) x13 x14 x15 x16 x17
                                          x18 x19 (wz dst) (wz nn) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                     F (wz AddrAU.f___asan_memcpy) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz dst) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz nn) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P27_RET_ZA) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DR NR KZ KC. unfold P27_RET_ZA, P27_SKIP, P27_RET_MC in *.
    (* beqz a0 *)
    zstep.
    destruct (Z.eq_dec dst 0) as [D0|D1].
    - subst dst. brF_t B. try clear B. exact (KZ eq_refl).
    - brF_f B. try clear B.
      (* mv s4,a0 ; beqz s5 (not taken: newn > 0) ; mv a0,s4 ; mv a1,s3 ; mv a2,s5 ; jal __asan_memcpy *)
      zstep. zstep. brF_f B. try clear B.
      zstep. zstep. zstep. zstep. first [ exact (KC D1) | au27_probe 14 ].
  Qed.

  (** [au27_x] +0x29d0: s2 := len = (ll + 256 lh) mod n + 1 ; s3 := mask = 1 + mb mod 255 ; mode 2 -> +0x3440 (a0 = the
      remainder) | mode 1 -> +0x346c | mode 0 -> +0x2a20 *)
  Lemma au27_x : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB n md mk ll lh : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < n < 2^64 -> 0 <= md <= 2 -> 0 <= mk < 256 -> 0 <= ll < 256 -> 0 <= lh < 256 ->
    mem_inv psegs m ->
    rw_cells psegs m (SB + 144) [C8 (wz lh)] -> rw_cells psegs m (SB + 152) [C8 (wz ll)] -> rw_cells psegs m (SB + 88) [C8 (wz 0xff80)] ->
    LibA.ExecF.rng RNG (SB + 144) 16 -> LibA.ExecF.rng RNG (SB + 88) 8 ->
    (md = 2 -> forall (z11 z12 z13 : word),
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz ((ll + 256 * lh) mod n)) z11 z12 z13 x14 x15 x16 x17
                                 (wz ((ll + 256 * lh) mod n + 1)) (wz (1 + mk mod 255)) x20 x21 x22 x23 (wz md) (wz mk) x26 x27 x28 x29 x30 x31)
                            F (wz P27_FILL) fc None m (seg_rom psegs))) ->
    (md = 1 -> forall (z10 z11 z12 z13 : word),
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) z10 z11 z12 z13 x14 x15 x16 x17
                                 (wz ((ll + 256 * lh) mod n + 1)) (wz (1 + mk mod 255)) x20 x21 x22 x23 (wz md) (wz mk) x26 x27 x28 x29 x30 x31)
                            F (wz P27_J) fc None m (seg_rom psegs))) ->
    (md = 0 -> forall (z10 z11 z12 z13 : word),
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) z10 z11 z12 z13 x14 x15 x16 x17
                                 (wz ((ll + 256 * lh) mod n + 1)) (wz (1 + mk mod 255)) x20 x21 x22 x23 (wz md) (wz mk) x26 x27 x28 x29 x30 x31)
                            F (wz P27_FLIP) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz n) x19 x20 x21 x22 x23 (wz md) (wz mk) x26 x27 x28 x29 x30 x31)
                         F (wz P27_RET_MC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB NR MR KR LLR LHR MI C144 C152 C88 R144 R88 K2 K1 K0. unfold P27_RET_MC, P27_FILL, P27_J, P27_FLIP in *.
    (* ld a0,144(s1) ; sllw a0,a0,8 ; sll a1,s9,48 ; ld a2,152(s1) ; or a0,a0,a2 ; ld a3,88(s1) ; add a2,a3,-127 ;
       remu a0,a0,s2 ; add a3,a3,127 ; srl a1,a1,48 ; sltiu a1,a1,255 ; add a1,a1,-1 ; and a1,a1,a2 ; add s2,a0,1 ;
       add a1,s9,a1 ; and a1,a1,a3 ; li a2,2 ; addw s3,a1,1 *)
    do 8 zstep.
    rewrite ?(au27_lorA ll lh) by lia.
    rewrite (au27_remu (ll + 256 * lh) n) by lia.
    do 10 zstep.
    first [ au27_byte_fix mk (fun x => 1 + x mod 255) | au27_probe 15 ].
    (* beq s8,a2 *)
    zstep.
    destruct (Z.eq_dec md 2) as [M2|M2].
    - subst md. brF_t B. try clear B. first [ eapply K2; reflexivity | au27_probe 16 ].
    - brF_f B. try clear B.
      (* bnez s8 *)
      zstep.
      destruct (Z.eq_dec md 0) as [M0|M0].
      + subst md. brF_f B. try clear B. first [ eapply K0; reflexivity | au27_probe 17 ].
      + brF_t B. try clear B. first [ eapply K1; lia | au27_probe 18 ].
  Qed.

  (** [au27_x0] +0x2a20 (mode 0): UBSan (copy + off does not wrap) ; the byte's shadow check (its partial granule at
      +0x3a04) ; copy[off] ^= mask ; j +0x3468 *)
  Lemma au27_x0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB dst off xv sho k : Z) (bx : byte)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= dst -> 0 <= off -> dst + off < 2^64 -> 0 <= xv < 256 -> 0 <= sho ->
    Z.shiftr (dst + off) 3 + sho < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 232) [C8 (wz off)] -> rw_cells psegs m (SB + 392) [C8 (wz sho)] ->
    LibA.ExecF.rng RNG (SB + 232) 8 -> LibA.ExecF.rng RNG (SB + 392) 8 ->
    rw_cells psegs m (dst + off) [C1 bx] -> LibA.ExecF.rng RNG (dst + off) 1 ->
    u8ro psegs m (Z.shiftr (dst + off) 3 + sho) [Z_to_bv 8 k] -> LibA.ExecF.rng RNG (Z.shiftr (dst + off) 3 + sho) 1 ->
    (k = 0 \/ (1 <= k <= 7 /\ (dst + off) mod 8 < k)) ->
    (forall m' (z10 z11 z12 : word), munch [(dst + off, dst + off + 1)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (dst + off) [C1 (Z_to_bv 8 (Z.lxor (bv_unsigned bx) xv))] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) z10 z11 z12 x13 x14 x15 x16 x17
                                 x18 (wz xv) (wz dst) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz P27_RET_FILL) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz xv) (wz dst) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P27_FLIP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB D0 O0 DO XR SH0 SHR MI C232 C392 R232 R392 CB RB SHK RSH KK K.
    unfold P27_FLIP, P27_RET_FILL in *.
    pose proof (munch_refl [(dst + off, dst + off + 1)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* not a0,s4 ; ld a1,232(s1) ; bgeu a0,a1 (taken: the UBSan trap is not) *)
    zstep. rewrite (lxor_ones64 dst) by lia. zstep. zstep. brF_t B. try clear B.
    (* add a0,s4,a1 ; srl a1,a0,3 ; ld a2,392(s1) ; add a1,a1,a2 *)
    zstep. zstep. zstep. zstep.
    (* the byte's address as one name *)
    assert (EA : exists A, A = dst + off) by (eexists; reflexivity). destruct EA as (A & EA). rewrite <- EA in *.
    assert (AR : 0 <= A < 2 ^ 64) by lia.
    pose proof (u8ro_read psegs m (Z.shiftr A 3 + sho) [Z_to_bv 8 k] 0 (Z_to_bv 8 k)
                  (wa (Z.shiftr A 3 + sho + 0)) SHK eq_refl ltac:(cbn [length]; lia) eq_refl) as RDK.
    rewrite Z.add_0_r in RDK.
    assert (K7 : 0 <= k <= 7) by lia.
    (* lb a1,0(a1) ; beqz a1 *)
    first [ zstep | au27_probe 19 ]. rewrite (au27_sxb_small k) by lia. zstep.
    destruct KK as [-> | (KR7 & KM)].
    - brF_t B. try clear B.
      (* lbu a1,0(a0) ; xor a1,a1,s3 ; sb a1,0(a0) ; j +0x3468 *)
      first [ zstep | au27_probe 20 ]. zstep. first [ zstep | au27_probe 21 ]. rewrite ?au27_le1_Z. try mem_after_store. zstep.
      first [ eapply K; try eassumption; try reflexivity | au27_probe 22 ].
    - brF_f B. try clear B.
      (* j +0x3a04 ; and a2,a0,7 ; bge a2,a1 (not taken: A mod 8 < k) ; j +0x2a4c *)
      zstep. zstep. zstep. rewrite (au27_lts_land7 A k) by lia. cbn [negb]. first [ brF_f B | idtac ]. try clear B. zstep.
      first [ zstep | au27_probe 23 ]. zstep. zstep. rewrite ?au27_le1_Z. try mem_after_store. zstep.
      first [ eapply K; try eassumption; try reflexivity | au27_probe 24 ].
  Qed.

  (** [au27_f2] +0x3440 (mode 2; a0 = r = l16 mod n, s2 = r + 1): UBSan (copy + off does not wrap) ;
      len' = min(r + 1, newn - off) ; dsl_fill(V, copy + off, len') *)
  Lemma au27_f2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V dst off nn r : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= dst -> 0 <= off <= nn -> nn < 2^64 -> dst + off < 2^64 -> 0 <= r < 2^64 - 1 ->
    mem_inv psegs m -> rw_cells psegs m (SB + 232) [C8 (wz off)] -> LibA.ExecF.rng RNG (SB + 232) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_FILL) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) (wz (dst + off))
                              (wz (if r <? nn - off then r + 1 else nn - off)) x13 x14 x15 x16 x17
                              (wz (if r <? nn - off then r + 1 else nn - off)) x19 (wz dst) (wz nn) x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_fill) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz r) x11 x12 x13 x14 x15 x16 x17
                              (wz (r + 1)) x19 (wz dst) (wz nn) x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_FILL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB D0 ON NB DO RR MI C232 R232 K. unfold P27_FILL, P27_RET_FILL in *.
    (* not a1,s4 ; ld a2,232(s1) ; bltu a1,a2 (not taken: the UBSan trap) *)
    zstep. rewrite (lxor_ones64 dst) by lia. zstep. zstep. brF_f B. try clear B.
    (* sub a1,s5,a2 ; bltu a0,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec r (nn - off)) as [L|L].
    - brF_t B. try clear B.
      (* add a1,s4,a2 ; mv a0,s10 ; mv a2,s2 ; jal dsl_fill *)
      zstep. zstep. zstep. zstep. first [ exact K | au27_probe 25 ].
    - brF_f B. try clear B.
      (* mv s2,a1 ; add a1,s4,a2 ; mv a0,s10 ; mv a2,s2 ; jal dsl_fill *)
      zstep. zstep. zstep. zstep. zstep. first [ exact K | au27_probe 26 ].
  Qed.

  (** [au27_j8] +0x3468: s6 := op (SB + 360) *)
  Lemma au27_j8 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB : Z) (wop : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 360) [C8 wop] -> LibA.ExecF.rng RNG (SB + 360) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 wop x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P27_J) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P27_RET_FILL) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros SB0 SBB MI C360 R360 K. unfold P27_RET_FILL, P27_J in *. zstep. exact K. Qed.

  (** [au27_note] +0x346c: dsl_note(V, fmt, kind's string, mode, n, off, mode = 2 ? len : 0, mask) *)
  Lemma au27_note : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V fl md n off ln : Z) (xm : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> (fl = 0 \/ fl = 1) -> 0 <= md <= 2 -> 0 <= ln < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 160) [C8 (wz fl)] -> rw_cells psegs m (SB + 504) [C8 (wz n)] -> rw_cells psegs m (SB + 232) [C8 (wz off)] ->
    LibA.ExecF.rng RNG (SB + 160) 8 -> LibA.ExecF.rng RNG (SB + 504) 8 -> LibA.ExecF.rng RNG (SB + 232) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) (wz P27_FMT)
                              (wz (if fl =? 0 then P27_RAW else P27_ZBUF)) (wz md) (wz n) (wz off) (wz (if md =? 2 then ln else 0)) xm
                              (wz ln) xm x20 x21 x22 x23 (wz md) x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz ln) xm x20 x21 x22 x23 (wz md) x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_J) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB FL MR LR MI C160 C504 C232 R160 R504 R232 K. unfold P27_J, P27_RET_NOTE, P27_FMT, P27_RAW, P27_ZBUF in *.
    (* ld a0,160(s1) ; beqz a0 *)
    zstep. zstep.
    destruct FL as [->| ->].
    - brF_t B. try clear B.
      (* +0x3480: auipc a0 ; add a2 ("raw") ; ld a4,504(s1) ; add a0,s8,-2 ; snez ; add -1 ; and a6,a0,s2 ; auipc a0 ;
         add a1 (fmt) ; mv a0,s10 ; mv a3,s8 ; ld a5,232(s1) ; mv a7,s3 ; jal dsl_note *)
      do 14 zstep.
      rewrite ?(au27_a6 md ln) by lia.
      destruct (Z.eq_dec md 2) as [-> | M2]; [| destruct (Z.eq_dec md 1) as [-> | M1]; [| assert (md = 0) as -> by lia]];
        first [ exact K | au27_probe 27 ].
    - brF_f B. try clear B.
      (* auipc a0 ; add a2 ("zbuf") ; j +0x3488 ; then as above *)
      do 15 zstep.
      rewrite ?(au27_a6 md ln) by lia.
      destruct (Z.eq_dec md 2) as [-> | M2]; [| destruct (Z.eq_dec md 1) as [-> | M1]; [| assert (md = 0) as -> by lia]];
        first [ exact K | au27_probe 28 ].
  Qed.

  (** [au27_rep] +0x34b8: dsl_report(V, "  out", 0, copy, newn) *)
  Lemma au27_rep : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_REP) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) (wz P27_OUT) (wz 0) x20 x21 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_report) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold P27_RET_NOTE, P27_RET_REP, P27_OUT in *.
    (* auipc a0 ; add a1 ("  out") ; mv a0,s10 ; li a2,0 ; mv a3,s4 ; mv a4,s5 ; jal dsl_report *)
    do 7 zstep. first [ exact K | au27_probe 29 ].
  Qed.

  (** [au27_hput] +0x34d4: dsl_hput(V, kind, copy, newn) *)
  Lemma au27_hput : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V : Z) (wk : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 168) [C8 wk] -> LibA.ExecF.rng RNG (SB + 168) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P27_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) wk x20 x21 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_hput) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P27_RET_REP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C168 R168 K. unfold P27_RET_REP, P27_RET_HPUT in *.
    (* mv a0,s10 ; ld a1,168(s1) ; mv a2,s4 ; mv a3,s5 ; jal dsl_hput *)
    do 5 zstep. first [ exact K | au27_probe 30 ].
  Qed.

  (** [au27_skip] +0x34ec: s5 := SB + 368's word ; s8 := 1 ; j +0x35e4 (the tail's rc clamp) *)
  Lemma au27_skip : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB : Z) (w368 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 368) [C8 w368] -> LibA.ExecF.rng RNG (SB + 368) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 w368 x22 x23 (wz 1) x25 x26 x27 x28 x29 x30 x31)
                         F (wz P27_ACCT) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P27_SKIP) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros SB0 SBB MI C368 R368 K. unfold P27_SKIP, P27_ACCT in *. zstep. zstep. zstep. exact K. Qed.

  (** [au27_ok] +0x34e8: s4 := 0 ; then the skip's code (rc 0) *)
  Lemma au27_ok : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB : Z) (w368 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 368) [C8 w368] -> LibA.ExecF.rng RNG (SB + 368) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz 0) w368 x22 x23 (wz 1) x25 x26 x27 x28 x29 x30 x31)
                         F (wz P27_ACCT) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P27_RET_HPUT) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros SB0 SBB MI C368 R368 K. unfold P27_RET_HPUT, P27_ACCT in *. zstep. zstep. zstep. zstep. exact K. Qed.
End Seg.
