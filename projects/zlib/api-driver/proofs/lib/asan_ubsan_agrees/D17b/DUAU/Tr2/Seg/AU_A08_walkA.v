(*                      (             ,     ): the MACHINE WALK of ARM 8 (OP_DEF_HEADER) inlined in target_run on the r2
   ASAN+UBSAN pin (api r2         ,             asan-ubsan 82286177, lps         ), part A: the head, the reset, the grant and
   the five operands with their shadow-checked stores, in the footprint model (LibA.ExecF.evtF, DUA/Sp/FpKitA), between the
   calls. Route: my r2 UBSan arm-8 walk (D17b/DU/Tr2/Seg/U_A08_seg.v us0 .. us10) and the 11-15 Both/DUA/Sp/A8_segA.v,
   carried to the AU code by symbol plus offset (            dis/target_run.rel.dis). WALK FIRST (    ).
   AU against UBSan: s1 = sp = SB (ArmStmtA ac_s1 F = ac_sp F); hn at SB+504 (A_SCR4); the struct pointer h in s6; the
   shadow offset SHB at SB+392 (ASpFrame.ta_shoff) loaded into s4 at +0x30fc; every store into the struct is preceded by its
   shadow check (lb/lbu of (A >> 3) + SHB, bnez to a report / partial-granule path NOT taken: the shadow byte is 0, the
   struct being a fresh 80-byte ASan heap block); the alignment check (h & 7) <> 0 -> unimp (+0x3df4) NOT taken; the rewound
   flag spilled at SB+232, the hcrc field's shadow address at SB+168.
   Pieces (symbol + offset):
     au8_head  +0x1f6c  hn := 0 (SB+504) ; want_def(V, &hn)
     au8_wd    +0x1f7c  s4 := 2 ; NULL -> +0x1fbc (s2 := op) -> +0x3324 -> the tail +0x35e4 ; s8 := p ; s3 := 0 ;
                        hn & 256 = 0 or (hn & 240) < 80 -> the grant +0x30d0 ; else deflateReset(p)
     au8_rs    +0x1fb4  rc <> 0 -> +0x1fbc -> the tail ; else +0x30b0 : dsl_hset(V, 3, p, p, hn & ~256)
     au8_hs    +0x30cc  s3 := 1 ; then the grant
     au8_grant +0x30d0  s2 := op ; dsl_zalloc(V, 80)
     au8_z1    +0x30e0  NULL -> +0x3324 -> the tail ; s6 := h ; dsl_flag(V)
     au8_f1    +0x30f0  UBSan (h & 7 = 0) ; s4 := SHB ; shadow(h) ; text at h ; dsl_u32(V)
     au8_t32   +0x3118  shadow(h+8) ; time at h+8 ; dsl_u8(V)
     au8_os    +0x3138  shadow(h+20) ; os at h+20 ; dsl_u8(V)
     au8_xf    +0x3158  shadow(h+16) ; rewound to SB+232 ; xflags at h+16 ; dsl_flag(V)
     au8_hc    +0x317c  s5 := h+68 ; its shadow address to SB+168 ; shadow(h+68) ; hcrc at h+68 ; dsl_flag(V) *)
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
(** ** r2 ASan+UBSan code points of arm 8 (symbol + offset)               *)
(* ===================================================================== *)
Definition P8_ENTRY   : Z := (addr! (AddrAU.f_target_run + 0x1f6c)).   (** = ArmStmtA.A_ARM_ENTRY 8 *)
Definition P8_RET_WD  : Z := (addr! (AddrAU.f_target_run + 0x1f7c)).   (** ra of jal want_def *)
Definition P8_RET_RS  : Z := (addr! (AddrAU.f_target_run + 0x1fb4)).   (** ra of jal deflateReset *)
Definition P8_RET_HS  : Z := (addr! (AddrAU.f_target_run + 0x30cc)).   (** ra of jal dsl_hset *)
Definition P8_GRANT   : Z := (addr! (AddrAU.f_target_run + 0x30d0)).   (** the header's grant *)
Definition P8_RET_Z1  : Z := (addr! (AddrAU.f_target_run + 0x30e0)).   (** ra of the grant's jal dsl_zalloc *)
Definition P8_RET_F1  : Z := (addr! (AddrAU.f_target_run + 0x30f0)).   (** ra of jal dsl_flag (text) *)
Definition P8_RET_U32 : Z := (addr! (AddrAU.f_target_run + 0x3118)).   (** ra of jal dsl_u32 (time) *)
Definition P8_RET_U8A : Z := (addr! (AddrAU.f_target_run + 0x3138)).   (** ra of jal dsl_u8 (os) *)
Definition P8_RET_U8B : Z := (addr! (AddrAU.f_target_run + 0x3158)).   (** ra of jal dsl_u8 (xflags) *)
Definition P8_RET_F2  : Z := (addr! (AddrAU.f_target_run + 0x317c)).   (** ra of jal dsl_flag (hcrc) *)
Definition P8_RET_F3  : Z := (addr! (AddrAU.f_target_run + 0x31a0)).   (** ra of jal dsl_flag (the extra's flag) *)
Definition P8_EXIT    : Z := (addr! (AddrAU.f_target_run + 0x3324)).   (** the arm's exit: s8 := 1 ; s6 := op ; j the tail *)
Definition P8_ACCT    : Z := (addr! (AddrAU.f_target_run + 0x35e4)).   (** = acct_tailK_r2.A_TAIL_CLAMP *)

(** diagnostic only (fails): the register file and pc of an evtF goal *)
Ltac au8_probe tag :=
  idtac "AU8-PROBE"; idtac tag;
  lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end; fail 1.

(** lb of a shadow byte 0 leaves 0 (r2 ASegKitA.sxb_small at k = 0, restated:    ) *)
Lemma au8_sxb0 : sxb (Z_to_bv 8 0) = Z_to_bv 64 0.
Proof. reflexivity. Qed.

(** dsl.c's [hn & ~(size_t)DEF_USED] as the stepper leaves it ([and a4,a0,-257]; my DU U_A08_seg.land_not256,    ) *)
Lemma land_not256A : forall h, 0 <= h < 2^64 -> Z.land h 18446744073709551359 = Z.land h (Z.lnot 256).
Proof.
  intros h Hh. assert (E : 18446744073709551359 = Z.land (Z.ones 64) (Z.lnot 256)) by reflexivity.
  rewrite E, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the pieces                                                        *)
(* ===================================================================== *)
Section SegA.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (** [au8_head] +0x1f6c: sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def *)
  Lemma au8_head : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V : Z) (w0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 504) [C8 w0] -> LibA.ExecF.rng RNG (SB + 504) 8 ->
    (forall m', munch [(SB + 504, SB + 512)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SB + 504) [C8 (wz 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_WD) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) (wz (SB + 504)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_want_def) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C504 R504 K. unfold P8_ENTRY, P8_RET_WD in *.
    pose proof (munch_refl [(SB + 504, SB + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    do 4 zstep.
    first [ eapply K; eassumption | au8_probe 1 ].
  Qed.

  (** [au8_wd] +0x1f7c (a0 = p): li s4,2 ; beqz a0 -> +0x1fbc ; mv s8,a0 ; ld a0,504(s1) ; and a1,a0,256 ; li s3,0 ;
      bnez a1 -> +0x1f9c ; j +0x30d0 | +0x1f9c: and a0,a0,240 ; li a1,80 ; bgeu a0,a1 -> +0x1fac ; j +0x30d0 |
      +0x1fac: mv a0,s8 ; jal deflateReset. NULL: +0x1fbc mv s2,s6 ; j +0x3324 ; li s8,1 ; mv s6,s2 ; j +0x35e4 *)
  Lemma au8_wd : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB p hnv : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= p < 2^64 -> 0 <= hnv < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 504) [C8 (wz hnv)] -> LibA.ExecF.rng RNG (SB + 504) 8 ->
    (p = 0 ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz 0) x11 x12 x13 x14 x15 x16 x17
                               x22 x19 (wz 2) x21 x22 x23 (wz 1) x25 x26 x27 x28 x29 x30 x31)
                          F (wz P8_ACCT) fc None m (seg_rom psegs))) ->
    (forall (z10 z11 : word), p <> 0 -> (Z.land hnv 256 = 0 \/ Z.land hnv 240 < 80) ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) z10 z11 x12 x13 x14 x15 x16 x17
                               x18 (wz 0) (wz 2) x21 x22 x23 (wz p) x25 x26 x27 x28 x29 x30 x31)
                          F (wz P8_GRANT) fc None m (seg_rom psegs))) ->
    (forall (z11 : word), p <> 0 -> Z.land hnv 256 <> 0 -> 80 <= Z.land hnv 240 ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_RS) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz p) z11 x12 x13 x14 x15 x16 x17
                               x18 (wz 0) (wz 2) x21 x22 x23 (wz p) x25 x26 x27 x28 x29 x30 x31)
                          F (wz AddrAU.f_deflateReset) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P8_RET_WD) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB PR HR MI C504 R504 KN KG KR.
    unfold P8_RET_WD, P8_ACCT, P8_GRANT, P8_RET_RS in *.
    pose proof (zr_land_lit hnv 256 ltac:(lia)) as L1. pose proof (zr_land_lit hnv 240 ltac:(lia)) as L2.
    unfold inr64 in L1, L2.
    (* li s4,2 ; beqz a0 *)
    zstep. zstep.
    destruct (Z.eq_dec p 0) as [P0|P1].
    - subst p. brF_t B. try clear B.
      (* mv s2,s6 ; j +0x3324 ; li s8,1 ; mv s6,s2 ; j +0x35e4 *)
      do 5 zstep. first [ exact (KN eq_refl) | au8_probe 2 ].
    - brF_f B. try clear B.
      (* mv s8,a0 ; ld a0,504(s1) ; and a1,a0,256 ; li s3,0 ; bnez a1 *)
      do 5 zstep.
      destruct (Z.eq_dec (Z.land hnv 256) 0) as [U0|U1].
      + brF_f B. try clear B. zstep. first [ eapply KG; [exact P1| left; exact U0] | au8_probe 3 ].
      + brF_t B. try clear B.
        (* and a0,a0,240 ; li a1,80 ; bgeu a0,a1 *)
        do 3 zstep.
        destruct (Z_lt_le_dec (Z.land hnv 240) 80) as [W0|W1].
        * brF_f B. try clear B. zstep. first [ eapply KG; [exact P1| right; exact W0] | au8_probe 4 ].
        * brF_t B. try clear B. do 2 zstep. first [ eapply KR; [exact P1| exact U1| exact W1] | au8_probe 5 ].
  Qed.

  (** [au8_rs] +0x1fb4 (a0 = rc): bnez a0 -> +0x1fbc (-> +0x3324 -> the tail) ; j +0x30b0 : ld a0,504(s1) ;
      and a4,a0,-257 ; li a1,3 ; mv a0,s10 ; mv a2,s8 ; mv a3,s8 ; jal dsl_hset *)
  Lemma au8_rs : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V rcz hnv : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 <= rcz < 2^64 -> 0 <= hnv < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 504) [C8 (wz hnv)] -> LibA.ExecF.rng RNG (SB + 504) 8 ->
    (rcz <> 0 ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz rcz) x11 x12 x13 x14 x15 x16 x17
                               x22 x19 x20 x21 x22 x23 (wz 1) x25 (wz V) x27 x28 x29 x30 x31)
                          F (wz P8_ACCT) fc None m (seg_rom psegs))) ->
    (rcz = 0 ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_HS) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz V) (wz 3) x24 x24
                               (wz (Z.land hnv (Z.lnot 256))) x15 x16 x17
                               x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                          F (wz AddrAU.f_dsl_hset) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz rcz) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_RS) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB RR HR MI C504 R504 KS KH.
    unfold P8_RET_RS, P8_ACCT, P8_RET_HS in *.
    (* bnez a0 *)
    zstep.
    destruct (Z.eq_dec rcz 0) as [R0|R1].
    - subst rcz. brF_f B. try clear B.
      (* j +0x30b0 ; ld a0,504(s1) ; and a4,a0,-257 ; li a1,3 ; mv a0,s10 ; mv a2,s8 ; mv a3,s8 ; jal dsl_hset *)
      do 8 zstep.
      first [ rewrite (land_not256A hnv HR) | idtac ].
      first [ exact (KH eq_refl) | au8_probe 6 ].
    - brF_t B. try clear B.
      do 5 zstep. first [ exact (KS R1) | au8_probe 7 ].
  Qed.
End SegA.
