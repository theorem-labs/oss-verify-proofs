(*                     (             owner2;          ): ARM 0 (op_info_r2) of the r2 ASan target_run (pin         ), THE MACHINE
   WALK, module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A00_walk. DRAFT r0: pieces added one by one.
   The r2 path (symbol + offset; dis = function-relative disassembly of the pin):
     a0r_s0  +0x8ec : jal zlibVersion (auipc ; add ; ret) ; mv s2,a0 ; jal zlibCompileFlags (li ; ret) ;
                      a2 = V.pc ; a1 = V.frame_end ; s3 = the flags                                     -> +0x904
     (next: the three shadow-checked byte reads +0x904 .. +0x2428 (report stubs +0x586c, +0x59b0, +0x59bc never
      taken), the skipped fourth byte +0x2428 .. +0x2434, compressBound (A_leavesA.compressBound_segA) and the
      dsl_note call +0x2438 .. +0x2458, the strlen interceptor (D6A.AIStrlenW) and dsl_report +0x245c .. +0x2480,
      the tail +0x2adc .. +0x2b04 -> +0x5698 .. +0x56c8 -> the join +0x56cc.)
   Unlike 11-15's A0_segA (zError, the CRC fold, frame words 240 / 224), r2's arm 0 writes no frame word: V is s10, the
   shadow base s6 (ArmStmtA.arm_regsA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc Deflate.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.   (* the model's byte read: u8_val / u8_pc / u8_pre *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA A_leavesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A0R_ENTRY : Z := (addr! (AddrA.f_target_run + 0x8ec)).     (** = ArmStmtA.A_ARM_ENTRY 0 (op-table word 0) *)
Definition A0R_RET_FL : Z := (addr! (AddrA.f_target_run + 0x8f8)).    (** ra of [jal zlibCompileFlags] *)
Definition A0R_BT0 : Z := (addr! (AddrA.f_target_run + 0x904)).       (** the first read's bounds test *)
Definition A0R_VER : Z := AddrA.d_zutil____str__9.                    (** zlibVersion's string = zlibVersion+0x0's auipc + 2004 *)
Definition A0R_R1 : Z := (addr! (AddrA.f_target_run + 0x23ac)).       (** the second read (byte 1 of the u32) *)
Definition A0R_R2 : Z := (addr! (AddrA.f_target_run + 0x23e8)).       (** the third read (byte 2) *)
Definition A0R_R3 : Z := (addr! (AddrA.f_target_run + 0x2428)).       (** the fourth byte, skipped (position only) *)
Definition A0R_RET_CB : Z := (addr! (AddrA.f_target_run + 0x2444)).   (** ra of [jal compressBound] *)
Definition A0R_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x245c)). (** ra of [jal dsl_note] *)
Definition A0R_NOTE : Z := AddrA.f_dsl_note.
Definition A0R_FMT : Z := AddrA.d___str__36.                          (** = target_run+0x2448's auipc + 1104 (addreq) *)
Definition A0R_STR_VERSION : Z := AddrA.d___str__37.                  (** = target_run+0x246c's auipc + 1132 (addreq) *)
Definition A0R_RET_SL : Z := (addr! (AddrA.f_target_run + 0x2468)).   (** ra of [jal __interceptor_trampoline_strlen] *)
Definition A0R_STRLEN : Z := AddrA.f___interceptor_trampoline_strlen.
Definition A0R_RET_REP : Z := (addr! (AddrA.f_target_run + 0x2484)).  (** ra of [jal dsl_report] *)
Definition A0R_REPORT : Z := AddrA.f_dsl_report.
Definition A0R_ACC0 : Z := (addr! (AddrA.f_target_run + 0x2adc)).     (** the rc 0 accounting piece (5 arms: digest ^ op,
                                                                           * FNV prime, last_rc := 0, j +0x5698 .. +0x56c8) *)

(* the third read's value as the stepper leaves it, `(b << 60 mod 2^64) >> 44` (clang's `sll 60 ; srl 44` for
   `(b & 15) << 16`), put as (b mod 16) * 65536: all 256 bytes decided (11-15 A0_segA's a0_nib16, the same text) *)
Ltac a0_nib16 b BR :=
  lazymatch goal with
  | |- context [Z.shiftr ?e 44] =>
      let EQ := fresh "EQB" in let bb := fresh "bb" in let Hb := fresh "Hb" in
      assert (EQ : Z.shiftr e 44 = bv_unsigned b mod 16 * 65536)
        by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; byte_eq20 bb Hb);
      rewrite EQ; clear EQ
  end.

Section Seg0.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1), V (s10) *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 *)

  (** [a0r_s0]: the entry: zlibVersion (s2 = its string) ; zlibCompileFlags (a0 = s3 = the flags) ; a2 = V.pc ;
      a1 = V.frame_end. No memory change *)
  Lemma a0r_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> mem_inv psegs m -> amem_rng vA VSIZE -> rng RNG vA VSIZE ->
    evtF psegs RNG Q (MS (mkR (wz A0R_RET_FL) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz zlibCompileFlags_m) (wz (mv_frame_end v))
                              (wz (mv_pc v)) x13 x14 x15 x16 x17
                              (wz A0R_VER) (wz zlibCompileFlags_m) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A0R_BT0) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A0R_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V MI RV FV K. unfold A0R_ENTRY, A0R_RET_FL, A0R_BT0, A0R_VER, VSIZE, zlibCompileFlags_m in *.
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    vat_open V.
    (* jal zlibVersion ; auipc a0 ; add a0,a0,2004 ; ret ; mv s2,a0 ; jal zlibCompileFlags ; li a0,169 ; ret ;
       ld a2,16(s10) ; ld a1,32(s10) ; mv s3,a0 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  (** [a0r_r0]: +0x904 (a2 = V.pc, a1 = V.frame_end): THE FIRST read (the u32's byte 0): a2 = the byte, or 0 ; a1 is
      kept ; +0x23ac. bltu taken = a byte is left (+0x90c: the read; its shadow check's partial-granule stub is
      +0x586c, back to +0x930) ; not taken = +0x908 j +0x23a8 ; li a2,0 *)
  Lemma a0r_r0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y13 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) (wz (u8_val v P)) y13
                                 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A0R_R1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) (wz (mv_pc v))
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A0R_BT0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A0R_BT0, A0R_R1 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* bltu a2,a1 *)
    zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a2,0(a0) ; j +0x23ac *)
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bltu not taken ; j +0x23a8 ; li a2,0 *)
      brF_f K2. try clear K2. zstep. zstep.
      rd_missS v P. rd_rwS v P K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a0r_r1]: +0x23ac (a1 = V.frame_end): THE SECOND read (byte 1): a0 = V.pc ; bgeu ; a3 = the byte << 8, or 0 ;
      a1 and a2 are kept ; +0x23e8 (stub +0x59b0, back to +0x23d8) *)
  Lemma a0r_r1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz (mv_frame_end v)) x12 (wz (u8_val v P * 256)) y14
                                 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A0R_R2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A0R_R1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A0R_R1, A0R_R2 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a3,0(a0) ; sll a3,a3,0x8 ; j +0x23e8 *)
        zstep. zstep. zstep.
        rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep.
        rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a3,0 *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 * 256) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a0r_r2]: +0x23e8 (a1 = V.frame_end): THE THIRD read (byte 2): a0 = V.pc ; bgeu ; a0 = (the byte & 15) << 16, or 0 ;
      a1, a2, a3 are kept ; +0x2428 (stub +0x59bc, back to +0x2414) *)
  Lemma a0r_r2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y14 y15 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (u8_val v P mod 16 * 65536)) (wz (mv_frame_end v)) x12 x13
                                 y14 y15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A0R_R3) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz (mv_frame_end v)) x12
                              x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A0R_R2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS K. unfold A0R_R2, A0R_R3 in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a0,16(s10) pc ; bgeu a0,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      rd_hitS v P. rd_rwS v P K.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brF_t0 G4.
        (* lbu a0,0(a0) ; sll a0,a0,0x3c ; srl a0,a0,0x2c ; j +0x2428 *)
        zstep. zstep. zstep. zstep. a0_nib16 b BR.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
      + rd_slowS v ks.
        zstep. zstep. zstep. zstep. a0_nib16 b BR.
        eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* the frame is exhausted: bgeu taken ; li a0,0 *)
      brF_t K2. try clear K2. zstep.
      rd_missS v P. rd_rwS v P K. change (0 mod 16 * 65536) with 0 in K.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a0r_s5]: +0x2428 (a0 = c2, a2 = c0, a3 = c1, a1 = V.frame_end): the u32's fourth byte SKIPPED (V.pc moves as the
      model's read moves it; the byte is masked off) ; a2 = c1 | c0 ; a0 = a2 | c2 = n ; compressBound(n)
      (A_leavesA.compressBound_segA) ; a3 = the bound ; a1 = .str.36 ; a0 = V ; a2 = s3 (the flags) ; jal dsl_note *)
  Lemma a0r_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (v : vmc) (P : list byte) (c0 c1 c2 : Z)
      (y1 x3 x4 x5 x6 x7 x8 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= c0 < 2 ^ 64 -> 0 <= c1 < 2 ^ 64 -> 0 <= c2 < 2 ^ 64 -> 0 <= Z.lor (Z.lor c1 c0) c2 < 2 ^ 20 ->
    (forall (m' : mem) (y14 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
       shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' ->
       evtF psegs RNG Q (MS (mkR (wz A0R_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A0R_FMT) x19
                                 (wz (compressBound_m (Z.lor (Z.lor c1 c0) c2))) y14 x15 x16 x17
                                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A0R_NOTE) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz c2) (wz (mv_frame_end v)) (wz c0) (wz c1)
                              x14 x15 x16 x17 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A0R_R3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZP RV RP FV FP FPS C0 C1 C2 NR K.
    unfold A0R_R3, A0R_RET_CB, A0R_RET_NOTE, A0R_NOTE, A0R_FMT in *.
    rd_preS vA v.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* ld a4,16(s10) pc ; bgeu a4,a1 *)
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. try clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EPC1 in K.
      (* add a4,a4,1 ; sd a4,16(s10) ; or a2,a3,a2 ; or a0,a2,a0 ; jal compressBound *)
      zstep. zstep. zstep. zstep. zstep.
      rewrite ?unsigned_lit by lia.
      eapply compressBound_segA; [exact NR|]. intros y11 y12 y13.
      rewrite ret_pc_even by first [lia | reflexivity].
      (* mv a3,a0 ; auipc a0 ; add a1,a0,1104 ; mv a0,s10 ; mv a2,s3 ; jal dsl_note *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
    - (* nothing left: bgeu taken *)
      brF_t K2. try clear K2.
      assert (EPC : set_pc v (u8_pc v) = v)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia);
            destruct v; reflexivity).
      rewrite EPC in K.
      (* or a2,a3,a2 ; or a0,a2,a0 ; jal compressBound *)
      zstep. zstep. zstep.
      rewrite ?unsigned_lit by lia.
      eapply compressBound_segA; [exact NR|]. intros y11 y12 y13.
      rewrite ret_pc_even by first [lia | reflexivity].
      zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K; [vat_close; exact V| exact PB| exact MI| rd_shzS| exact MU| exact WM].
  Qed.

  (** [a0r_s6]: +0x245c (dsl_note returned; s2 = zlibVersion's string, never NULL): beqz s2 not taken ; a0 = s2 ;
      jal __interceptor_trampoline_strlen. No memory change *)
  Lemma a0r_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A0R_RET_SL) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz A0R_VER) x11 x12 x13 x14 x15 x16 x17
                              (wz A0R_VER) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A0R_STRLEN) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz A0R_VER) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A0R_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A0R_RET_NOTE, A0R_RET_SL, A0R_STRLEN, A0R_VER in *.
    (* beqz s2 (not taken: the string's address is not 0) ; mv a0,s2 ; jal *)
    zstep. brF_f G. try clear G.
    zstep. zstep. exact K.
  Qed.

  (** [a0r_s7]: +0x2468 (the interceptor returned a0 = n): a4 = n ; a1 = .str.37 ; a0 = V ; a2 = 0 ; a3 = s2 ;
      jal dsl_report. No memory change *)
  Lemma a0r_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (n : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A0R_RET_REP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A0R_STR_VERSION) (wz 0) (wz A0R_VER)
                              (wz n) x15 x16 x17 (wz A0R_VER) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A0R_REPORT) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz n) x11 x12 x13 x14 x15 x16 x17
                              (wz A0R_VER) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A0R_RET_SL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A0R_RET_SL, A0R_RET_REP, A0R_REPORT, A0R_STR_VERSION in *.
    (* mv a4,a0 ; auipc a0 ; add a1,a0,1132 ; mv a0,s10 ; li a2,0 ; mv a3,s2 ; jal dsl_report *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [a0r_s8]: +0x2484 (dsl_report returned): j +0x2adc, the shared rc 0 accounting piece (cited by the proof as the
      accounting tail's site, not walked here) *)
  Lemma a0r_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : bvmap 5 word),
    evtF psegs RNG Q (MS r F (wz A0R_ACC0) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS r F (wz A0R_RET_REP) fc None m (seg_rom psegs)).
  Proof. intros Q RNG m r K. unfold A0R_RET_REP, A0R_ACC0 in *. zstep. exact K. Qed.
End Seg0.
