(*                     (                              , successor of             ;       the walk first): the machine
   pieces of ARM 3 (OP_DEF_NEW) inlined in target_run on the r2 ASAN+UBSAN pin (            api-driver.asan-ubsan, lps
           ), in the footprint model (LibA.ExecF.evtF, DUA/Sp/FpKitA). Pattern:          's AU_A14 walk (Pf/AU_A14_proof
   part 1, arm 14 inf_new: the same calls), carried to arm 3's AU offsets and registers. The AU listing (function-relative,
               dis/target_run.rel.dis; deflateInit_ from the frozen AU binary,                   , read only):
     +0x125c sd s6,360(s1) (the op index, s6 at the entry, parked in the scratch word 360) ; mv a0,s10 ; jal dsl_u8 (au3_s0)
     +0x1268 mv s6,a0 (b0) ; li s9,171 ; mv a0,s10 ; jal dsl_u8                                          (au3_s1)
     +0x1278 mv s3,a0 (b1) ; mv a0,s10 ; jal dsl_u8                                                      (au3_s2)
     +0x1284 mv s8,a0 (b2) ; mv a0,s10 ; jal dsl_u8                                                      (au3_s3)
     +0x1290 and s4,a0,7 (bs) ; add s2,s4,8 ; mv a0,s10 ; jal dsl_u8                                     (au3_s4)
     +0x12a0 a0 := b4 mod 3 (the 171 multiply)                                                           (au3_s5)
     +0x12bc the mode switch: 0 -> s2 = 8 + bs ; 1 -> s2 = -(8 + bs) (+0x12d0) ; 2 -> +0x259c s2 = bs + 24 ;
             +0x25a0 mv a0,s10 ; jal dsl_flag                                                             (au3_mode)
     +0x25a8 mv s5,a0 (plain) ; mv a0,s10 ; jal new_stream                                               (au3_flag)
     +0x25b4 beqz a0 -> +0x265c li s4,2 ; j +0x28d8 (the back)                                           (au3_null)
             mv s4,a0 ; level s6 = b0 mod 12 - 2 ; s3 = b1 mod 11 ; s8 = b2 mod 6 (+0x25bc .. +0x2630)   (au3_par)
     +0x2634 beqz s5 ; plain: deflateInit_(s, level, "1.4", 112), ra +0x2650; deflateInit_ is a PURE TAIL CALL (7
             instructions: mv a7,a3 ; mv a6,a2 ; li a2,8 ; li a3,15 ; li a4,8 ; li a5,0 ; j deflateInit2_+0x0; only the
             argument registers, no stack, no shadow, no ASan check), so the plain call reaches deflateInit2_'s entry with
             (s, level, 8, 15, 8, 0, "1.4", 112) and ra +0x2650 (                        U_A03_proof's route, no new
             statement)                                                                                  (au3_i1)
             not plain: +0x2854 deflateInit2_(s, level, 8, wb, ml, st, "1.4", 112), ra +0x287c          (au3_i2)
     +0x2650 mv s9,a0 ; li s2,15 ; j +0x2880 ; dsl_note(V, fmt, level, wb, ml, st, plain, rc)            (au3_n1)
     +0x287c mv s9,a0 ; +0x2880 dsl_note(V, fmt, level, wb, ml, st, plain, rc)                           (au3_n2)
     +0x28a8 beqz s9: rc = 0 -> +0x28c0 dsl_hput(V, 3, s, wb + 64)                                        (au3_ok)
                      rc <> 0 -> note_msg(V, s)                                                           (au3_err)
     +0x28b8 li s4,1 ; j +0x28d8 (au3_msgback) | +0x28d4 li s4,0 (au3_putback) ;
     +0x28d8 ld s5,368(s1) ; li s8,1 ; ld s6,360(s1) ; j +0x35f0                                          (au3_back)
   The accounting tail (+0x35f0 .. the join +0x3648) is not in this file. Registers (D17b/DUAU/Tr2/ArmStmtA.arm_regsA):
   s1 = the slot base, s5 = F + 160 (reloaded from slot 368), s7 = F's shadow, s8 = 1 (restored), s10 = V, s11 = V + 576;
   s6 = k at the entry (parked at 360, restored); s4 = the rc for the tail. The arm's own code makes no memory access but
   the store / reload of the scratch word 360 and the reload of slot 368, and has no sanitizer site (         ub 0,
   asan 0). Strings by content (                   over the frozen binary): "1.4" = AddrAU.d___str__43 (.str.43, 32 bytes),
   "def_new lvl=%d wb=%d ml=%d st=%d plain=%d rc=%d\n" = AddrAU.d___str__44 (.str.44, 96 bytes). The window bits =
   the model's ZArmsGen.wb_of (8 + bs) (Z.to_N md) (no copy under a new name). Symbol + offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** ** the cut points (symbol plus offset) *)
Definition AU3_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x125c)).       (** = ArmStmtA.A_ARM_ENTRY 3 *)
Definition AU3_RET_U8A : Z := (addr! (AddrAU.f_target_run + 0x1268)).     (** ra of the first jal dsl_u8 *)
Definition AU3_RET_U8B : Z := (addr! (AddrAU.f_target_run + 0x1278)).     (** ra of the second jal dsl_u8 *)
Definition AU3_RET_U8C : Z := (addr! (AddrAU.f_target_run + 0x1284)).     (** ra of the third jal dsl_u8 *)
Definition AU3_RET_U8D : Z := (addr! (AddrAU.f_target_run + 0x1290)).     (** ra of the fourth jal dsl_u8 *)
Definition AU3_RET_U8E : Z := (addr! (AddrAU.f_target_run + 0x12a0)).     (** ra of the fifth jal dsl_u8 *)
Definition AU3_MODE : Z := (addr! (AddrAU.f_target_run + 0x12bc)).        (** the mode switch (a0 = b4 mod 3) *)
Definition AU3_RET_FLAG : Z := (addr! (AddrAU.f_target_run + 0x25a8)).    (** ra of the jal dsl_flag *)
Definition AU3_RET_NEW : Z := (addr! (AddrAU.f_target_run + 0x25b4)).     (** ra of the jal new_stream *)
Definition AU3_PLAIN : Z := (addr! (AddrAU.f_target_run + 0x2634)).       (** the plain test (beqz s5) *)
Definition AU3_RET_INIT : Z := (addr! (AddrAU.f_target_run + 0x2650)).    (** ra of the jal deflateInit_ *)
Definition AU3_RET_INIT2 : Z := (addr! (AddrAU.f_target_run + 0x287c)).   (** ra of the jal deflateInit2_ *)
Definition AU3_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x28a8)).    (** ra of the jal dsl_note *)
Definition AU3_RET_MSG : Z := (addr! (AddrAU.f_target_run + 0x28b8)).     (** ra of the jal note_msg *)
Definition AU3_RET_HPUT : Z := (addr! (AddrAU.f_target_run + 0x28d4)).    (** ra of the jal dsl_hput *)
Definition AU3_BACK : Z := (addr! (AddrAU.f_target_run + 0x28d8)).        (** the reloads before the tail *)
Definition AU3_ACCT0 : Z := (addr! (AddrAU.f_target_run + 0x35f0)).       (** the tail after the rc clamp *)
Definition AU3_ZVER : Z := AddrAU.d___str__43.                            (** "1.4" (ZLIB_VERSION) *)
Definition AU3_FMT : Z := AddrAU.d___str__44.                             (** "def_new lvl=%d wb=%d ml=%d st=%d plain=%d rc=%d\n" *)

Local Ltac unf := unfold AU3_ENTRY, AU3_RET_U8A, AU3_RET_U8B, AU3_RET_U8C, AU3_RET_U8D, AU3_RET_U8E, AU3_MODE, AU3_RET_FLAG,
                         AU3_RET_NEW, AU3_PLAIN, AU3_RET_INIT, AU3_RET_INIT2, AU3_RET_NOTE, AU3_RET_MSG, AU3_RET_HPUT,
                         AU3_BACK, AU3_ACCT0, AU3_ZVER, AU3_FMT in *.

(** a bit-vector equation in one byte variable [b], by enumeration of the 256 bytes (         's AU_A14 walk) *)
Ltac byte_eq b Hb :=
  apply bv_eq;
  lazymatch goal with
  | |- ?L = ?R =>
      let f0 := eval pattern b in (Z.eqb L R) in
      lazymatch f0 with
      | ?f _ =>
          let E := fresh "EB" in
          pose proof (byte_cases f ltac:(vm_compute; reflexivity) b Hb) as E;
          cbv beta in E; apply Z.eqb_eq in E; exact E
      end
  end.

(** one footprint step, then a branch if the step left one (the side refuted by zify_cond + lia) *)
Ltac zbF := zstep; try (let B := fresh "BRK" in first [ brF_t B; try clear B | brF_f B; try clear B ]).

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variable vA : Z.

  (* ===================================================================== *)
  (** ** + 0x125c: the op index parked in the scratch word 360 ; the first operand byte *)
  (* ===================================================================== *)
  Lemma au3_s0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (S1 : Z) (w360 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2 ^ 47 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 360) [C8 w360] -> LibA.ExecF.rng RNG (S1 + 360) 8 ->
    (forall m' : mem, rw_cells psegs m' (S1 + 360) [C8 x22] -> mem_inv psegs m' ->
       munch [(S1 + 360, S1 + 368)] m m' -> wmono psegs m m' ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_U8A) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU3_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH MI C360 R360 K. unf.
    pose proof (munch_refl [(S1 + 360, S1 + 368)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd s6,360(s1) ; mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (* ===================================================================== *)
  (** ** + 0x1268 .. + 0x1290: back from dsl_u8 with b0, b1, b2 kept in s6, s3, s8 (s9 = 171) *)
  (* ===================================================================== *)
  Lemma au3_s1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (b0 : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_U8B) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz b0) x23 x24 (wz 171) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU3_RET_U8A) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* mv s6,a0 ; li s9,171 ; mv a0,s10 ; jal dsl_u8 *)
    zbF. zbF. zbF. zbF. exact K.
  Qed.

  Lemma au3_s2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (b1 : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_U8C) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz b1) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b1) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU3_RET_U8B) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* mv s3,a0 ; mv a0,s10 ; jal dsl_u8 *)
    zbF. zbF. zbF. exact K.
  Qed.

  Lemma au3_s3 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (b2 : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_U8D) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz b2) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b2) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU3_RET_U8C) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* mv s8,a0 ; mv a0,s10 ; jal dsl_u8 *)
    zbF. zbF. zbF. exact K.
  Qed.

  (* ===================================================================== *)
  (** ** + 0x1290: back from dsl_u8 with b3: s4 = b3 & 7 (= bs) ; s2 = bs + 8 ; the fifth byte *)
  (* ===================================================================== *)
  Lemma au3_s4 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (b3 : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= b3 < 256 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_U8E) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
                              (wz (8 + b3 mod 8)) x19 (wz (b3 mod 8)) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b3) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU3_RET_U8D) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros B3 K. unf.
    (* and s4,a0,7 ; add s2,s4,8 *)
    zstep. zstep.
    assert (KK : forall w18 w20 : word, w20 = wz (b3 mod 8) -> w18 = wz (8 + b3 mod 8) ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b3) x11 x12 x13 x14 x15 x16 x17
                                w18 x19 w20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x1298))) fc None m (seg_rom psegs))).
    { intros w18 w20 -> ->. (* mv a0,s10 ; jal dsl_u8 *) zstep. zstep. exact K. }
    eapply KK; clear KK K; byte_eq b3 B3.
  Qed.

  (* ===================================================================== *)
  (** ** + 0x12a0: back from dsl_u8 with b4: a0 = b4 mod 3 (the 171 multiply) *)
  (* ===================================================================== *)
  Lemma au3_s5 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (b4 : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= b4 < 256 ->
    (forall z11 z12 : word,
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (b4 mod 3)) z11 z12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 (wz 171) x26 x27 x28 x29 x30 x31)
                            F (wz AU3_MODE) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b4) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz 171) x26 x27 x28 x29 x30 x31)
                         F (wz AU3_RET_U8E) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros B4 K. unf.
    (* zext.b a1,a0 ; mul a1,a1,s9 ; srl a1,a1,9 ; sll a2,a1,1 ; subw a0,a0,a1 ; subw a0,a0,a2 ; zext.b a0,a0 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    assert (KK : forall w10 z11 z12 : word, w10 = wz (b4 mod 3) ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 z11 z12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 (wz 171) x26 x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x12bc))) fc None m (seg_rom psegs))).
    { intros w10 z11 z12 ->. apply K. }
    eapply KK; clear KK K; byte_eq b4 B4.
  Qed.

  (* ===================================================================== *)
  (** ** + 0x12bc: the mode switch -> s2 = the window bits ; + 0x25a0 dsl_flag *)
  (* ===================================================================== *)
  Lemma au3_mode : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (bs md : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= bs < 8 -> 0 <= md < 3 ->
    (forall z11 z12 : word,
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) z11 z12 x13 x14 x15 x16 x17
                                 (wz (ZArmsGen.wb_of (8 + bs) (Z.to_N md))) x19 (wz bs) x21 x22 x23 x24 x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_flag) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz md) x11 x12 x13 x14 x15 x16 x17
                              (wz (8 + bs)) x19 (wz bs) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU3_MODE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros B8 M3 K. unf.
    assert (BB : 0 <= bs < 256) by lia.
    (* + 0x25a0: mv a0,s10 ; jal dsl_flag, from any s2 = the window bits *)
    assert (KK : forall (w18 w10 z11 z12 : word), w18 = wz (ZArmsGen.wb_of (8 + bs) (Z.to_N md)) ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 z11 z12 x13 x14 x15 x16 x17
                                w18 x19 (wz bs) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x25a0))) fc None m (seg_rom psegs))).
    { intros w18 w10 z11 z12 ->. zstep. zstep. apply K. }
    clear K.
    assert (MD : md = 0 \/ md = 1 \/ md = 2) by lia.
    destruct MD as [->|[->| ->]].
    - (* mode 0: bnez a0 (not taken) ; j + 0x25a0 *)
      zbF. zbF.
      eapply KK. cbn [ZArmsGen.wb_of Z.to_N N.eqb]. reflexivity.
    - (* mode 1: bnez (taken) ; li a1,1 ; beq (taken) ; neg s2,s2 ; j + 0x25a0 *)
      zbF. zbF. zbF. zbF. zbF.
      eapply KK. cbn [ZArmsGen.wb_of Z.to_N N.eqb]. byte_eq bs BB.
    - (* mode 2: bnez (taken) ; li a1,1 ; beq (not taken) ; j + 0x259c ; add s2,s4,24 *)
      zbF. zbF. zbF. zbF. zbF.
      eapply KK. cbn [ZArmsGen.wb_of Z.to_N N.eqb]. byte_eq bs BB.
  Qed.

  (* ===================================================================== *)
  (** ** + 0x25a8: back from dsl_flag: s5 = plain ; new_stream *)
  (* ===================================================================== *)
  Lemma au3_flag : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (fl : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_NEW) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz fl) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_new_stream) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz fl) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU3_RET_FLAG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* mv s5,a0 ; mv a0,s10 ; jal new_stream *)
    zbF. zbF. zbF. exact K.
  Qed.

  (* ===================================================================== *)
  (** ** + 0x28d8: the back: s5 from slot 368, s8 = 1, s6 from the scratch word 360 ; j + 0x35f0 *)
  (* ===================================================================== *)
  Lemma au3_back : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (S1 : Z) (w368 w360 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2 ^ 47 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 368) [C8 w368] -> LibA.ExecF.rng RNG (S1 + 368) 8 ->
    rw_cells psegs m (S1 + 360) [C8 w360] -> LibA.ExecF.rng RNG (S1 + 360) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 w368 w360 x23 (wz 1) x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU3_ACCT0) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU3_BACK) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH MI C368 R368 C360 R360 K. unf.
    (* ld s5,368(s1) ; li s8,1 ; ld s6,360(s1) ; j + 0x35f0 *)
    zbF. zbF. zbF. zbF. exact K.
  Qed.

  (* ===================================================================== *)
  (** ** + 0x25b4: back from new_stream *)
  (* ===================================================================== *)
  (** the arena refused (a0 = 0): beqz a0 -> + 0x265c li s4,2 ; j + 0x28d8 *)
  Lemma au3_null : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz 2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU3_BACK) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU3_RET_NEW) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* beqz a0 (taken) ; li s4,2 ; j + 0x28d8 *)
    zbF. zbF. zbF. exact K.
  Qed.

  (** granted (a0 = s <> 0): s4 = s ; the level, memLevel and strategy from b0, b1, b2 ; the plain test *)
  Lemma au3_par : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (sv b0 b1 b2 : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x23 x26 x27 x28 x29 x30 x31 : word),
    0 < sv < 2 ^ 64 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    (forall z10 z11 z12 z13 z14 : word,
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 z11 z12 z13 z14 x15 x16 x17
                                 x18 (wz (b1 mod 11)) (wz sv) x21 (wz (b0 mod 12 - 2)) x23 (wz (b2 mod 6)) (wz 171) x26
                                 x27 x28 x29 x30 x31)
                            F (wz AU3_PLAIN) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz sv) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz b1) x20 x21 (wz b0) x23 (wz b2) (wz 171) x26 x27 x28 x29 x30 x31)
                         F (wz AU3_RET_NEW) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SV B0 B1 B2 K. unf.
    (* beqz a0 (not taken) ; mv s4,a0 *)
    zbF. zbF.
    (* the arithmetic, + 0x25bc .. + 0x2630 (30 instructions; two sentences for     ) *)
    do 15 zstep.
    do 15 zstep.
    assert (KK : forall (w19 w22 w24 z10 z11 z12 z13 z14 : word),
              w22 = wz (b0 mod 12 - 2) -> w19 = wz (b1 mod 11) -> w24 = wz (b2 mod 6) ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 z11 z12 z13 z14 x15 x16 x17
                                x18 w19 (wz sv) x21 w22 x23 w24 (wz 171) x26 x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x2634))) fc None m (seg_rom psegs))).
    { intros w19 w22 w24 z10 z11 z12 z13 z14 -> -> ->. apply K. }
    eapply KK; clear KK K; [byte_eq b0 B0| byte_eq b1 B1| byte_eq b2 B2].
  Qed.

  (* ===================================================================== *)
  (** ** + 0x2634: the plain test ; the init call *)
  (* ===================================================================== *)
  (** plain (s5 <> 0): deflateInit_(s, level, "1.4", 112), a pure tail call into deflateInit2_'s entry *)
  Lemma au3_i1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (fl sv : Z) (lv : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < fl < 2 ^ 64 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_INIT) x2 x3 x4 x5 x6 x7 x8 x9 (wz sv) lv (wz 8) (wz 15) (wz 8) (wz 0)
                              (wz AU3_ZVER) (wz 112) x18 x19 (wz sv) (wz fl) lv x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_deflateInit2_) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz sv) (wz fl) lv x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU3_PLAIN) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros FL K. unf.
    (* beqz s5 (not taken) *)
    zbF.
    (* + 0x2640 li a3,112 ; mv a0,s4 ; mv a1,s6 ; jal deflateInit_ ; deflateInit_: mv a7,a3 ; mv a6,a2 ; li a2,8 ;
       li a3,15 ; li a4,8 ; li a5,0 ; j deflateInit2_, from any a2 = "1.4" *)
    assert (KK : forall (w10 w12 : word), w12 = wz AddrAU.d___str__43 ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 x11 w12 x13 x14 x15 x16 x17
                                x18 x19 (wz sv) (wz fl) lv x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x2640))) fc None m (seg_rom psegs))).
    { intros w10 w12 ->. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. exact K. }
    (* auipc a0 ; add a2,a0,172 *)
    zbF. zbF. eapply KK. apply bv_eq; vm_compute; reflexivity.
  Qed.

  (** not plain (s5 = 0): + 0x2854 deflateInit2_(s, level, 8, wb, ml, st, "1.4", 112) *)
  Lemma au3_i2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (sv : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_INIT2) x2 x3 x4 x5 x6 x7 x8 x9 (wz sv) x22 (wz 8) x18 x19 x24
                              (wz AU3_ZVER) (wz 112) x18 x19 (wz sv) (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_deflateInit2_) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz sv) (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU3_PLAIN) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* beqz s5 (taken: + 0x2854) *)
    zbF.
    (* + 0x2858 li a2,8 ; add a6,a0,-368 ; li a7,112 ; mv a0,s4 ; mv a1,s6 ; mv a3,s2 ; mv a4,s3 ; mv a5,s8 ;
       jal deflateInit2_, from any a6 = "1.4" (auipc a0 first) *)
    assert (KK : forall (w10 w16 : word), w16 = wz AddrAU.d___str__43 ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 x11 (wz 8) x13 x14 x15 w16 x17
                                x18 x19 (wz sv) (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x2860))) fc None m (seg_rom psegs))).
    { intros w10 w16 ->. zbF. zbF. zbF. zbF. zbF. zbF. zbF. exact K. }
    (* auipc a0 ; li a2,8 ; add a6,a0,-368 *)
    zbF. zbF. zbF. eapply KK. apply bv_eq; vm_compute; reflexivity.
  Qed.

  (* ===================================================================== *)
  (** ** back from the init: s9 = rc ; the note's arguments ; jal dsl_note *)
  (* ===================================================================== *)
  (** + 0x2650 (plain): mv s9,a0 ; li s2,15 ; j + 0x2880 ; the arguments *)
  Lemma au3_n1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz AU3_FMT) x22 (wz 15) x19 x24
                              x21 x10 (wz 15) x19 x20 x21 x22 x23 x24 x10 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU3_RET_INIT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* mv s9,a0 ; li s2,15 ; j + 0x2880 *)
    zbF. zbF. zbF.
    (* + 0x2888 mv a0,s10 ; mv a2,s6 ; mv a3,s2 ; mv a4,s3 ; mv a5,s8 ; mv a6,s5 ; mv a7,s9 ; jal dsl_note, from any
       a1 = the format *)
    assert (KK : forall (w10 w11 : word), w11 = wz AddrAU.d___str__44 ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 w11 x12 x13 x14 x15 x16 x17
                                (wz 15) x19 x20 x21 x22 x23 x24 x10 (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x2888))) fc None m (seg_rom psegs))).
    { intros w10 w11 ->. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. exact K. }
    (* auipc a0 ; add a1,a0,-380 *)
    zbF. zbF. eapply KK. apply bv_eq; vm_compute; reflexivity.
  Qed.

  (** + 0x287c (not plain): mv s9,a0 ; the arguments *)
  Lemma au3_n2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz AU3_FMT) x22 x18 x19 x24
                              x21 x10 x18 x19 x20 x21 x22 x23 x24 x10 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU3_RET_INIT2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* mv s9,a0 *)
    zbF.
    assert (KK : forall (w10 w11 : word), w11 = wz AddrAU.d___str__44 ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 w11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x10 (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x2888))) fc None m (seg_rom psegs))).
    { intros w10 w11 ->. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. exact K. }
    (* auipc a0 ; add a1,a0,-380 *)
    zbF. zbF. eapply KK. apply bv_eq; vm_compute; reflexivity.
  Qed.

  (* ===================================================================== *)
  (** ** + 0x28a8: back from the note: the rc test *)
  (* ===================================================================== *)
  (** rc = 0: + 0x28c0 dsl_hput(V, 3, s, wb + 64) *)
  Lemma au3_ok : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (wb : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= wb < 2^31 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 3) x20 (wz (wb + 64)) x14 x15 x16 x17
                              (wz wb) x19 x20 x21 x22 x23 x24 (wz 0) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_hput) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz wb) x19 x20 x21 x22 x23 x24 (wz 0) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU3_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros WB K. unf.
    (* beqz s9 (taken: + 0x28c0) *)
    zbF.
    (* + 0x28c4 li a1,3 ; mv a0,s10 ; mv a2,s4 ; jal dsl_hput, from any a3 = wb + 64 *)
    assert (KK : forall (w13 : word), w13 = wz (wb + 64) ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 w13 x14 x15 x16 x17
                                (wz wb) x19 x20 x21 x22 x23 x24 (wz 0) (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x28c4))) fc None m (seg_rom psegs))).
    { intros w13 ->. zbF. zbF. zbF. zbF. exact K. }
    (* add a3,s2,64 *)
    zbF. eapply KK. apply Z_to_bv_eqm. rewrite ?unsigned_lit_wrap, ?Z_to_bv_unsigned.
    unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
  Qed.

  (** rc <> 0: note_msg(V, s) *)
  Lemma au3_err : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (rcz : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 -> rcz <> 0 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU3_RET_MSG) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x20 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz rcz) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_note_msg) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz rcz) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU3_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RCR RN K. unf.
    (* beqz s9 (not taken) *)
    zstep.
    brF_f_by B0 ltac:(clear - B0 RCR RN; Z.div_mod_to_equations; lia). try clear B0.
    (* mv a0,s10 ; mv a1,s4 ; jal note_msg *)
    zbF. zbF. zbF. exact K.
  Qed.

  (* ===================================================================== *)
  (** ** back from note_msg / dsl_hput: s4 = the rc flag ; j + 0x28d8 (the back) *)
  (* ===================================================================== *)
  Lemma au3_msgback : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz 1) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU3_BACK) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU3_RET_MSG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* li s4,1 ; j + 0x28d8 *)
    zbF. zbF. exact K.
  Qed.

  Lemma au3_putback : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU3_BACK) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU3_RET_HPUT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* li s4,0 (falls into + 0x28d8) *)
    zbF. exact K.
  Qed.
End Seg.


(* ======================================================================================= *)
(* PART 2: the head and the model                                                          *)
(* ======================================================================================= *)
(*                     (                    ): PART 2 (the head, machine side, and the model) of the row
   text                    After the park (AU_A03_walk.au3_s0): the five dsl_u8 reads by the placed AU site proof in
   continuation form (AU_A05_lib.u8_contA,          ), the mode switch, the flag by the placed AU site proof
   (dsl_flag_specA_r2_proof), to new_stream's entry. The pattern: AU_A05_lib.au5_reads (arm 5's seven reads). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2 dsl_flag_specA_r2 dsl_flag_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A05_lib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* mem, wz: part 1's *)

Local Notation vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc.
Local Notation VAT := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT.
Local Notation VSIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE.
Local Notation mv_prog := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog.
Local Notation mv_prog_len := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len.
Local Notation set_pc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc.
Local Notation flag_val := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_val.
Local Notation flag_vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_vmc.
Local Notation flag_ok := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_ok.
Local Notation shbase_ok := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok.
Local Notation shz0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0.
Local Notation shz := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz.
Local Notation shadow_of := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of.
Local Notation nshz := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz.
Local Notation amem_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF.

Module L5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A05_lib.

Section Head3.
  Context {rc : runConstT}.

  #[local] Ltac rpc X := rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even X) by (unfold X; cbn; lia).

  (** the five reads: from the first dsl_u8's entry (after the park; ra +0x1268) to the mode switch at +0x12bc, the
      bytes b0 b1 b2 in s6 s3 s8, bs = b3 mod 8 in s4, 8 + bs in s2, s9 = 171, a0 = b4 mod 3; V's cursor advanced five times *)
  Lemma au3_reads : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp vA prog plen : Z) (c : vmc) (P : list byte) (m : mem)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    mv_prog c = prog -> mv_prog_len c = plen ->
    VAT psegs m vA c -> u8ro psegs m prog P -> Mem.mem_inv psegs m -> u8_pre vA c P -> stk psegs m lo sp ->
    lo + 16 <= sp -> ATOP <= lo -> (sp <= vA \/ vA + VSIZE <= sp - 16) -> prog + plen <= lo -> 0 < plen ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m prog plen ->
    amem_rng vA VSIZE -> amem_rng prog plen -> AddrAU.img_hi <= vA ->
    rng RNG lo (sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG prog plen -> rng RNG (shadow_of prog) (Z.of_nat (nshz prog plen)) ->
    (forall (y1 y13 y14 y15 z11 z12 : word) (m' : mem),
       munch [(vA + 16, vA + 24); (sp - 16, sp)] m m' -> wmono psegs m m' -> Mem.mem_inv psegs m' ->
       VAT psegs m' vA (L5.u5_vsA c 5) -> u8ro psegs m' prog P -> stk psegs m' lo sp -> shbase_ok psegs m' ->
       shz0 psegs m' vA VSIZE -> shz psegs m' prog plen ->
       evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR y1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (u8_val (L5.u5_vsA c 4) P mod 3)) z11 z12 y13 y14 y15 x16 x17
              (wz (8 + u8_val (L5.u5_vsA c 3) P mod 8)) (wz (u8_val (L5.u5_vsA c 1) P))
              (wz (u8_val (L5.u5_vsA c 3) P mod 8)) x21 (wz (u8_val (L5.u5_vsA c 0) P)) x23
              (wz (u8_val (L5.u5_vsA c 2) P)) (wz 171) (wz vA) x27 x28 x29 x30 x31)
         FR (wz AU3_MODE) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
      (mkR (wz AU3_RET_U8A) (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
           x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
      FR (wz AddrAU.f_dsl_u8) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros Q RNG FR fc lo sp vA prog plen c P m x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
           x24 x25 x27 x28 x29 x30 x31 Hp Hl V0 PB0 MI0 PRE0 ST0 L1 L2 VP PL P0 SHB0 SZV0 SZP0 RV RP VIM R1 R2 R3 R4 R5 R6 K.
    assert (HPk : forall k, mv_prog (L5.u5_vsA c k) = prog)
      by (intros k; destruct (L5.u5_vsA_keep c k) as (_ & _ & _ & X & _); rewrite X; exact Hp).
    assert (HLk : forall k, mv_prog_len (L5.u5_vsA c k) = plen)
      by (intros k; destruct (L5.u5_vsA_keep c k) as (_ & _ & _ & _ & X); rewrite X; exact Hl).
    pose proof (fun k => L5.u5_preA vA c P k PRE0) as PREk.
    pose proof (fun k => U_u8.u8_val_range (L5.u5_vsA c k) P) as BRk.
    (* read 0 *)
    eapply (L5.u8_contA _ RNG sp vA lo prog plen (L5.u5_vsA c 0) P m FR fc);
      [exact (HPk 0%nat)| exact (HLk 0%nat)| exact V0| exact PB0| exact MI0| exact (PREk 0%nat)| exact ST0| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB0| exact SZV0| exact SZP0| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a1 b11 b12 b13 b14 b15 m1 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1.
    change (set_pc (L5.u5_vsA c 0) (u8_pc (L5.u5_vsA c 0))) with (L5.u5_vsA c 1) in V1. rpc AU3_RET_U8A.
    eapply (au3_s1 FR fc vA).
    (* read 1 *)
    eapply (L5.u8_contA _ RNG sp vA lo prog plen (L5.u5_vsA c 1) P m1 FR fc);
      [exact (HPk 1%nat)| exact (HLk 1%nat)| exact V1| exact PB1| exact MI1| exact (PREk 1%nat)| exact ST1| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB1| exact SZV1| exact SZP1| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a2 c11 c12 c13 c14 c15 m2 MU2 WM2 MI2 V2 PB2 ST2 SHB2 SZV2 SZP2.
    change (set_pc (L5.u5_vsA c 1) (u8_pc (L5.u5_vsA c 1))) with (L5.u5_vsA c 2) in V2. rpc AU3_RET_U8B.
    eapply (au3_s2 FR fc vA).
    (* read 2 *)
    eapply (L5.u8_contA _ RNG sp vA lo prog plen (L5.u5_vsA c 2) P m2 FR fc);
      [exact (HPk 2%nat)| exact (HLk 2%nat)| exact V2| exact PB2| exact MI2| exact (PREk 2%nat)| exact ST2| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB2| exact SZV2| exact SZP2| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a3 d11 d12 d13 d14 d15 m3 MU3 WM3 MI3 V3 PB3 ST3 SHB3 SZV3 SZP3.
    change (set_pc (L5.u5_vsA c 2) (u8_pc (L5.u5_vsA c 2))) with (L5.u5_vsA c 3) in V3. rpc AU3_RET_U8C.
    eapply (au3_s3 FR fc vA).
    (* read 3 *)
    eapply (L5.u8_contA _ RNG sp vA lo prog plen (L5.u5_vsA c 3) P m3 FR fc);
      [exact (HPk 3%nat)| exact (HLk 3%nat)| exact V3| exact PB3| exact MI3| exact (PREk 3%nat)| exact ST3| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB3| exact SZV3| exact SZP3| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a4 e11 e12 e13 e14 e15 m4 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4.
    change (set_pc (L5.u5_vsA c 3) (u8_pc (L5.u5_vsA c 3))) with (L5.u5_vsA c 4) in V4. rpc AU3_RET_U8D.
    eapply (au3_s4 FR fc vA); [exact (BRk 3%nat)|].
    (* read 4 *)
    eapply (L5.u8_contA _ RNG sp vA lo prog plen (L5.u5_vsA c 4) P m4 FR fc);
      [exact (HPk 4%nat)| exact (HLk 4%nat)| exact V4| exact PB4| exact MI4| exact (PREk 4%nat)| exact ST4| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB4| exact SZV4| exact SZP4| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a5 f11 f12 f13 f14 f15 m5 MU5 WM5 MI5 V5 PB5 ST5 SHB5 SZV5 SZP5.
    change (set_pc (L5.u5_vsA c 4) (u8_pc (L5.u5_vsA c 4))) with (L5.u5_vsA c 5) in V5. rpc AU3_RET_U8E.
    eapply (au3_s5 FR fc); [exact (BRk 4%nat)|].   (* au3_s5 does not use the section variable vA *)
    intros z11 z12.
    assert (MU : munch [(vA + 16, vA + 24); (sp - 16, sp)] m m5).
    { eapply munch_trans; [| exact MU5]. eapply munch_trans; [| exact MU4]. eapply munch_trans; [| exact MU3].
      eapply munch_trans; [| exact MU2]. exact MU1. }
    assert (WM : wmono psegs m m5).
    { eapply wmono_trans; [| exact WM5]. eapply wmono_trans; [| exact WM4]. eapply wmono_trans; [| exact WM3].
      eapply wmono_trans; [| exact WM2]. exact WM1. }
    exact (K a5 f13 f14 f15 z11 z12 m5 MU WM MI5 V5 PB5 ST5 SHB5 SZV5 SZP5).
  Qed.
End Head3.

(** the window bits the head leaves in s2: the model's ZArmsGen.wb_of over the fourth and fifth bytes *)
Definition wb3A (c : vmc) (P : list byte) : Z :=
  ZArmsGen.wb_of (8 + u8_val (L5.u5_vsA c 3) P mod 8) (Z.to_N (u8_val (L5.u5_vsA c 4) P mod 3)).

Lemma wb3A_range : forall c P, -15 <= wb3A c P <= 31.
Proof.
  intros c P. unfold wb3A.
  pose proof (U_u8.u8_val_range (L5.u5_vsA c 3) P). pose proof (U_u8.u8_val_range (L5.u5_vsA c 4) P).
  pose proof (Z.mod_pos_bound (u8_val (L5.u5_vsA c 3) P) 8 ltac:(lia)) as M8.
  pose proof (Z.mod_pos_bound (u8_val (L5.u5_vsA c 4) P) 3 ltac:(lia)) as M3.
  assert (MD : u8_val (L5.u5_vsA c 4) P mod 3 = 0 \/ u8_val (L5.u5_vsA c 4) P mod 3 = 1 \/ u8_val (L5.u5_vsA c 4) P mod 3 = 2)
    by lia.
  unfold ZArmsGen.wb_of. destruct MD as [E|[E|E]]; rewrite E; cbn [Z.to_N N.eqb Pos.eqb]; lia.
Qed.

(** the flag's premise after the five reads: set_pc keeps V's bit fields (AU_A14's flag_ok_v2, n reads) *)
Lemma flag_ok_u5 : forall c k, flag_ok c -> flag_ok (L5.u5_vsA c k).
Proof. intros c k H. induction k as [|k IH]; [exact H| cbn [L5.u5_vsA]; unfold set_pc; exact IH]. Qed.

Section HeadF.
  Context {rc : runConstT}.
  Hypothesis dsl_flag_specA_r2 : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_specA_r2_stmt rc.

  (** THE HEAD (machine): from the first dsl_u8's entry (after the park at the arm's entry, au3_s0) to new_stream's entry:
      five dsl_u8 (the placed AU site, AU_A05_lib.u8_contA), the mode switch, dsl_flag (the AU site), au3_flag; the AU twin
      of          's au14_head with arm 3's five bytes *)
  Lemma au3_head : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32)
      (SP vA lo : Z) (c : vmc) (P : list byte) (m : mem)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA c -> u8ro psegs m (mv_prog c) P -> Mem.mem_inv psegs m -> u8_pre vA c P -> flag_ok c ->
    stk psegs m lo SP -> lo + 64 <= SP -> ATOP <= lo -> (SP <= vA \/ vA + VSIZE <= SP - 64) ->
    mv_prog c + mv_prog_len c <= lo -> 0 < mv_prog_len c ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m (mv_prog c) (mv_prog_len c) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog c) (mv_prog_len c) -> AddrAU.img_hi <= vA ->
    rng RNG lo (SP - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG vA VSIZE ->
    rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) -> rng RNG (mv_prog c) (mv_prog_len c) ->
    rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))) ->
    (forall (m' : mem) (z5 z11 z12 z13 z14 z15 z16 z17 : word),
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584); (SP - 64, SP)] m m' -> wmono psegs m m' -> Mem.mem_inv psegs m' ->
       VAT psegs m' vA (flag_vmc (L5.u5_vsA c 5) P) -> u8ro psegs m' (mv_prog c) P -> stk psegs m' lo SP ->
       shbase_ok psegs m' -> shz0 psegs m' vA VSIZE -> shz psegs m' (mv_prog c) (mv_prog_len c) ->
       evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR (wz AU3_RET_NEW) (wz SP) x3 x4 z5 x6 x7 x8 x9 (wz vA) z11 z12 z13 z14 z15 z16 z17
              (wz (wb3A c P)) (wz (u8_val (L5.u5_vsA c 1) P)) (wz (u8_val (L5.u5_vsA c 3) P mod 8))
              (wz (flag_val (L5.u5_vsA c 5) P)) (wz (u8_val (L5.u5_vsA c 0) P)) x23
              (wz (u8_val (L5.u5_vsA c 2) P)) (wz 171) (wz vA) x27 x28 x29 x30 x31)
         FR (wz AddrAU.f_new_stream) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
      (mkR (wz AU3_RET_U8A) (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
           x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
      FR (wz AddrAU.f_dsl_u8) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros Q RNG FR fc SP vA lo c P m x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
           x27 x28 x29 x30 x31 V PB MI PRE FOK ST LO64 ATL SEP PLO PLEN SHB SZV SZP AMV AMP IHV RST RIM RV RVS RP RPS K.
    destruct (L5.u5_vsA_keep c 5) as (_ & _ & _ & HP5 & HL5).
    (* ---- the five reads ---- *)
    eapply (au3_reads _ RNG FR fc lo SP vA (mv_prog c) (mv_prog_len c) c P m);
      [ reflexivity | reflexivity | exact V | exact PB | exact MI | exact PRE | exact ST | lia | exact ATL | lia
      | exact PLO | exact PLEN | exact SHB | exact SZV | exact SZP | exact AMV | exact AMP | exact IHV
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RST| lia| lia]
      | exact RIM | exact RV | exact RVS | exact RP | exact RPS | ].
    intros y1 y13 y14 y15 z11 z12 m5 MU5 WM5 MI5 V5 PB5 ST5 SHB5 SZV5 SZP5.
    (* ---- the mode switch -> s2 = the window bits ; jal dsl_flag ---- *)
    pose proof (U_u8.u8_val_range (L5.u5_vsA c 3) P) as B3. pose proof (U_u8.u8_val_range (L5.u5_vsA c 4) P) as B4.
    eapply (au3_mode FR fc vA _ RNG m5 (u8_val (L5.u5_vsA c 3) P mod 8) (u8_val (L5.u5_vsA c 4) P mod 3));
      [ pose proof (Z.mod_pos_bound (u8_val (L5.u5_vsA c 3) P) 8 ltac:(lia)); lia
      | pose proof (Z.mod_pos_bound (u8_val (L5.u5_vsA c 4) P) 3 ltac:(lia)); lia |].
    intros w11 w12.
    (* ---- dsl_flag (the AU site) ---- *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (dsl_flag_specA_r2 RNG SP vA (L5.u5_vsA c 5) P lo m5 FR fc);
        first [ exact V5 | rewrite HP5; exact PB5 | exact MI5 | exact (L5.u5_preA vA c P 5 PRE) | exact (flag_ok_u5 c 5 FOK)
              | exact ST5 | exact LO64 | exact ATL | exact SEP | rewrite HP5, HL5; exact PLO | rewrite HL5; exact PLEN
              | exact SHB5 | exact SZV5 | rewrite HP5, HL5; exact SZP5 | exact AMV | rewrite HP5, HL5; exact AMP | exact IHV
              | exact RST | exact RIM | exact RV | exact RVS | rewrite HP5, HL5; exact RP | rewrite HP5, HL5; exact RPS ]. }
    intros ms6 PO6.
    destruct PO6 as (x1' & z5' & z11' & z12' & z13' & z14' & z15' & z16' & z17' & m6 & -> & MU6 & WM6 & MI6 & V6 & PB6 & ST6
                     & SHB6 & SZV6 & SZP6).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU3_RET_FLAG)) with (wz AU3_RET_FLAG)
      by (apply bv_eq; vm_compute; reflexivity).
    (* ---- s5 = plain ; jal new_stream ---- *)
    eapply (au3_flag FR fc vA _ RNG m6 (flag_val (L5.u5_vsA c 5) P)).
    rewrite HP5 in PB6. rewrite HP5, HL5 in SZP6.
    assert (S1 : sub_fp [(vA + 16, vA + 24); (SP - 16, SP)] [(vA + 16, vA + 24); (vA + 576, vA + 584); (SP - 64, SP)]).
    { intros x Hx. cbn in Hx |- *. lia. }
    eapply (K m6 z5' z11' z12' z13' z14' z15' z16' z17').
    - eapply munch_trans; [eapply munch_weaken; [exact S1| exact MU5]| exact MU6].
    - eapply wmono_trans; [exact WM5| exact WM6].
    - exact MI6.
    - exact V6.
    - exact PB6.
    - exact ST6.
    - exact SHB6.
    - exact SZV6.
    - exact SZP6.
  Qed.
End HeadF.

(* ===================================================================== *)
(** ** the model side of the head: the five choice bytes (         's AU_A14 choices2_simA with arm 3's five choices, over
    AU_A05_lib's u5_dsA / u5_vsA / u5_simA) and the model of arm 3 from new_stream on *)
(* ===================================================================== *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS A_hsiteA ArmKit25A.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.

#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr
                             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation choiceDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA.

(** one choice at the k-th read state is the k-th byte mod n, and the next read state *)
Lemma choice_dsA : forall (d : DS) k (n : N), (n =? 0)%N = false ->
  choiceDA n (L5.u5_dsA d k) = ((Z.to_N (fst (A_hsiteS.u8DA (L5.u5_dsA d k))) mod n)%N, L5.u5_dsA d (S k)).
Proof.
  intros d k n Hn. rewrite L5.u5_dsA_S. unfold A_hsiteA.choiceDA.
  destruct (A_hsiteS.u8DA (L5.u5_dsA d k)) as [b d1]. cbn [fst snd]. try rewrite Hn. reflexivity.
Qed.

(** the five choices of op_def_new (level 12, memLevel 11, strategy 6, base 8, wrap 3) as the five bytes the head reads *)
Lemma choices5_simA : forall (hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc),
  VmRepA.vm_rel hp PAY CFG d c -> VmRepA.vm_wf d ->
  let P := Stdio.to_bytes (DState.d_prog d) in
  snd (choiceDA 3 (snd (choiceDA 8 (snd (choiceDA 6 (snd (choiceDA 11 (snd (choiceDA 12 d))))))))) = L5.u5_dsA d 5
  /\ fst (choiceDA 12 d) = (Z.to_N (u8_val (L5.u5_vsA c 0) P) mod 12)%N
  /\ fst (choiceDA 11 (snd (choiceDA 12 d))) = (Z.to_N (u8_val (L5.u5_vsA c 1) P) mod 11)%N
  /\ fst (choiceDA 6 (snd (choiceDA 11 (snd (choiceDA 12 d))))) = (Z.to_N (u8_val (L5.u5_vsA c 2) P) mod 6)%N
  /\ fst (choiceDA 8 (snd (choiceDA 6 (snd (choiceDA 11 (snd (choiceDA 12 d))))))) = (Z.to_N (u8_val (L5.u5_vsA c 3) P) mod 8)%N
  /\ fst (choiceDA 3 (snd (choiceDA 8 (snd (choiceDA 6 (snd (choiceDA 11 (snd (choiceDA 12 d)))))))))
       = (Z.to_N (u8_val (L5.u5_vsA c 4) P) mod 3)%N.
Proof.
  intros hp PAY CFG d c R W P.
  assert (S : forall n, fst (A_hsiteS.u8DA (L5.u5_dsA d n)) = u8_val (L5.u5_vsA c n) P)
    by (intros n; destruct (L5.u5_simA hp PAY CFG d c n R W) as (_ & _ & _ & _ & _ & X); exact X).
  (* rewrites only: the kernel must not convert nested u8DA terms (AU_A05_lib's note) *)
  rewrite (choice_dsA d 0 12 eq_refl : choiceDA 12 d = _). cbn [fst snd].
  rewrite (choice_dsA d 1 11 eq_refl). cbn [fst snd].
  rewrite (choice_dsA d 2 6 eq_refl). cbn [fst snd].
  rewrite (choice_dsA d 3 8 eq_refl). cbn [fst snd].
  rewrite (choice_dsA d 4 3 eq_refl). cbn [fst snd].
  rewrite !S. repeat split.
Qed.

(** the note's line (dsl.c "def_new lvl=%d wb=%d ml=%d st=%d plain=%d rc=%d\n"):          's A3_tlA (6d37d686) l.95
    dnew_line, word for word (RULING    ; the ASan row's definition, image-free) *)
Definition dnew_line (lv wb ml st pl rc : Z) : list Z :=
  DslBytes.s "def_new lvl="%string ++ sdecZ lv ++ DslBytes.s " wb="%string ++ sdecZ wb ++ DslBytes.s " ml="%string
  ++ sdecZ ml ++ DslBytes.s " st="%string ++ sdecZ st ++ DslBytes.s " plain="%string ++ sdecZ pl
  ++ DslBytes.s " rc="%string ++ sdecZ rc ++ DslZlib.nl.

Section ModelA3.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Open Scope dmd_scope.
  #[local] Abbreviation MDA := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlib.zt DslZlib.zobj).

  (** op_def_new from its library call on (         's A3_tlA l.134 dnew_kA at the ASan allocator, the kill function
      written out as          's AU_A14 n14_create_kA does) *)
  Definition dnew_kA (plain : bool) (lv ml st wb0 : Z) : MDA Z :=
    let wb := if plain then 15 else wb0 in
    r <- ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD req_fa G0
           (fun hk => if plain
                      then Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) lv Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL
                             Z_DEFAULT_STRATEGY
                      else Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) lv Z_DEFLATED wb ml st) ;;
    let '(os, zr) := r in
    znote (ptr:=AsanCtrl.aptr) ModelA.psa_so ModelA.set_so_psa (dnew_line lv wb ml st (if plain then 1 else 0) (zr_rc zr)) ;;;
    match os with
    | Some ds =>
        if zr_rc zr =? Z_OK
        then (_ <- DslPrimD.dsl_hput DslZlib.Lz (z_killD (ZArmsD.zkillD_def (ModelA.amallocD RESV) ModelA.afreeD)
                                                          (ZArmsD.zkillD_inf (ModelA.amallocD RESV) ModelA.afreeD))
                     K_DEF (Some (ZO_def (zr_strm zr) ds)) (wb + WB_BIAS) ;;
              DslPrimD.ret DSL_OK)
        else (ZArmsGen.note_msg (ptr:=AsanCtrl.aptr) ModelA.psa_so ModelA.set_so_psa (zr_strm zr) ;;; DslPrimD.ret DSL_LIBERR)
    | None => ZArmsGen.note_msg (ptr:=AsanCtrl.aptr) ModelA.psa_so ModelA.set_so_psa (zr_strm zr) ;;; DslPrimD.ret DSL_LIBERR
    end.

  Lemma op_def_new3_unfoldA : ZArmsGen.op_def_new (ModelA.amallocD RESV) ModelA.afreeD ModelA.psa_so ModelA.set_so_psa =
    (lv <- DslPrimD.dsl_choice 12 ;; mlc <- DslPrimD.dsl_choice 11 ;; stc <- DslPrimD.dsl_choice 6 ;;
     bs <- DslPrimD.dsl_choice 8 ;; wrap <- DslPrimD.dsl_choice 3 ;;
     plain <- DslPrimD.dsl_flag ;;
     ok <- DslPrimD.dsl_zalloc (ModelA.amallocD RESV) DslZlib.Lz SIZEOF_z_stream ;;
     if negb ok then DslPrimD.ret DSL_SKIP
     else dnew_kA plain (-2 + Z.of_N lv) (Z.of_N mlc) (Z.of_N stc) (ZArmsGen.wb_of (8 + Z.of_N bs) wrap)).
  Proof. reflexivity. Qed.
End ModelA3.


(* ======================================================================================= *)
(* PART 3: helpers, the tail, the core, the row theorem                                    *)
(* ======================================================================================= *)
(*                     (                    ; the tail au3_tailA by the helper          ,                               ):
   Section DefNewCoreA =          's AU_A14_proof Section InfNewCoreA (l.942-1058) word for word but the four changes
               approved at           (   ): (1) D2W in place of IW1 / IW2, (2) SREP_D in place of SRINF, (3) NSITE_Qd at
   librepQdA (         's A3_tlA l.207, with librepQdA_frameA / librepQdA_vmA) in place of NSITE_Q at librepQA, (4) ERRMSGS
   (ErrMsgsA.errmsgs_lawA glob_shzA). Helpers     from AU_A14_proof l.719-738 / l.772-940 (suffix 14 -> 3), AU_A05_proof
   l.88 (arg_i_wz) and A3_tlA l.100-114 (dnew_line's length and bytes). The ends close by the placed
   Sites/acct_post_r2_proof.acct_post_generic_r2A (         's AU_A05 frame: the arm parks s6 in the scratch word 360).
   Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateCarDef Deflate ZApiMisc.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ArmKit25A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA ArmReadA A_zallocA A_hputLS A_notemsgS ArmTopKitA A_ksiteA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zleafA A_pendCloseA ArmKitM1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarReq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_flag_specA_r2 dsl_flag_specA_r2_proof dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 acct_tailK_r2 acct_tailK_r2_proof AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require zalloc_siteA_r2 new_stream_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A03.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require P_fr_core P_aflag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres ShadowKitA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt A_i2wStmt A_i1wStmt A_ir2Stmt A_i2Stmt ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShzHeapA.
(*          (AU_A03): the deflate call and its representation, the msg texts, the park's cell kit, the generic accounting *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ErrMsgsA A_errmsgbA A_hnslotA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_post_r2 acct_post_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A05_lib AU_A21_libF.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST of the vocabulary *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_cstrWA.   (* the core's park: the scratch cell as its word *)

(* DS: part 2's
 *)
Module HN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.
Module LF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.
Module L5T := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A05_lib.
Module AP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.
Module APP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2_proof.

(** a numeric note argument in its register (         's AU_A05_proof l.88 arg_i_wz,     restated) *)
Lemma arg_i_wz3 : forall v, -2^31 <= v < 2^31 ->
  note_siteA_r2.arg_staticA (wz v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i v).
Proof.
  intros v H. cbn [note_siteA_r2.arg_staticA]. split; [exact H|]. rewrite Z_to_bv_unsigned.
  assert (E : bv_wrap 64 v = v mod 2^64) by reflexivity. rewrite E.
  assert (E2 : v mod 2^64 = v + (- (2^32 * (v / 2^64))) * 2^32).
  { rewrite (Z.mod_eq v (2^64)) by lia. change (2^64) with (2^32 * 2^32) at 1. ring. }
  rewrite E2, Z.mod_add by lia. reflexivity.
Qed.

(** the note's six int arguments in a2 .. a7 as dsl_note reads them *)
Lemma args6_staticA : forall (a b c e f g : Z), -2^31 <= a < 2^31 -> -2^31 <= b < 2^31 -> -2^31 <= c < 2^31 ->
  -2^31 <= e < 2^31 -> -2^31 <= f < 2^31 -> -2^31 <= g < 2^31 ->
  note_siteA_r2.args_staticA ([wz a; wz b; wz c; wz e; wz f; wz g] ++ [])
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i a;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i b;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i c;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i e;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i f;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i g].
Proof.
  intros a b c e f g Ha Hb Hc He Hf Hg. cbn [note_siteA_r2.args_staticA app].
  split; [apply arg_i_wz3; exact Ha|]. split; [apply arg_i_wz3; exact Hb|]. split; [apply arg_i_wz3; exact Hc|].
  split; [apply arg_i_wz3; exact He|]. split; [apply arg_i_wz3; exact Hf|]. split; [apply arg_i_wz3; exact Hg| exact I].
Qed.
Lemma mf_zgrant3A : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; first [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(** the decimal renderings' lengths (     DU/Sp/U_fr_note l.99-111, which       does not build) *)
Lemma udigits_aux_length3 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length3 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length3 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length3 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length3 (- v)). pose proof (udecZ_length3 v). destruct (v <? 0); cbn [length]; lia. Qed.

(** the def_new line's length and bytes (         's A3_tlA l.100-114 over the lengths above) *)
Lemma dnew_line_lenA : forall lv wb ml st pl rc, 1 <= zlength (dnew_line lv wb ml st pl rc) <= 239.
Proof.
  intros lv wb ml st pl rc. unfold dnew_line, zlength, DslZlib.nl.
  pose proof (sdecZ_length3 lv) as L1. pose proof (sdecZ_length3 wb) as L2.
  pose proof (sdecZ_length3 ml) as L3. pose proof (sdecZ_length3 st) as L4.
  pose proof (sdecZ_length3 pl) as L5. pose proof (sdecZ_length3 rc) as L6.
  generalize dependent (sdecZ lv). generalize dependent (sdecZ wb). generalize dependent (sdecZ ml).
  generalize dependent (sdecZ st). generalize dependent (sdecZ pl). generalize dependent (sdecZ rc). intros.
  rewrite !length_app. cbn [Datatypes.length DslBytes.s String.length]. lia.
Qed.
Lemma dnew_line_bytesA : forall lv wb ml st pl rc, Forall (fun ch => 0 <= ch < 256) (dnew_line lv wb ml st pl rc).
Proof.
  intros lv wb ml st pl rc. unfold dnew_line, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** dsl_hput's D-state shape is an mf 0 step (11-15 A_copyTA.mf0_hput_shapeA l.134) *)
Lemma mf0_hput3 : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (A_hsiteS.u8DA dA))) dk -> d_pc dA <= d_fe dA ->
  mf 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  pose proof (prstep_mf _ _ (u8D_prstep dA) PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact M| | lia| lia].
  destruct M. rewrite E. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** an empty caller frame *)
Lemma rw_cells_nil3 : forall (m : mem) A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A H. split; [split; [cbn; first [exact I| constructor| tauto] | apply Mem.bytes_at_nil; exact H]|].
  split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

(** an 8-byte block cell as its word (11-15 A_new14TA.rw_cells_CB8_C8NA l.90) *)
Lemma rw_cells_CB8_C8_3 : forall (m : mem) A bs, rw_cells psegs m A [CB 8 bs] -> rw_cells psegs m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.le8_of_bytes. exact HL.
Qed.

Lemma nodup_app_apart3 : forall {T} (l1 l2 : list T) x y, List.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  intros T l1. induction l1 as [|h t IH]; intros l2 x y ND Hx Hy; [destruct Hx|].
  inversion ND as [|h' t' NI ND']; subst. destruct Hx as [<-|Hx].
  - intros <-. apply NI. apply in_or_app. right. exact Hy.
  - exact (IH l2 x y ND' Hx Hy).
Qed.

Section Slice3.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** a call that writes only [X] among the caller's client addresses (a block of LA, or the hooks' counters) keeps
      presFA over V's window (11-15 A_copyTA.presF_callXA l.183-273, at the r2 DUAU names) *)
  Lemma presF_callA3 : forall F RNG RNG' s s' LA LBL NL sp m m' (X : Z -> Prop),
    actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) m' ->
    ac_lo F <= sp -> sp <= ac_sp F ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) (LBa F LA LBL) sp a ->
       ~ X a -> m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (forall a, X a -> (exists b, In b LA /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a) ->
    presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG RNG' s s' LA LBL NL sp m m' X AOK HP HP' SPL SPS ZP XB a Ha HC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (XH : forall x, X x ->
                 (exists b, In b LA /\ ab3_addr b <= x < ab3_addr b + ab3_size b
                            /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b))
                 \/ (A_DSLC_LO <= x < A_DSLC_HI)).
    { intros x Xx. destruct (XB x Xx) as [(b & Hb & Hr)|Hh]; [left| right].
      - exists b. split; [exact Hb|]. split; [exact Hr|].
        exact (proj1 (A_minvA.blkA_range AI _ _ _ F LA LBL m b HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))).
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. unfold A_DSLC_LO, A_DSLC_HI. lia. }
    assert (XLT : forall x, X x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= x < ATOP
                                   \/ x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi).
    { intros x Xx. destruct (XH x Xx) as [(b & _ & Hr & BK)|Hd]; [left| right].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK |- *. lia.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ X (shadow_of a')).
    { intros a' Ha' Xa.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (XH _ Xa) as [(b & _ & Hr & BK)|Hd].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. unfold SHB in SR. lia. }
    assert (APX : forall b, In b (LBa F LA LBL) -> (forall b', In b' LA -> b <> to_ablock b') ->
                  forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= x
                            < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b -> ~ X x).
    { intros b Hb NE x Hx Xx.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      destruct (XH x Xx) as [(b' & Hb' & Hr' & _)|Hd]; [| unfold A_DSLC_LO, A_DSLC_HI in Hd; lia].
      assert (IN' : In (to_ablock b') (LBa F LA LBL))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact Hb').
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP Hb IN'
                    (NE b' Hb')) as DJ.
      destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia. }
    unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
    - apply ZP; [exact Ha| left; lia|]. intros Xa. destruct (XLT a Xa); unfold ARM_STACK_A in *; lia.
    - assert (INq : In (to_ablock bq) (LBa F LA LBL)) by (apply In_LBa_l; apply in_or_app; left; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists (to_ablock bq); split; [exact INq|]|].
      + destruct bq as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn in Hr |- *. lia.
      + apply (APX (to_ablock bq) INq); [| destruct bq as [[p A] k]; unfold ab3_addr, ab3_size in Hr; cbn in Hr |- *; lia].
        intros b' Hb' E. unfold LBa in ND. rewrite map_app in ND.
        apply (nodup_app_apart3 (map to_ablock (ac_lb F)) (map to_ablock (LA ++ LBL) ++ ac_fk F) (to_ablock bq) (to_ablock b'));
          [rewrite app_assoc; exact ND| apply in_map; exact Hb| apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb'| exact E].
    - assert (INq : In bq (LBa F LA LBL)) by (apply In_LBa_fk; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists bq; split; [exact INq| exact Hr]|].
      apply (APX bq INq); [| exact Hr].
      intros b' Hb' E. unfold LBa in ND.
      apply (nodup_app_apart3 (map to_ablock (ac_lb F ++ LA ++ LBL)) (ac_fk F) (to_ablock b') bq);
        [exact ND| apply in_map; apply in_or_app; right; apply in_or_app; left; exact Hb'| exact Hb| symmetry; exact E].
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply ZP; [exact Ha| right; left; exists iv; split; [exact Hiv| exact Hr]|].
      intros Xa. destruct (XH a Xa) as [(b' & _ & Hr' & BK)|Hd].
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. lia.
      + apply NA. left. exact Hd.
    - assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Y|(bq & Hb & Hr)]; [lia|].
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                      (In_LBa_fk F LA LBL bq Hb)) as (HB0 & _ & HB).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HB0. lia. }
      destruct Ha' as [Y|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
        split; [left; lia| symmetry; apply A_sitesA.shad_shadow_of].
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP (In_LBa_fk F LA LBL _ Hb) HP'
                      (In_LBa_fk F LA (NL ++ LBL) _ Hb) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
          split; [right; right; exists cl, bA, bn; split; [apply In_LBa_fk; exact Hb| exact Hr]|].
          symmetry; apply A_sitesA.shad_shadow_of.
  Qed.
  (** a slice of a live heap block: in the footprint with its shadow, zero shadow over whole granules *)
  Lemma blk_sliceA3 : forall L RNG st LB m p A n P len,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A <= P -> (P - A) mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> P + len <= A + n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P len))
    /\ shz0 psegs m P len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A (A + n) /\ A mod 16 = 0 /\ A + n <= ATOP.
  Proof.
    intros L RNG st LB m p A n P len HP IN H1 H2' H3 H4 H5.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN)
      as (NB & (ABK & N0 & ATP & A16) & RA & RS & ASH & _).
    assert (H2 : P mod 8 = 0) by (clear - H2' A16; Z.div_mod_to_equations; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & _).
    cbn in B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
    pose proof (@ATOP_hi rc) as AH.
    assert (NE : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1)
      by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); reflexivity).
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RA| lia| lia]|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RS| |].
      - rewrite <- A_sitesA.shad_shadow_of. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - rewrite NE, <- A_sitesA.shad_shadow_of.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split.
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.shz0_of_shz8A; [lia| exact H2| exact H3| exact H4|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShzHeapA.shz_of_ablock_any; [exact ASH| lia| lia| | lia| lia| lia].
      clear - A16. Z.div_mod_to_equations. lia. }
    split; [exact ABK|]. split; [exact A16| exact ATP].
  Qed.
End Slice3.
Section DefNewCoreA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (LibRepA.librepA srep_defA srep_infA trepA tfpA).

  (** the arm-family equation, at the ASan allocator and stdout *)
  Hypothesis Z3 : zstepD 3%N = ZArmsGen.op_def_new (amallocD RESV) afreeD psa_so set_so_psa.
  (** the library's frame laws (11-15 A_infnewA l.172-181) and the image-placed laws (one LAWS, AsanLawsA_r2 ed.2) *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIB m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, LIB m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIB m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis REPL : LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA.
  (** new_stream's site and the premises it takes beyond LAWS (11-15 A_infnewA l.164-203 / A_newstreamSA l.75-100) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> LIB m b ps LA LBL -> LIB m d ps ((p, A, n) :: LA) LBL.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis LR_FAR : forall m d ps LA LBL, LIB m d ps LA LBL ->
    rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [C1 (Z_to_bv 8 1)].
  Hypothesis NEWS : new_stream_siteA_r2.new_stream_siteA_r2_stmt RESV LIB hp AI glob_shzA.
  (** the init call and what it reads (AU_A14's HCI / VERS;              (1),                        D2W, A_wdsiteAW l.143,
      in place of IW1 / IW2; plain = deflateInit_'s pure tail call into deflateInit2_,           ) *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis D2W : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.deflateInit2_stmtA AI RESV.
  Hypothesis VERS : forall m, Mem.mem_inv psegs m -> glob_shzA m ->
    Mem.bytes_at psegs m A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.

  (** the pending stream's introduction, the hput site, the note at the pending library form (11-15 A_infnewA l.168,
      l.205-207) and the init's representation as the tail's (l.214) *)
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).
  Hypothesis PI : A_hputLS.PEND_INTRO_A srep_defA srep_infA trepA tfpA.
  Hypothesis HPUT : A_hputLS.hput_siteLA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA ZKD ZKI.
  Hypothesis NSITE_P : forall o pv n nb,
    note_siteA_r2.note_siteA_r2_stmt (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA o pv n nb) hp AI glob_shzA.
  (*              (2): SREP_D (A_wdsiteAW l.146-147) in place of SRINF *)
  Hypothesis SREP_D : forall m L HA pv z ds,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds -> srep_defA m L HA pv z ds.
  Hypothesis LVM : forall HA m (d d' : DS) ps LA LBL, LibRepA.librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    LibRepA.librepAx srep_defA srep_infA trepA tfpA m d' ps LA LBL HA.
  (** MemInvAo at one library form carries to another that holds at the same state (11-15 A_new14TA.minvo_lrA l.244) *)
  Lemma minvo_lr3 : forall (l1 l2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG d s m c LA LBL errv,
    MemInvAo l1 hp AI glob_shzA F RNG d s m c LA LBL errv -> l2 m d (pws c) LA LBL ->
    MemInvAo l2 hp AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros l1 l2 F RNG d s m c LA LBL errv MO L2.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & REST). exact (conj V (conj REL (conj WF (conj CH (conj SCR
      (conj HP (conj L2 REST))))))).
  Qed.

  (**              (3): the library at a pinned header map with a failed z_stream's msg cell (q + 48) kept: the word ma, its
      shadow byte zero, inside an arena block (         's A3_tlA          l.207 librepQdA on the AU names; DW2's failure
      post leaves msg = MSG_NULL or ERR_MSG(Z_MEM_ERROR), the cell = ma by ZdRepA.zmsg_defA) *)
  Definition librepQdA (HA : Z -> option Z) (q ma : Z) (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) : Prop :=
    LibRepA.librepAH srep_defA srep_infA trepA tfpA HA m d ps LA LBL /\ 0 <= q /\ q + 56 <= 2^47
    /\ rw_cells psegs m (q + 48) [C8 (wz ma)] /\ u8ro psegs m (shadow_of (q + 48)) [Z_to_bv 8 0]
    /\ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= q + 48 /\ q + 56 <= ab3_addr b + ab3_size b).

  (** its frame law, from the pinned library's (A3_tlA l.213-241) *)
  Lemma librepQdA_frameA : forall HA q ma,
    (forall m m' d ps LA LBL, LibRepA.librepAH srep_defA srep_infA trepA tfpA HA m d ps LA LBL ->
       (forall a, 0 <= a < 2^64 ->
          (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
           \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
          m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
       arena_blocks_ofA d LA -> LibRepA.librepAH srep_defA srep_infA trepA tfpA HA m' d ps LA LBL) ->
    forall m m' d ps LA LBL, librepQdA HA q ma m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
          \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      arena_blocks_ofA d LA -> librepQdA HA q ma m' d ps LA LBL.
  Proof.
    intros HA q ma LRH m m' d ps LA LBL (LR & Q0 & QH & C48 & S48 & (b & Hb & B1 & B2)) K AB.
    split; [exact (LRH m m' d ps LA LBL LR K AB)|]. split; [exact Q0|]. split; [exact QH|].
    split.
    { eapply A_hsiteA.rw_cells_agreeA; [exact C48|]. intros a Ha. cbn in Ha.
      refine (proj1 (K a _ _)); [lia| right; left; exists b; split; [exact Hb| lia]]. }
    split.
    { eapply A_zallocA.bytes_at_keep; [exact S48|]. intros i Hi. cbn in Hi. destruct i as [|i]; [| lia].
      rewrite Z.add_0_r. unfold Mem.mrd.
      assert (SR : 0 <= shadow_of (q + 48) < 2^64) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
      assert (KS : m' (Mem.wa (shadow_of (q + 48))) = m (Mem.wa (shadow_of (q + 48)))).
      { refine (proj1 (K (shadow_of (q + 48)) SR _)).
        right; right; right. exists (q + 48). split; [right; exists b; split; [exact Hb| lia]| reflexivity]. }
      rewrite KS. reflexivity. }
    exists b. split; [exact Hb|]. split; lia.
  Qed.

  (** its vm law (A3_tlA l.243-249, over the Section hypothesis LVM) *)
  Lemma librepQdA_vmA : forall HA q ma m (d d' : DS) ps LA LBL, librepQdA HA q ma m d ps LA LBL ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    librepQdA HA q ma m d' ps LA LBL.
  Proof.
    intros HA q ma m d d' ps LA LBL (LR & REST) EH ET EB EA. split; [| exact REST].
    exact (LVM HA m d d' ps LA LBL LR EH ET EB EA).
  Qed.

  (** the note at that library form (    (3): NSITE_Qd in place of AU_A14's NSITE_Q), and note_msg at the pinned library
      (AU_A14's NMSG_H) *)
  Hypothesis NSITE_Qd : forall HA q ma, note_siteA_r2.note_siteA_r2_stmt (librepQdA HA q ma) hp AI glob_shzA.
  Hypothesis NMSG_H : forall HA, A_notemsgS.note_msg_siteAo_stmt (LibRepA.librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA.
  (**     (4): the global shadow and window of the deflate texts strm->msg may point at (the SD top's ERRMSGS, the deflate
      twin of AU_A16's MSGS); their bytes are the placed A_errmsgbA.errmsgb_A *)
  Hypothesis ERRMSGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsA.errmsgs_lawA glob_shzA.

  (** THE TAIL (the AU port of          's A3_tlA.new3_tailA at the inlined AU arm's frame, sp = s1 = ac_sp F; the ends as
               's AU_A05 (the arm parks s6 at the scratch word 360, so the ends keep what the arm kept since its entry over
      winArmA and close by the placed acct_post_r2_proof.acct_post_generic_r2A)): from deflateInit2_'s entry (plain: after
      deflateInit_'s pure tail call, ra + 0x2650; else ra + 0x287c), back from new_stream with the arena block (p, A, 128)
      granted, to the arm's post after the accounting *)
  Definition au3_tail_stmtA : Prop :=
    forall (F : actxA) (RNG RNG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d3 d5 : DS) (s4 : PStateA)
           (m m1 m4 : mem) (c5 : vmc) (p : aptrA) (A : Z) (LA1 LBL1 : list ablk3) (errv : word) (HA : Z -> option Z)
           (plain : bool) (lv ml st wb0 : Z) (t0 t1 t2 s0 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
      fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4 ->
      MemInvAo (LibRepA.librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG4 d5 s4 m4 c5 ((p, A, 128) :: LA1) LBL1 errv ->
      LibRepA.librepAx srep_defA srep_infA trepA tfpA m4 d3 (pws c5) LA1 LBL1 HA ->
      d_t d3 = d_t d5 -> d_h d3 = d_h d5 -> d_blocks d3 = d_blocks d5 ->
      dinv d5 -> 0 < Z.of_nat (length (d_prog d5)) -> mf 0 d d5 -> arm_room d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
      (* the park (au3_s0): target_run's slots and scratch and the op word in the scratch word 360 at the memory after it
         (m1); what the arm kept from its entry (m) to m1 and from m1 to the call (m4) *)
      pslotsA F m1 -> pscratchA F m1 -> rw_cells psegs m1 (ac_s1 F + 360) [C8 (wz (Z.of_N 3))] ->
      presFA AI F (winArmA F) m m1 -> presFA AI F (winVA F) m1 m4 ->
      (* op_def_new's parameters: level -2 .. 9, memLevel 0 .. 10, strategy 0 .. 5, ZArmsGen.wb_of: -15 .. 31 *)
      -2 <= lv <= 9 -> 0 <= ml <= 10 -> 0 <= st <= 5 -> -15 <= wb0 <= 31 ->
      (* new_stream's block, a fresh z_stream at its payload *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A 128 ->
      rw_cells psegs m4 (A + 16) A_i2wStmt.fresh_zstreamA ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG4 A 128 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (128 + 7)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      ImplA.implMDA RNG4 (dnew_kA RESV plain lv ml st wb0 d5) s4
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
           (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
              /\ arm_postA LIB hp AI glob_shzA F 3 d m (wz (ac_gp F)) (wz RATP_A) s0
                   (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 3) (fst r) (snd r)) s' RNG' ms'') ms')
        (MS (mkR (wz (if plain then AU3_RET_INIT else AU3_RET_INIT2)) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0
                 (wz (ac_s1 F)) (wz (A + 16)) (wz lv) (wz 8)
                 (wz (if plain then 15 else wb0)) (wz (if plain then 8 else ml)) (wz (if plain then 0 else st))
                 (wz AU3_ZVER) (wz 112)
                 (wz wb0) (wz ml) (wz (A + 16)) (wz (if plain then 1 else 0)) (wz lv)
                 (wz (shadow_of (ac_fr F))) (wz st) (wz 171) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
            FR (wz AddrAU.f_deflateInit2_) fc None m4 (seg_rom psegs)).
  (** THE TAIL's PROOF (         , helper on AU_A03 for         ): AU_A14_proof.au14_tailA's structure; the deflate parts
      of          's ASan A3_tlA 6d37d686 (the D2W call, the pending close by SREP_D, the failure's msg cell); the msg's
      string as         's AU_A04_tl msg4A (ZdRepA.zmsg_defA, A_errmsgbA.errmsgb_A, ERRMSGS); THE ENDS as AU_A05_proof
      l.414-445: au3_putback / au3_msgback, au3_back (target_run+0x28d8: slot 368, the 360 cell), then the placed
      acct_post_r2_proof.acct_post_generic_r2A at target_run+0x35f0 *)
  Lemma au3_tailA : au3_tail_stmtA.
  Proof.
    unfold au3_tail_stmtA.
    intros F RNG RNG4 d d3 d5 s4 m m1 m4 c5 p A LA1 LBL1 errv HA plain lv ml st wb0 t0 t1 t2 s0 t3 t4 t5 t6 FR fc
           AOK S1SP SLT FP FK4 MO LX0 ET0 EH0 EB0 DI PLP MF0 ROOM NOK NLE NSK PSL1 PSC1 C1 PRA PR14 LVR MLR STR WBR
           BR FRESH RA4 RSA4 FRM ARS.
    pose proof (actx_okA_site F AOK) as ASITE.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & AMVa & VIMa & VAB
                       & SMF0 & SMF2 & ATR).
    assert (FP4 : fpA F RNG4) by (fpAk FK4; exact FP).
    pose proof FP4 as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F ((p, A, 128) :: LA1) LBL1) in HP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof LR as (_ & _ & LRL & _).
    assert (TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) <= 2^47)
      by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & X & _); exact X).
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by lia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1SP) as SEP.
    unfold V_A, A_V_OFF, A_V_SIZE in SEP.
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw; lia).
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA, V_A, A_V_OFF in Hw; lia).
    (* ---- the z_stream at A + 16: a slice of the granted block ---- *)
    assert (INQ : In (to_ablock (p, A, 128)) (LBa F ((p, A, 128) :: LA1) LBL1))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    destruct (blk_sliceA3 AI _ _ _ _ _ p A 128 (A + 16) 112 HP INQ ltac:(lia)
                ltac:(replace (A + 16 - A) with 16 by lia; reflexivity) ltac:(reflexivity) ltac:(lia) ltac:(lia))
      as (RQ & RQS & ZQ & BKQ & A16 & ATQ).
    assert (BKQ' := BKQ). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKQ'.
    pose proof (VERS m4 MI GLOB) as (VB & VS).
    assert (Q8 : (A + 16) mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (S16c : ac_sp F mod 16 = 0) by (clear - A32; Z.div_mod_to_equations; lia).
    assert (BLKQ : exists b, In b (ac_lb F ++ (p, A, 128) :: LA1) /\ ab3_addr b <= A + 16
                             /\ A + 16 + A_i2wStmt.ZSTRM_SIZE_A <= ab3_addr b + ab3_size b).
    { exists (p, A, 128). split; [apply in_or_app; right; left; reflexivity|].
      unfold ab3_addr, ab3_size, A_i2wStmt.ZSTRM_SIZE_A; cbn [fst snd]; lia. }
    assert (SZW : stk_shz0 psegs m4 (bv_unsigned (wz (ac_sp F))) A_d2wStmt.D2W_STACK_A).
    { rewrite unsigned_lit by (unfold ARM_STACK_A in *; lia). unfold stk_shz0 in *.
      eapply (ShadowKitA.shz0_sub psegs); [| | | | | exact SZ0];
        unfold ARM_STACK_A, A_d2wStmt.D2W_STACK_A in *; lia. }
    assert (FRAS : Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (ac_L F)))
                          A_d2wStmt.D2W_FREE_RAS).
    { unfold A_d2wStmt.D2W_FREE_RAS.
      repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]]|]).
      apply Forall_nil. }
    assert (HKT : In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC;
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (ac_L F)))
      by (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]]).
    (* ==== the init call (D2W, d2w_postA): deflateInit2_ at (15, 8, 0) when plain ==== *)
    unfold dnew_kA.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply (ImplAKit.implMDA_mono RNG4 _ s4
              (A_d2wStmt.d2w_postA AI (wz (if plain then AU3_RET_INIT else AU3_RET_INIT2)) (wz (ac_sp F)) (wz (ac_gp F))
                 (wz RATP_A) s0 (wz (ac_s1 F)) (wz wb0) (wz ml) (wz (A + 16)) (wz (if plain then 1 else 0)) (wz lv)
                 (wz (shadow_of (ac_fr F))) (wz st) (wz 171) (wz (V_A F)) (wz (V_A F + 576))
                 (ac_L F) RNG4 d5 s4 (ac_lb F ++ (p, A, 128) :: LA1) LBL1 (ac_fk F) (ac_lo F) (A + 16)
                 (if plain then 15 else wb0) m4)).
    { destruct plain;
        [ eapply (D2W (ac_L F) RNG4 d5 s4 (ac_lb F ++ (p, A, 128) :: LA1) LBL1 (ac_fk F) m4
                   (wz AU3_RET_INIT) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz (ac_s1 F))
                   (wz wb0) (wz ml) (wz (A + 16)) (wz 1) (wz lv) (wz (shadow_of (ac_fr F))) (wz st) (wz 171) (wz (V_A F))
                   (wz (V_A F + 576)) t3 t4 t5 t6 FR fc (ac_lo F) (A + 16) lv 15 8 0)
        | eapply (D2W (ac_L F) RNG4 d5 s4 (ac_lb F ++ (p, A, 128) :: LA1) LBL1 (ac_fk F) m4
                   (wz AU3_RET_INIT2) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz (ac_s1 F))
                   (wz wb0) (wz ml) (wz (A + 16)) (wz 0) (wz lv) (wz (shadow_of (ac_fr F))) (wz st) (wz 171) (wz (V_A F))
                   (wz (V_A F + 576)) t3 t4 t5 t6 FR fc (ac_lo F) (A + 16) lv wb0 ml st) ];
        lazymatch goal with
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ _ => rewrite <- app_assoc; exact HP
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok _ _ => exact ARS
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA _ => exact HCI
        | |- LibRepA.lbl_relA _ _ => exact LRL
        | |- aef_cells _ _ _ _ _ => exact AEF
        | |- 0 <= d_sched32 _ < _ => exact (vw_sched32 _ WF)
        | |- 0 <= d_alloc_n _ => pose proof (vw_alloc_n _ WF); lia
        | |- d_alloc_n _ + A_d2wStmt.D2W_TICKS < _ =>
            pose proof (mf_alloc_n _ _ _ MF0); unfold ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *; lia
        | |- Forall _ (d_cfg _) => exact (vw_cfg _ WF)
        | |- Forall _ A_d2wStmt.D2W_FREE_RAS => exact FRAS
        | |- ids_ok _ _ => exact (di_ids _ DI)
        | |- Mem.mem_inv _ _ => exact MI
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTC
        | |- stk _ _ _ _ => rewrite unsigned_lit by (unfold ARM_STACK_A in *; lia); exact STK
        | |- ATOP + 4096 <= _ => exact ALO
        | |- HIGHMEM_LO <= _ => unfold HIGHMEM_LO; lia
        | |- _ + A_d2wStmt.D2W_LO_A <= _ =>
            rewrite unsigned_lit by (unfold ARM_STACK_A in *; lia);
            unfold ARM_STACK_A, A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in *; lia
        | |- bv_unsigned _ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top _ =>
            rewrite unsigned_lit by (unfold ARM_STACK_A in *; lia); lia
        | |- bv_unsigned (Z_to_bv 64 (ac_sp F)) mod 16 = 0 => rewrite unsigned_lit by (unfold ARM_STACK_A in *; lia); exact S16c
        | |- bv_unsigned (Z_to_bv 64 _) mod 2 = 0 => unfold AU3_RET_INIT, AU3_RET_INIT2; vm_compute; reflexivity
        | |- stk_shz0 _ _ _ _ => exact SZW
        | |- _ = Z_to_bv 64 RATP_A => reflexivity
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 _ => exact FRM
        | |- In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; _] _ => exact HKT
        | |- In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] _ => exact UZ1
        | |- Mem.bytes_at _ _ _ _ => exact VB
        | |- exists _, _ => first [exact VS| exact BLKQ]
        | |- rw_cells _ _ _ _ => exact FRESH
        | |- shz0 _ _ _ _ => exact ZQ
        | |- amem_rng _ _ => unfold amem_rng, A_i2wStmt.ZSTRM_SIZE_A, SHB, HIGHMEM_LO; lia
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= _ => lia
        | |- _ \/ _ => left; unfold A_i2wStmt.ZSTRM_SIZE_A; lia
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ =>
            first [exact FSTK| exact FSTKS| exact FIMG| exact FIMGS| exact RQ| exact RQS]
        | |- -2^31 <= _ < 2^31 => lia
        | |- (_ + 16) mod 8 = 0 => exact Q8
        | |- _ => lia
        end. }
    cbv beta. intros [[os zr] d6] s6 RNG6 ms6 PO.
    cbv beta iota delta [A_d2wStmt.d2w_postA] in PO.
    destruct PO as (FPLE6 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR6 & fc6
                    & m6 & nb & NL & -> & FRM6 & ED6 & AN6 & IDS6 & NDnb & LRn & HP6 & SO6 & AEF6 & MI6 & RT6 & ST6 & SZ6
                    & ZP6 & RCR & OS).
    cbn [fst snd]. cbv beta iota.
    set (wbn := if plain then 15 else wb0) in *.
    set (fl := if plain then 1 else 0) in *.
    assert (WBNR : -15 <= wbn <= 31) by (subst wbn; destruct plain; lia).
    assert (FLR : 0 <= fl <= 1) by (subst fl; destruct plain; lia).
    (* ---- the walk from the call's return to the note's entry (au3_n1 / au3_n2) ---- *)
    assert (S3P : forall (Q : machine_state -> Prop) (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
                         (m' : mem) (FR' : bvmap 5 word) (fc' : bv 32) (r : word)
                         (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG' Q
                (MS (mkR (wz AU3_RET_NOTE) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
                         (wz (V_A F)) (wz AU3_FMT) (wz lv) (wz wbn) (wz ml) (wz st) (wz fl) r
                         (wz wbn) (wz ml) (wz (A + 16)) (wz fl) (wz lv) (wz (shadow_of (ac_fr F))) (wz st) r
                         (wz (V_A F)) (wz (V_A F + 576)) y28 y29 y30 y31)
                    FR' (wz AddrAU.f_dsl_note) fc' None m' (seg_rom psegs)) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG' Q
                (MS (mkR (wz (if plain then AU3_RET_INIT else AU3_RET_INIT2)) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A)
                         y5 y6 y7 s0 (wz (ac_s1 F)) r y11 y12 y13 y14 y15 y16 y17
                         (wz wb0) (wz ml) (wz (A + 16)) (wz fl) (wz lv) (wz (shadow_of (ac_fr F))) (wz st) (wz 171)
                         (wz (V_A F)) (wz (V_A F + 576)) y28 y29 y30 y31)
                    FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz (if plain then AU3_RET_INIT else AU3_RET_INIT2)))
                    fc' None m' (seg_rom psegs))).
    { intros Q RNG' m' FR' fc' r y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 K.
      subst wbn fl. destruct plain.
      - replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU3_RET_INIT)) with (wz AU3_RET_INIT)
          by (apply bv_eq; vm_compute; reflexivity).
        apply (au3_n1 FR' fc' (V_A F)). exact K.
      - replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU3_RET_INIT2)) with (wz AU3_RET_INIT2)
          by (apply bv_eq; vm_compute; reflexivity).
        apply (au3_n2 FR' fc' (V_A F)). exact K. }
    (* ---- the D-state after the call ---- *)
    pose proof (mf_alloc_n _ _ _ MF0) as MFan. pose proof (mf_pc _ _ _ MF0) as MFpc. pose proof (mf_fe _ _ _ MF0) as MFfe.
    pose proof (mf_out_bytes _ _ _ MF0) as MFob. pose proof (mf_prog _ _ _ MF0) as MFpg.
    assert (E6 : d_h d6 = d_h d5 /\ d_t d6 = d_t d5 /\ d_blocks d6 = nb ++ d_blocks d5 /\ d_arena d6 = d_arena d5
                 /\ d_prog d6 = d_prog d5 /\ d_cfg d6 = d_cfg d5 /\ d_pc d6 = d_pc d5 /\ d_fe d6 = d_fe d5
                 /\ d_out_bytes d6 = d_out_bytes d5) by (rewrite ED6; repeat split; reflexivity).
    destruct E6 as (Eh6 & Et6 & Eb6 & Ea6 & Ep6 & Ec6 & Epc6 & Efe6 & Eob6).
    assert (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c5) by (rewrite ED6; exact REL).
    assert (WF6 : vm_wf d6).
    { rewrite ED6. destruct WF; constructor; cbn; try assumption. unfold ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *. lia. }
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d5) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (IDS6 b Hb) as Rb. destruct (di_ids _ DI) as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    assert (DI6 : dinv d6).
    { rewrite ED6. destruct DI as [W L Ar H0 HB [FI NDb]]. constructor; cbn; try assumption.
      - destruct W; constructor; cbn; try assumption. unfold ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *. lia.
      - split.
        + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS6 (fst x) (in_map _ _ _ Hx)); lia|].
          eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
        + rewrite map_app. apply List.NoDup_app; [exact NDnb| exact NDb|].
          intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
    assert (MF6 : mf A_d2wStmt.D2W_TICKS d5 d6)
      by (rewrite ED6; constructor; cbn; try reflexivity; try lia; exists []; reflexivity).
    assert (FP6 : fpA F RNG6) by (fpAk FPLE6; exact FP4).
    assert (OB6 : d_out_bytes d6 + 239 < 2^63)
      by (rewrite Eob6; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *; lia).
    pose proof (dnew_line_lenA lv wbn ml st fl (zr_rc zr)) as LL6. pose proof (dnew_line_bytesA lv wbn ml st fl (zr_rc zr)) as LB6.
    rewrite unsigned_lit in ST6, SZ6, ZP6 by (unfold ARM_STACK_A in *; lia).
    rewrite <- app_assoc in HP6, ZP6.
    pose proof REPL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
    (* the init call kept V's window (presF_callA3: it wrote only the z_stream and the hooks' counters) *)
    assert (XB : forall a, A_d2wStmt.d2wX (A + 16) a ->
                 (exists b, In b ((p, A, 128) :: LA1) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a).
    { intros a [Hs|Hh]; [left| right; exact Hh]. exists (p, A, 128). split; [left; reflexivity|].
      unfold LibRepA.fp_strmA in Hs. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    assert (PR46 : presFA AI F (winVA F) m4 m6).
    { eapply (presF_callA3 AI F RNG4 RNG6 s4 s6 ((p, A, 128) :: LA1) LBL1 NL (ac_sp F) m4 m6 (A_d2wStmt.d2wX (A + 16)));
        [ exact ASITE | exact HP | exact HP6 | unfold ARM_STACK_A in *; lia | lia | exact ZP6 | exact XB ]. }
    destruct os as [dst|].
    - (* ======== Z_OK: the new stream pends; the note; filed by dsl_hput ======== *)
      destruct OS as (RC0 & PMd & SRd & HD0 & DEFH).
      rewrite RC0 in LL6, LB6 |- *.
      assert (ZOKd : LibRepA.zt_slot_okA (d_t d5)
                       (A_hsiteS.hput_eA (LibRepA.kind_ofA (Some (ZO_def (zr_strm zr) dst))) (ZO_def (zr_strm zr) dst)
                          (wbn + WB_BIAS))).
      { unfold LibRepA.zt_slot_okA; cbn [h_p h_n A_hsiteS.hput_eA]; split; [left; exact HD0| exact (DEFH (d_t d5))]. }
      assert (MP1 : MemInvAo (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA (ZO_def (zr_strm zr) dst) (A + 16)
                                (wbn + WB_BIAS) nb) hp AI glob_shzA F RNG6 d6 s6 m6 c5 ((p, A, 128) :: LA1) (NL ++ LBL1) errv).
      { eapply (A_pendCloseA.pend_closeA_fpk srep_defA srep_infA trepA tfpA AI TFP TRA PI hp glob_shzA
                  (AsanLawsA_r2.al_gs_frame _ _ LAWS) (AsanLawsA_r2.al_aci_dslc _ _ LAWS) (AsanLawsA_r2.al_aci_errno _ _ LAWS)
                  ACI_GOTSTD ACI_STDC (AsanLawsA_r2.al_aci_auxv _ _ LAWS) (AsanLawsA_r2.al_aci_file _ _ LAWS)
                  (AsanLawsA_r2.al_aci_buf _ _ LAWS) (AsanLawsA_r2.al_aci_ssp _ _ LAWS) (AsanLawsA_r2.al_aci_bufh _ _ LAWS)
                  (AsanLawsA_r2.al_aci_rseg _ _ LAWS)
                  F RNG4 RNG6 d3 d5 d6 s4 s6 m4 m6 c5 (p, A, 128) LA1 LBL1 NL errv (ac_sp F) (ZO_def (zr_strm zr) dst)
                  (wbn + WB_BIAS) nb HA).
        all: first [ exact ASITE | exact MO | exact LX0 | exact ET0 | exact EH0 | exact EB0
                   | exact FPLE6 | exact ZP6 | exact HP6 | exact SO6 | exact AEF6 | exact MI6 | exact RT6 | exact ST6
                   | exact REL6 | exact WF6 | exact Ea6 | exact Et6 | exact Ep6 | exact Ec6 | exact Eh6 | exact Eb6
                   | exact LRn | exact FRS | exact PMd | exact ZOKd
                   | (unfold A_hputLS.srep_ofA, ab3_addr; cbn [fst snd]; apply SREP_D; apply SRd)
                   | (cbn; lia) | (unfold ARM_STACK_A in *; lia) | lia | reflexivity ]. }
      assert (MC6 : MemInvAc (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA (ZO_def (zr_strm zr) dst) (A + 16)
                                (wbn + WB_BIAS) nb) hp AI glob_shzA F RNG6 d6 s6 m6 c5)
        by (apply (proj2 (MemInvAc_iff _ hp AI glob_shzA F RNG6 d6 s6 m6 c5));
            exists ((p, A, 128) :: LA1), (NL ++ LBL1), errv; exact MP1).
      (* ==== the note ==== *)
      apply A_zallocA.implMDA_prefix.
      eapply (S3P _ RNG6 m6 FR6 fc6 (wz Z_OK)). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply ImplAKit.implMDA_mono.
      { eapply (NSITE_P (ZO_def (zr_strm zr) dst) (A + 16) (wbn + WB_BIAS) nb F RNG6 d6 s6 m6 c5
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_new_lvl (dnew_line lv wbn ml st fl Z_OK)
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i lv;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i wbn;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i ml;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i st;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i fl;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i Z_OK]
                  AU3_FMT (ac_sp F) []);
          [ exact ASITE | exact FP6 | exact MC6 | exact SMF0 | exact SMF3
          | unfold ARM_STACK_A, note_siteA_r2.NOTE_STACK_A; lia
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact S16c
          | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil;
            unfold ARM_STACK_A in *; lia
          | vm_compute; reflexivity
          | apply args6_staticA; unfold Z_OK; lia
          | unfold dnew_line, DslZlib.nl; apply U_zlinesD.zline_def_new; unfold Z_OK; lia
          | vm_compute; reflexivity
          | exact LL6 | exact LB6 | exact OB6 | exact FRM6 ]. }
      cbv beta. intros [[] d7] s7 RNG7 ms7 (FPLE7 & PO7).
      destruct PO7 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR7 & fc7 & m7 & -> & FRM7
                       & Ed7 & MC7 & PR67 & MU7 & WM7 & KP7).
      cbn [snd] in Ed7. subst d7. cbn [fst snd]. cbv beta iota. rewrite Z.eqb_refl.
      set (l1 := dnew_line lv wbn ml st fl Z_OK) in *.
      change (note_siteA_r2.vnote_dA true l1 d6) with (vnote_d true l1 d6) in *.
      pose proof (ArmKitM1A.vnote_d_pcfe true l1 d6) as (P7 & F7e & O7).
      pose proof (mf_pcfe _ _ _ MF0) as PC5.
      assert (DI7 : dinv (vnote_d true l1 d6)) by (apply vnote_d_dinv; [lia| exact OB6| exact DI6]).
      assert (MFn : mf 1 d6 (vnote_d true l1 d6)) by (apply vnote_d_mf; [lia| rewrite Epc6, Efe6; exact PC5]).
      assert (FP7 : fpA F RNG7) by (fpAk FPLE7; exact FP6).
      destruct (proj1 (MemInvAc_iff _ hp AI glob_shzA F RNG7 _ s7 m7 _) MC7) as (LA7 & LBL7 & errv7 & MO7).
      (* ==== rc = 0: dsl_hput(V, K_DEF, s, wb + 64) ==== *)
      apply A_zallocA.implMDA_prefix.
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU3_RET_NOTE)) with (wz AU3_RET_NOTE)
        by (apply bv_eq; vm_compute; reflexivity).
      (* au3_ok binds an unused x26 (s10 is wz vA): its goal first *)
      eapply (au3_ok FR7 fc7 (V_A F) _ RNG7 m7 wbn); [exact (wz 0)| lia|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply ImplAKit.implMDA_mono.
      { eapply (HPUT F RNG7 (vnote_d true l1 d6) s7 m7 _ LA7 LBL7 errv7 K_DEF (ZO_def (zr_strm zr) dst) (A + 16)
                  (wbn + WB_BIAS) nb (ac_sp F) []);
          [ exact ASITE | exact FP7 | exact MO7 | exact DI7
          | rewrite (mf_prog _ _ _ MFn), Ep6; unfold zlength; exact PLP
          | apply rw_cells_nil3; unfold ARM_STACK_A in *; lia | cbn; lia | exact S16c
          | unfold ARM_STACK_A, KILL_STACK_A; lia
          | left; split; [reflexivity| exists (zr_strm zr), dst; reflexivity]
          | unfold WB_BIAS; lia
          | unfold AU3_RET_HPUT; vm_compute; reflexivity
          | exact FRM7 ]. }
      cbv beta. intros [slot8 d8] s8 RNG8 ms8 (FPLE8 & PO8).
      cbv beta iota delta [A_hputLS.hputLA_postA] in PO8.
      destruct PO8 as (ra8 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR8 & fc8 & m8 & dk
                       & c8 & -> & FRM8 & MC8 & FRc8 & PR78 & Eslot & KF8 & DK8 & Ed8 & DI8 & SL16 & PW8 & WV8).
      cbn [fst snd]. cbv beta.
      apply A_hsiteA.implMDA_retD'.
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU3_RET_HPUT)) with (wz AU3_RET_HPUT)
        by (apply bv_eq; vm_compute; reflexivity).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      (* ---- the D-state, the footprint, the frame facts at m8 ---- *)
      pose proof (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG8 d8 s8 m8 c8) MC8) as (LA8 & LBL8 & errv8 & MO8).
      pose proof MO8 as (V8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI8 & _).
      assert (MF78 : mf 0 (vnote_d true l1 d6) d8)
        by (rewrite Ed8; eapply mf0_hput3; [exact KF8| rewrite P7, F7e, Epc6, Efe6; exact PC5]).
      assert (MF08 : mf (0 + A_d2wStmt.D2W_TICKS + 1 + 0) d d8).
      { eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF0| exact MF6| lia| lia]| exact MFn| lia| lia]| exact MF78| lia| lia]. }
      assert (FK8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG8).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FK4|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE6|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE7| exact FPLE8]. }
      assert (FP8 : fpA F RNG8) by (fpAk FK8; exact FP).
      pose proof FP8 as (FSTK8 & _).
      assert (PR18 : presFA AI F (winVA F) m1 m8).
      { eapply (LF.presFA_trans AI); [exact PR14|].
        eapply (LF.presFA_trans AI); [exact PR46|].
        eapply (LF.presFA_trans AI); [exact PR67| exact PR78]. }
      pose proof (LF.pslotsA_presFA AI F (winVA F) m1 m8 S1SP SLT47 NWs PR18 PSL1) as PSL8.
      pose proof (LF.pscratchA_presFA AI F (winVA F) m1 m8 AOK S1SP SLT47 NWs NWf PR18 PSC1) as PSC8.
      pose proof (HN.hn_cell_keepA AI F m1 m8 (ac_s1 F + 360) _ ASITE PR18 ltac:(lia) ltac:(lia) C1) as C18.
      assert (PRA8 : presFA AI F (winArmA F) m m8).
      { eapply (LF.presFA_trans AI); [exact PRA|].
        eapply (LF.presFA_widen AI F); [exact (LF.winVA_arm F)| exact PR18]. }
      (* ==== target_run+0x28d4: s4 = 0 ; target_run+0x28d8: s5 = [S1 + 368], s8 = 1, s6 = [S1 + 360] ;
         target_run+0x35f0 (the generic tail, rc 0) ==== *)
      eapply (au3_putback FR8 fc8 _ RNG8 m8).
      eapply (au3_back FR8 fc8 _ RNG8 m8 (ac_s1 F) (wz (ac_fr F + 160)) (wz (Z.of_N 3)));
        [ unfold ARM_STACK_A in *; lia | lia | exact MI8 | exact (L5T.slot368A F m8 PSL8)
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK8| unfold ARM_STACK_A in *; lia| lia]
        | exact C18
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK8| unfold ARM_STACK_A in *; lia| lia] | ].
      replace (wz AU3_ACCT0) with (wz acct_tailK_r2.A_TAIL_GENERIC) by (apply bv_eq; vm_compute; reflexivity).
      change DSL_OK with 0.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [| intros ms'' H''; split; [exact FK8| exact H'']].
      eapply (APP.acct_post_generic_r2A LIB hp AI glob_shzA LR_FRAMEc LR_VM (AsanLawsA_r2.al_gs_frame _ _ LAWS)
                (AsanLawsA_r2.al_aci_file _ _ LAWS) (AsanLawsA_r2.al_aci_buf _ _ LAWS) F RNG8 3%N d d8 m m8 s8 _ 0).
      unfold AP.acct_preA.
      split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP8|].
      split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
      split; [lia|]. split; [cbn; lia|].
      split; [exact MC8|]. split; [exact PSL8|]. split; [exact PSC8|]. split; [exact PRA8|].
      split; [exact DI8|].
      split; [eapply (mf_arm_frame (0 + A_d2wStmt.D2W_TICKS + 1 + 0));
              [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *; lia]| exact FRM8].
    - (* ======== the init failed: no grant; the note; note_msg; DSL_LIBERR ======== *)
      destruct OS as (RCN & -> & -> & (ma0 & ZMS & C48m) & MSGC).
      (*       each disequality / disjunction left in the context doubles every later lia's case split; the facts
         needed later are taken here and the sources cleared *)
      assert (RCN0 : zr_rc zr <> 0) by (unfold Z_OK in RCN; exact RCN).
      clear RCN.
      assert (L2L : zlength (A_notemsgS.nm_lineA (zr_strm zr)) <= 239).
      { unfold A_notemsgS.nm_lineA.
        destruct MSGC as [EM|EM]; rewrite EM; vm_compute; intros HC; discriminate HC. }
      clear MSGC.
      assert (MP1 : MemInvAo (LibRepA.librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG6 d6 s6 m6 c5
                      ((p, A, 128) :: LA1) ([] ++ LBL1) errv).
      { eapply (A_pendCloseA.plain_closeA_fpk srep_defA srep_infA trepA tfpA AI TFP TRA hp glob_shzA
                  (AsanLawsA_r2.al_gs_frame _ _ LAWS) (AsanLawsA_r2.al_aci_dslc _ _ LAWS) (AsanLawsA_r2.al_aci_errno _ _ LAWS)
                  ACI_GOTSTD ACI_STDC (AsanLawsA_r2.al_aci_auxv _ _ LAWS) (AsanLawsA_r2.al_aci_file _ _ LAWS)
                  (AsanLawsA_r2.al_aci_buf _ _ LAWS) (AsanLawsA_r2.al_aci_ssp _ _ LAWS) (AsanLawsA_r2.al_aci_bufh _ _ LAWS)
                  (AsanLawsA_r2.al_aci_rseg _ _ LAWS) SDF SIF TRF LVM
                  F RNG4 RNG6 d3 d5 d6 s4 s6 m4 m6 c5 (p, A, 128) LA1 LBL1 errv (ac_sp F) HA).
        all: first [ exact ASITE | exact MO | exact LX0 | exact ET0 | exact EH0 | exact EB0
                   | exact FPLE6 | exact ZP6 | exact HP6 | exact SO6 | exact AEF6 | exact MI6 | exact RT6 | exact ST6
                   | exact REL6 | exact WF6 | exact Ea6 | exact Et6 | exact Ep6 | exact Ec6 | exact Eh6
                   | (rewrite Eb6; reflexivity)
                   | (cbn; lia) | (unfold ARM_STACK_A in *; lia) | lia ]. }
      (* ---- the failed stream's msg cell (the word ma: NULL or z_errmsg's entry) and its shadow, carried in the library
         form librepQdA ---- *)
      set (ma := ma0 mod 2^64) in *.
      assert (C48 : rw_cells psegs m6 (A + 16 + 48) [C8 (wz ma)]).
      { assert (WMA : Z_to_bv 64 ma = Z_to_bv 64 ma0).
        { apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). unfold ma.
          apply Z.mod_mod. lia. }
        rewrite WMA. change AddrAUo.o_z_stream__msg with 48 in C48m. exact C48m. }
      assert (MNUL : zs_msg (zr_strm zr) = MSG_NULL -> ma = 0).
      { intros EN. destruct ZMS as [[_ E0]|(err & EE & ER & _)].
        - unfold ma. rewrite E0. reflexivity.
        - exfalso. rewrite EN in EE. revert EE. unfold MSG_NULL, MSG_ERR.
          assert (B : ((err <? -6) || (2 <? err))%bool = false)
            by (apply Bool.orb_false_iff; split; apply Z.ltb_ge; lia).
          rewrite B. lia. }
      assert (MERR : zs_msg (zr_strm zr) <> MSG_NULL ->
                     forall m', Mem.mem_inv psegs m' -> glob_shzA m' ->
                     0 < ma /\ A_notemsgS.msg_strA m' ma (ZApiMisc.zmsg (zs_msg (zr_strm zr)))).
      { intros NN m' MI' GL'. destruct ZMS as [[EN' _]|(err & EE & ER & CL)]; [exfalso; exact (NN EN')|].
        rewrite EE.
        assert (CL' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs
                        (fun _ => None) (AddrAU.d_z_errmsg + 8 * (2 - err)) 8 ma).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in CL |- *. unfold ma.
          rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.Z_to_le_bytes_mod 8 ma0 64) by lia. exact CL. }
        assert (MR : 0 <= ma < 2^64) by (unfold ma; apply Z.mod_pos_bound; lia).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_errmsgbA.errmsgb_A m' err ma MI' ER CL' MR) as (P0 & K).
        destruct (ERRMSGS m' MI' GL' err ma ER CL' MR) as (SZ & AW).
        split; [exact P0| exact (K SZ AW)]. }
      (*       ma's body (ma0 mod 2^64) costs every later lia its mod reasoning; its facts are proved *)
      clearbody ma. clear ZMS C48m.
      assert (INQ1 : In (to_ablock (p, A, 128)) (LBa F ((p, A, 128) :: LA1) ([] ++ LBL1)))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
      pose proof MP1 as (_ & _ & _ & _ & _ & HPm1 & LR1 & _).
      fold (LBa F ((p, A, 128) :: LA1) ([] ++ LBL1)) in HPm1.
      destruct (blk_sliceA3 AI _ _ _ _ _ p A 128 (A + 16) 112 HPm1 INQ1 ltac:(lia)
                  ltac:(replace (A + 16 - A) with 16 by lia; reflexivity) ltac:(reflexivity) ltac:(lia) ltac:(lia))
        as (_ & _ & ZQ1 & _).
      assert (S48 : u8ro psegs m6 (shadow_of (A + 16 + 48)) [Z_to_bv 8 0]).
      { unfold shz0 in ZQ1.
        assert (N14 : nshz (A + 16) 112 = 14%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          replace ((A + 16 + 112 - 1) / 8 - (A + 16) / 8 + 1) with 14 by (clear - Q8; Z.div_mod_to_equations; lia).
          reflexivity. }
        rewrite N14 in ZQ1. change (repeat (Z_to_bv 8 0) 14) with (repeat (Z_to_bv 8 0) 6 ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 7)
          in ZQ1.
        pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) ZQ1)) as ZR.
        pose proof (proj1 (proj1 (bytes_at_app _ _ _ _ _) ZR)) as ZM.
        rewrite repeat_length in ZM. cbn [Z.of_nat Pos.of_succ_nat] in ZM.
        replace (shadow_of (A + 16 + 48)) with (shadow_of (A + 16) + 6); [exact ZM|].
        rewrite !shadow_of_div. clear - Q8. Z.div_mod_to_equations. lia. }
      pose proof LX0 as (_ & _ & _ & _ & _ & LEN4 & _).
      assert (LQ1 : librepQdA HA (A + 16) ma m6 d6 (pws c5) ((p, A, 128) :: LA1) ([] ++ LBL1)).
      { split; [exact LR1|]. split; [lia|]. split; [lia|]. split; [exact C48|]. split; [exact S48|].
        exists (p, A, 128). split; [apply A_hsiteA.head_in_lib_arenaA; cbn [length]; lia|].
        unfold ab3_addr, ab3_size; cbn [fst snd]; lia. }
      pose proof (minvo_lr3 _ _ F RNG6 d6 s6 m6 c5 _ _ errv MP1 LQ1) as MQ1.
      assert (MC1 : MemInvAc (librepQdA HA (A + 16) ma) hp AI glob_shzA F RNG6 d6 s6 m6 c5)
        by (apply (proj2 (MemInvAc_iff _ hp AI glob_shzA F RNG6 d6 s6 m6 c5));
            exists ((p, A, 128) :: LA1), ([] ++ LBL1), errv; exact MQ1).
      (* ==== the note ==== *)
      apply A_zallocA.implMDA_prefix.
      eapply (S3P _ RNG6 m6 FR6 fc6 (wz (zr_rc zr))). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply ImplAKit.implMDA_mono.
      { eapply (NSITE_Qd HA (A + 16) ma F RNG6 d6 s6 m6 c5
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_new_lvl
                  (dnew_line lv wbn ml st fl (zr_rc zr))
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i lv;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i wbn;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i ml;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i st;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i fl;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                  AU3_FMT (ac_sp F) []);
          [ exact ASITE | exact FP6 | exact MC1 | exact SMF0 | exact SMF3
          | unfold ARM_STACK_A, note_siteA_r2.NOTE_STACK_A; lia
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact S16c
          | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil;
            unfold ARM_STACK_A in *; lia
          | vm_compute; reflexivity
          | apply args6_staticA; lia
          | unfold dnew_line, DslZlib.nl; apply U_zlinesD.zline_def_new; lia
          | vm_compute; reflexivity
          | exact LL6 | exact LB6 | exact OB6 | exact FRM6 ]. }
      cbv beta. intros [[] d7] s7 RNG7 ms7 (FPLE7 & PO7).
      destruct PO7 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR7 & fc7 & m7 & -> & FRM7
                       & Ed7 & MC7 & PR67 & MU7 & WM7 & KP7).
      cbn [snd] in Ed7. subst d7. cbn [fst snd]. cbv beta iota.
      set (l1 := dnew_line lv wbn ml st fl (zr_rc zr)) in *.
      change (note_siteA_r2.vnote_dA true l1 d6) with (vnote_d true l1 d6) in *.
      pose proof (ArmKitM1A.vnote_d_pcfe true l1 d6) as (P7 & F7e & O7).
      pose proof (mf_pcfe _ _ _ MF0) as PC5.
      assert (DI7 : dinv (vnote_d true l1 d6)) by (apply vnote_d_dinv; [lia| exact OB6| exact DI6]).
      assert (MFn : mf 1 d6 (vnote_d true l1 d6)) by (apply vnote_d_mf; [lia| rewrite Epc6, Efe6; exact PC5]).
      assert (FP7 : fpA F RNG7) by (fpAk FPLE7; exact FP6).
      destruct (proj1 (MemInvAc_iff _ hp AI glob_shzA F RNG7 _ s7 m7 _) MC7) as (LA7 & LBL7 & errv7 & MQ2).
      pose proof MQ2 as (_ & _ & _ & _ & _ & _ & (LR2 & _ & _ & C48b & S48b & _) & _).
      pose proof (minvo_lr3 _ (LibRepA.librepAH srep_defA srep_infA trepA tfpA HA) F RNG7 _ s7 m7 _ LA7 LBL7 errv7 MQ2 LR2) as MO2.
      pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & _ & _ & _ & _ & _ & _ & GL7 & _).
      assert (OB7 : d_out_bytes (vnote_d true l1 d6) + 239 < 2^63)
        by (rewrite O7, Eob6; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *; lia).
      (* ==== rc <> 0: note_msg(V, s) (the note_msg site at the pinned library) ==== *)
      apply A_zallocA.implMDA_prefix.
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU3_RET_NOTE)) with (wz AU3_RET_NOTE)
        by (apply bv_eq; vm_compute; reflexivity).
      eapply (au3_err FR7 fc7 (V_A F) _ RNG7 m7 (zr_rc zr)); [exact (wz 0)| exact RCR| exact RCN0|].
      clear RCN0.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      (* the msg cell's footprint at RNG7 (the z_stream slice, across the fpk steps) and its shadow byte (the heap) *)
      assert (FK47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG4 RNG7)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE6| exact FPLE7]).
      assert (R48 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG7 (A + 16 + 48) 8) by (rngk_sub FK47 RQ; lia).
      assert (R48S : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG7 (shadow_of (A + 16 + 48)) 1).
      { pose proof MQ2 as (_ & _ & _ & _ & _ & HPq & (_ & Q0 & _ & _ & _ & EXq) & _).
        destruct EXq as ([[pq Aq] nq] & INq & Aq1 & Aq2).
        unfold ab3_addr, ab3_size in Aq1, Aq2; cbn [fst snd] in Aq1, Aq2.
        fold (LBa F LA7 LBL7) in HPq.
        assert (INq2 : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pq) Aq nq) (LBa F LA7 LBL7))
          by (change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pq) Aq nq) with (to_ablock (pq, Aq, nq));
              apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact (A_hsiteA.In_lib_arenaA _ _ INq)).
        destruct (A_hsiteA.blk_rng_subA AI _ _ _ _ _ pq Aq nq (A + 16 + 48) 8 HPq INq2
                    ltac:(clear - Aq1; lia) ltac:(clear - Aq2; lia) ltac:(reflexivity)) as (_ & RQS2).
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQS2| apply Z.le_refl|].
        rewrite A_minvA.nshz_val by (clear - Q0; lia). clear - Q0. Z.div_mod_to_equations. lia. }
      apply A_hsiteA.implMDA_bindD_cps.
      eapply ImplAKit.implMDA_mono.
      { eapply (NMSG_H HA F RNG7 (vnote_d true l1 d6) s7 m7 _ LA7 LBL7 errv7 (zr_strm zr) (A + 16) ma (ac_sp F));
          [ exact ASITE | exact FP7 | exact MO2 | exact SMF0 | exact SMF3
          | unfold ARM_STACK_A, note_siteA_r2.NOTE_STACK_A; lia | lia | exact S16c
          | exact C48b | clear - Q8; Z.div_mod_to_equations; lia | lia
          | left; lia | lia
          | exact S48b | exact R48 | exact R48S
          | exact MNUL
          | intros NN; exact (MERR NN m7 MI7 GL7)
          | exact OB7 | exact FRM7 ]. }
      clear MNUL MERR.
      cbv beta. intros [[] d8] s8 RNG8 ms8 (FPLE8 & PO8).
      unfold A_nsiteSo.note_postAo in PO8.
      destruct PO8 as (n0 & n1 & n2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & n3 & n4 & n5 & n6 & FR8 & fc8 & m8 & -> & FRM8
                       & Ed8 & MO8 & PR78 & MU8 & WM8 & KP8).
      cbn [snd] in Ed8. subst d8. cbn [snd].
      set (l2 := A_notemsgS.nm_lineA (zr_strm zr)) in *.
      try change (note_siteA_r2.vnote_dA true l2 (vnote_d true l1 d6)) with (vnote_d true l2 (vnote_d true l1 d6)) in *.
      assert (DI8 : dinv (vnote_d true l2 (vnote_d true l1 d6))) by (apply vnote_d_dinv; [lia| exact OB7| exact DI7]).
      assert (MFn2 : mf 1 (vnote_d true l1 d6) (vnote_d true l2 (vnote_d true l1 d6)))
        by (apply vnote_d_mf; [lia| rewrite P7, F7e, Epc6, Efe6; exact PC5]).
      apply A_hsiteA.implMDA_retD'.
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU3_RET_MSG)) with (wz AU3_RET_MSG)
        by (apply bv_eq; vm_compute; reflexivity).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      (* ---- the invariant at the library form LIB, the D-state, the footprint, the frame facts at m8 ---- *)
      pose proof MO8 as (V8 & _ & _ & _ & _ & _ & LR8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI8 & _).
      pose proof (minvo_lr3 _ LIB F RNG8 _ s8 m8 _ LA7 LBL7 errv7 MO8 (ex_intro _ HA LR8)) as MO8L.
      assert (MC8 : MemInvAc LIB hp AI glob_shzA F RNG8 (vnote_d true l2 (vnote_d true l1 d6)) s8 m8
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 _ l2
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted _ (zlength l2))))
        by (apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG8 _ s8 m8 _)); exists LA7, LBL7, errv7; exact MO8L).
      assert (MF08 : mf (0 + A_d2wStmt.D2W_TICKS + 1 + 1) d (vnote_d true l2 (vnote_d true l1 d6))).
      { eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF0| exact MF6| lia| lia]| exact MFn| lia| lia]| exact MFn2| lia| lia]. }
      assert (FK8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG8).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FK4|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FK47| exact FPLE8]. }
      assert (FP8 : fpA F RNG8) by (fpAk FK8; exact FP).
      pose proof FP8 as (FSTK8 & _).
      assert (PR18 : presFA AI F (winVA F) m1 m8).
      { eapply (LF.presFA_trans AI); [exact PR14|].
        eapply (LF.presFA_trans AI); [exact PR46|].
        eapply (LF.presFA_trans AI); [exact PR67| exact PR78]. }
      pose proof (LF.pslotsA_presFA AI F (winVA F) m1 m8 S1SP SLT47 NWs PR18 PSL1) as PSL8.
      pose proof (LF.pscratchA_presFA AI F (winVA F) m1 m8 AOK S1SP SLT47 NWs NWf PR18 PSC1) as PSC8.
      pose proof (HN.hn_cell_keepA AI F m1 m8 (ac_s1 F + 360) _ ASITE PR18 ltac:(lia) ltac:(lia) C1) as C18.
      assert (PRA8 : presFA AI F (winArmA F) m m8).
      { eapply (LF.presFA_trans AI); [exact PRA|].
        eapply (LF.presFA_widen AI F); [exact (LF.winVA_arm F)| exact PR18]. }
      (* ==== target_run+0x28b8: s4 = 1 ; target_run+0x28d8: s5 = [S1 + 368], s8 = 1, s6 = [S1 + 360] ;
         target_run+0x35f0 (the generic tail, rc 1) ==== *)
      eapply (au3_msgback FR8 fc8 _ RNG8 m8).
      eapply (au3_back FR8 fc8 _ RNG8 m8 (ac_s1 F) (wz (ac_fr F + 160)) (wz (Z.of_N 3)));
        [ unfold ARM_STACK_A in *; lia | lia | exact MI8 | exact (L5T.slot368A F m8 PSL8)
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK8| unfold ARM_STACK_A in *; lia| lia]
        | exact C18
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK8| unfold ARM_STACK_A in *; lia| lia] | ].
      replace (wz AU3_ACCT0) with (wz acct_tailK_r2.A_TAIL_GENERIC) by (apply bv_eq; vm_compute; reflexivity).
      change DSL_LIBERR with 1.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [| intros ms'' H''; split; [exact FK8| exact H'']].
      eapply (APP.acct_post_generic_r2A LIB hp AI glob_shzA LR_FRAMEc LR_VM (AsanLawsA_r2.al_gs_frame _ _ LAWS)
                (AsanLawsA_r2.al_aci_file _ _ LAWS) (AsanLawsA_r2.al_aci_buf _ _ LAWS) F RNG8 3%N d _ m m8 s8 _ 1).
      unfold AP.acct_preA.
      split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP8|].
      split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
      split; [lia|]. split; [cbn; lia|].
      split; [exact MC8|]. split; [exact PSL8|]. split; [exact PSC8|]. split; [exact PRA8|].
      split; [exact DI8|].
      split; [eapply (mf_arm_frame (0 + A_d2wStmt.D2W_TICKS + 1 + 1));
              [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX, A_d2wStmt.D2W_TICKS in *; lia]| exact FRM8].
  Qed.

  (** the model's five choice values as the walk's register values *)
  Lemma dnew_args3 : forall b0 b1 b2 b3 b4, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> 0 <= b4 < 256 ->
    -2 + Z.of_N (Z.to_N b0 mod 12) = b0 mod 12 - 2 /\ Z.of_N (Z.to_N b1 mod 11) = b1 mod 11
    /\ Z.of_N (Z.to_N b2 mod 6) = b2 mod 6
    /\ ZArmsGen.wb_of (8 + Z.of_N (Z.to_N b3 mod 8)) (Z.to_N b4 mod 3) = ZArmsGen.wb_of (8 + b3 mod 8) (Z.to_N (b4 mod 3)).
  Proof.
    intros b0 b1 b2 b3 b4 R0 R1 R2 R3 R4.
    split; [rewrite N2Z.inj_mod, Z2N.id by lia; change (Z.of_N 12) with 12; lia|].
    split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
    split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
    f_equal; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
    rewrite Z2N.inj_mod by lia. reflexivity.
  Qed.

  (** V's handle words after the grant: proved over a variable record, so that no use converts through the readers *)
  Lemma pws_zgrowA3 : forall c A t, pws (A_sitesA.zgrowA_c c A t) = pws c.
  Proof. intros c A t. reflexivity. Qed.

  (** THE CORE: arm 3 (def_new) on the r2 ASan+UBSan build, arm_stmtA 3 at the four representations. The park and the
      accounting frame as          's AU_A05 (the op word in the scratch word 360, ends over winArmA); the model, the head
      by the AU sites, new_stream (NEWS) and the grant as          's AU_A14 inf_new_coreA; the null branch (rc 2) by the
      walk's au3_null / au3_back and the placed generic accounting; the granted branch by au3_par, au3_i1 / au3_i2 and the
      tail au3_tailA *)
  Theorem def_new_coreA : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 3%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP SLT FP [c MC] PSL PSC DI ROOM ARS NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as ASITE.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct ROOM as [ROOM PLP]. pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & AMVa & VIMa & VAB
                       & SMF0 & SMF2 & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    unfold ARM_STACK_A in ALS.
    assert (TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) <= 2^47)
      by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & X & _); exact X).
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by lia.
    (* the slot area apart from V (AU_A05 l.155-156: acct_tailK_r2_proof.tail_sepA) *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1SP) as SEP.
    unfold V_A, A_V_OFF, A_V_SIZE in SEP.
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw; lia).
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a)
      by (intros a Ha Hw; unfold winVA, V_A, A_V_OFF in Hw; lia).
    (* ---- the accounting after the op (AU_A05 l.134-143: accountD = modify account_funA) ---- *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    eapply (ImplAKit.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
                 (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                    /\ arm_postA LIB hp AI glob_shzA F 3 d m (wz (ac_gp F)) (wz RATP_A) s0
                         (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 3) (fst p) (snd p)) s' RNG' ms'') ms')).
    2: { intros p s' RNG' ms' H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. cbv beta.
         apply ImplAKit.implMDA_ret. exact H. }
    match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step ?T 3%N d] =>
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step T 3%N d) with (zstepD 3%N d) end.
    rewrite Z3, (op_def_new3_unfoldA RESV).
    (* ==== the model: the five choices and the flag ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 12) (choiceDA 12));
      [intros st0; apply dsl_choice_runA|]. cbv beta.
    apply (A_hsiteA.implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 11) (choiceDA 11));
      [intros st0; apply dsl_choice_runA|]. cbv beta.
    apply (A_hsiteA.implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 6) (choiceDA 6));
      [intros st0; apply dsl_choice_runA|]. cbv beta.
    apply (A_hsiteA.implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 8) (choiceDA 8));
      [intros st0; apply dsl_choice_runA|]. cbv beta.
    apply (A_hsiteA.implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 3) (choiceDA 3));
      [intros st0; apply dsl_choice_runA|]. cbv beta.
    apply (A_hsiteA.implMDA_run_bind RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag flagD);
      [intros st0; apply dsl_flag_run|]. cbv beta.
    pose proof (choices5_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as CS. cbv zeta in CS.
    destruct CS as (E5 & C0 & C1 & C2 & C3 & C4).
    rewrite C0, C1, C2, C3, C4, E5.
    pose proof (L5T.u5_simA hp (ac_pay F) (ac_cfg F) d c 5 REL WF) as (REL5 & WF5 & K05 & MFu5 & DI5i & _).
    pose proof (DI5i DI) as DI5.
    assert (PD5 : to_bytes (d_prog (L5T.u5_dsA d 5)) = to_bytes (d_prog d)).
    { pose proof K05 as KK. unfold AKitDefs.dkeepA in KK. destruct KK as (X & _). rewrite X. reflexivity. }
    pose proof (mf_pcfe _ _ _ MFu5) as PC5.
    pose proof (flag_sim hp (ac_pay F) (ac_cfg F) (L5T.u5_dsA d 5) (L5T.u5_vsA c 5) REL5 WF5) as (KFV & REL6 & WF6 & K6).
    pose proof (flagD_mf (L5T.u5_dsA d 5) PC5) as MF6. pose proof (flagD_dinv (L5T.u5_dsA d 5) DI5) as DI6.
    destruct (flagD (L5T.u5_dsA d 5)) as [kf d6] eqn:EFL. cbn [fst snd] in KFV, REL6, WF6, K6, MF6, DI6 |- *.
    rewrite PD5 in KFV, REL6.
    assert (K06 : AKitDefs.dkeepA d d6) by (eapply dkeepA_trans; [exact K05| exact K6]).
    assert (MF06 : mf 0 d d6).
    { replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MFu5| exact MF6| lia| lia]. }
    set (P := to_bytes (d_prog d)) in *.
    (* ==== the machine: + 0x125c, sd s6,360(s1) (the op word into target_run's scratch word 360) ==== *)
    apply A_zallocA.implMDA_prefix.
    unfold arm_regsA.
    replace (A_ARM_ENTRY 3) with AU3_ENTRY by (vm_compute; reflexivity).
    pose proof PSC as (_ & _ & (j3 & C3w) & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_cstrWA.rw_cells_CB8_C8A in C3w.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3 in C3w.
    eapply (au3_s0 FR fc (V_A F) _ RNG m (ac_s1 F) _);
      [ lia | lia | exact MI | exact C3w
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia] | ].
    intros m1 C1c MI1 MU1 WM1.
    assert (MU1' : munch [(ac_s1 F + 360, ac_s1 F + 360 + 8)] m m1)
      by (replace (ac_s1 F + 360 + 8) with (ac_s1 F + 368) by lia; exact MU1).
    pose proof (HN.minvo_hnA LIB hp AI glob_shzA LR_FRAMEc (AsanLawsA_r2.al_gs_frame _ _ LAWS) F RNG d s m m1 c LA LBL errv
                  (ac_s1 F + 360) ASITE MO0 MU1' WM1 MI1 ltac:(lia) ltac:(lia)) as MO1.
    pose proof (HN.presFA_hnA AI F RNG s LA LBL m m m1 (ac_s1 F + 360) ASITE HP MU1' WM1 ltac:(lia) ltac:(lia)) as PR01.
    pose proof (L5T.pslotsA_store F m m1 MU1 WM1 PSL) as PSL1.
    pose proof (L5T.pscratchA_store F m m1 _ ASITE S1SP MU1 WM1 C1c PSC) as PSC1.
    assert (PRA01 : presFA AI F (winArmA F) m m1).
    { eapply (LF.presFA_widen AI F); [| exact PR01].
      intros x [X|[_ X]]; [left; exact X| right; right; right; left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3; lia]. }
    assert (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d s m1 c)
      by (apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m1 c)); exists LA, LBL, errv; exact MO1).
    pose proof MO1 as (_ & _ & _ & _ & _ & HP1 & _).
    try fold (LBa F LA LBL) in HP1.
    (* ==== the head: five dsl_u8, the mode switch, dsl_flag (the PROVED AU sites), to new_stream's entry ==== *)
    pose proof (ArmTopKitA.entry_sitesA LIB hp AI glob_shzA F RNG d s m1 c AOK FP MC1 PLP) as ES. cbv zeta in ES. fold P in ES.
    destruct ES as (V0 & PB0 & MI0 & PRE0 & FOK0 & STK0 & LO4096 & ATL & VLO & PLO & PLEN & SHB0 & SZV0 & SZP0 & AMV & AMP & IHV
                    & RST & RIM & RV1 & RVS & RP1 & RPS).
    eapply (au3_head (dsl_flag_specA_r2_proof.dsl_flag_specA_r2_proof dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof)
              _ RNG FR fc (ac_sp F) (V_A F) (ac_lo F) c P m1);
      [ exact V0 | exact PB0 | exact MI0 | exact PRE0 | exact FOK0 | exact STK0 | unfold ARM_STACK_A in *; lia | lia
      | right; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A in *; lia | exact PLO | exact PLEN | exact SHB0 | exact SZV0
      | exact SZP0 | exact AMV | exact AMP | exact IHV | exact RST | exact RIM | exact RV1 | exact RVS | exact RP1 | exact RPS | ].
    intros m6 z5 z11 z12 z13 z14 z15 z16 z17 MU6 WM6 MI6 V6 PB6 ST6 SHB6 SZV6 SZP6.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ==== the invariant at new_stream's call: the head wrote V's pc / bits words and the stack below sp ==== *)
    set (c6 := flag_vmc (L5T.u5_vsA c 5) P) in *.
    set (W1 := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)]) in MU6.
    assert (HW1 : Forall (ArmTopKitA.VSw F) W1).
    { unfold W1, ArmTopKitA.VSw. unfold ARM_STACK_A, A_V_SIZE in *.
      constructor; [right; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia|].
      constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (MC6 : MemInvAc LIB hp AI glob_shzA F RNG d6 s m6 c6).
    { pose proof K06 as KK. unfold AKitDefs.dkeepA in KK.
      repeat match type of KK with _ /\ _ => let X := fresh "KE" in destruct KK as [X KK] end.
      eapply (ArmTopKitA.closeVS LIB hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG d d6 s m1 m6 W1 c c6 LA LBL errv MO1 ASITE
                MU6 WM6 HW1 MI6 ST6 V6 REL6 WF6);
        first [reflexivity| assumption]. }
    assert (PR16 : presFA AI F (winVA F) m1 m6).
    { apply (A_minvA.presF_armA AI F RNG s LA LBL m1 m6 W1 [] HP1 ASITE MU6 WM6 (ArmTopKitA.VS_warm F _ HW1)). intros iv []. }
    assert (PLP6 : 0 < Z.of_nat (length (d_prog d6))).
    { pose proof K06 as KK. unfold AKitDefs.dkeepA in KK. destruct KK as (X & _). rewrite X. exact PLP. }
    (* ==== new_stream(V): dsl_zalloc(V, 112) and the hooks' stores (the site NEWS) ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d6 s m6 c6) MC6) as (LA1 & LBL1 & errv1 & MO6).
    pose proof MO6 as (V1' & REL1' & WF1' & CH1 & SCR1 & HP6 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1
                       & SPC1 & MI1' & STK1 & AUX1 & RT1 & SZS1 & SW1 & SZV1' & GLOB1 & VH1 & PEN1).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply ImplAKit.implMDA_mono.
    { eapply (NEWS MSETF LR_FRAMEc LR_ARENA (AsanLawsA_r2.al_gs_frame _ _ LAWS) (AsanLawsA_r2.al_aci_dslc _ _ LAWS)
                (AsanLawsA_r2.al_aci_errno _ _ LAWS) ACI_GOTSTD ACI_STDC (AsanLawsA_r2.al_aci_auxv _ _ LAWS)
                (AsanLawsA_r2.al_aci_file _ _ LAWS) (AsanLawsA_r2.al_aci_buf _ _ LAWS) LR_FAR
                F RNG d6 s m6 c6 LA1 LBL1 errv1 (ac_sp F) FR fc);
        [ exact ASITE | exact FP | exact MO6 | exact ARS | exact STK1
        | unfold A_zallocA.ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A in *; lia
        | lia | clear - A32; Z.div_mod_to_equations; lia | ].
      unfold stk_shz0 in *.
      eapply (ShadowKitA.shz0_sub psegs m6 (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SZS1];
        unfold A_zallocA.ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A in *; lia. }
    cbv beta. intros [ok d4] s4' RNG4 ms4 [FPLE4 PO4].
    destruct PO4 as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m4 & -> & ZC & VH4
                     & CASE).
    pose proof ZC as (MI4 & STA4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & RT4 & SZ4 & SW4 & SZV4 & GS4
                      & FRK4 & PR64 & ZP4).
    pose proof PEN1 as (PEN1m & PEN1r).
    assert (PEN4mK : forall L' RNG' st' LB', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L' RNG' st' LB' m4 ->
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m4).
    { intros L' RNG' st' LB' HP4. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
      all: first [ exact ASITE | exact ZP4 | exact HP6 | exact HP4 | exact PEN1m | exact (AsanLawsA_r2.al_aci_ssp _ _ LAWS)
                 | exact (AsanLawsA_r2.al_aci_bufh _ _ LAWS) | exact (AsanLawsA_r2.al_aci_rseg _ _ LAWS)
                 | exact ACI_GOTSTD | exact ACI_STDC | exact (AsanLawsA_r2.al_aci_auxv _ _ LAWS)
                 | exact (AsanLawsA_r2.al_aci_file _ _ LAWS) | exact (AsanLawsA_r2.al_aci_buf _ _ LAWS)
                 | exact (AsanLawsA_r2.al_aci_dslc _ _ LAWS) | exact (AsanLawsA_r2.al_aci_errno _ _ LAWS) ]. }
    assert (PEN4r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_rng RNG4)
      by (eapply A_minvA.penvA_rng_mono; [exact FPLE4| exact PEN1r]).
    assert (FK4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le; exact FPLE4).
    assert (PR14 : presFA AI F (winVA F) m1 m4) by (eapply (ASpPres.presFA_trans AI); [exact PR16| exact PR64]).
    assert (FP4 : fpA F RNG4) by (fpAk FK4; exact FP).
    pose proof FP4 as (FSTK4 & _).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU3_RET_NEW)) with (wz AU3_RET_NEW)
      by (apply bv_eq; vm_compute; reflexivity).
    destruct ok; cbn [fst snd negb].
    2: { (* ======== no stream: s4 = 2, + 0x28d8, the generic tail with rc 2 (AU_A05 l.446-466); abstracted for      ======== *)
      abstract (
      destruct CASE as (-> & -> & V4 & CH4 & SCR4 & HP4 & LR4);
      assert (MC4 : MemInvAc LIB hp AI glob_shzA F RNG4 d6 s4' m4 c6)
        by (apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG4 d6 s4' m4 c6)); exists LA1, LBL1, errv1;
            split; [exact V4|]; split; [exact REL1'|]; split; [exact WF1'|]; split; [exact CH4|]; split; [exact SCR4|];
            split; [exact HP4|]; split; [exact LR4|]; split; [exact AEF4|]; split; [exact SO4|];
            split; [exact PAY4|]; split; [exact CFG4|]; split; [exact IB11|]; split; [exact IB21|]; split; [exact IB31|];
            split; [exact ERR4|]; split; [exact UP4|]; split; [exact MI4|]; split; [exact STA4|]; split; [exact AUX4|];
            split; [exact RT4|]; split; [exact SZ4|]; split; [exact SW4|]; split; [exact SZV4|]; split; [exact GS4|];
            split; [exact VH4|]; split; [exact (PEN4mK _ _ _ _ HP4)| exact PEN4r]);
      apply A_hsiteA.implMDA_retD';
      eapply (au3_null FR fc);
      pose proof (LF.pslotsA_presFA AI F (winVA F) m1 m4 S1SP SLT47 NWs PR14 PSL1) as PSL4;
      pose proof (LF.pscratchA_presFA AI F (winVA F) m1 m4 AOK S1SP SLT47 NWs NWf PR14 PSC1) as PSC4;
      pose proof (HN.hn_cell_keepA AI F m1 m4 (ac_s1 F + 360) _ ASITE PR14 ltac:(lia) ltac:(lia) C1c) as C14;
      eapply (au3_back FR fc _ RNG4 m4 (ac_s1 F) (wz (ac_fr F + 160)) (wz (Z.of_N 3)));
        [ lia | lia | exact MI4 | exact (L5T.slot368A F m4 PSL4)
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK4| unfold ARM_STACK_A in *; lia| lia]
        | exact C14
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK4| unfold ARM_STACK_A in *; lia| lia] | ];
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done; cbv beta iota;
      replace (wz AU3_ACCT0) with (wz acct_tailK_r2.A_TAIL_GENERIC) by (apply bv_eq; vm_compute; reflexivity);
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_SKIP with 2;
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [| intros ms'' H''; split; [exact FK4| exact H'']];
      eapply (APP.acct_post_generic_r2A LIB hp AI glob_shzA LR_FRAMEc LR_VM (AsanLawsA_r2.al_gs_frame _ _ LAWS)
                (AsanLawsA_r2.al_aci_file _ _ LAWS) (AsanLawsA_r2.al_aci_buf _ _ LAWS) F RNG4 3%N d d6 m m4 s4' _ 2);
      unfold AP.acct_preA;
      split; [exact AOK|]; split; [exact S1SP|]; split; [exact SLT|]; split; [exact FP4|];
      split; [exact NOK|]; split; [exact NLE|]; split; [exact NSK|]; split; [lia|]; split; [cbn; lia|];
      split; [exact MC4|]; split; [exact PSL4|]; split; [exact PSC4|];
      split; [eapply (LF.presFA_trans AI); [exact PRA01| eapply (LF.presFA_widen AI F); [exact (LF.winVA_arm F)| exact PR14]]|];
      split; [exact DI6|];
      split; [eapply (mf_arm_frame 0); [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia]| exact FRM]). }
    (* ======== the arena block granted: the parameters, the plain test, the init call, the tail ======== *)
    destruct CASE as (p & A & -> & -> & BR & LIVE & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & BLK4 & RA4 & RSA4).
    change (16 + 112) with 128 in *.
    pose proof (A_sitesA.zgrantA_fields d6 p 128) as (EA5 & EH5 & ET5 & EB5 & EP5 & EC5 & EL5).
    set (c5 := A_sitesA.zgrowA_c c6 A 128) in *.
    set (d5 := A_zallocA.zgrantA d6 p 128) in *.
    pose proof REPL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
    pose proof LR4 as (HA & LX4).
    assert (LX4c : LibRepA.librepAx srep_defA srep_infA trepA tfpA m4 d6 (pws c5) LA1 LBL1 HA)
      by (unfold c5; rewrite pws_zgrowA3; exact LX4).
    assert (LX4a : LibRepA.librepAx srep_defA srep_infA trepA tfpA m4 d6 (pws c5) ((p, A, 128) :: LA1) LBL1 HA).
    { eapply LibRepAP.lrx_arenaA;
        first [exact SDF | exact SIF | exact SDM | exact SIM | exact TRF | exact TFP | exact TRA | exact TRC | exact TRB | exact LX4c]. }
    assert (LX4g : LibRepA.librepAx srep_defA srep_infA trepA tfpA m4 d5 (pws c5) ((p, A, 128) :: LA1) LBL1 HA).
    { eapply LibRepAP.lrx_vmA;
        first [exact SDF | exact SIF | exact SDM | exact SIM | exact TRF | exact TFP | exact TRA | exact TRC | exact TRB
              | exact LX4a | exact EH5 | exact ET5 | exact EB5 | exact EA5 | (symmetry; exact EH5) | (symmetry; exact ET5)
              | (symmetry; exact EB5)]. }
    assert (MO5 : MemInvAo (LibRepA.librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG4 d5 s4' m4 c5
                    ((p, A, 128) :: LA1) LBL1 errv1).
    { split; [exact V4|]. split; [exact REL4|]. split; [exact WF4|]. split; [exact CH4|]. split; [exact SCR4|].
      split; [exact HP4|]. split; [exact LX4g|]. split; [exact AEF4|]. split; [exact SO4|].
      split; [exact PAY4|]. split; [exact CFG4|]. split; [exact IB11|]. split; [exact IB21|]. split; [exact IB31|].
      split; [exact ERR4|]. split; [exact UP4|]. split; [exact MI4|]. split; [exact STA4|]. split; [exact AUX4|].
      split; [exact RT4|]. split; [exact SZ4|]. split; [exact SW4|]. split; [exact SZV4|]. split; [exact GS4|].
      split; [exact VH4|]. split; [exact (PEN4mK _ _ _ _ HP4)| exact PEN4r]. }
    assert (MF05 : mf 0 d d5).
    { replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MF06| apply mf_zgrant3A; exact (mf_pcfe _ _ _ MF6)| lia| lia]. }
    assert (DI5' : dinv d5) by (apply A_sitesA.zgrantA_dinv; [exact DI6| lia| exact LIVE]).
    assert (PLP5 : 0 < Z.of_nat (length (d_prog d5))) by (change (d_prog d5) with (d_prog d6); exact PLP6).
    (* the states and V's record as VARIABLES from here (AU_A05 l.298-303: the kernel must not unfold the readers) *)
    clearbody c5 d5 c6.
    (* ---- the model's parameters as the walk's ---- *)
    pose proof (U_u8.u8_val_range (L5T.u5_vsA c 0) P) as B0. pose proof (U_u8.u8_val_range (L5T.u5_vsA c 1) P) as B1.
    pose proof (U_u8.u8_val_range (L5T.u5_vsA c 2) P) as B2. pose proof (U_u8.u8_val_range (L5T.u5_vsA c 3) P) as B3.
    pose proof (U_u8.u8_val_range (L5T.u5_vsA c 4) P) as B4.
    destruct (dnew_args3 _ _ _ _ _ B0 B1 B2 B3 B4) as (EL & EM & ES & EW).
    rewrite EL, EM, ES, EW. fold (wb3A c P).
    pose proof (Z.mod_pos_bound (u8_val (L5T.u5_vsA c 0) P) 12 ltac:(lia)) as M12.
    pose proof (Z.mod_pos_bound (u8_val (L5T.u5_vsA c 1) P) 11 ltac:(lia)) as M11.
    pose proof (Z.mod_pos_bound (u8_val (L5T.u5_vsA c 2) P) 6 ltac:(lia)) as M6.
    pose proof (wb3A_range c P) as WBR.
    set (b0 := u8_val (L5T.u5_vsA c 0) P) in *. set (b1 := u8_val (L5T.u5_vsA c 1) P) in *.
    set (b2 := u8_val (L5T.u5_vsA c 2) P) in *. set (wb := wb3A c P) in *.
    clearbody b0 b1 b2 wb.
    (* ==== back from new_stream (a0 = s <> 0): s4 = s ; level, memLevel, strategy ; the plain flag ==== *)
    apply A_zallocA.implMDA_prefix.
    rewrite <- KFV.
    eapply (au3_par FR fc _ RNG4 m4 (A + 16) b0 b1 b2);
      [ pose proof BR as (BK & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK; lia
      | exact B0 | exact B1 | exact B2 | ].
    intros z10 z11' z12' z13' z14'.
    destruct kf.
    - (* plain: deflateInit_, its pure tail call into deflateInit2_ at (15, 8, 0) *)
      (* au3_i1 quantifies x21 (s5) unused (its statement writes wz fl there): one stray word goal *)
      eapply (au3_i1 FR fc _ RNG4 m4 1 (A + 16)); [exact (wz 0)| lia|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      abstract (eapply (au3_tailA F RNG RNG4 d d6 d5 s4' m m1 m4 c5 p A LA1 LBL1 errv1 HA true
                (b0 mod 12 - 2) (b1 mod 11) (b2 mod 6) wb t0' t1' t2' s0 t3' t4' t5' t6' FR fc);
        [ exact AOK | exact S1SP | exact SLT | exact FP | exact FK4 | exact MO5 | exact LX4c
        | first [exact ET5 | symmetry; exact ET5 | match goal with |- ?G => idtac "DBGF1" G; fail end]
        | first [exact EH5 | symmetry; exact EH5 | match goal with |- ?G => idtac "DBGF2" G; fail end]
        | first [exact EB5 | symmetry; exact EB5 | match goal with |- ?G => idtac "DBGF3" G; fail end]
        | exact DI5' | exact PLP5 | exact MF05 | exact ROOM | exact NOK | exact NLE | exact NSK
        | exact PSL1 | exact PSC1 | exact C1c | exact PRA01 | exact PR14
        | lia | lia | lia | exact WBR | exact BR | exact BLK4 | exact RA4 | exact RSA4 | exact FRM | exact ARS ]).
    - (* not plain: + 0x2854 deflateInit2_(s, level, 8, wb, ml, st, "1.4", 112) *)
      eapply (au3_i2 FR fc _ RNG4 m4 (A + 16)).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      abstract (eapply (au3_tailA F RNG RNG4 d d6 d5 s4' m m1 m4 c5 p A LA1 LBL1 errv1 HA false
                (b0 mod 12 - 2) (b1 mod 11) (b2 mod 6) wb t0' t1' t2' s0 t3' t4' t5' t6' FR fc);
        [ exact AOK | exact S1SP | exact SLT | exact FP | exact FK4 | exact MO5 | exact LX4c
        | first [exact ET5 | symmetry; exact ET5] | first [exact EH5 | symmetry; exact EH5] | first [exact EB5 | symmetry; exact EB5]
        | exact DI5' | exact PLP5 | exact MF05 | exact ROOM | exact NOK | exact NLE | exact NSK
        | exact PSL1 | exact PSC1 | exact C1c | exact PRA01 | exact PR14
        | lia | lia | lia | exact WBR | exact BR | exact BLK4 | exact RA4 | exact RSA4 | exact FRM | exact ARS ]).
  Qed.

End DefNewCoreA.
(** ---- the row statement (      D17b/DUAU/Tr2/Seg/AU_A03.v         , RA-1 edition 2) AT THE AU INSTANCE:
   librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA.
   def_new_coreA above is over the four reps; here every Section hypothesis is the same statement at that instance
   (         's AU_A14 InfNewInstA, word for word but            's     changes of            D2W, NSITE_Qd, ERRMSGS;
   SREP_D is the identity here, as AU_A14's SRINF). ---- *)
Section DefNewInstA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation SDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA.
  #[local] Abbreviation SIA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA.
  #[local] Abbreviation TRA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA.
  #[local] Abbreviation TFA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
  #[local] Abbreviation LIBA := (LibRepA.librepA SDA SIA TRA TFA).
  #[local] Abbreviation HPA := LibRepA.hpA.

  Hypothesis Z3 : zstepD 3%N = ZArmsGen.op_def_new (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, LIBA m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIBA m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, LIBA m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIBA m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis REPL : LibRepA.rep_lawsA SDA SIA TRA TFA.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> LIBA m b ps LA LBL -> LIBA m d ps ((p, A, n) :: LA) LBL.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis LR_FAR : forall m d ps LA LBL, LIBA m d ps LA LBL ->
    rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [C1 (Z_to_bv 8 1)].
  Hypothesis NEWS : new_stream_siteA_r2.new_stream_siteA_r2_stmt RESV LIBA HPA AI glob_shzA.
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis D2W : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.deflateInit2_stmtA AI RESV.
  Hypothesis VERS : forall m, Mem.mem_inv psegs m -> glob_shzA m ->
    Mem.bytes_at psegs m A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.
  Hypothesis PI : A_hputLS.PEND_INTRO_A SDA SIA TRA TFA.
  Hypothesis HPUT : A_hputLS.hput_siteLA_stmt SDA SIA TRA TFA HPA AI glob_shzA
                      (zkillD_def (amallocD RESV) afreeD) (zkillD_inf (amallocD RESV) afreeD).
  Hypothesis NSITE_P : forall o pv n nb,
    note_siteA_r2.note_siteA_r2_stmt (A_hputLS.librepPendA SDA SIA TRA TFA o pv n nb) HPA AI glob_shzA.
  Hypothesis LVM : forall HA m (d d' : DS) ps LA LBL, LibRepA.librepAx SDA SIA TRA TFA m d ps LA LBL HA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    LibRepA.librepAx SDA SIA TRA TFA m d' ps LA LBL HA.
  Hypothesis NSITE_Qd : forall HA q ma, note_siteA_r2.note_siteA_r2_stmt (librepQdA SDA SIA TRA TFA HA q ma) HPA AI glob_shzA.
  Hypothesis NMSG_H : forall HA, A_notemsgS.note_msg_siteAo_stmt (LibRepA.librepAH SDA SIA TRA TFA HA) HPA AI glob_shzA.
  Hypothesis ERRMSGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsA.errmsgs_lawA glob_shzA.
  Hypothesis BK3 : ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 3%N.
  Hypothesis BKK3 : ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 3%N.



  Theorem AU_A03_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A03.AU_A03_stmt
                           RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A03.AU_A03_stmt.
    eapply ArmBudA.arm_stmtAxB_of0; [exact BK3| exact BKK3|].
    eapply def_new_coreA; first [eassumption | exact (fun m L HA pv z st H => H)].
  Qed.
End DefNewInstA.
