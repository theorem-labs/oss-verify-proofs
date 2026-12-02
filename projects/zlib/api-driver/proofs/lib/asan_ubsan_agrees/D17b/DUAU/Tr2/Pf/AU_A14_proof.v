(*                       ROW AU_A14 = arm 14 (inf_new) on the r2 ASan+UBSan build (pin         ), ArmStmtA r5, the row
   statement                  edition 2 at the RA-1 edition-2 AU instance. ONE text in three parts, each under its own
   imports: (1) the walk (published alone         , verbatim here), (2) the head (dsl_u8 x2, dsl_flag, the mode switch)
   and the model of arm 14, (3)     helpers, the tail (init / note / hput or note_msg / the join), the core over the four
   reps and the row theorem AU_A14_proof at the instance. Section hypotheses:                    design (B), the 11-15 Both
   DUA/Sp/A_infnewA list, site statements as hypotheses. Symbol + offset only. *)

(* ======================================================================================= *)
(* PART 1: the walk                                                                        *)
(* ======================================================================================= *)
(*                      (              reclaim       ,      /      /    ): the machine pieces of ARM 14 (OP_INF_NEW) inlined in
   target_run on the r2 ASAN+UBSAN pin (            api-driver.asan-ubsan, lps         ), in the footprint model
   (LibA.ExecF.evtF, DUA/Sp/FpKitA). WALK FIRST: the proof of AU_A14 waits on the AU proof library (    ).
   Cut and proof steps: the r2 UBSan twin's pieces u14_w_* (                        , U_A14_proof.v l.137-433), carried to the
   AU offsets and registers; the AU form of            's AU_A07 walk (        ).              's released sketch
   (src_au/AU_A14_walk.v, never compiled) was read for the listing only.
   The r2 AU listing (function-relative; my au/dis/arm14*.dis):
     +0xa4c  mv a0,s10 ; jal dsl_u8                                                                  (au14_s0)
     +0xa54  and s3,a0,7 ; mv a0,s10 ; jal dsl_u8                                                    (au14_s1)
     +0xa60  zext.b ; li 205 ; mul ; srl 10 ; sll 2 ; subw ; subw s2 (= b2 mod 5) ; mv a0,s10 ; jal dsl_flag (au14_s2)
     +0xa84  zext.b a1,s2 ; li a2,1 ; mv s2,a0 (plain) ; the mode switch (+0xa90 .. +0xab4, +0x2570 .. +0x2584, +0x28e8,
             +0x28f0) -> s3 = windowBits ; +0x28f4 mv a0,s10 ; jal new_stream                         (au14_mode)
     +0x28fc beqz a0 -> +0x35ec (rc = 2, the tail)                                                   (au14_null)
             mv s4,a0 ; beqz s2 -> +0x2928 ; plain: inflateInit_(s, "1.4", 112)                       (au14_i1)
             +0x2928 not plain: inflateInit2_(s, wb, "1.4", 112)                                       (au14_i2)
     +0x291c mv s5,a0 ; li s3,15 ; j +0x2944 ; dsl_note(V, fmt, wb, plain, rc)                        (au14_n1)
     +0x2940 mv s5,a0 ; +0x2944 dsl_note(V, fmt, wb, plain, rc)                                       (au14_n2)
     +0x2960 beqz s5: rc = 0 -> +0x2978 dsl_hput(V, 4, s, wb + 64)                                    (au14_ok)
                      rc <> 0 -> note_msg(V, s)                                                       (au14_err)
     +0x2970 li s4,1 ; j +0x2990 ; ld s5,368(s1) ; j +0x35f0                                          (au14_msgback)
     +0x298c li s4,0 ; ld s5,368(s1) ; j +0x35f0                                                      (au14_putback)
   +0xaac (j +0x28e8 when the mode byte is 1 after bnez) is never reached. The accounting tail (+0x35ec / +0x35f0 .. the join
   +0x3648) is not in this file.
   Registers (D17b/DUAU/Tr2/ArmStmtA.arm_regsA;            item 9): s1 = the slot base (slot 368 = the reload of s5 = F + 160),
   s10 = V, s4 = the rc for the tail. The arm's own code makes no memory access but that reload, and has no sanitizer site
   (AU_A14.v: ub 0, asan 0).
   Strings by content (    ;                    , a copy of          's): "1.4" = AddrAU.d___str__43,
   "inf_new wb=%d plain=%d rc=%d\n" = AddrAU.d___str__56. windowBits = the model's ZArmsGen.iwb_of (8 + k) (Z.to_N md)
   (RULING      no copy under a new name). *)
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
Definition AU14_ENTRY : Z := (addr! (AddrAU.f_target_run + 0xa4c)).       (** = ArmStmtA.A_ARM_ENTRY 14 *)
Definition AU14_RET_U8A : Z := (addr! (AddrAU.f_target_run + 0xa54)).     (** ra of the first jal dsl_u8 *)
Definition AU14_RET_U8B : Z := (addr! (AddrAU.f_target_run + 0xa60)).     (** ra of the second jal dsl_u8 *)
Definition AU14_RET_FLAG : Z := (addr! (AddrAU.f_target_run + 0xa84)).    (** ra of the jal dsl_flag *)
Definition AU14_RET_NEW : Z := (addr! (AddrAU.f_target_run + 0x28fc)).    (** ra of the jal new_stream *)
Definition AU14_RET_INIT : Z := (addr! (AddrAU.f_target_run + 0x291c)).   (** ra of the jal inflateInit_ *)
Definition AU14_RET_INIT2 : Z := (addr! (AddrAU.f_target_run + 0x2940)).  (** ra of the jal inflateInit2_ *)
Definition AU14_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x2960)).   (** ra of the jal dsl_note *)
Definition AU14_RET_MSG : Z := (addr! (AddrAU.f_target_run + 0x2970)).    (** ra of the jal note_msg *)
Definition AU14_RET_HPUT : Z := (addr! (AddrAU.f_target_run + 0x298c)).   (** ra of the jal dsl_hput *)
Definition AU_RC2 : Z := (addr! (AddrAU.f_target_run + 0x35ec)).          (** the tail's rc = 2 entry *)
Definition AU_ACCT0 : Z := (addr! (AddrAU.f_target_run + 0x35f0)).        (** the tail after the rc clamp *)
Definition AU14_ZVER : Z := AddrAU.d___str__43.                           (** "1.4" (ZLIB_VERSION) *)
Definition AU14_FMT : Z := AddrAU.d___str__56.                            (** "inf_new wb=%d plain=%d rc=%d\n" *)

Local Ltac unf := unfold AU14_ENTRY, AU14_RET_U8A, AU14_RET_U8B, AU14_RET_FLAG, AU14_RET_NEW, AU14_RET_INIT, AU14_RET_INIT2,
                         AU14_RET_NOTE, AU14_RET_MSG, AU14_RET_HPUT, AU_RC2, AU_ACCT0, AU14_ZVER, AU14_FMT in *.

(** a bit-vector equation in one byte variable [b], by enumeration of the 256 bytes (           's U_A14_proof.v l.121) *)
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
  (** ** + 0xa4c: the first operand byte *)
  (* ===================================================================== *)
  Lemma au14_s0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU14_RET_U8A) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU14_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep. exact K.
  Qed.

  (* ===================================================================== *)
  (** ** + 0xa54: back from dsl_u8 with byte 1: s3 = b1 & 7 ; the second byte *)
  (* ===================================================================== *)
  Lemma au14_s1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (b1 : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= b1 < 256 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU14_RET_U8B) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz (b1 mod 8)) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b1) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU14_RET_U8A) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros B1 K. unf.
    (* and s3,a0,7 *)
    zstep.
    assert (KK : forall w19 : word, w19 = wz (b1 mod 8) ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b1) x11 x12 x13 x14 x15 x16 x17
                                x18 w19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0xa58))) fc None m (seg_rom psegs))).
    { intros w19 ->. (* mv a0,s10 ; jal dsl_u8 *) zstep. zstep. exact K. }
    eapply KK. clear KK K. byte_eq b1 B1.
  Qed.

  (* ===================================================================== *)
  (** ** + 0xa60: back from dsl_u8 with byte 2: s2 = b2 mod 5 (205 multiply) ; the flag *)
  (* ===================================================================== *)
  Lemma au14_s2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (b2 : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= b2 < 256 ->
    (forall z11 z12 : word,
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU14_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) z11 z12 x13 x14 x15 x16 x17
                                 (wz (b2 mod 5)) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_flag) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b2) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU14_RET_U8B) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros B2 K. unf.
    (* zext.b a1,a0 ; li a2,205 ; mul a1,a1,a2 ; srl a1,a1,10 ; sll a2,a1,2 ; subw a0,a0,a1 ; subw s2,a0,a2 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    assert (KK : forall w18 w10 z11 z12 : word, w18 = wz (b2 mod 5) ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 z11 z12 x13 x14 x15 x16 x17
                                w18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0xa7c))) fc None m (seg_rom psegs))).
    { intros w18 w10 z11 z12 ->. (* mv a0,s10 ; jal dsl_flag *) zstep. zstep. apply K. }
    eapply KK. clear KK K. byte_eq b2 B2.
  Qed.

  (* ===================================================================== *)
  (** ** + 0xa84: back from dsl_flag: s2 = plain ; the mode switch -> s3 = windowBits ; new_stream *)
  (* ===================================================================== *)
  Lemma au14_mode : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (k md fl : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= k < 8 -> 0 <= md < 5 ->
    (forall z11 z12 : word,
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU14_RET_NEW) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) z11 z12 x13 x14 x15 x16 x17
                                 (wz fl) (wz (ZArmsGen.iwb_of (8 + k) (Z.to_N md))) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_new_stream) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz fl) x11 x12 x13 x14 x15 x16 x17
                              (wz md) (wz k) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU14_RET_FLAG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K8 M5 K. unf.
    assert (KB : 0 <= k < 256) by lia.
    (* + 0x28f4: mv a0,s10 ; jal new_stream, from any s3 = the windowBits *)
    assert (KK : forall (w19 w10 z11 z12 : word), w19 = wz (ZArmsGen.iwb_of (8 + k) (Z.to_N md)) ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 z11 z12 x13 x14 x15 x16 x17
                                (wz fl) w19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x28f4))) fc None m (seg_rom psegs))).
    { intros w19 w10 z11 z12 ->. zstep. zstep. apply K. }
    clear K.
    assert (MD : md = 0 \/ md = 1 \/ md = 2 \/ md = 3 \/ md = 4) by lia.
    destruct MD as [->|[->|[->|[->| ->]]]].
    - (* mode 0: zext.b ; li ; mv ; bge (taken) ; add s3,s3,8 ; bnez a1 (not taken) ; j + 0x28f4 *)
      zbF. zbF. zbF. zbF. zbF. zbF. zbF.
      eapply KK. byte_eq k KB.
    - (* mode 1: ... bnez a1 (taken) ; li a0,1 ; beq (taken) ; neg s3,s3 ; j + 0x28f4 *)
      zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF.
      eapply KK. byte_eq k KB.
    - (* mode 2: bge (not taken) ; j + 0x2570 ; li a0,2 ; beq (taken) ; + 0x28f0 add s3,s3,24 *)
      zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF.
      eapply KK. byte_eq k KB.
    - (* mode 3: ... beq (not taken) ; li a0,3 ; bne (not taken) ; add s3,s3,40 ; j + 0x28f4 *)
      zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF.
      eapply KK. byte_eq k KB.
    - (* mode 4: ... bne (taken) ; + 0x28e8 li s3,0 ; j + 0x28f4 *)
      zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF. zbF.
      eapply KK. byte_eq k KB.
  Qed.

  (* ===================================================================== *)
  (** ** + 0x28fc: back from new_stream *)
  (* ===================================================================== *)
  (** the arena refused (a0 = 0): beqz a0 -> + 0x35ec (rc = 2, the tail) *)
  Lemma au14_null : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU_RC2) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU14_RET_NEW) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    zbF. exact K.
  Qed.

  (** granted (a0 = s <> 0), plain: s4 = s ; inflateInit_(s, "1.4", 112) *)
  Lemma au14_i1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (sv : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < sv < 2^64 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU14_RET_INIT) x2 x3 x4 x5 x6 x7 x8 x9 (wz sv) (wz AU14_ZVER) (wz 112) x13 x14 x15 x16 x17
                              (wz 1) x19 (wz sv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_inflateInit_) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz sv) x11 x12 x13 x14 x15 x16 x17
                              (wz 1) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU14_RET_NEW) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SV K. unf.
    (* beqz a0 (not taken) ; mv s4,a0 ; beqz s2 (not taken) *)
    zbF. zbF. zbF.
    (* + 0x2910 li a2,112 ; mv a0,s4 ; jal inflateInit_, from any a1 = "1.4" *)
    assert (KK : forall (w10 w11 : word), w11 = wz AddrAU.d___str__43 ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 w11 x12 x13 x14 x15 x16 x17
                                (wz 1) x19 (wz sv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x2910))) fc None m (seg_rom psegs))).
    { intros w10 w11 ->. zbF. zbF. zbF. exact K. }
    (* auipc a0 ; add a1,a0,-548 *)
    zbF. zbF. eapply KK. apply bv_eq; vm_compute; reflexivity.
  Qed.

  (** granted, not plain: s4 = s ; inflateInit2_(s, wb, "1.4", 112) *)
  Lemma au14_i2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (sv : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < sv < 2^64 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU14_RET_INIT2) x2 x3 x4 x5 x6 x7 x8 x9 (wz sv) x19 (wz AU14_ZVER) (wz 112) x14 x15 x16 x17
                              (wz 0) x19 (wz sv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_inflateInit2_) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz sv) x11 x12 x13 x14 x15 x16 x17
                              (wz 0) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU14_RET_NEW) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SV K. unf.
    (* beqz a0 (not taken) ; mv s4,a0 ; beqz s2 (taken: + 0x2928) *)
    zbF. zbF. zbF.
    (* + 0x2930 li a3,112 ; mv a0,s4 ; mv a1,s3 ; jal inflateInit2_, from any a2 = "1.4" *)
    assert (KK : forall (w10 w12 : word), w12 = wz AddrAU.d___str__43 ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 x11 w12 x13 x14 x15 x16 x17
                                (wz 0) x19 (wz sv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x2930))) fc None m (seg_rom psegs))).
    { intros w10 w12 ->. zbF. zbF. zbF. zbF. exact K. }
    (* auipc a0 ; add a2,a0,-580 *)
    zbF. zbF. eapply KK. apply bv_eq; vm_compute; reflexivity.
  Qed.

  (* ===================================================================== *)
  (** ** back from the init: s5 = rc ; the note's arguments ; jal dsl_note *)
  (* ===================================================================== *)
  (** + 0x291c (plain): mv s5,a0 ; li s3,15 ; j + 0x2944 ; the arguments *)
  Lemma au14_n1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU14_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz AU14_FMT) (wz 15) x18 x10 x15 x16 x17
                              x18 (wz 15) x20 x10 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU14_RET_INIT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* mv s5,a0 ; li s3,15 ; j + 0x2944 *)
    zbF. zbF. zbF.
    (* + 0x294c mv a0,s10 ; mv a2,s3 ; mv a3,s2 ; mv a4,s5 ; jal dsl_note, from any a1 = the format *)
    assert (KK : forall (w10 w11 : word), w11 = wz AddrAU.d___str__56 ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 w11 x12 x13 x14 x15 x16 x17
                                x18 (wz 15) x20 x10 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x294c))) fc None m (seg_rom psegs))).
    { intros w10 w11 ->. zbF. zbF. zbF. zbF. zbF. exact K. }
    (* auipc a0 ; add a1,a0,480 *)
    zbF. zbF. eapply KK. apply bv_eq; vm_compute; reflexivity.
  Qed.

  (** + 0x2940 (not plain): mv s5,a0 ; the arguments *)
  Lemma au14_n2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU14_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz AU14_FMT) x19 x18 x10 x15 x16 x17
                              x18 x19 x20 x10 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU14_RET_INIT2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unf.
    (* mv s5,a0 *)
    zbF.
    assert (KK : forall (w10 w11 : word), w11 = wz AddrAU.d___str__56 ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 w10 w11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x10 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x294c))) fc None m (seg_rom psegs))).
    { intros w10 w11 ->. zbF. zbF. zbF. zbF. zbF. exact K. }
    (* auipc a0 ; add a1,a0,480 *)
    zbF. zbF. eapply KK. apply bv_eq; vm_compute; reflexivity.
  Qed.

  (* ===================================================================== *)
  (** ** + 0x2960: back from the note: the rc test *)
  (* ===================================================================== *)
  (** rc = 0: + 0x2978 dsl_hput(V, 4, s, wb + 64) *)
  Lemma au14_ok : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (wb : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= wb < 2^31 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU14_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 4) x20 (wz (wb + 64)) x14 x15 x16 x17
                              x18 (wz wb) x20 (wz 0) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_hput) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz wb) x20 (wz 0) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU14_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros WB K. unf.
    (* beqz s5 (taken: + 0x2978) *)
    zbF.
    (* + 0x297c li a1,4 ; mv a0,s10 ; mv a2,s4 ; jal dsl_hput, from any a3 = wb + 64 *)
    assert (KK : forall (w13 : word), w13 = wz (wb + 64) ->
      LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 w13 x14 x15 x16 x17
                                x18 (wz wb) x20 (wz 0) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (wz (addr! (AddrAU.f_target_run + 0x297c))) fc None m (seg_rom psegs))).
    { intros w13 ->. zbF. zbF. zbF. zbF. exact K. }
    (* add a3,s3,64 *)
    zbF. eapply KK. apply Z_to_bv_eqm. rewrite ?unsigned_lit_wrap, ?Z_to_bv_unsigned.
    unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
  Qed.

  (** rc <> 0: note_msg(V, s) *)
  Lemma au14_err : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (rcz : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 -> rcz <> 0 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU14_RET_MSG) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x20 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz rcz) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_note_msg) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz rcz) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU14_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RCR RN K. unf.
    (* beqz s5 (not taken) *)
    zstep.
    brF_f_by B0 ltac:(clear - B0 RCR RN; Z.div_mod_to_equations; lia). try clear B0.
    (* mv a0,s10 ; mv a1,s4 ; jal note_msg *)
    zbF. zbF. zbF. exact K.
  Qed.

  (* ===================================================================== *)
  (** ** back from note_msg / dsl_hput: s4 = the rc flag ; s5 reloaded from slot 368 ; j + 0x35f0 *)
  (* ===================================================================== *)
  Lemma au14_msgback : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (S1 s368 : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 376 <= 2^64 -> 0 <= s368 < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 368) [C8 (wz s368)] -> LibA.ExecF.rng RNG (S1 + 368) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz 1) (wz s368) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU_ACCT0) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU14_RET_MSG) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S10 S1B SR MI C368 R368 K. unf.
    (* li s4,1 ; j + 0x2990 ; ld s5,368(s1) ; j + 0x35f0 *)
    zbF. zbF. zbF. zbF. exact K.
  Qed.

  Lemma au14_putback : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (S1 s368 : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 376 <= 2^64 -> 0 <= s368 < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 368) [C8 (wz s368)] -> LibA.ExecF.rng RNG (S1 + 368) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz 0) (wz s368) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU_ACCT0) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU14_RET_HPUT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S10 S1B SR MI C368 R368 K. unf.
    (* li s4,0 ; ld s5,368(s1) ; j + 0x35f0 *)
    zbF. zbF. zbF. exact K.
  Qed.
End Seg.


(* ======================================================================================= *)
(* PART 2: the head and the model                                                          *)
(* ======================================================================================= *)
(*                      (              reclaim       ;            's design (B)       ): DRAFT of THE PROOF OF ROW AU_A14 = AU
   ARM 14 (OP_INF_NEW) of the r2 ASan+UBSan target_run, AU_A14_stmt (                 RA-1 edition 2: at the AU instance LIB /
   LibRepA.hpA). Route: the r2 UBSan proof of             (38998a3bf967, u14_head / n14_init_r2 / u14_exit / inf_new_core) on
   the AU vocabulary; the init / note / hput tail as the 11-15 AU A_new14TA.new14_tailA (IW1 / IW2 + A_hputLS.PEND_INTRO_A +
   HPUT), at the inlined AU arm (sp = ac_sp F, no dsl_step frame). PART 1: the head (entry .. new_stream's call). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2 dsl_flag_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS A_hsiteA ArmKit25A.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc.
Local Notation VAT := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT.
Local Notation VSIZE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE.
Local Notation mv_prog := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog.
Local Notation mv_prog_len := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len.
Local Notation set_pc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc.
Local Notation u8_pc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc.
Local Notation u8_val := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val.
Local Notation u8_pre := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre.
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

(** the two bytes' windowBits (the model's ZArmsGen.iwb_of,    ) and the plain flag, read off V's record [v] and the program [P]
    (the UBSan twin's wi_wbP, U_A14_proof.v l.545) *)
Definition v2 (v : vmc) : vmc := set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v))).
Definition wb14A (v : vmc) (P : list BvBase.byte) : Z :=
  ZArmsGen.iwb_of (8 + u8_val v P mod 8) (Z.to_N (u8_val (set_pc v (u8_pc v)) P mod 5)).

(** the flag's premise at the third call from the entry's (         's entry_sitesA gives [flag_ok c]): set_pc keeps
    V's bit fields *)
Lemma flag_ok_v2 : forall v, flag_ok v -> flag_ok (v2 v).
Proof. intros v H. unfold v2, set_pc. exact H. Qed.

Section Head.
  Context {rc : runConstT}.
  Hypothesis dsl_u8_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.
  Hypothesis dsl_flag_specA_r2 : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_specA_r2_stmt rc.

  (** THE HEAD (machine): target_run+0xa4c .. new_stream's entry: dsl_u8, dsl_u8, dsl_flag (the AU sites), the mode switch;
      the AU twin of            's u14_head, with the footprint facts the AU sites read *)
  Lemma au14_head : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32)
      (SP vA lo : Z) (v : vmc) (P : list BvBase.byte) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> Mem.mem_inv psegs m -> u8_pre vA v P -> flag_ok (v2 v) ->
    stk psegs m lo SP -> lo + 64 <= SP -> ATOP <= lo -> (SP <= vA \/ vA + VSIZE <= SP - 64) ->
    mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAU.img_hi <= vA ->
    rng RNG lo (SP - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG vA VSIZE ->
    rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) -> rng RNG (mv_prog v) (mv_prog_len v) ->
    rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (z5 z11 z12 z13 z14 z15 z16 z17 : word),
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584); (SP - 64, SP)] m m' -> wmono psegs m m' -> Mem.mem_inv psegs m' ->
       VAT psegs m' vA (flag_vmc (v2 v) P) -> u8ro psegs m' (mv_prog v) P -> stk psegs m' lo SP ->
       shbase_ok psegs m' -> shz0 psegs m' vA VSIZE -> shz psegs m' (mv_prog v) (mv_prog_len v) ->
       evtF psegs RNG Q (MS (mkR (wz AU14_RET_NEW) (wz SP) x3 x4 z5 x6 x7 x8 x9 (wz vA) z11 z12 z13 z14 z15 z16 z17
                                 (wz (flag_val (v2 v) P)) (wz (wb14A v P)) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_new_stream) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU14_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE FOK ST LO64 ATL SEP PLO PLEN SHB SZV SZP AMV AMP IHV RST RIM RV RVS RP RPS K.
    pose proof (U_u8.u8_val_range v P) as B1. pose proof (U_u8.u8_val_range (set_pc v (u8_pc v)) P) as B2.
    (* + 0xa4c: the first byte *)
    eapply (au14_s0 F fc vA).
    eapply ExecF.evtF_cut.
    { eapply (dsl_u8_specA_r2 RNG SP vA v P lo m F fc); try eassumption; lia. }
    intros ms1 PO1. destruct PO1 as (y1 & y11 & y12 & y13 & y14 & y15 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1 & SHB1 & SZV1 & SZP1).
    replace (MState.ret_pc (wz AU14_RET_U8A)) with (wz AU14_RET_U8A) by (apply bv_eq; vm_compute; reflexivity).
    (* + 0xa54: s3 = b1 mod 8 ; the second byte *)
    eapply (au14_s1 F fc vA _ _ m1 (u8_val v P)); [exact B1|].
    eapply ExecF.evtF_cut.
    { eapply (dsl_u8_specA_r2 RNG SP vA (set_pc v (u8_pc v)) P lo m1 F fc); try eassumption;
        try (apply U_u8.u8_pre_next; exact PRE); try lia. }
    intros ms2 PO2. destruct PO2 as (y1' & y11' & y12' & y13' & y14' & y15' & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
    replace (MState.ret_pc (wz AU14_RET_U8B)) with (wz AU14_RET_U8B) by (apply bv_eq; vm_compute; reflexivity).
    (* + 0xa60: s2 = b2 mod 5 ; the flag *)
    eapply (au14_s2 F fc vA _ _ m2 (u8_val (set_pc v (u8_pc v)) P)); [exact B2|]. intros z11 z12.
    eapply ExecF.evtF_cut.
    { eapply (dsl_flag_specA_r2 RNG SP vA (v2 v) P lo m2 F fc); try eassumption;
        try (unfold v2; apply U_u8.u8_pre_next, U_u8.u8_pre_next; exact PRE); try lia. }
    intros ms3 PO3. destruct PO3 as (x1' & z5' & z11' & z12' & z13' & z14' & z15' & z16' & z17' & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3
                                       & SHB3 & SZV3 & SZP3).
    replace (MState.ret_pc (wz AU14_RET_FLAG)) with (wz AU14_RET_FLAG) by (apply bv_eq; vm_compute; reflexivity).
    (* + 0xa84: s2 = plain ; the mode switch -> s3 = windowBits ; new_stream *)
    eapply (au14_mode F fc vA _ _ m3 (u8_val v P mod 8) (u8_val (set_pc v (u8_pc v)) P mod 5) (flag_val (v2 v) P));
      [pose proof (Z.mod_pos_bound (u8_val v P) 8 ltac:(lia)); lia
      | pose proof (Z.mod_pos_bound (u8_val (set_pc v (u8_pc v)) P) 5 ltac:(lia)); lia|].
    intros w11 w12.
    assert (S1 : sub_fp [(vA + 16, vA + 24); (SP - 16, SP)] [(vA + 16, vA + 24); (vA + 576, vA + 584); (SP - 64, SP)]).
    { intros x Hx. cbn in Hx |- *. lia. }
    eapply (K m3 z5' w11 w12 z13' z14' z15' z16' z17').
    - eapply munch_trans; [eapply munch_trans; [eapply munch_weaken; [exact S1| exact MU1]| eapply munch_weaken; [exact S1| exact MU2]]| exact MU3].
    - eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3].
    - exact MI3.
    - exact V3.
    - exact PB3.
    - exact ST3.
    - exact SHB3.
    - exact SZV3.
    - exact SZP3.
  Qed.
End Head.

(* ===================================================================== *)
(** ** the model side of the head: the two choice bytes (the AU twin of            's choices2_simO, U_A14_proof.v l.561,
    over VmRepA with A_hsiteA.u8_simA / choiceDA and ArmKit25A.dkeepA_trans) *)
(* ===================================================================== *)
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr
                             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation choiceDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA.
Local Notation dkeepA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dkeepA.

Lemma choices2_simA : forall (hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc),
  VmRepA.vm_rel hp PAY CFG d c -> VmRepA.vm_wf d ->
  let P := Stdio.to_bytes (DState.d_prog d) in
  VmRepA.vm_rel hp PAY CFG (snd (choiceDA 5 (snd (choiceDA 8 d)))) (v2 c)
  /\ VmRepA.vm_wf (snd (choiceDA 5 (snd (choiceDA 8 d))))
  /\ dkeepA d (snd (choiceDA 5 (snd (choiceDA 8 d))))
  /\ ZArmsGen.iwb_of (8 + Z.of_N (fst (choiceDA 8 d))) (fst (choiceDA 5 (snd (choiceDA 8 d)))) = wb14A c P.
Proof.
  intros hp PAY CFG d c REL WF P.
  assert (STEP : forall (n : N) (dd : DS) cc, VmRepA.vm_rel hp PAY CFG dd cc -> VmRepA.vm_wf dd -> DState.d_prog dd = DState.d_prog d ->
            (n =? 0)%N = false ->
            fst (choiceDA n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ VmRepA.vm_rel hp PAY CFG (snd (choiceDA n dd)) (set_pc cc (u8_pc cc))
            /\ VmRepA.vm_wf (snd (choiceDA n dd)) /\ dkeepA dd (snd (choiceDA n dd)) /\ DState.d_prog (snd (choiceDA n dd)) = DState.d_prog d).
  { intros n dd cc R W EP Hn. pose proof (A_hsiteA.u8_simA hp PAY CFG dd cc R W) as (A & R1 & W1 & K1).
    unfold choiceDA, A_hsiteA.choiceDA. destruct (A_hsiteS.u8DA dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
    split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|]. destruct K1 as [X _]. congruence. }
  destruct (STEP 8%N d c REL WF eq_refl eq_refl) as (F1 & R1 & W1 & K1 & E1).
  destruct (STEP 5%N _ _ R1 W1 E1 eq_refl) as (F2 & R2 & W2 & K2 & E2).
  rewrite F1, F2.
  pose proof (U_u8.u8_val_range c P) as B1. pose proof (U_u8.u8_val_range (set_pc c (u8_pc c)) P) as B2.
  split; [exact R2|]. split; [exact W2|].
  split; [eapply ArmKit25A.dkeepA_trans; [exact K1| exact K2]|].
  set (b1 := u8_val c P) in *. set (b2 := u8_val (set_pc c (u8_pc c)) P) in *.
  pose proof (Z.mod_pos_bound b1 8 eq_refl) as M1. pose proof (Z.mod_pos_bound b2 5 eq_refl) as M2.
  unfold wb14A. fold b1 b2. f_equal.
  - rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
  - rewrite Z2N.inj_mod by lia. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the model of arm 14 at the ASan allocator (the AU twin of            's n14_create_k / op_inf_new14_unfold /
    n14_init_eq, U_A14_proof.v l.468-494; = the 11-15 AU A_new14TA.inew_kA, l.130-143) *)
(* ===================================================================== *)
Section ModelA14.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Open Scope dmd_scope.
  #[local] Abbreviation MDA := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr DslZlib.zt DslZlib.zobj).

  Definition n14_create_kA (plain : bool) (wb0 : Z) : MDA Z :=
    let wb := if plain then 15 else wb0 in
    r <- ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD req_fa G0
           (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) (if plain then DEF_WBITS else wb)) ;;
    let '(os, zr) := r in
    znote (ptr:=AsanCtrl.aptr) ModelA.psa_so ModelA.set_so_psa
      (s"inf_new wb=" ++ sdecZ wb ++ s" plain=" ++ sdecZ (if plain then 1 else 0) ++ s" rc=" ++ sdecZ (zr_rc zr) ++ nl) ;;;
    match os with
    | Some ist =>
        if zr_rc zr =? Z_OK then
          _ <- DslPrimD.dsl_hput DslZlib.Lz (z_killD (ZArmsD.zkillD_def (ModelA.amallocD RESV) ModelA.afreeD) (ZArmsD.zkillD_inf (ModelA.amallocD RESV) ModelA.afreeD))
                 K_INF (Some (ZO_inf (zr_strm zr) ist)) (wb + WB_BIAS) ;; DslPrimD.ret DSL_OK
        else (ZArmsGen.note_msg (ptr:=AsanCtrl.aptr) ModelA.psa_so ModelA.set_so_psa (zr_strm zr) ;;; DslPrimD.ret DSL_LIBERR)
    | None => ZArmsGen.note_msg (ptr:=AsanCtrl.aptr) ModelA.psa_so ModelA.set_so_psa (zr_strm zr) ;;; DslPrimD.ret DSL_LIBERR
    end.

  Lemma op_inf_new14_unfoldA : ZArmsGen.op_inf_new (ModelA.amallocD RESV) ModelA.afreeD ModelA.psa_so ModelA.set_so_psa =
    (bs <- DslPrimD.dsl_choice 8 ;; md <- DslPrimD.dsl_choice 5 ;;
     plain <- DslPrimD.dsl_flag ;;
     ok <- DslPrimD.dsl_zalloc (ModelA.amallocD RESV) DslZlib.Lz SIZEOF_z_stream ;;
     if negb ok then DslPrimD.ret DSL_SKIP
     else n14_create_kA plain (ZArmsGen.iwb_of (8 + Z.of_N bs) md)).
  Proof. reflexivity. Qed.

  Lemma n14_init_eqA : forall (plain : bool) wb0,
    ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD (T:=DslZlib.zt) (H:=DslZlib.zobj) req_fa G0
      (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) (if plain then DEF_WBITS else (if plain then 15 else wb0)))
    = ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD (T:=DslZlib.zt) (H:=DslZlib.zobj) req_fa G0
      (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) (if plain then DEF_WBITS else wb0)).
  Proof. intros [|] wb0; reflexivity. Qed.
End ModelA14.


(* ======================================================================================= *)
(* PART 3: helpers, the tail, the core, the row theorem                                    *)
(* ======================================================================================= *)
(*                       the core of AU_A14 = arm 14 (inf_new) on the r2 ASan+UBSan build,
   ArmStmtA r5 arm_stmtA 14, over the four reps (                   design (B): the 11-15 Both DUA/Sp/A_infnewA hypothesis
   list as Section hypotheses). Route: the inlined AU arm as          's AU_A25 end_A (head by the AU sites, closeVS,
   tail_generic + ArmTopKitA v2 exit_genA), the 11-15 A_new14TA tail (init / note / hput or note_msg) at the r2 frame.
   Symbol + offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateCarDef.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require P_fr_core P_aflag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres ShadowKitA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt A_i2wStmt A_i1wStmt A_ir2Stmt A_i2Stmt ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST of the vocabulary *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** ***     helpers (image-free; 11-15 Both DUA/Sp/A_infnewA l.107-141 and A_copyTA l.276-308, at the r2 DUAU names) *)
Lemma iwb_range14A : forall bs md, 0 <= bs < 8 -> (md < 5)%N -> -15 <= ZArmsGen.iwb_of (8 + bs) md <= 47.
Proof.
  intros bs md Hb Hm.
  assert (MD : md = 0%N \/ md = 1%N \/ md = 2%N \/ md = 3%N \/ md = 4%N) by lia.
  unfold ZArmsGen.iwb_of. destruct MD as [->|[->|[->|[->| ->]]]]; cbn [N.eqb Pos.eqb]; lia.
Qed.

Lemma wb14A_range : forall v P, -15 <= wb14A v P <= 47.
Proof.
  intros v P. unfold wb14A. apply iwb_range14A.
  - pose proof (u8_val_range v P). pose proof (Z.mod_pos_bound (u8_val v P) 8 ltac:(lia)). lia.
  - pose proof (u8_val_range (set_pc v (u8_pc v)) P).
    pose proof (Z.mod_pos_bound (u8_val (set_pc v (u8_pc v)) P) 5 ltac:(lia)). lia.
Qed.

Lemma mf_zgrant14A : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; first [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(** the decimal renderings' lengths (     DU/Sp/U_fr_note l.99-111, which       does not build) *)
Lemma udigits_aux_length14 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length14 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length14 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length14 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length14 (- v)). pose proof (udecZ_length14 v). destruct (v <? 0); cbn [length]; lia. Qed.

(** the note's line (dsl.c "inf_new wb=%d plain=%d rc=%d\n"; 11-15 A_new14TA l.85-110) *)
Definition inew_lineA (wb pl rcz : Z) : list Z :=
  DslBytes.s "inf_new wb="%string ++ sdecZ wb ++ DslBytes.s " plain="%string ++ sdecZ pl
  ++ DslBytes.s " rc="%string ++ sdecZ rcz ++ DslZlib.nl.

Lemma inew_lineA_len : forall wb pl rcz, 1 <= zlength (inew_lineA wb pl rcz) <= 239.
Proof.
  intros wb pl rcz. unfold inew_lineA, zlength, DslZlib.nl.
  pose proof (sdecZ_length14 wb) as L1. pose proof (sdecZ_length14 pl) as L2. pose proof (sdecZ_length14 rcz) as L3.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ pl). generalize dependent (sdecZ rcz). intros.
  rewrite !length_app. cbn [Datatypes.length DslBytes.s String.length]. lia.
Qed.

Lemma inew_lineA_bytes : forall wb pl rcz, Forall (fun ch => 0 <= ch < 256) (inew_lineA wb pl rcz).
Proof.
  intros wb pl rcz. unfold inew_lineA, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the note's three int arguments in a2 .. a4 as dsl_note reads them *)
Lemma args3_staticA : forall (a b c : Z) (x15 x16 x17 : word), -2^31 <= a < 2^31 -> -2^31 <= b < 2^31 -> -2^31 <= c < 2^31 ->
  note_siteA_r2.args_staticA ([wz a; wz b; wz c; x15; x16; x17] ++ [])
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i a;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i b;
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i c].
Proof.
  intros a b c x15 x16 x17 Ha Hb Hc. cbn [note_siteA_r2.args_staticA app note_siteA_r2.arg_staticA].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  assert (M : forall x, (x mod 18446744073709551616) mod 2^32 = x mod 2^32) by (intros x; Z.div_mod_to_equations; lia).
  rewrite !M. repeat split; lia.
Qed.

(** dsl_hput's D-state shape is an mf 0 step (11-15 A_copyTA.mf0_hput_shapeA l.134) *)
Lemma mf0_hput14 : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (A_hsiteS.u8DA dA))) dk -> d_pc dA <= d_fe dA ->
  mf 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  pose proof (prstep_mf _ _ (u8D_prstep dA) PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact M| | lia| lia].
  destruct M. rewrite E. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** an empty caller frame *)
Lemma rw_cells_nil14 : forall (m : mem) A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A H. split; [split; [cbn; first [exact I| constructor| tauto] | apply Mem.bytes_at_nil; exact H]|].
  split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

(** an 8-byte block cell as its word (11-15 A_new14TA.rw_cells_CB8_C8NA l.90) *)
Lemma rw_cells_CB8_C8_14 : forall (m : mem) A bs, rw_cells psegs m A [CB 8 bs] -> rw_cells psegs m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.le8_of_bytes. exact HL.
Qed.

Lemma nodup_app_apart14 : forall {T} (l1 l2 : list T) x y, List.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  intros T l1. induction l1 as [|h t IH]; intros l2 x y ND Hx Hy; [destruct Hx|].
  inversion ND as [|h' t' NI ND']; subst. destruct Hx as [<-|Hx].
  - intros <-. apply NI. apply in_or_app. right. exact Hy.
  - exact (IH l2 x y ND' Hx Hy).
Qed.

Section Slice14.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** a call that writes only [X] among the caller's client addresses (a block of LA, or the hooks' counters) keeps
      presFA over V's window (11-15 A_copyTA.presF_callXA l.183-273, at the r2 DUAU names) *)
  Lemma presF_callA14 : forall F RNG RNG' s s' LA LBL NL sp m m' (X : Z -> Prop),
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
        apply (nodup_app_apart14 (map to_ablock (ac_lb F)) (map to_ablock (LA ++ LBL) ++ ac_fk F) (to_ablock bq) (to_ablock b'));
          [rewrite app_assoc; exact ND| apply in_map; exact Hb| apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb'| exact E].
    - assert (INq : In bq (LBa F LA LBL)) by (apply In_LBa_fk; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists bq; split; [exact INq| exact Hr]|].
      apply (APX bq INq); [| exact Hr].
      intros b' Hb' E. unfold LBa in ND.
      apply (nodup_app_apart14 (map to_ablock (ac_lb F ++ LA ++ LBL)) (ac_fk F) (to_ablock b') bq);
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
  Lemma blk_sliceA14 : forall L RNG st LB m p A n P len,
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
End Slice14.

Section InfNewCoreA.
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
  Hypothesis Z14 : zstepD 14%N = ZArmsGen.op_inf_new (amallocD RESV) afreeD psa_so set_so_psa.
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

  (** THE TAIL (the r2 port of 11-15 A_new14TA.new14_tail_stmtA at the inlined AU arm's frame): from the init call's entry
      (back from new_stream with the arena block (p, A, 128) granted; plain = inflateInit_, else inflateInit2_) to the
      join, the arm's accounting continuation *)
  Definition au14_tail_stmtA : Prop :=
    forall (F : actxA) (RNG RNG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d3 d5 : DS) (s4 : PStateA)
           (m m4 : mem) (c5 : vmc) (p : aptrA) (A : Z) (LA1 LBL1 : list ablk3) (errv : word) (HA : Z -> option Z)
           (plain : bool) (wb0 : Z) (t0 t1 t2 s0 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
      fpA F RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4 ->
      MemInvAo (LibRepA.librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG4 d5 s4 m4 c5 ((p, A, 128) :: LA1) LBL1 errv ->
      LibRepA.librepAx srep_defA srep_infA trepA tfpA m4 d3 (pws c5) LA1 LBL1 HA ->
      d_t d3 = d_t d5 -> d_h d3 = d_h d5 -> d_blocks d3 = d_blocks d5 ->
      dinv d5 -> 0 < Z.of_nat (length (d_prog d5)) -> mf 0 d d5 -> arm_room d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
      pslotsA F m -> pscratchA F m -> presFA AI F (winVA F) m m4 ->
      -15 <= wb0 <= 47 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A 128 ->
      rw_cells psegs m4 (A + 16) A_i2wStmt.fresh_zstreamA ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG4 A 128 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (128 + 7)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      ImplA.implMDA RNG4 (n14_create_kA RESV plain wb0 d5) s4
        (fun r s' RNG' ms' => ImplA.implMDA RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 14) (fst r) (snd r)) s'
           (fun r0 s'0 RNG'0 ms'0 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'0
              /\ arm_postA LIB hp AI glob_shzA F 14 d m (wz (ac_gp F)) (wz RATP_A) s0 r0 s'0 RNG'0 ms'0) ms')
        (MS (mkR (wz (if plain then AU14_RET_INIT else AU14_RET_INIT2)) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0
                 (wz (ac_s1 F)) (wz (A + 16)) (if plain then wz AU14_ZVER else wz wb0) (if plain then wz 112 else wz AU14_ZVER)
                 (if plain then a3 else wz 112) a4 a5 a6 a7
                 (wz (if plain then 1 else 0)) (wz wb0) (wz (A + 16)) (wz (ac_fr F + 160)) (wz (Z.of_N 14))
                 (wz (shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
            FR (wz (if plain then AddrAU.f_inflateInit_ else AddrAU.f_inflateInit2_)) fc None m4 (seg_rom psegs)).

  (** the two init calls and what they read (11-15 A_infnewA l.197 / l.212-219) *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis IW1 : A_i1wStmt.inflateInit_stmtA AI RESV.
  Hypothesis IW2 : A_i2wStmt.inflateInit2_stmtA AI RESV.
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
  Hypothesis SRINF : forall m L HA pv z st, ZiRepA.srep_infA m L HA pv z st -> srep_infA m L HA pv z st.
  Hypothesis LVM : forall HA m (d d' : DS) ps LA LBL, LibRepA.librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    LibRepA.librepAx srep_defA srep_infA trepA tfpA m d' ps LA LBL HA.

  (** the library at a pinned header map with a failed z_stream's msg cell (q + 48) kept: NULL, its shadow byte zero,
      inside an arena block (11-15 A_new14TA.librepQA l.200-203) *)
  Definition librepQA (HA : Z -> option Z) (q : Z) (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) : Prop :=
    LibRepA.librepAH srep_defA srep_infA trepA tfpA HA m d ps LA LBL /\ 0 <= q /\ q + 56 <= 2^47
    /\ rw_cells psegs m (q + 48) [C8 (wz 0)] /\ u8ro psegs m (shadow_of (q + 48)) [Z_to_bv 8 0]
    /\ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= q + 48 /\ q + 56 <= ab3_addr b + ab3_size b).

  (** MemInvAo at one library form carries to another that holds at the same state (11-15 A_new14TA.minvo_lrA l.244) *)
  Lemma minvo_lr14 : forall (l1 l2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG d s m c LA LBL errv,
    MemInvAo l1 hp AI glob_shzA F RNG d s m c LA LBL errv -> l2 m d (pws c) LA LBL ->
    MemInvAo l2 hp AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros l1 l2 F RNG d s m c LA LBL errv MO L2.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & REST). exact (conj V (conj REL (conj WF (conj CH (conj SCR
      (conj HP (conj L2 REST))))))).
  Qed.

  (** the note at that library form, and note_msg at the pinned library (11-15 A_infnewA l.208-211) *)
  Hypothesis NSITE_Q : forall HA q, note_siteA_r2.note_siteA_r2_stmt (librepQA HA q) hp AI glob_shzA.
  Hypothesis NMSG_H : forall HA, A_notemsgS.note_msg_siteAo_stmt (LibRepA.librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA.

  (** s5's reload word: slot 368 (run 4's first word) = F + 160 (acct_tailK_r2_proof.tail_slotsA's method) *)
  Lemma slot368A : forall F m, pslotsA F m -> rw_cells psegs m (ac_s1 F + 368) [C8 (wz (ac_fr F + 160))].
  Proof.
    intros F m (s & SC & _ & _ & _ & R4).
    unfold slots_ctxA in SC. cbv zeta in SC.
    destruct SC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & _ & HDL & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 in R4.
    cbn [map] in R4.
    match type of R4 with rw_cells _ _ _ ?L => assert (E : L = firstn 1 L ++ skipn 1 L) by (symmetry; apply firstn_skipn) end.
    rewrite E in R4. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in R4. destruct R4 as [R4 _].
    cbn [firstn skipn] in R4. rewrite HDL in R4.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R4. exact R4.
  Qed.

  Lemma au14_tailA : au14_tail_stmtA.
  Proof.
    unfold au14_tail_stmtA.
    intros F RNG RNG4 d d3 d5 s4 m m4 c5 p A LA1 LBL1 errv HA plain wb0 t0 t1 t2 s0 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6 FR fc
           AOK S1SP SLT FP FK4 MO LX0 ET0 EH0 EB0 DI PLP MF0 ROOM NOK NLE NSK PSL PSC PR0 WBR BR FRESH RA4 RSA4 FRM ARS.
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
    (* ---- the z_stream at A + 16: a slice of the granted block ---- *)
    assert (INQ : In (to_ablock (p, A, 128)) (LBa F ((p, A, 128) :: LA1) LBL1))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    destruct (blk_sliceA14 AI _ _ _ _ _ p A 128 (A + 16) 112 HP INQ ltac:(lia)
                ltac:(replace (A + 16 - A) with 16 by lia; reflexivity) ltac:(reflexivity) ltac:(lia) ltac:(lia))
      as (RQ & RQS & ZQ & BKQ & A16 & ATQ).
    assert (BKQ' := BKQ). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKQ'.
    pose proof (VERS m4 MI GLOB) as (VB & VS).
    assert (Q8 : (A + 16) mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (S16c : ac_sp F mod 16 = 0) by (clear - A32; Z.div_mod_to_equations; lia).
    assert (BLKQ : exists b, In b ((ac_lb F ++ (p, A, 128) :: LA1) ++ LBL1) /\ ab3_addr b <= A + 16
                             /\ A + 16 + A_i2wStmt.ZSTRM_SIZE_A <= ab3_addr b + ab3_size b).
    { exists (p, A, 128). split; [apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
      unfold ab3_addr, ab3_size, A_i2wStmt.ZSTRM_SIZE_A; cbn [fst snd]; lia. }
    assert (SZW : stk_shz0 psegs m4 (bv_unsigned (wz (ac_sp F))) A_i2wStmt.I2W_STACK_A).
    { rewrite unsigned_lit by (unfold ARM_STACK_A in *; lia). unfold stk_shz0 in *.
      eapply (ShadowKitA.shz0_sub psegs); [| | | | | exact SZ0];
        unfold ARM_STACK_A, A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in *; lia. }
    (* ==== the init call (IW1 / IW2, both with i2w_postA), its leaf kept (A_zleafA) ==== *)
    unfold n14_create_kA.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply (ImplAKit.implMDA_mono RNG4 _ s4
              (fun a s' RNG' ms' =>
               A_i2wStmt.i2w_postA AI (wz (if plain then AU14_RET_INIT else AU14_RET_INIT2)) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A)
                 s0 (wz (ac_s1 F)) (wz (if plain then 1 else 0)) (wz wb0) (wz (A + 16)) (wz (ac_fr F + 160)) (wz (Z.of_N 14))
                 (wz (shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576))
                 (ac_L F) RNG4 d5 s4 (ac_lb F ++ (p, A, 128) :: LA1) LBL1 (ac_fk F) HA (ac_lo F) (A + 16) m4 a s' RNG' ms'
               /\ A_zleafA.tleafA _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.Exc.Ok (a, s')))).
    { apply A_zleafA.implMDA_leaves.
      destruct plain;
        [ eapply (IW1 (ac_L F) RNG4 d5 s4 (ac_lb F ++ (p, A, 128) :: LA1) LBL1 (ac_fk F) HA m4
                   (wz AU14_RET_INIT) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz (ac_s1 F))
                   a3 a4 a5 a6 a7 (wz 1) (wz wb0) (wz (A + 16)) (wz (ac_fr F + 160)) (wz (Z.of_N 14)) (wz (shadow_of (ac_fr F)))
                   (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6 FR fc (ac_lo F) (A + 16))
        | eapply (IW2 (ac_L F) RNG4 d5 s4 (ac_lb F ++ (p, A, 128) :: LA1) LBL1 (ac_fk F) HA m4
                   (wz AU14_RET_INIT2) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz (ac_s1 F))
                   a4 a5 a6 a7 (wz 0) (wz wb0) (wz (A + 16)) (wz (ac_fr F + 160)) (wz (Z.of_N 14)) (wz (shadow_of (ac_fr F)))
                   (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6 FR fc (ac_lo F) (A + 16) wb0) ];
        lazymatch goal with
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ _ => rewrite <- app_assoc; exact HP
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok _ _ => exact ARS
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA _ => exact HCI
        | |- LibRepA.lbl_relA _ _ => exact LRL
        | |- aef_cells _ _ _ _ _ => exact AEF
        | |- 0 <= d_sched32 _ < _ => exact (vw_sched32 _ WF)
        | |- 0 <= d_alloc_n _ => pose proof (vw_alloc_n _ WF); lia
        | |- d_alloc_n _ + 1 < _ => pose proof (mf_alloc_n _ _ _ MF0); unfold ARM_TICKS_MAX in *; lia
        | |- Forall _ (d_cfg _) => exact (vw_cfg _ WF)
        | |- ids_ok _ _ => exact (di_ids _ DI)
        | |- Mem.mem_inv _ _ => exact MI
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTC
        | |- stk _ _ _ _ => rewrite unsigned_lit by (unfold ARM_STACK_A in *; lia); exact STK
        | |- ATOP + 4096 <= _ => exact ALO
        | |- HIGHMEM_LO <= _ => unfold HIGHMEM_LO; lia
        | |- _ + A_i2wStmt.I2W_STACK_A <= _ =>
            rewrite unsigned_lit by (unfold ARM_STACK_A in *; lia);
            unfold ARM_STACK_A, A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in *; lia
        | |- bv_unsigned _ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top _ =>
            rewrite unsigned_lit by (unfold ARM_STACK_A in *; lia); lia
        | |- bv_unsigned (Z_to_bv 64 (ac_sp F)) mod 16 = 0 => rewrite unsigned_lit by (unfold ARM_STACK_A in *; lia); exact S16c
        | |- bv_unsigned (Z_to_bv 64 _) mod 2 = 0 => unfold AU14_RET_INIT, AU14_RET_INIT2; vm_compute; reflexivity
        | |- stk_shz0 _ _ _ _ => exact SZW
        | |- _ = Z_to_bv 64 RATP_A => reflexivity
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 _ => exact FRM
        | |- In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; _] _ =>
            apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | |- In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] _ => exact UZ1
        | |- ~ _ -> In _ _ => intros _; apply atraces_inA; [exact ATR| unfold ATRACES_A; right; left; reflexivity]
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
    cbv beta. intros [[os zr] d6] s6 RNG6 ms6 [PO LEAF6].
    cbv beta iota delta [A_i2wStmt.i2w_postA] in PO.
    destruct PO as (FPLE6 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR6 & fc6
                    & m6 & nb & NL & -> & FRM6 & ED6 & AN6 & IDS6 & NDnb & LRn & HP6 & SO6 & AEF6 & MI6 & RT6 & ST6 & SZ6
                    & ZP6 & RCR & OS).
    cbn [fst snd]. cbv beta iota.
    set (wbn := if plain then 15 else wb0) in *.
    set (fl := if plain then 1 else 0) in *.
    assert (WBNR : -15 <= wbn <= 47) by (subst wbn; destruct plain; lia).
    assert (FLR : 0 <= fl <= 1) by (subst fl; destruct plain; lia).
    (* ---- the walk from the call's return to the note's entry (au14_n1 / au14_n2) ---- *)
    assert (S3P : forall (Q : machine_state -> Prop) (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
                         (m' : mem) (FR' : bvmap 5 word) (fc' : bv 32) (r : word)
                         (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG' Q
                (MS (mkR (wz AU14_RET_NOTE) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
                         (wz (V_A F)) (wz AU14_FMT) (wz wbn) (wz fl) r y15 y16 y17
                         (wz fl) (wz wbn) (wz (A + 16)) r (wz (Z.of_N 14)) (wz (shadow_of (ac_fr F))) (wz 1) s9
                         (wz (V_A F)) (wz (V_A F + 576)) y28 y29 y30 y31)
                    FR' (wz AddrAU.f_dsl_note) fc' None m' (seg_rom psegs)) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG' Q
                (MS (mkR (wz (if plain then AU14_RET_INIT else AU14_RET_INIT2)) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A)
                         y5 y6 y7 s0 (wz (ac_s1 F)) r y11 y12 y13 y14 y15 y16 y17
                         (wz fl) (wz wb0) (wz (A + 16)) (wz (ac_fr F + 160)) (wz (Z.of_N 14)) (wz (shadow_of (ac_fr F)))
                         (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576)) y28 y29 y30 y31)
                    FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz (if plain then AU14_RET_INIT else AU14_RET_INIT2)))
                    fc' None m' (seg_rom psegs))).
    { intros Q RNG' m' FR' fc' r y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 K.
      subst wbn fl. destruct plain.
      - replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU14_RET_INIT)) with (wz AU14_RET_INIT)
          by (apply bv_eq; vm_compute; reflexivity).
        apply (au14_n1 FR' fc' (V_A F)). exact K.
      - replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU14_RET_INIT2)) with (wz AU14_RET_INIT2)
          by (apply bv_eq; vm_compute; reflexivity).
        apply (au14_n2 FR' fc' (V_A F)). exact K. }
    (* ---- the D-state after the call (11-15 A_new14TA l.495-519) ---- *)
    pose proof (mf_alloc_n _ _ _ MF0) as MFan. pose proof (mf_pc _ _ _ MF0) as MFpc. pose proof (mf_fe _ _ _ MF0) as MFfe.
    pose proof (mf_out_bytes _ _ _ MF0) as MFob. pose proof (mf_prog _ _ _ MF0) as MFpg.
    assert (E6 : d_h d6 = d_h d5 /\ d_t d6 = d_t d5 /\ d_blocks d6 = nb ++ d_blocks d5 /\ d_arena d6 = d_arena d5
                 /\ d_prog d6 = d_prog d5 /\ d_cfg d6 = d_cfg d5 /\ d_pc d6 = d_pc d5 /\ d_fe d6 = d_fe d5
                 /\ d_out_bytes d6 = d_out_bytes d5) by (rewrite ED6; repeat split; reflexivity).
    destruct E6 as (Eh6 & Et6 & Eb6 & Ea6 & Ep6 & Ec6 & Epc6 & Efe6 & Eob6).
    assert (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c5) by (rewrite ED6; exact REL).
    assert (WF6 : vm_wf d6).
    { rewrite ED6. destruct WF; constructor; cbn; try assumption. unfold ARM_TICKS_MAX in *. lia. }
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d5) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (IDS6 b Hb) as Rb. destruct (di_ids _ DI) as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    assert (DI6 : dinv d6).
    { rewrite ED6. destruct DI as [W L Ar H0 HB [FI NDb]]. constructor; cbn; try assumption.
      - destruct W; constructor; cbn; try assumption. unfold ARM_TICKS_MAX in *. lia.
      - split.
        + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS6 (fst x) (in_map _ _ _ Hx)); lia|].
          eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
        + rewrite map_app. apply List.NoDup_app; [exact NDnb| exact NDb|].
          intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
    assert (MF6 : mf 1 d5 d6) by (rewrite ED6; constructor; cbn; try reflexivity; try lia; exists []; reflexivity).
    assert (FP6 : fpA F RNG6) by (fpAk FPLE6; exact FP4).
    assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (rewrite Eob6; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in *; lia).
    pose proof (inew_lineA_len wbn fl (zr_rc zr)) as LL6. pose proof (inew_lineA_bytes wbn fl (zr_rc zr)) as LB6.
    rewrite unsigned_lit in ST6, SZ6, ZP6 by (unfold ARM_STACK_A in *; lia).
    rewrite <- app_assoc in HP6, ZP6.
    pose proof REPL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
    destruct os as [ist|].
    - (* ======== Z_OK: the new stream pends; the note; filed by dsl_hput ======== *)
      destruct OS as (RC0 & PMd & SRd & HD0 & CAR0).
      assert (CQW0 : InflateCarReq.CARq ist /\ InflateCarReq.CARw ist).
      { destruct (A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAF6) as (g1 & EZL1).
        cbv beta in EZL1. cbn [fst] in EZL1.
        split; [exact (ZtKeepQ.iinit2_carq _ _ _ _ _ _ _ _ _ EZL1) | exact (ZtKeepQ.iinit2_carw _ _ _ _ _ _ _ _ _ EZL1)]. }
      rewrite RC0 in LL6, LB6 |- *.
      assert (ZOKd : LibRepA.zt_slot_okA (d_t d5)
                       (A_hsiteS.hput_eA (LibRepA.kind_ofA (Some (ZO_inf (zr_strm zr) ist))) (ZO_inf (zr_strm zr) ist) (wbn + WB_BIAS))).
      { unfold LibRepA.zt_slot_okA; cbn [h_p A_hsiteS.hput_eA]. split; [left; exact HD0| exact (conj CAR0 CQW0)]. }
      assert (MP1 : MemInvAo (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA (ZO_inf (zr_strm zr) ist) (A + 16)
                                (wbn + WB_BIAS) nb) hp AI glob_shzA F RNG6 d6 s6 m6 c5 ((p, A, 128) :: LA1) (NL ++ LBL1) errv).
      { eapply (A_pendCloseA.pend_closeA_fpk srep_defA srep_infA trepA tfpA AI TFP TRA PI hp glob_shzA
                  (AsanLawsA_r2.al_gs_frame _ _ LAWS) (AsanLawsA_r2.al_aci_dslc _ _ LAWS) (AsanLawsA_r2.al_aci_errno _ _ LAWS)
                  ACI_GOTSTD ACI_STDC (AsanLawsA_r2.al_aci_auxv _ _ LAWS) (AsanLawsA_r2.al_aci_file _ _ LAWS)
                  (AsanLawsA_r2.al_aci_buf _ _ LAWS) (AsanLawsA_r2.al_aci_ssp _ _ LAWS) (AsanLawsA_r2.al_aci_bufh _ _ LAWS)
                  (AsanLawsA_r2.al_aci_rseg _ _ LAWS)
                  F RNG4 RNG6 d3 d5 d6 s4 s6 m4 m6 c5 (p, A, 128) LA1 LBL1 NL errv (ac_sp F) (ZO_inf (zr_strm zr) ist)
                  (wbn + WB_BIAS) nb HA).
        all: first [ exact ASITE | exact MO | exact LX0 | exact ET0 | exact EH0 | exact EB0
                   | exact FPLE6 | exact ZP6 | exact HP6 | exact SO6 | exact AEF6 | exact MI6 | exact RT6 | exact ST6
                   | exact REL6 | exact WF6 | exact Ea6 | exact Et6 | exact Ep6 | exact Ec6 | exact Eh6 | exact Eb6
                   | exact LRn | exact FRS | exact PMd | exact ZOKd
                   | (unfold A_hputLS.srep_ofA, ab3_addr; cbn [fst snd]; apply SRINF; exact SRd)
                   | (cbn; lia) | (unfold ARM_STACK_A in *; lia) | lia | reflexivity ]. }
      assert (MC6 : MemInvAc (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA (ZO_inf (zr_strm zr) ist) (A + 16)
                                (wbn + WB_BIAS) nb) hp AI glob_shzA F RNG6 d6 s6 m6 c5)
        by (apply (proj2 (MemInvAc_iff _ hp AI glob_shzA F RNG6 d6 s6 m6 c5));
            exists ((p, A, 128) :: LA1), (NL ++ LBL1), errv; exact MP1).
      (* ==== the note ==== *)
      apply A_zallocA.implMDA_prefix.
      eapply (S3P _ RNG6 m6 FR6 fc6 (wz Z_OK)). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply ImplAKit.implMDA_mono.
      { eapply (NSITE_P (ZO_inf (zr_strm zr) ist) (A + 16) (wbn + WB_BIAS) nb F RNG6 d6 s6 m6 c5
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_new_wb (inew_lineA wbn fl Z_OK)
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i wbn;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i fl;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i Z_OK]
                  AU14_FMT (ac_sp F) []);
          [ exact ASITE | exact FP6 | exact MC6 | exact SMF0 | exact SMF3
          | unfold ARM_STACK_A, note_siteA_r2.NOTE_STACK_A; lia
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact S16c
          | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil;
            unfold ARM_STACK_A in *; lia
          | vm_compute; reflexivity
          | apply args3_staticA; unfold Z_OK; lia
          | unfold inew_lineA, DslZlib.nl; apply U_zlines.zline_inf_new; unfold Z_OK; lia
          | vm_compute; reflexivity
          | exact LL6 | exact LB6 | exact OB6 | exact FRM6 ]. }
      cbv beta. intros [[] d7] s7 RNG7 ms7 (FPLE7 & PO7).
      destruct PO7 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR7 & fc7 & m7 & -> & FRM7
                       & Ed7 & MC7 & PR67 & MU7 & WM7 & KP7).
      cbn [snd] in Ed7. subst d7. cbn [fst snd]. cbv beta iota. rewrite Z.eqb_refl.
      set (l1 := inew_lineA wbn fl Z_OK) in *.
      change (note_siteA_r2.vnote_dA true l1 d6) with (vnote_d true l1 d6) in *.
      pose proof (ArmKitM1A.vnote_d_pcfe true l1 d6) as (P7 & F7e & O7).
      pose proof (mf_pcfe _ _ _ MF0) as PC5.
      assert (DI7 : dinv (vnote_d true l1 d6)) by (apply vnote_d_dinv; [lia| exact OB6| exact DI6]).
      assert (MFn : mf 1 d6 (vnote_d true l1 d6)) by (apply vnote_d_mf; [lia| rewrite Epc6, Efe6; exact PC5]).
      assert (FP7 : fpA F RNG7) by (fpAk FPLE7; exact FP6).
      destruct (proj1 (MemInvAc_iff _ hp AI glob_shzA F RNG7 _ s7 m7 _) MC7) as (LA7 & LBL7 & errv7 & MO7).
      (* the init call kept V's window (presF_callA14: it wrote only the z_stream and the hooks' counters) *)
      assert (XB : forall a, A_i2wStmt.i2wX (A + 16) a ->
                   (exists b, In b ((p, A, 128) :: LA1) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                   \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a).
      { intros a [Hs|Hh]; [left| right; exact Hh]. exists (p, A, 128). split; [left; reflexivity|].
        unfold LibRepA.fp_strmA in Hs. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
      assert (PR46 : presFA AI F (winVA F) m4 m6).
      { eapply (presF_callA14 AI F RNG4 RNG6 s4 s6 ((p, A, 128) :: LA1) LBL1 NL (ac_sp F) m4 m6 (A_i2wStmt.i2wX (A + 16)));
          [ exact ASITE | exact HP | exact HP6 | unfold ARM_STACK_A in *; lia | lia | exact ZP6 | exact XB ]. }
      (* ==== rc = 0: dsl_hput(V, K_INF, s, wb + 64) ==== *)
      apply A_zallocA.implMDA_prefix.
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU14_RET_NOTE)) with (wz AU14_RET_NOTE)
        by (apply bv_eq; vm_compute; reflexivity).
      eapply (au14_ok FR7 fc7 (V_A F) _ RNG7 m7 wbn); [lia|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply ImplAKit.implMDA_mono.
      { eapply (HPUT F RNG7 (vnote_d true l1 d6) s7 m7 _ LA7 LBL7 errv7 K_INF (ZO_inf (zr_strm zr) ist) (A + 16)
                  (wbn + WB_BIAS) nb (ac_sp F) []);
          [ exact ASITE | exact FP7 | exact MO7 | exact DI7
          | rewrite (mf_prog _ _ _ MFn), Ep6; unfold zlength; exact PLP
          | apply rw_cells_nil14; unfold ARM_STACK_A in *; lia | cbn; lia | exact S16c
          | unfold ARM_STACK_A, KILL_STACK_A; lia
          | right; split; [reflexivity| exists (zr_strm zr), ist; reflexivity]
          | unfold WB_BIAS; lia
          | unfold AU14_RET_HPUT; vm_compute; reflexivity
          | exact FRM7 ]. }
      cbv beta. intros [slot8 d8] s8 RNG8 ms8 (FPLE8 & PO8).
      cbv beta iota delta [A_hputLS.hputLA_postA] in PO8.
      destruct PO8 as (ra8 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR8 & fc8 & m8 & dk
                       & c8 & -> & FRM8 & MC8 & FRc8 & PR78 & Eslot & KF8 & DK8 & Ed8 & DI8 & SL16 & PW8 & WV8).
      cbn [fst snd]. cbv beta.
      apply A_hsiteA.implMDA_retD'.
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU14_RET_HPUT)) with (wz AU14_RET_HPUT)
        by (apply bv_eq; vm_compute; reflexivity).
      (* ---- the D-state, the footprint, the frame facts at m8 ---- *)
      pose proof (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG8 d8 s8 m8 c8) MC8) as (LA8 & LBL8 & errv8 & MO8).
      pose proof MO8 as (V8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI8 & _).
      assert (MF78 : mf 0 (vnote_d true l1 d6) d8)
        by (rewrite Ed8; eapply mf0_hput14; [exact KF8| rewrite P7, F7e, Epc6, Efe6; exact PC5]).
      assert (MF08 : mf (0 + 1 + 1 + 0) d d8).
      { eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF0| exact MF6| lia| lia]| exact MFn| lia| lia]| exact MF78| lia| lia]. }
      assert (PLP8 : 0 < Z.of_nat (length (d_prog d8))) by (rewrite (mf_prog _ _ _ MF08), <- (mf_prog _ _ _ MF0); exact PLP).
      assert (FK8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG8).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FK4|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE6|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE7| exact FPLE8]. }
      assert (FP8 : fpA F RNG8) by (fpAk FK8; exact FP).
      pose proof FP8 as (FSTK8 & _).
      assert (PR08 : presFA AI F (winVA F) m m8).
      { eapply (ASpPres.presFA_trans AI); [exact PR0|].
        eapply (ASpPres.presFA_trans AI); [exact PR46|].
        eapply (ASpPres.presFA_trans AI); [exact PR67| exact PR78]. }
      destruct VFK as (cf & INF & VSZ).
      pose proof (FKA _ INF) as FKB.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKB.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKB.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_fk _ _ _ _ INF))
        as (VB0 & _ & VBB).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
      assert (TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) <= 2^47)
        by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & X & _); exact X).
      assert (SLT47 : ac_s1 F + 536 <= 2^47) by lia.
      assert (PSL8 : pslotsA F m8).
      { eapply ArmTopKitA.pslotsA_presF; [| | exact SLT47| | exact PR08| exact PSL];
          [ clear - ALO ALS AL; unfold ARM_STACK_A in *; lia | lia | ].
        clear - VSZ VBB ALO ALS AL. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia. }
      (* ==== + 0x298c: s4 = 0 ; s5 reloaded from slot 368 ; j + 0x35f0 (the generic tail, rc 0) ==== *)
      eapply (au14_putback FR8 fc8 _ RNG8 m8 (ac_s1 F) (ac_fr F + 160));
        [ unfold ARM_STACK_A in *; lia | lia
        | clear - FKB VSZ VB0 VBB AH AL; unfold A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *; lia
        | exact MI8 | exact (slot368A F m8 PSL8)
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK8| unfold ARM_STACK_A in *; lia| lia] | ].
      replace (wz AU_ACCT0) with (wz acct_tailK_r2.A_TAIL_GENERIC) by (apply bv_eq; vm_compute; reflexivity).
      pose proof (ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG8 d8 s8 m8 c8 ASITE MC8 PLP8) as (WFC8 & _).
      change DSL_OK with 0.
      eapply (acct_tailK_r2_proof.tail_generic _ F RNG8 c8 FR8 fc8 WFC8 m8 (Z.of_N 14) 0); [ lia | lia | | exact V8 | exact MI8 | ].
      + split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP8| exact PSL8].
      + eapply (ArmTopKitA.exit_genA LIB hp AI glob_shzA LR_FRAMEc LR_VM LAWS 14%N F RNG RNG8 d d8 s8 m m8 c8 0);
          [ exact AOK | exact S1SP | exact SLT47 | exact FRM8 | lia | exact NOK | exact NLE | exact NSK
          | exact FK8 | exact MC8 | exact PSL | exact PSC | exact PR08 | exact DI8
          | eapply (mf_arm_frame (0 + 1 + 1 + 0)); [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in *; lia] ].
    - (* ======== the init failed: no grant; the note; note_msg; DSL_LIBERR ======== *)
      destruct OS as (RCN & -> & -> & FRZ & MSGN).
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
      (* ---- the failed stream's msg cell (NULL, fresh) and its shadow, carried in the library form librepQA ---- *)
      assert (C48 : rw_cells psegs m6 (A + 16 + 48) [C8 (wz 0)]).
      { unfold A_i2wStmt.fresh_zstreamA in FRZ.
        pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m6 (A + 16)
                             [CB 64 (repeat (Z_to_bv 8 0) 64)] _) FRZ) as [Z64 _].
        pose proof (rw_cells_split_CB psegs m6 (A + 16) [] 64 (repeat (Z_to_bv 8 0) 64) [] [48%nat; 8%nat; 8%nat] Z64 eq_refl)
          as Z3.
        cbn [app mk_CB_cells] in Z3.
        pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m6 (A + 16)
                             [CB 48 _] _) Z3) as [_ Z2].
        pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m6 _ [CB 8 _] _) Z2) as [Z1 _].
        apply rw_cells_CB8_C8_14 in Z1. cbn [cells_size csize Nat.add Z.of_nat] in Z1.
        replace (Z_to_bv 64 0) with (le_bytes_to_word (firstn 8 (skipn 48 (repeat (Z_to_bv 8 0) 64))))
          by (vm_compute; reflexivity).
        replace (A + 16 + 48) with (A + 16 + Z.of_nat 48) by reflexivity. exact Z1. }
      assert (INQ1 : In (to_ablock (p, A, 128)) (LBa F ((p, A, 128) :: LA1) ([] ++ LBL1)))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
      pose proof MP1 as (_ & _ & _ & _ & _ & HPm1 & LR1 & _).
      fold (LBa F ((p, A, 128) :: LA1) ([] ++ LBL1)) in HPm1.
      destruct (blk_sliceA14 AI _ _ _ _ _ p A 128 (A + 16) 112 HPm1 INQ1 ltac:(lia)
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
      assert (LQ1 : librepQA HA (A + 16) m6 d6 (pws c5) ((p, A, 128) :: LA1) ([] ++ LBL1)).
      { split; [exact LR1|]. split; [lia|]. split; [lia|]. split; [exact C48|]. split; [exact S48|].
        exists (p, A, 128). split; [apply A_hsiteA.head_in_lib_arenaA; cbn [length]; lia|].
        unfold ab3_addr, ab3_size; cbn [fst snd]; lia. }
      pose proof (minvo_lr14 _ _ F RNG6 d6 s6 m6 c5 _ _ errv MP1 LQ1) as MQ1.
      assert (MC1 : MemInvAc (librepQA HA (A + 16)) hp AI glob_shzA F RNG6 d6 s6 m6 c5)
        by (apply (proj2 (MemInvAc_iff _ hp AI glob_shzA F RNG6 d6 s6 m6 c5));
            exists ((p, A, 128) :: LA1), ([] ++ LBL1), errv; exact MQ1).
      (* ==== the note ==== *)
      apply A_zallocA.implMDA_prefix.
      eapply (S3P _ RNG6 m6 FR6 fc6 (wz (zr_rc zr))). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply ImplAKit.implMDA_mono.
      { eapply (NSITE_Q HA (A + 16) F RNG6 d6 s6 m6 c5
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_new_wb (inew_lineA wbn fl (zr_rc zr))
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i wbn;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i fl;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                  AU14_FMT (ac_sp F) []);
          [ exact ASITE | exact FP6 | exact MC1 | exact SMF0 | exact SMF3
          | unfold ARM_STACK_A, note_siteA_r2.NOTE_STACK_A; lia
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact S16c
          | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil;
            unfold ARM_STACK_A in *; lia
          | vm_compute; reflexivity
          | apply args3_staticA; lia
          | unfold inew_lineA, DslZlib.nl; apply U_zlines.zline_inf_new; lia
          | vm_compute; reflexivity
          | exact LL6 | exact LB6 | exact OB6 | exact FRM6 ]. }
      cbv beta. intros [[] d7] s7 RNG7 ms7 (FPLE7 & PO7).
      destruct PO7 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR7 & fc7 & m7 & -> & FRM7
                       & Ed7 & MC7 & PR67 & MU7 & WM7 & KP7).
      cbn [snd] in Ed7. subst d7. cbn [fst snd]. cbv beta iota.
      set (l1 := inew_lineA wbn fl (zr_rc zr)) in *.
      change (note_siteA_r2.vnote_dA true l1 d6) with (vnote_d true l1 d6) in *.
      pose proof (ArmKitM1A.vnote_d_pcfe true l1 d6) as (P7 & F7e & O7).
      pose proof (mf_pcfe _ _ _ MF0) as PC5.
      assert (DI7 : dinv (vnote_d true l1 d6)) by (apply vnote_d_dinv; [lia| exact OB6| exact DI6]).
      assert (MFn : mf 1 d6 (vnote_d true l1 d6)) by (apply vnote_d_mf; [lia| rewrite Epc6, Efe6; exact PC5]).
      assert (FP7 : fpA F RNG7) by (fpAk FPLE7; exact FP6).
      destruct (proj1 (MemInvAc_iff _ hp AI glob_shzA F RNG7 _ s7 m7 _) MC7) as (LA7 & LBL7 & errv7 & MQ2).
      pose proof MQ2 as (_ & _ & _ & _ & _ & _ & (LR2 & _ & _ & C48b & S48b & _) & _).
      pose proof (minvo_lr14 _ (LibRepA.librepAH srep_defA srep_infA trepA tfpA HA) F RNG7 _ s7 m7 _ LA7 LBL7 errv7 MQ2 LR2) as MO2.
      assert (OB7 : d_out_bytes (vnote_d true l1 d6) + 239 < 2^63)
        by (rewrite O7, Eob6; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in *; lia).
      assert (RCN0 : zr_rc zr <> 0) by (unfold Z_OK in RCN; exact RCN).
      (* ==== rc <> 0: note_msg(V, s) (the note_msg site at the pinned library) ==== *)
      apply A_zallocA.implMDA_prefix.
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU14_RET_NOTE)) with (wz AU14_RET_NOTE)
        by (apply bv_eq; vm_compute; reflexivity).
      eapply (au14_err FR7 fc7 (V_A F) _ RNG7 m7 (zr_rc zr)); [exact RCR| exact RCN0|].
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
      { eapply (NMSG_H HA F RNG7 (vnote_d true l1 d6) s7 m7 _ LA7 LBL7 errv7 (zr_strm zr) (A + 16) 0 (ac_sp F));
          [ exact ASITE | exact FP7 | exact MO2 | exact SMF0 | exact SMF3
          | unfold ARM_STACK_A, note_siteA_r2.NOTE_STACK_A; lia | lia | exact S16c
          | exact C48b | clear - Q8; Z.div_mod_to_equations; lia | lia
          | left; lia | lia
          | exact S48b | exact R48 | exact R48S
          | intros _; reflexivity
          | intros X; exfalso; exact (X MSGN)
          | exact OB7 | exact FRM7 ]. }
      cbv beta. intros [[] d8] s8 RNG8 ms8 (FPLE8 & PO8).
      unfold A_nsiteSo.note_postAo in PO8.
      destruct PO8 as (n0 & n1 & n2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & n3 & n4 & n5 & n6 & FR8 & fc8 & m8 & -> & FRM8
                       & Ed8 & MO8 & PR78 & MU8 & WM8 & KP8).
      cbn [snd] in Ed8. subst d8. cbn [snd].
      assert (NML : A_notemsgS.nm_lineA (zr_strm zr) = DslBytes.s "  msg none"%string ++ DslZlib.nl)
        by (unfold A_notemsgS.nm_lineA; rewrite MSGN, Z.eqb_refl; reflexivity).
      rewrite NML in MO8 |- *.
      set (l2 := DslBytes.s "  msg none"%string ++ DslZlib.nl) in *.
      try change (note_siteA_r2.vnote_dA true l2 (vnote_d true l1 d6)) with (vnote_d true l2 (vnote_d true l1 d6)) in *.
      assert (L2L : zlength l2 = 11) by (subst l2; vm_compute; reflexivity).
      assert (DI8 : dinv (vnote_d true l2 (vnote_d true l1 d6))) by (apply vnote_d_dinv; [lia| exact OB7| exact DI7]).
      assert (MFn2 : mf 1 (vnote_d true l1 d6) (vnote_d true l2 (vnote_d true l1 d6)))
        by (apply vnote_d_mf; [lia| rewrite P7, F7e, Epc6, Efe6; exact PC5]).
      apply A_hsiteA.implMDA_retD'.
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU14_RET_MSG)) with (wz AU14_RET_MSG)
        by (apply bv_eq; vm_compute; reflexivity).
      (* ---- the invariant at the library form LIB, the D-state, the footprint, the frame facts at m8 ---- *)
      pose proof MO8 as (V8 & _ & _ & _ & _ & _ & LR8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI8 & _).
      pose proof (minvo_lr14 _ LIB F RNG8 _ s8 m8 _ LA7 LBL7 errv7 MO8 (ex_intro _ HA LR8)) as MO8L.
      assert (MC8 : MemInvAc LIB hp AI glob_shzA F RNG8 (vnote_d true l2 (vnote_d true l1 d6)) s8 m8
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 _ l2
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted _ (zlength l2))))
        by (apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG8 _ s8 m8 _)); exists LA7, LBL7, errv7; exact MO8L).
      assert (MF08 : mf (0 + 1 + 1 + 1) d (vnote_d true l2 (vnote_d true l1 d6))).
      { eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF0| exact MF6| lia| lia]| exact MFn| lia| lia]| exact MFn2| lia| lia]. }
      assert (PLP8 : 0 < Z.of_nat (length (d_prog (vnote_d true l2 (vnote_d true l1 d6)))))
        by (rewrite (mf_prog _ _ _ MF08), <- (mf_prog _ _ _ MF0); exact PLP).
      assert (FK8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG8).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FK4|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FK47| exact FPLE8]. }
      assert (FP8 : fpA F RNG8) by (fpAk FK8; exact FP).
      pose proof FP8 as (FSTK8 & _).
      assert (XB : forall a, A_i2wStmt.i2wX (A + 16) a ->
                   (exists b, In b ((p, A, 128) :: LA1) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                   \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a).
      { intros a [Hs|Hh]; [left| right; exact Hh]. exists (p, A, 128). split; [left; reflexivity|].
        unfold LibRepA.fp_strmA in Hs. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
      assert (PR46 : presFA AI F (winVA F) m4 m6).
      { eapply (presF_callA14 AI F RNG4 RNG6 s4 s6 ((p, A, 128) :: LA1) LBL1 [] (ac_sp F) m4 m6 (A_i2wStmt.i2wX (A + 16)));
          [ exact ASITE | exact HP | exact HP6 | unfold ARM_STACK_A in *; lia | lia | exact ZP6 | exact XB ]. }
      assert (PR08 : presFA AI F (winVA F) m m8).
      { eapply (ASpPres.presFA_trans AI); [exact PR0|].
        eapply (ASpPres.presFA_trans AI); [exact PR46|].
        eapply (ASpPres.presFA_trans AI); [exact PR67| exact PR78]. }
      destruct VFK as (cf & INF & VSZ).
      pose proof (FKA _ INF) as FKB.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKB.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKB.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_fk _ _ _ _ INF))
        as (VB0 & _ & VBB).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
      assert (TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) <= 2^47)
        by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & X & _); exact X).
      assert (SLT47 : ac_s1 F + 536 <= 2^47) by lia.
      assert (PSL8 : pslotsA F m8).
      { eapply ArmTopKitA.pslotsA_presF; [| | exact SLT47| | exact PR08| exact PSL];
          [ clear - ALO ALS AL; unfold ARM_STACK_A in *; lia | lia | ].
        clear - VSZ VBB ALO ALS AL. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia. }
      (* ==== + 0x2970: s4 = 1 ; s5 reloaded from slot 368 ; j + 0x35f0 (the generic tail, rc 1) ==== *)
      eapply (au14_msgback FR8 fc8 _ RNG8 m8 (ac_s1 F) (ac_fr F + 160));
        [ unfold ARM_STACK_A in *; lia | lia
        | clear - FKB VSZ VB0 VBB AH AL; unfold A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *; lia
        | exact MI8 | exact (slot368A F m8 PSL8)
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK8| unfold ARM_STACK_A in *; lia| lia] | ].
      replace (wz AU_ACCT0) with (wz acct_tailK_r2.A_TAIL_GENERIC) by (apply bv_eq; vm_compute; reflexivity).
      pose proof (ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG8 _ s8 m8 _ ASITE MC8 PLP8) as (WFC8 & _).
      change DSL_LIBERR with 1.
      eapply (acct_tailK_r2_proof.tail_generic _ F RNG8 _ FR8 fc8 WFC8 m8 (Z.of_N 14) 1); [ lia | lia | | exact V8 | exact MI8 | ].
      + split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [exact FP8| exact PSL8].
      + eapply (ArmTopKitA.exit_genA LIB hp AI glob_shzA LR_FRAMEc LR_VM LAWS 14%N F RNG RNG8 d _ s8 m m8 _ 1);
          [ exact AOK | exact S1SP | exact SLT47 | exact FRM8 | lia | exact NOK | exact NLE | exact NSK
          | exact FK8 | exact MC8 | exact PSL | exact PSC | exact PR08 | exact DI8
          | eapply (mf_arm_frame (0 + 1 + 1 + 1)); [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in *; lia] ].
  Qed.

  Theorem inf_new_coreA : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 14%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP SLT FP [c MC] PSL PSC DI ROOM RV NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as ASITE.
    pose proof MC as MC0.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct ROOM as [ROOM PLP]. pose proof ROOM as (RM1 & RM2 & RM3).
    (* ---- split off the accounting (the inlined arm's model is dtD_step >>= accountD) ---- *)
    apply implMDA_bindD_cps.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 14%N d)
      with (zstepD 14%N d).
    rewrite Z14, op_inf_new14_unfoldA.
    set (P := to_bytes (d_prog d)) in *.
    (* ---- the model: the two choices and the flag (11-15 A_infnewA l.280-299) ---- *)
    apply (implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 8) (choiceDA 8)); [intros st0; apply dsl_choice_runA|].
    apply (implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 5) (choiceDA 5)); [intros st0; apply dsl_choice_runA|].
    apply (implMDA_run_bind RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    (* the model's states: d1 / d2 after the choices, d3 after the flag; the VM v2 c, then flag_vmc *)
    pose proof (choices2_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (REL2 & WF2 & K02 & EWB). fold P in EWB.
    set (d1 := snd (choiceDA 8 d)) in *. set (d2 := snd (choiceDA 5 d1)) in *.
    assert (E1 : d1 = snd (u8DA d)) by (unfold d1, choiceDA, A_hsiteA.choiceDA; destruct (u8DA d); reflexivity).
    assert (E2 : d2 = snd (u8DA d1)) by (unfold d2, choiceDA, A_hsiteA.choiceDA; destruct (u8DA d1); reflexivity).
    pose proof (u8D_prstep d) as PS1. rewrite <- E1 in PS1.
    pose proof (prstep_dinv _ _ PS1 RM1 DI) as DI1. pose proof (prstep_mf _ _ PS1 RM1) as MF1.
    pose proof (mf_pcfe _ _ _ MF1) as PC1.
    pose proof (u8D_prstep d1) as PS2. rewrite <- E2 in PS2.
    pose proof (prstep_dinv _ _ PS2 PC1 DI1) as DI2. pose proof (prstep_mf _ _ PS2 PC1) as MF2.
    pose proof (mf_pcfe _ _ _ MF2) as PC2.
    assert (PD2 : to_bytes (d_prog d2) = P).
    { unfold P. pose proof K02 as KK. unfold AKitDefs.dkeepA in KK. destruct KK as (X & _). rewrite X. reflexivity. }
    pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d2 (v2 c) REL2 WF2) as (KFV & REL3 & WF3 & K3).
    pose proof (flagD_mf d2 PC2) as MF3. pose proof (flagD_dinv d2 DI2) as DI3.
    destruct (flagD d2) as [kf d3] eqn:EFL. cbn [fst snd] in KFV, REL3, WF3, K3, MF3, DI3 |- *.
    rewrite PD2 in KFV, REL3.
    rewrite EWB.
    assert (K03 : AKitDefs.dkeepA d d3) by (eapply dkeepA_trans; [exact K02| exact K3]).
    (* ==== the machine head: dsl_u8 x2, dsl_flag (the PROVED AU sites), the mode switch, to new_stream's entry ==== *)
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & AMVa & VIMa & VAB
                       & SMF0 & SMF2 & ATR).
    apply A_zallocA.implMDA_prefix.
    unfold arm_regsA.
    replace (A_ARM_ENTRY 14) with AU14_ENTRY by (vm_compute; reflexivity).
    pose proof (ArmTopKitA.entry_sitesA LIB hp AI glob_shzA F RNG d s m c AOK FP MC0 PLP) as ES. cbv zeta in ES. fold P in ES.
    destruct ES as (V0 & PB0 & MI0 & PRE0 & FOK0 & STK0 & LO4096 & ATL & VLO & PLO & PLEN & SHB0 & SZV0 & SZP0 & AMV & AMP & IHV
                    & RST & RIM & RV1 & RVS & RP1 & RPS).
    eapply (au14_head dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof
              (dsl_flag_specA_r2_proof.dsl_flag_specA_r2_proof dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof)
              _ RNG FR fc (ac_sp F) (V_A F) (ac_lo F) c P m);
      [ exact V0 | exact PB0 | exact MI0 | exact PRE0 | exact (flag_ok_v2 c FOK0) | exact STK0 | unfold ARM_STACK_A in *; lia | lia
      | right; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A in *; lia | exact PLO | exact PLEN | exact SHB0 | exact SZV0 | exact SZP0
      | exact AMV | exact AMP | exact IHV | exact RST | exact RIM | exact RV1 | exact RVS | exact RP1 | exact RPS | ].
    intros m1 z5 z11 z12 z13 z14 z15 z16 z17 MU1 WM1 MI1 V1 PB1 ST1 SHB1 SZV1 SZP1.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ==== the invariant at new_stream's call: the head wrote V's pc / bits words and the stack below sp ==== *)
    set (c3 := flag_vmc (v2 c) P) in *.
    set (W1 := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)]) in MU1.
    assert (HW1 : Forall (ArmTopKitA.VSw F) W1).
    { unfold W1, ArmTopKitA.VSw. unfold ARM_STACK_A, A_V_SIZE in *.
      constructor; [right; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia|].
      constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d3 s m1 c3).
    { pose proof K03 as KK. unfold AKitDefs.dkeepA in KK.
      repeat match type of KK with _ /\ _ => let X := fresh "KE" in destruct KK as [X KK] end.
      eapply (ArmTopKitA.closeVS LIB hp AI glob_shzA LR_FRAMEc LR_VM LAWS F RNG d d3 s m m1 W1 c c3 LA LBL errv MO0 ASITE
                MU1 WM1 HW1 MI1 ST1 V1 REL3 WF3);
        first [reflexivity| assumption]. }
    assert (PR01 : presFA AI F (winVA F) m m1).
    { apply (A_minvA.presF_armA AI F RNG s LA LBL m m1 W1 [] HP ASITE MU1 WM1 (ArmTopKitA.VS_warm F _ HW1)). intros iv []. }
    assert (TOP47 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) <= 2^47)
      by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & X & _); exact X).
    assert (SLT47 : ac_s1 F + 536 <= 2^47) by lia.
    assert (MF03 : mf 0 d d3).
    { replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MF1| |lia|lia].
      replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MF2| exact MF3| lia| lia]. }
    assert (PLP3 : 0 < Z.of_nat (length (d_prog d3))).
    { pose proof K03 as KK. unfold AKitDefs.dkeepA in KK. destruct KK as (X & _). rewrite X. exact PLP. }
    (* ==== new_stream(V): dsl_zalloc(V, 112) and the hooks' stores (the site NEWS) ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d3 s m1 c3) MC1) as (LA1 & LBL1 & errv1 & MO1).
    pose proof MO1 as (V1' & REL1' & WF1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1
                       & SPC1 & MI1' & STK1 & AUX1 & RT1 & SZS1 & SW1 & SZV1' & GLOB1 & VH1 & PEN1).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply ImplAKit.implMDA_mono.
    { eapply (NEWS MSETF LR_FRAMEc LR_ARENA (AsanLawsA_r2.al_gs_frame _ _ LAWS) (AsanLawsA_r2.al_aci_dslc _ _ LAWS)
                (AsanLawsA_r2.al_aci_errno _ _ LAWS) ACI_GOTSTD ACI_STDC (AsanLawsA_r2.al_aci_auxv _ _ LAWS)
                (AsanLawsA_r2.al_aci_file _ _ LAWS) (AsanLawsA_r2.al_aci_buf _ _ LAWS) LR_FAR
                F RNG d3 s m1 c3 LA1 LBL1 errv1 (ac_sp F) FR fc);
        [ exact ASITE | exact FP | exact MO1 | exact RV | exact STK1
        | unfold A_zallocA.ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A in *; lia
        | lia | clear - A32; Z.div_mod_to_equations; lia | ].
      unfold stk_shz0 in *.
      eapply (ShadowKitA.shz0_sub psegs m1 (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SZS1];
        unfold A_zallocA.ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A in *; lia. }
    cbv beta. intros [ok d4] s4' RNG4 ms4 [FPLE4 PO4].
    destruct PO4 as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m4 & -> & ZC & VH4
                     & CASE).
    pose proof ZC as (MI4 & STA4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & RT4 & SZ4 & SW4 & SZV4 & GS4
                      & FRK4 & PR14 & ZP4).
    pose proof PEN1 as (PEN1m & PEN1r).
    assert (PEN4mK : forall L' RNG' st' LB', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L' RNG' st' LB' m4 ->
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m4).
    { intros L' RNG' st' LB' HP4. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
      all: first [ exact ASITE | exact ZP4 | exact HP1 | exact HP4 | exact PEN1m | exact (AsanLawsA_r2.al_aci_ssp _ _ LAWS)
                 | exact (AsanLawsA_r2.al_aci_bufh _ _ LAWS) | exact (AsanLawsA_r2.al_aci_rseg _ _ LAWS)
                 | exact ACI_GOTSTD | exact ACI_STDC | exact (AsanLawsA_r2.al_aci_auxv _ _ LAWS)
                 | exact (AsanLawsA_r2.al_aci_file _ _ LAWS) | exact (AsanLawsA_r2.al_aci_buf _ _ LAWS)
                 | exact (AsanLawsA_r2.al_aci_dslc _ _ LAWS) | exact (AsanLawsA_r2.al_aci_errno _ _ LAWS) ]. }
    assert (PEN4r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_rng RNG4)
      by (eapply A_minvA.penvA_rng_mono; [exact FPLE4| exact PEN1r]).
    assert (FK4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le; exact FPLE4).
    assert (PR04 : presFA AI F (winVA F) m m4) by (eapply (ASpPres.presFA_trans AI); [exact PR01| exact PR14]).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU14_RET_NEW)) with (wz AU14_RET_NEW)
      by (apply bv_eq; vm_compute; reflexivity).
    destruct ok; cbn [fst snd negb].
    2: { (* ======== no stream: SKIP (rc 2), the tail at +0x35ec, the join ======== *)
      destruct CASE as (-> & -> & V4 & CH4 & SCR4 & HP4 & LR4).
      assert (MC4 : MemInvAc LIB hp AI glob_shzA F RNG4 d3 s4' m4 c3).
      { apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG4 d3 s4' m4 c3)). exists LA1, LBL1, errv1.
        split; [exact V4|]. split; [exact REL1'|]. split; [exact WF1'|]. split; [exact CH4|]. split; [exact SCR4|].
        split; [exact HP4|]. split; [exact LR4|]. split; [exact AEF4|]. split; [exact SO4|].
        split; [exact PAY4|]. split; [exact CFG4|]. split; [exact IB11|]. split; [exact IB21|]. split; [exact IB31|].
        split; [exact ERR4|]. split; [exact UP4|]. split; [exact MI4|]. split; [exact STA4|]. split; [exact AUX4|].
        split; [exact RT4|]. split; [exact SZ4|]. split; [exact SW4|]. split; [exact SZV4|]. split; [exact GS4|].
        split; [exact VH4|]. split; [exact (PEN4mK _ _ _ _ HP4)| exact PEN4r]. }
      apply A_hsiteA.implMDA_retD'.
      eapply au14_null.
      replace (wz AU_RC2) with (wz acct_tailK_r2.A_TAIL_RC2) by (apply bv_eq; vm_compute; reflexivity).
      pose proof (ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG4 d3 s4' m4 c3 ASITE MC4 PLP3) as (WFC4 & _).
      change DSL_SKIP with 2.
      eapply (acct_tailK_r2_proof.tail_rc2 _ F RNG4 c3 FR fc WFC4 m4 (Z.of_N 14)); [ lia | | exact V4 | exact MI4 | ].
      + split; [exact AOK|]. split; [exact S1SP|]. split; [exact SLT|]. split; [fpAk FK4; exact FP|].
        eapply ArmTopKitA.pslotsA_presF; [| | exact SLT47| | exact PR04| exact PSL];
          [ clear - ALO ALS AL; unfold ARM_STACK_A in *; lia | lia | ].
        destruct VFK as (cf & INF & VSZ).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_fk _ _ _ _ INF))
          as (VB0 & _ & VBB).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
        clear - VSZ VBB ALO ALS AL. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *; lia.
      + eapply (ArmTopKitA.exit_genA LIB hp AI glob_shzA LR_FRAMEc LR_VM LAWS 14%N F RNG RNG4 d d3 s4' m m4 c3 2);
          [ exact AOK | exact S1SP | exact SLT47 | exact FRM | lia | exact NOK | exact NLE | exact NSK
          | exact FK4 | exact MC4 | exact PSL | exact PSC | exact PR04 | exact DI3
          | eapply (mf_arm_frame 0); [exact MF03| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia] ]. }
    (* ======== the arena block granted: the init call, the note, dsl_hput or note_msg, the join ======== *)
    destruct CASE as (p & A & -> & -> & BR & LIVE & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & BLK4 & RA4 & RSA4).
    change (16 + 112) with 128 in *.
    set (c5 := A_sitesA.zgrowA_c c3 A 128) in *.
    set (d5 := A_zallocA.zgrantA d3 p 128) in *.
    pose proof (A_sitesA.zgrantA_fields d3 p 128) as (EA5 & EH5 & ET5 & EB5 & EP5 & EC5 & EL5).
    pose proof REPL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
    pose proof LR4 as (HA & LX4).
    assert (LX4a : LibRepA.librepAx srep_defA srep_infA trepA tfpA m4 d3 (pws c5) ((p, A, 128) :: LA1) LBL1 HA).
    { eapply LibRepAP.lrx_arenaA;
        first [exact SDF | exact SIF | exact SDM | exact SIM | exact TRF | exact TFP | exact TRA | exact TRC | exact TRB | exact LX4]. }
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
    { replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact MF03| apply mf_zgrant14A; exact (mf_pcfe _ _ _ MF3)| lia| lia]. }
    assert (DI5 : dinv d5) by (apply A_sitesA.zgrantA_dinv; [exact DI3| lia| exact LIVE]).
    assert (PLP5 : 0 < Z.of_nat (length (d_prog d5))) by (change (d_prog d5) with (d_prog d3); exact PLP3).
    (* ==== back from new_stream (a0 = s <> 0): s4 = s ; the plain flag picks inflateInit_ | inflateInit2_ ==== *)
    apply A_zallocA.implMDA_prefix.
    rewrite <- KFV.
    destruct kf.
    - eapply (au14_i1 FR fc _ RNG4 m4 (A + 16));
        [pose proof BR as (BK & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK; lia|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      eapply (au14_tailA F RNG RNG4 d d3 d5 s4' m m4 c5 p A LA1 LBL1 errv1 HA true (wb14A c P)
                t0' t1' t2' s0 a3' a4' a5' a6' a7' s9 t3' t4' t5' t6' FR fc);
        [ exact AOK | exact S1SP | exact SLT | exact FP | exact FK4 | exact MO5 | exact LX4
        | first [exact ET5 | symmetry; exact ET5] | first [exact EH5 | symmetry; exact EH5] | first [exact EB5 | symmetry; exact EB5]
        | exact DI5 | exact PLP5 | exact MF05 | exact ROOM | exact NOK | exact NLE | exact NSK | exact PSL | exact PSC | exact PR04
        | apply wb14A_range | exact BR | exact BLK4 | exact RA4 | exact RSA4 | exact FRM | exact RV ].
    - eapply (au14_i2 FR fc _ RNG4 m4 (A + 16));
        [pose proof BR as (BK & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK; lia|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      eapply (au14_tailA F RNG RNG4 d d3 d5 s4' m m4 c5 p A LA1 LBL1 errv1 HA false (wb14A c P)
                t0' t1' t2' s0 a3' a4' a5' a6' a7' s9 t3' t4' t5' t6' FR fc);
        [ exact AOK | exact S1SP | exact SLT | exact FP | exact FK4 | exact MO5 | exact LX4
        | first [exact ET5 | symmetry; exact ET5] | first [exact EH5 | symmetry; exact EH5] | first [exact EB5 | symmetry; exact EB5]
        | exact DI5 | exact PLP5 | exact MF05 | exact ROOM | exact NOK | exact NLE | exact NSK | exact PSL | exact PSC | exact PR04
        | apply wb14A_range | exact BR | exact BLK4 | exact RA4 | exact RSA4 | exact FRM | exact RV ].
  Qed.
End InfNewCoreA.

(** ---- the row statement (                 edition 2,         ) AT THE AU INSTANCE (RA-1 edition 2):
   librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA.
   inf_new_coreA above is over the four reps; here every Section hypothesis is the same statement at that instance
   (                   design (B): the 11-15 A_infnewA list; the composition discharges them). ---- *)
Section InfNewInstA.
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

  Hypothesis Z14 : zstepD 14%N = ZArmsGen.op_inf_new (amallocD RESV) afreeD psa_so set_so_psa.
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
  Hypothesis IW1 : A_i1wStmt.inflateInit_stmtA AI RESV.
  Hypothesis IW2 : A_i2wStmt.inflateInit2_stmtA AI RESV.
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
  Hypothesis NSITE_Q : forall HA q, note_siteA_r2.note_siteA_r2_stmt (librepQA SDA SIA TRA TFA HA q) HPA AI glob_shzA.
  Hypothesis NMSG_H : forall HA, A_notemsgS.note_msg_siteAo_stmt (LibRepA.librepAH SDA SIA TRA TFA HA) HPA AI glob_shzA.
  Hypothesis BK14 : ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 14%N.
  Hypothesis BKK14 : ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 14%N.

  Theorem AU_A14_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A14.AU_A14_stmt
                           RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A14.AU_A14_stmt.
    eapply ArmBudA.arm_stmtAxB_of0; [exact BK14| exact BKK14|].
    eapply inf_new_coreA; first [eassumption | exact (fun m L HA pv z st H => H)].
  Qed.
End InfNewInstA.
