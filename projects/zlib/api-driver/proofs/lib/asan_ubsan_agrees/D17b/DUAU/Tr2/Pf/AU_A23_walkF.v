(*                       AU_A23_walkF = my AU_A23_walk (its header follows) in the FOOTPRINT form (LibA.ExecF.evtF over a
   footprint RNG;                   ), by                         each piece over RNG, the hn slot's two accesses with their
   `rng RNG (SB + 504) 8` premise (SB = ac_s1 F: the slot area [s1, s1 + 536) lies in fpA's stack range, ArmStmtA RE-DESIGN r3),
   brF_t / brF_f, DUA/Sp/FpKitA last. *)
(*                      (api r2          ASAN+UBSAN, pin             asan-ubsan, lps         ): THE MACHINE PIECES OF ARM 23
   (OP_INF_COPY) on the r2 ASan+UBSan pin, for row AU_A23 (             ; statement                 , ArmStmtA.arm_stmtAxB 23).
   The UBSan r2 walk (         's U_A23_walk, from the 11-15 plain P_icopyO_head / P_cpputO) carried to the AU code: the hn
   out-cell is a SLOT of the real frame's slot base s1 (s1 + 504), V is in s10, the rc register is s4, the source stream in s3, the
   copy in s2 (           items 1, 9: the loop register file s1 = slot base, s10 = V); the arm region has no sanitizer branch
   site (AU_A23.v header: ub 0, asan 0) and no shadow store.
   r2 ASan+UBSan listing (             asan-ubsan target_run 0x0 0x4100; symbol + offset only):
     +0x2184 sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_inf                                         (au23_s0)
     +0x2194 li s4,2 ; bnez a0 (else j +0x35e4) ; mv s3,a0 ; li a1,112 ; mv a0,s10 ; jal dsl_zalloc               (au23_s1)
     +0x21b0 bnez a0 (else j +0x35e4) ; mv s2,a0 ; mv a1,s3 ; jal inflateCopy                                    (au23_s2)
     +0x21c4 mv s3,a0 ; a1 = "inf_copy rc=%d\n" (AddrAU.d___str__67) ; mv a0,s10 ; mv a2,s3 ; jal dsl_note          (au23_s3)
     +0x21dc beqz s3 (to +0x2e6c) ; li s4,1 ; j +0x35e4                                                          (au23_s4)
     +0x2e6c ld a3,504(s1) ; li a1,4 ; mv a0,s10 ; mv a2,s2 ; jal dsl_hput                                       (au23_put)
     +0x2e80 li s4,0 ; j +0x35e4                                                                                 (au23_ok)
   +0x35e4 is the AU accounting tail's entry (li a0,2 ; bltu s4,a0 ; li s4,2 ; the fold ; the counters ; join +0x3648).
   RAW MACHINE LEVEL: no model, no invariant, no hypothesis. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (LibA/StepF zstep, brF_t / brF_f) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_AU23_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x2184)).      (** = op-table word 23 *)
Definition P_AU23_RET_WI : Z := (addr! (AddrAU.f_target_run + 0x2194)).     (** ra of the jal want_inf *)
Definition P_AU23_RET_ZA : Z := (addr! (AddrAU.f_target_run + 0x21b0)).     (** ra of the jal dsl_zalloc *)
Definition P_AU23_RET_COPY : Z := (addr! (AddrAU.f_target_run + 0x21c4)).   (** ra of the jal inflateCopy *)
Definition P_AU23_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x21dc)).   (** ra of the jal dsl_note *)
Definition P_AU23_PUT : Z := (addr! (AddrAU.f_target_run + 0x2e6c)).        (** the put piece of arm 23 *)
Definition P_AU23_RET_HPUT : Z := (addr! (AddrAU.f_target_run + 0x2e80)).   (** ra of its jal dsl_hput *)
Definition P_AU_ACCT : Z := (addr! (AddrAU.f_target_run + 0x35e4)).         (** the AU accounting tail's entry *)

(** +0x2184: hn := 0 (slot SB + 504) ; want_inf(V, &hn) *)
Lemma au23_s0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (SB V : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= SB -> SB + 1024 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SB + 504) [C8 w0] -> LibA.ExecF.rng RNG (SB + 504) 8 ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SB + 504) [C8 (Z_to_bv 64 0)] -> munch [(SB + 504, SB + 512)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU23_RET_WI) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 V) (Z_to_bv 64 (SB + 504)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_want_inf) fc None m' (seg_rom psegs))) ->
  LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU23_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SB0 SBB MI W0 RG K. unfold P_AU23_ENTRY, P_AU23_RET_WI in *.
  pose proof (munch_refl [(SB + 504, SB + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x2194: s4 := 2 ; the NULL test ; s3 := the source stream ; dsl_zalloc(V, 112) (to its entry) *)
Lemma au23_s1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (V pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 2) x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU_ACCT) fc None m (seg_rom psegs))) ->
  (pv <> 0 ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU23_RET_ZA) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 V) (Z_to_bv 64 112) x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 pv) (Z_to_bv 64 2) x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU23_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR KN KZ.
  unfold P_AU23_RET_WI, P_AU23_RET_ZA, P_AU_ACCT in *.
  (* li s4,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  { subst pv. brF_f B0. clear B0. zstep. apply KN. reflexivity. }
  brF_t B0. clear B0.
  (* mv s3,a0 ; li a1,112 ; mv a0,s10 ; jal dsl_zalloc *)
  zstep. zstep. zstep. zstep.
  apply KZ. exact PNZ.
Qed.

(** +0x21b0: back from dsl_zalloc (a0 = the payload q, or 0): the NULL test ; s2 := q ; inflateCopy(q, the source) *)
Lemma au23_s2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (q : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= q < 2^64 ->
  (q = 0 ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU_ACCT) fc None m (seg_rom psegs))) ->
  (q <> 0 ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU23_RET_COPY) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x19 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 q) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_inflateCopy) fc None m (seg_rom psegs))) ->
  LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU23_RET_ZA) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros QR KG KC.
  unfold P_AU23_RET_ZA, P_AU23_RET_COPY, P_AU_ACCT in *.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec q 0) as [QZ|QNZ].
  { subst q. brF_f B0. clear B0. zstep. apply KG. reflexivity. }
  brF_t B0. clear B0.
  (* mv s2,a0 ; mv a1,s3 ; jal inflateCopy *)
  zstep. zstep. zstep.
  apply KC. exact QNZ.
Qed.

(** +0x21c4: back from inflateCopy: s3 := rc ; dsl_note(V, "inf_copy rc=%d\n", rc) *)
Lemma au23_s3 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (V : Z) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU23_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 V) (Z_to_bv 64 AddrAU.d___str__67) r x13 x14 x15 x16 x17
                   x18 r x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
  LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU23_RET_COPY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_AU23_RET_COPY, P_AU23_RET_NOTE in *.
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** +0x21dc: back from dsl_note: rc = 0 -> the put piece +0x2e6c ; else s4 := 1 ; j +0x35e4 (the LIBERR exit) *)
Lemma au23_s4 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  (rcz <> 0 ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 rcz) (Z_to_bv 64 1) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU_ACCT) fc None m (seg_rom psegs))) ->
  (rcz = 0 ->
     LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_AU23_PUT) fc None m (seg_rom psegs))) ->
  LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU23_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC KF KP. unfold P_AU23_RET_NOTE, P_AU23_PUT, P_AU_ACCT in *.
  (* beqz s3 *)
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. brF_t B0. clear B0. apply KP. reflexivity.
  - if_cases B0.
    + exfalso. zify_cond B0.
      change 18446744073709551615 with (Z.ones 64) in B0. rewrite ?Z.land_ones in B0 by lia.
      clear -B0 RC RNZ. Z.div_mod_to_equations. lia.
    + zstep. zstep. apply KF. exact RNZ.
Qed.

(** +0x2e6c: a3 := hn (slot SB + 504) ; a1 := 4 (K_INF) ; a0 := V ; a2 := s2 (the pending copy's word) ; jal dsl_hput *)
Lemma au23_put : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (SB V : Z) (hw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= SB -> SB + 1024 <= 2^64 -> rw_cells psegs m (SB + 504) [C8 hw] -> LibA.ExecF.rng RNG (SB + 504) 8 ->
  LibA.ExecF.evtF psegs RNG Q (MS (mkR (Z_to_bv 64 P_AU23_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) (Z_to_bv 64 V) (Z_to_bv 64 4) x18 hw x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrAU.f_dsl_hput) fc None m (seg_rom psegs)) ->
  LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SB) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU23_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SB0 SBB HW RG K. unfold P_AU23_PUT, P_AU23_RET_HPUT in *.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** +0x2e80: back from dsl_hput: s4 := 0 ; j +0x35e4 *)
Lemma au23_ok : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU_ACCT) fc None m (seg_rom psegs)) ->
  LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_AU23_RET_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_AU23_RET_HPUT, P_AU_ACCT in *.
  zstep. zstep. exact K.
Qed.
