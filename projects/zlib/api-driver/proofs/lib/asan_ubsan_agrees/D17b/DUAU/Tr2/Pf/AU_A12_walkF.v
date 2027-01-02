(*                      (claim AU_A12;             ,     ): the machine pieces of ARM 12 (OP_DEF_COPY) inlined in target_run on
   the r2 ASAN+UBSAN pin (            82286177, lps         ), symbol plus offset, in the AU FOOTPRINT form LibA/ExecF.evtF over
   the arm's RNG (the form the AU sites and the accounting tail are stated in), as          's Pf/AU_A21_walkF. Same pieces as
   my plain walk src/AU_A12_walk.v (au12_s0 .. aufail_s); the two accesses (the hn word at s1 + 504 = ASpFrame.A_SCR4, stored
   at +0x0 and loaded at +0x5c) take an rng fact (the arm has it from fpA: [ac_lo, al_top) and s1 + 536 <= al_top).
   r2 ASan+UBSan listing (symbol + offset only):
     +0xe00 sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def                                       (au12F_s0)
     +0xe10 li s4,2 ; bnez a0 (else j +0x35e4) ; mv s3,a0 ; li a1,112 ; mv a0,s10 ; jal dsl_zalloc              (au12F_s1)
     +0xe2c bnez a0 (else j +0x35e4) ; mv s2,a0 ; mv a1,s3 ; jal deflateCopy                                    (au12F_s2)
     +0xe40 mv s3,a0 ; a1 = "def_copy rc=%d\n" (AddrAU.d___str__54) ; mv a0,s10 ; mv a2,s3 ; jal dsl_note       (au12F_s3)
     +0xe58 beqz s3 (else j +0x21e0) ; ld a3,504(s1) ; li a1,3 ; j +0x2e74                                        (au12F_s4)
     +0x2e74 mv a0,s10 ; mv a2,s2 ; jal dsl_hput                                                                 (auputF_s0)
     +0x2e80 li s4,0 ; j +0x35e4                                                                                (auputF_s1)
     +0x21e0 li s4,1 ; j +0x35e4                                                                                (aufailF_s)
   +0x35e4 is the accounting tail's rc clamp entry acct_tailK_r2.A_TAIL_CLAMP (sites/au/acct_post_r2 acct_post_clamp_r2A). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition AU12_ENTRY : Z := (addr! (AddrAU.f_target_run + 0xe00)).       (** = ArmStmtA.A_ARM_ENTRY 12 *)
Definition AU12_RET_WD : Z := (addr! (AddrAU.f_target_run + 0xe10)).      (** ra of the jal want_def *)
Definition AU12_RET_ZA : Z := (addr! (AddrAU.f_target_run + 0xe2c)).      (** ra of the jal dsl_zalloc *)
Definition AU12_RET_COPY : Z := (addr! (AddrAU.f_target_run + 0xe40)).    (** ra of the jal deflateCopy *)
Definition AU12_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0xe58)).    (** ra of the jal dsl_note *)
Definition AU12_PUT : Z := (addr! (AddrAU.f_target_run + 0x2e74)).        (** the put piece (shared with +0x2e6c) *)
Definition AU12_RET_HPUT : Z := (addr! (AddrAU.f_target_run + 0x2e80)).   (** ra of its jal dsl_hput *)
Definition AU12_FAIL : Z := (addr! (AddrAU.f_target_run + 0x21e0)).       (** the LIBERR exit (li s4,1 ; j +0x35e4) *)
Definition AU12_ACCT : Z := (addr! (AddrAU.f_target_run + 0x35e4)).       (** the tail's rc clamp entry (A_TAIL_CLAMP) *)

Section WalkF.
  Context {rc : runConstT}.

(** +0xe00: hn := 0 ; want_def(V, &hn) *)
Lemma au12F_s0 : forall (Q : machine_state -> Prop) RNG (S1 V : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= S1 -> S1 + 512 <= 2^64 -> 0 <= V < 2^64 -> mem_inv psegs m -> rw_cells psegs m (S1 + 504) [C8 w0] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 504) 8 ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (S1 + 504) [C8 (Z_to_bv 64 0)] -> munch [(S1 + 504, S1 + 512)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 AU12_RET_WD) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 V) (Z_to_bv 64 (S1 + 504)) x12 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_want_def) fc None m' (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU12_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros S0 SB VR MI W0 RW K. unfold AU12_ENTRY, AU12_RET_WD in *.
  pose proof (munch_refl [(S1 + 504, S1 + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0xe10: s4 := 2 ; the NULL test ; s3 := the source stream ; dsl_zalloc(V, 112) (to its entry) *)
Lemma au12F_s1 : forall (Q : machine_state -> Prop) RNG (S1 V pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                x18 x19 (Z_to_bv 64 2) x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AU12_ACCT) fc None m (seg_rom psegs))) ->
  (pv <> 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 AU12_RET_ZA) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 V) (Z_to_bv 64 112) x12 x13 x14 x15 x16 x17
                x18 (Z_to_bv 64 pv) (Z_to_bv 64 2) x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU12_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR KN KZ.
  unfold AU12_RET_WD, AU12_RET_ZA, AU12_ACCT in *.
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  { subst pv. brF_f B0. clear B0. zstep. apply KN. reflexivity. }
  brF_t B0. clear B0.
  zstep. zstep. zstep. zstep.
  apply KZ. exact PNZ.
Qed.

(** +0xe2c: back from dsl_zalloc (a0 = the payload q, or 0): the NULL test ; s2 := q ; deflateCopy(q, the source) *)
Lemma au12F_s2 : forall (Q : machine_state -> Prop) RNG (q : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= q < 2^64 ->
  (q = 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AU12_ACCT) fc None m (seg_rom psegs))) ->
  (q <> 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 AU12_RET_COPY) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x19 x12 x13 x14 x15 x16 x17
                (Z_to_bv 64 q) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrAU.f_deflateCopy) fc None m (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU12_RET_ZA) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros QR KG KC.
  unfold AU12_RET_ZA, AU12_RET_COPY, AU12_ACCT in *.
  zstep.
  destruct (Z.eq_dec q 0) as [QZ|QNZ].
  { subst q. brF_f B0. clear B0. zstep. apply KG. reflexivity. }
  brF_t B0. clear B0.
  zstep. zstep. zstep.
  apply KC. exact QNZ.
Qed.

(** +0xe40: back from deflateCopy: s3 := rc ; dsl_note(V, "def_copy rc=%d\n", rc) *)
Lemma au12F_s3 : forall (Q : machine_state -> Prop) RNG (V : Z) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR (Z_to_bv 64 AU12_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 V) (Z_to_bv 64 AddrAU.d___str__54) r x13 x14 x15 x16 x17
             x18 r x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 V) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU12_RET_COPY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold AU12_RET_COPY, AU12_RET_NOTE in *.
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** +0xe58: back from dsl_note: rc <> 0 -> +0x21e0 ; else a3 := hn ; a1 := 3 (K_DEF) ; j +0x2e74, the put piece *)
Lemma au12F_s4 : forall (Q : machine_state -> Prop) RNG (S1 rcz : Z) (hw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= S1 -> S1 + 512 <= 2^64 -> -2^31 <= rcz < 2^31 -> rw_cells psegs m (S1 + 504) [C8 hw] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 504) 8 ->
  (rcz <> 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
                x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AU12_FAIL) fc None m (seg_rom psegs))) ->
  (rcz = 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 (Z_to_bv 64 3) x12 hw x14 x15 x16 x17
                x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AU12_PUT) fc None m (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
             x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU12_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros S0 SB RC HW RW KF KP. unfold AU12_RET_NOTE, AU12_FAIL, AU12_PUT in *.
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. brF_t B0. clear B0. zstep. zstep. zstep. apply KP. reflexivity.
  - brF_f_by B0 ltac:(change 18446744073709551615 with (Z.ones 64) in B0; rewrite ?Z.land_ones in B0 by lia;
                      clear - B0 RC RNZ; Z.div_mod_to_equations; lia).
    clear B0. zstep. apply KF. exact RNZ.
Qed.

(** +0x2e74: a0 := s10 (V) ; a2 := s2 (the pending stream's word) ; jal dsl_hput. The caller has a1 = the kind, a3 = n *)
Lemma auputF_s0 : forall (Q : machine_state -> Prop) RNG (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR (Z_to_bv 64 AU12_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 x9 x26 x11 x18 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrAU.f_dsl_hput) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU12_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold AU12_PUT, AU12_RET_HPUT in *.
  zstep. zstep. zstep. exact K.
Qed.

(** +0x2e80: back from dsl_hput: s4 := 0 ; j +0x35e4 *)
Lemma auputF_s1 : forall (Q : machine_state -> Prop) RNG (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU12_ACCT) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU12_RET_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold AU12_RET_HPUT, AU12_ACCT in *.
  zstep. zstep. exact K.
Qed.

(** +0x21e0: the LIBERR exit: s4 := 1 ; j +0x35e4 *)
Lemma aufailF_s : forall (Q : machine_state -> Prop) RNG (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 (Z_to_bv 64 1) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU12_ACCT) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU12_FAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold AU12_FAIL, AU12_ACCT in *.
  zstep. zstep. exact K.
Qed.

End WalkF.
