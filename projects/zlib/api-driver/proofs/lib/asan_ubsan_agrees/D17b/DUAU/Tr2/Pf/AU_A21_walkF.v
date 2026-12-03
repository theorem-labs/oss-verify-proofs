(*                      (claim AU_A21;             ,     ): the machine pieces of ARM 21 (OP_INF_QUERY) inlined in target_run on
   the r2 ASAN+UBSAN pin (            82286177, lps         ), symbol plus offset, in the AU FOOTPRINT form LibA/ExecF.evtF over
   the arm's RNG (the form the AU sites and the accounting tail are stated in). The arm body makes no memory access, so no step
   needs a rng fact. Same pieces as this seat's AU_A21_walk.v (plain evt), read off the pin by                 
     +0x1a04 mv a0,s10 (V) ; li a1,0 ; jal want_inf                                         (au21F_s0)
     +0x1a10 bnez a0,+0x1a18 ; [+0x1a14 j +0x35ec] ; +0x1a18 jal inflateMark                (au21F_s1)
     +0x1a1c mv s2,a0 ; auipc+add a1 = fmt (AddrAU.d___str__65) ; mv a0,s10 ; mv a2,s2 ;
             jal dsl_note                                                                   (au21F_s2)
     +0x1a34 lui a0,        ; xor a0,s2,a0 ; seqz s4,a0 ; j +0x35f0                         (au21F_s3)
   +0x35ec (the NULL path's target) and +0x35f0 are the accounting tail's entries A_TAIL_RC2 / A_TAIL_GENERIC
   (sites/au/acct_tailK_r2, sites/au/acct_post_r2). *)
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

Definition AU21_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x1a04)).     (** = A_ARM_ENTRY 21 *)
Definition AU21_RET_WI : Z := (addr! (AddrAU.f_target_run + 0x1a10)).    (** ra of the jal want_inf *)
Definition AU21_RET_MARK : Z := (addr! (AddrAU.f_target_run + 0x1a1c)).  (** ra of the jal inflateMark *)
Definition AU21_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x1a34)).  (** ra of the jal dsl_note *)
Definition AU21_T35EC : Z := (addr! (AddrAU.f_target_run + 0x35ec)).     (** the tail's rc-2 entry (A_TAIL_RC2) *)
Definition AU21_T35F0 : Z := (addr! (AddrAU.f_target_run + 0x35f0)).     (** the tail's fold (A_TAIL_GENERIC), rc in s4 *)
Definition AU21_FMT : Z := AddrAU.d___str__65.                            (** "inf_query mark=%ld\n" (read off the pin) *)
Definition AU21_WANT_INF : Z := AddrAU.f_want_inf.
Definition AU21_MARK : Z := AddrAU.f_inflateMark.
Definition AU21_NOTE : Z := AddrAU.f_dsl_note.

Section WalkF.
  Context {rc : runConstT}.

(** +0x1a04: want_inf(V, NULL), V in s10 *)
Lemma au21F_s0 : forall (Q : machine_state -> Prop) RNG (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR (Z_to_bv 64 AU21_RET_WI) x2 x3 x4 x5 x6 x7 x8 x9 x26 (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU21_WANT_INF) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU21_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold AU21_ENTRY, AU21_RET_WI, AU21_WANT_INF in *.
  (* mv a0,s10 ; li a1,0 ; jal want_inf *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x1a10: back from want_inf (a0 = the stream word): NULL -> the tail's rc-2 entry +0x35ec, else inflateMark(s) *)
Lemma au21F_s1 : forall (Q : machine_state -> Prop) RNG (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AU21_T35EC) fc None m (seg_rom psegs))) ->
  (pv <> 0 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 AU21_RET_MARK) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AU21_MARK) fc None m (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU21_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR KS KC. unfold AU21_RET_WI, AU21_RET_MARK, AU21_MARK, AU21_T35EC in *.
  (* bnez a0,+0x1a18 *)
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. brF_f B0. try clear B0.
    (* j +0x35ec *)
    zstep. exact (KS eq_refl).
  - brF_t B0. try clear B0.
    (* jal inflateMark *)
    zstep. exact (KC PNZ).
Qed.

(** +0x1a1c: back from inflateMark (a0 = mark): s2 := mark ; dsl_note(V, fmt, mark) *)
Lemma au21F_s2 : forall (Q : machine_state -> Prop) RNG (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR (Z_to_bv 64 AU21_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x26 (Z_to_bv 64 AU21_FMT) r x13 x14 x15 x16 x17
             r x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU21_NOTE) fc None m (seg_rom psegs)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU21_RET_MARK) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold AU21_RET_MARK, AU21_RET_NOTE, AU21_NOTE, AU21_FMT in *.
  (* mv s2,a0 ; auipc a0 ; add a1,a0,868 ; mv a0,s10 ; mv a2,s2 ; jal dsl_note *)
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** [seqz] of (mark xor -65536) (lui         = -65536 sign-extended); this seat's UBSan / plain walks *)
Lemma seqz_mark21F : forall mark, -2^63 <= mark < 2^63 ->
  Z.b2z (Z.lxor (mark mod 18446744073709551616) 18446744073709486080 <? 1) = (if mark =? - 65536 then 1 else 0).
Proof.
  intros mark R. destruct (Z.eqb_spec mark (- 65536)) as [E|NE].
  - subst mark. vm_compute. reflexivity.
  - change 18446744073709551616 with (2^64).
    assert (U : 0 <= mark mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
    assert (NU : mark mod 2^64 <> 18446744073709486080).
    { intros H. apply NE. destruct (Z.lt_ge_cases mark 0).
      - rewrite <- (Z.mod_add mark 1 (2^64)) in H by lia. rewrite Z.mod_small in H by lia. lia.
      - rewrite Z.mod_small in H by lia. lia. }
    assert (NN : 0 <= Z.lxor (mark mod 2^64) 18446744073709486080) by (apply Z.lxor_nonneg; lia).
    assert (NZ : Z.lxor (mark mod 2^64) 18446744073709486080 <> 0) by (intros H; apply NU; apply Z.lxor_eq_0_iff; exact H).
    destruct (Z.ltb_spec (Z.lxor (mark mod 2^64) 18446744073709486080) 1); [lia| reflexivity].
Qed.

(** +0x1a34: back from dsl_note (s2 = mark): s4 := (mark == -65536), then j +0x35f0 (the tail's fold, rc in s4) *)
Lemma au21F_s3 : forall (Q : machine_state -> Prop) RNG (mark : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^63 <= mark < 2^63 ->
  (forall y10 : word,
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                (Z_to_bv 64 mark) x19 (Z_to_bv 64 (if mark =? - 65536 then 1 else 0)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AU21_T35F0) fc None m (seg_rom psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 mark) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AU21_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MR K. unfold AU21_T35F0, AU21_RET_NOTE in *.
  (* lui a0,        ; xor a0,s2,a0 ; seqz s4,a0 ; j +0x35f0 *)
  zstep. zstep. zstep.
  rewrite (seqz_mark21F mark MR).
  zstep. eapply K.
Qed.
End WalkF.
