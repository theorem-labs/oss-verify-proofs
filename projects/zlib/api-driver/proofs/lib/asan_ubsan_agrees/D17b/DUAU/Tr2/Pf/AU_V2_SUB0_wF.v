(*                          (                 ; api r2          ASAN+UBSAN, pin                     , lps         ): the MACHINE
   WALK of row AU_V2_SUB0 (AVStmts.V_check_stmtA 1, the VM check "digest", statement                              ), footprint form
   (LibA/ExecF.evtF over DAUImg.psegs, DUA/Sp/FpKitA last), over ASpInv.lregsA (V = s10, s8 = 1). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V2_SUB0_wF. Every out-of-line call ends a lemma at the callee with ra fixed
   (dsl_u32 x2: sites/au/dsl_u32_specA_r2; dsl_vnote x2: the AU note site). AU code (            dis/target_run.rel.dis):
     target_run+0x8ac  ld a0,16(s10) (pc) ; ld a1,32(s10) (frame_end) ; sub a1 = avail ; li a0,7 ; bgeu a0,a1 -> +0x8c4 ;
                       j +0x272c
     target_run+0x8c4  a1 = .str.5 (auipc / add) ; j +0x254c (= AVStmts.A_V_NOTE_FAIL): mv a0,s10 ; jal dsl_vnote (ra +0x2554)
     target_run+0x2554 j +0x2788 (= AVStmts.A_V_TFAIL, the fail tail)
     target_run+0x272c ld s2,160(s10) (V.digest) ; mv a0,s10 ; jal dsl_u32 (ra +0x2738)
     target_run+0x2738 mv s3,a0 (lo) ; mv a0,s10 ; jal dsl_u32 (ra +0x2744)
     target_run+0x2744 sll a0,a0,32 ; or s3,a0,s3 (want = lo + 2^32 hi) ; beq s3,s2 -> +0x2f6c (a4 = .str.7, pass) ; else
                       a4 = .str.8 (FAIL), j +0x2f74 ; +0x2f74 a1 = .str.6 ; j +0x3090: mv a0,s10 ; mv a2,s3 ; mv a3,s2 ;
                       jal dsl_vnote (ra +0x30a0)
     target_run+0x30a0 beq s3,s2 -> +0x3648 (= ASpFrags.A_TR_JOIN) ; j +0x2788 (the fail tail)
   No sanitizer site on this arm (V's cells are not shadow-checked here). s4 = 16 is untouched; the fail tail stores s8 (= 1).
   String objects by AddrAU name (dsl.c .str.5 .. .str.8). Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA ASpInv ASpFrags AVStmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* lor_pow2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the arm's return points (target_run + offset) *)
Definition AU_TR_VSJ : Z := (addr! (AddrAU.f_target_run + 0x2554)).    (** after the short line's note: j the fail tail *)
Definition AU_TR_VDGR1 : Z := (addr! (AddrAU.f_target_run + 0x2738)).  (** after the first dsl_u32 (lo) *)
Definition AU_TR_VDGR2 : Z := (addr! (AddrAU.f_target_run + 0x2744)).  (** after the second dsl_u32 (hi) *)
Definition AU_TR_VCMP1 : Z := (addr! (AddrAU.f_target_run + 0x30a0)).  (** after the want/got note: beq s3,s2 *)
Definition au_pf_str (ok : bool) : Z := if ok then AddrAU.d_dsl____str__7 else AddrAU.d_dsl____str__8.

(** ** "lo | hi << 32" as FpKitA's zstep leaves it (the masks of lo and hi already dropped; my U_V2_SUB0_proof's
    lor_shl32 has the plain zstep's form) *)
Lemma land_ones64 : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma lor_shl32F : forall lo hi, 0 <= lo < 2^32 -> 0 <= hi < 2^32 ->
  Z.lor (Z.land (Z.shiftl hi 32) 18446744073709551615) lo = lo + 4294967296 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite land_ones64. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia.
  rewrite (USpTac.lor_pow2 32 lo hi) by lia. lia.
Qed.

Section TrAUV1.
  Context {rc : runConstT}.

  (** the digest arm + 0x8ac: short (avail <= 7) -> the note at dsl_vnote (a1 = .str.5, ra + 0x2554); else the first u32
      read at dsl_u32 (s2 = V.digest, ra + 0x2738) *)
  Lemma AU_tr_VDG : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= ArmStmtA.V_A F -> ArmStmtA.V_A F + VSIZE <= 2^64 -> VAT psegs m (ArmStmtA.V_A F) v -> vmc_wf v ->
    mv_pc v <= mv_frame_end v -> rng RNG (ArmStmtA.V_A F) VSIZE ->
    (mv_frame_end v - mv_pc v <= 7 ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_VSJ) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 AddrAU.d_dsl____str__5) x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                     x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (7 < mv_frame_end v - mv_pc v ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_VDGR1) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 (mv_frame_end v - mv_pc v)) x12 x13 x14 x15 x16 x17
                                     (Z_to_bv 64 (mv_digest v)) x19 x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_u32) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) FR (Z_to_bv 64 AVStmts.A_V_DIGEST) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. unfold ASpInv.lregsA. remember (ArmStmtA.V_A F) as V eqn:EV. clear EV.
    intros VI VB V0 WF LE RV KS KL. unfold VSIZE in *.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_digest v WF) as R3.
    unfold zu64 in R1, R2, R3.
    unfold AVStmts.A_V_DIGEST. vat_open V0.
    (* ld pc ; ld fe ; sub ; li a0,7 ; bgeu a0,a1 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.le_gt_cases (mv_frame_end v - mv_pc v) 7) as [LE7|GT7].
    - brF_t Br. clear Br. (* auipc ; add a1 ; j + 0x254c ; mv a0,s10 ; jal dsl_vnote *)
      zstep. zstep. zstep. zstep. zstep. unfold AU_TR_VSJ in KS. exact (KS LE7).
    - brF_f Br. clear Br. (* j + 0x272c ; ld s2,160(s10) ; mv a0,s10 ; jal dsl_u32 *)
      zstep. zstep. zstep. zstep. unfold AU_TR_VDGR1 in KL. exact (KL GT7).
  Qed.

  (** after the short line's note, + 0x2554: j the fail tail *)
  Lemma AU_tr_VSJ : forall (RNG : footprint) (Q : machine_state -> Prop) (R : bvmap 5 word) (FR : bvmap 5 word) (fc : bv 32)
      (m : word -> option byte),
    ExecF.evtF psegs RNG Q (MS R FR (Z_to_bv 64 AVStmts.A_V_TFAIL) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS R FR (Z_to_bv 64 AU_TR_VSJ) fc None m (seg_rom psegs)).
  Proof. intros RNG Q R FR fc m K. unfold AU_TR_VSJ. zstep. unfold AVStmts.A_V_TFAIL in K. exact K. Qed.

  (** after the first dsl_u32, + 0x2738 (a0 = lo): mv s3,a0 ; mv a0,s10 ; jal dsl_u32 (ra + 0x2744) *)
  Lemma AU_tr_VDG1 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_VDGR2) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F)) x11
                                  x12 x13 x14 x15 x16 x17 x18 x10 x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AddrAU.f_dsl_u32) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) FR (Z_to_bv 64 AU_TR_VDGR1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold ASpInv.lregsA in *. unfold AU_TR_VDGR1.
    zstep. zstep. zstep. unfold AU_TR_VDGR2 in K. exact K.
  Qed.

  (** after the second dsl_u32, + 0x2744 (a0 = hi, s3 = lo, s2 = got): want = lo + 2^32 hi; a4 = pass / FAIL; a1 = .str.6;
      a0 = V ; a2 = want ; a3 = got ; jal dsl_vnote (ra + 0x30a0) *)
  Lemma AU_tr_VDG2 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE lo hi got : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 : word),
    0 <= lo < 2^32 -> 0 <= hi < 2^32 -> 0 <= got < 2^64 ->
    let want := lo + 4294967296 * hi in
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_VCMP1) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                  (Z_to_bv 64 AddrAU.d_dsl____str__6) (Z_to_bv 64 want) (Z_to_bv 64 got)
                                  (Z_to_bv 64 (au_pf_str (want =? got))) x15 x16 x17 (Z_to_bv 64 got) (Z_to_bv 64 want)
                                  x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 hi) x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 got) (Z_to_bv 64 lo) x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VDGR2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RL RH RG want K. unfold ASpInv.lregsA in *. unfold AU_TR_VDGR2.
    (* sll a0,a0,32 ; or s3,a0,s3 *)
    zstep. zstep. rewrite (lor_shl32F _ _ RL RH). fold want.
    assert (RW : 0 <= want < 2^64) by (unfold want; lia).
    unfold au_pf_str in K.
    zstep.   (* beq s3,s2 *)
    destruct (Z.eqb_spec want got) as [E|N].
    - brF_t Br. clear Br. (* + 0x2f6c a4 = pass ; + 0x2f74 a1 ; j ; mv ; mv ; mv ; jal *)
      do 9 zstep. unfold AU_TR_VCMP1 in K. exact K.
    - brF_f Br. clear Br. (* + 0x2750 a4 = FAIL ; j + 0x2f74 ; a1 ; j ; mv ; mv ; mv ; jal *)
      do 10 zstep. unfold AU_TR_VCMP1 in K. exact K.
  Qed.

  (** the compare site + 0x30a0: beq s3,s2 -> the join ; j the fail tail ([want] in s3, [got] in s2) *)
  Lemma AU_tr_VCMP1 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE want got : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 : word),
    0 <= want < 2^64 -> 0 <= got < 2^64 ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 got)
                                  (Z_to_bv 64 want) x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 (if want =? got then ASpFrags.A_TR_JOIN else AVStmts.A_V_TFAIL)) fc None m
                           (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 got)
                                  (Z_to_bv 64 want) x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VCMP1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RW RG K. unfold ASpInv.lregsA in *. unfold AU_TR_VCMP1.
    zstep.
    destruct (Z.eqb_spec want got) as [E|N].
    - brF_t Br. clear Br. unfold ASpFrags.A_TR_JOIN in K. exact K.
    - brF_f Br. clear Br. zstep. unfold AVStmts.A_V_TFAIL in K. exact K.
  Qed.
End TrAUV1.
