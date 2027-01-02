(*                      (                  ,            's        assignment; api r2          ASAN+UBSAN, pin                     ,
   lps         ): the MACHINE WALK of row AU_V3_SUB23 (AVStmts.V_check_stmtA 3 "last" and 4 "live", statement                      
   de02e71d), footprint form (LibA/ExecF.evtF over DAUImg.psegs, DUA/Sp/FpKitA last), over ASpInv.lregsA (V = s10, s1 = the slot
   base, s8 = 1, s11 = V + 576 = &V.h[16]). Style of              's AU_V2_SUB0_wF (every out-of-line call ends a lemma at the
   callee with ra fixed: dsl_u8 x3,          dsl_u8_specA_r2; dsl_vnote x4, the AU note site); the arms' logic                
   UBSan twin                U_V3_SUB23_walk          (= the 11-15 plain                      tr_V3 / tr_V4 / tr_live_loop). AU code
   (            dis/target_run.rel.dis):
     last  target_run+0x24a8  ld a0,16(s10) (pc) ; ld a1,32(s10) (frame_end) ; bne a1,a0 -> +0x26e0 ; a1 = .str.12 ; j +0x254c
           target_run+0x254c  mv a0,s10 ; jal dsl_vnote (ra +0x2554) ; +0x2554 j +0x2788 (AVStmts.A_V_TFAIL:
                              AU_V2_SUB0_wF.AU_tr_VSJ, the AU_V rows' one copy, with au_pf_str and land_ones64)
           target_run+0x26e0  mv a0,s10 ; jal dsl_u8 (ra +0x26e8)
           target_run+0x26e8  mv s2,a0 ; li a0,4 ; bltu s2,a0 -> +0x2f18 ; a1 = .str.13 ; j +0x277c: mv a0,s10 ; mv a2,s2 ;
                              jal dsl_vnote (ra = +0x2788, the fail tail)
           target_run+0x2f18  lw s3,116(s10) (last_rc) ; beq s2,s3 -> +0x3330 (a4 = .str.7) ; a4 = .str.8 ; +0x3338 a1 = .str.14 ;
                              mv a0,s10 ; mv a2,s2 ; mv a3,s3 ; jal dsl_vnote (ra +0x3350)
           target_run+0x3350  beq s2,s3 -> +0x3648 (ASpFrags.A_TR_JOIN) ; j +0x2788
     live  target_run+0x24c0  ld a0,16(s10) ; ld a1,32(s10) ; sub a1 = avail ; bltu s8 (= 1),a1 -> +0x2700 ; a1 = .str.15 ; j +0x254c
           target_run+0x2700  mv a0,s10 ; jal dsl_u8 (ra +0x2708) ; +0x2708 mv s2,a0 (kind) ; mv a0,s10 ; jal dsl_u8 (ra +0x2714)
           target_run+0x2714  mv s3,a0 (want) ; li a0,64 ; bgeu a0,s2 -> +0x2f2c ; a1 = .str.16 ; j +0x277c (note, ra the fail tail)
           target_run+0x2f2c  li s4,0 ; ld a0,456(s1) (= &V.h[0], ASpFrame.ta_vh) ; the count loop +0x2f34 .. +0x2f58 over the
                              24-byte cells (lw ; seqz ; snez ; xor ; seqz ; or ; and ; add a0,24 ; addw s4 ; bne a0,s11)
           target_run+0x2f5c  beq s3,s4 -> +0x3358 (a5 = .str.7) ; a5 = .str.8 ; +0x3360 a1 = .str.17 ; j +0x337c: mv a0,s10 ;
                              mv a2,s2 ; mv a3,s3 ; mv a4,s4 ; jal dsl_vnote (ra +0x3390)
           target_run+0x3390  beq s3,s4 -> +0x3648 ; j +0x2788
   No sanitizer site on these arms (         ub 0, asan 0). String objects by content (                        ): dsl.c .str.7
   "pass", .str.8 "FAIL", .str.12 .. .str.17 the six formats. Symbol plus offset only. Every proof ends in Qed; nothing is
   assumed. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
(* the AU_V rows' ONE home of AU_TR_VSJ / AU_tr_VSJ, au_pf_str and land_ones64 (             's published walk,       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require Import AU_V2_SUB0_wF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** the arms' return points (target_run + offset) and the strings (AU_TR_VSJ, the short notes' return, and au_pf_str,
       "pass" / "FAIL", are AU_V2_SUB0_wF's) *)
Definition AU_TR_V3U8 : Z := (addr! (AddrAU.f_target_run + 0x26e8)).    (** last: after dsl_u8 (want) *)
Definition AU_TR_V3CMP : Z := (addr! (AddrAU.f_target_run + 0x3350)).   (** last: after the want/got note: beq s2,s3 *)
Definition AU_TR_V4U8A : Z := (addr! (AddrAU.f_target_run + 0x2708)).   (** live: after dsl_u8 (kind) *)
Definition AU_TR_V4U8B : Z := (addr! (AddrAU.f_target_run + 0x2714)).   (** live: after dsl_u8 (want) *)
Definition AU_TR_V4LOOP : Z := (addr! (AddrAU.f_target_run + 0x2f34)).  (** live: the count loop's head *)
Definition AU_TR_V4DONE : Z := (addr! (AddrAU.f_target_run + 0x2f5c)).  (** live: after the loop: beq s3,s4 *)
Definition AU_TR_V4CMP : Z := (addr! (AddrAU.f_target_run + 0x3390)).   (** live: after the kind/want/got note: beq s3,s4 *)
Definition AU_FMT_LAST_SHORT : Z := AddrAU.d_dsl____str__12.    (** "expect last short FAIL\n" *)
Definition AU_FMT_LAST_UNKNOWN : Z := AddrAU.d_dsl____str__13.  (** "expect last want=%u unknown FAIL\n" *)
Definition AU_FMT_LAST : Z := AddrAU.d_dsl____str__14.          (** "expect last want=%u got=%d %s\n" *)
Definition AU_FMT_LIVE_SHORT : Z := AddrAU.d_dsl____str__15.    (** "expect live short FAIL\n" *)
Definition AU_FMT_LIVE_RANGE : Z := AddrAU.d_dsl____str__16.    (** "expect live kind=%u range FAIL\n" *)
Definition AU_FMT_LIVE : Z := AddrAU.d_dsl____str__17.          (** "expect live kind=%u want=%u got=%u %s\n" *)

(* ==================================================================== *)
(** ** the expect-live count over V's cell record (RULING      11-15 D17b/DP/Sp/P_tr_Vc.v l.539-545 and l.553, same names, as
                     's UBSan walk; the 11-15 module is image-dependent and has no r2 build) *)
(* ==================================================================== *)
(** 11-15 P_tr_Vc.v:539 *)
Definition live_hit (kind kd : Z) : bool := negb (kd =? 0) && ((kind =? 0) || (Z.land kd 4294967295 =? kind)).
(** 11-15 P_tr_Vc.v:540 *)
Fixpoint live_cnt (kind : Z) (hs : list (Z * Z * Z)) : Z :=
  match hs with [] => 0 | (kd, _, _) :: t => (if live_hit kind kd then 1 else 0) + live_cnt kind t end.
(** 11-15 P_tr_Vc.v:542 *)
Lemma live_cnt_range : forall kind hs, 0 <= live_cnt kind hs <= Z.of_nat (length hs).
Proof. intros kind hs. induction hs as [|[[kd p] n] hs IH]; cbn [live_cnt length]; [lia|]. destruct (live_hit kind kd); lia. Qed.

(** 11-15 P_tr_Vc.v:553: the branch-free predicate the loop body computes: (kd != 0) & ((kind == 0) | (kd == kind)) *)
Lemma live_bit_eq : forall kind kd, 0 <= kd < 2^31 -> 0 <= kind < 256 ->
  Z.land (Z.b2z (0 <? kd)) (Z.lor (Z.b2z (kind <? 1)) (Z.b2z (Z.lxor kd kind <? 1))) = (if live_hit kind kd then 1 else 0).
Proof.
  intros kind kd KD KI. unfold live_hit. change 4294967295 with (Z.ones 32). rewrite Z.land_ones, (Z.mod_small kd (2^32)) by lia.
  pose proof (proj2 (Z.lxor_nonneg kd kind) ltac:(lia)) as LX.
  destruct (Z.ltb_spec 0 kd) as [A|A]; destruct (Z.ltb_spec kind 1) as [B|B]; destruct (Z.ltb_spec (Z.lxor kd kind) 1) as [C|C];
    destruct (Z.eqb_spec kd 0) as [D|D]; destruct (Z.eqb_spec kind 0) as [E|E]; destruct (Z.eqb_spec kd kind) as [G|G];
    cbn [Z.b2z Z.land Z.lor negb andb orb]; try reflexivity; try lia.
  all: try (exfalso; assert (X : Z.lxor kd kind = 0) by lia; apply Z.lxor_eq in X; lia).
  all: try (exfalso; subst; rewrite Z.lxor_nilpotent in C; lia).
  all: try reflexivity.
Qed.

(** refute the other side of a word compare of two values in the signed range (land_ones64: AU_V2_SUB0_wF's) *)
Ltac wcmp_refute Br :=
  first [ (subst; lia)
        | (rewrite ?land_ones64 in Br; Z.div_mod_to_equations; lia) ].

Section TrAUV3.
  Context {rc : runConstT}.

  (* ================================================================== *)
  (** [AU_tr_V3] the last arm + 0x24a8: no operand byte (frame_end = pc) -> the short note at dsl_vnote (a1 = .str.12,
      ra + 0x2554); else dsl_u8 (ra + 0x26e8) *)
  (* ================================================================== *)
  Lemma AU_tr_V3 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= ArmStmtA.V_A F -> ArmStmtA.V_A F + VSIZE <= 2^64 -> VAT psegs m (ArmStmtA.V_A F) v -> vmc_wf v ->
    rng RNG (ArmStmtA.V_A F) VSIZE ->
    (mv_frame_end v = mv_pc v ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_VSJ) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 AU_FMT_LAST_SHORT) x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (mv_frame_end v <> mv_pc v ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_V3U8) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 (mv_frame_end v)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) FR (Z_to_bv 64 AVStmts.A_V_LAST) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. unfold ASpInv.lregsA. remember (ArmStmtA.V_A F) as V eqn:EV. clear EV.
    intros VI VB V0 WF RV KS KO. unfold VSIZE in *.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
    unfold AVStmts.A_V_LAST. vat_open V0.
    (* ld pc ; ld fe ; bne a1,a0 *)
    zstep. zstep. zstep.
    destruct (Z.eq_dec (mv_frame_end v) (mv_pc v)) as [EQ|NE].
    - brF_f Br. clear Br. (* auipc ; add a1 ; j + 0x254c ; mv a0,s10 ; jal dsl_vnote *)
      zstep. zstep. zstep. zstep. zstep. unfold AU_TR_VSJ, AU_FMT_LAST_SHORT in KS. exact (KS EQ).
    - brF_t Br. clear Br. (* + 0x26e0: mv a0,s10 ; jal dsl_u8 *)
      zstep. zstep. unfold AU_TR_V3U8 in KO. exact (KO NE).
  Qed.

  (* the short notes return to + 0x2554: AU_V2_SUB0_wF.AU_tr_VSJ (j the fail tail) *)

  (* ================================================================== *)
  (** [AU_tr_V3w] + 0x26e8, back from dsl_u8 (a0 = want w): w >= 4 -> the unknown FAIL note (a1 = .str.13, a2 = w, ra = the
      fail tail); else the want/got note (a1 = .str.14, a2 = w, a3 = last_rc, a4 = pass / FAIL, ra + 0x3350) *)
  (* ================================================================== *)
  Lemma AU_tr_V3w : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE w : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    0 <= w < 256 -> AddrAU.img_hi <= ArmStmtA.V_A F -> ArmStmtA.V_A F + VSIZE <= 2^64 -> VAT psegs m (ArmStmtA.V_A F) v -> vmc_wf v ->
    rng RNG (ArmStmtA.V_A F) VSIZE ->
    (4 <= w ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AVStmts.A_V_TFAIL) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 AU_FMT_LAST_UNKNOWN) (Z_to_bv 64 w) x13 x14 x15 x16 x17 (Z_to_bv 64 w) x19 x20 x22 x25
                                     x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (w < 4 ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_V3CMP) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 AU_FMT_LAST) (Z_to_bv 64 w) (Z_to_bv 64 (mv_last_rc v))
                                     (Z_to_bv 64 (au_pf_str (w =? mv_last_rc v))) x15 x16 x17 (Z_to_bv 64 w) (Z_to_bv 64 (mv_last_rc v))
                                     x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 w) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) FR (Z_to_bv 64 AU_TR_V3U8) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. unfold ASpInv.lregsA. remember (ArmStmtA.V_A F) as V eqn:EV. clear EV.
    intros WR VI VB V0 WF RV KU KL. unfold VSIZE in *.
    pose proof (wf_last_rc v WF) as R3. unfold zi31 in R3.
    unfold AU_TR_V3U8. vat_open V0.
    (* mv s2,a0 ; li a0,4 ; bltu s2,a0 *)
    zstep. zstep. zstep.
    destruct (Z.lt_ge_cases w 4) as [LT4|GE4].
    - brF_t Br. clear Br.
      (* + 0x2f18: lw s3,116(s10) ; beq s2,s3 *)
      zstep. rewrite (sx32_small (mv_last_rc v)) by lia. zstep.
      unfold au_pf_str, AU_TR_V3CMP, AU_FMT_LAST in KL. specialize (KL LT4).
      destruct (Z.eqb_spec w (mv_last_rc v)) as [E|NE].
      + brF_t_by Br ltac:(clear - Br E WR R3; Z.div_mod_to_equations; lia). all: try clear Br.
        (* + 0x3330: auipc ; add a4 (pass) ; + 0x3338: auipc ; add a1 ; mv a0 ; mv a2 ; mv a3 ; jal dsl_vnote *)
        do 8 zstep. exact KL.
      + brF_f_by Br ltac:(clear - Br NE WR R3; Z.div_mod_to_equations; lia). all: try clear Br.
        (* auipc ; add a4 (FAIL) ; j + 0x3338 ; auipc ; add a1 ; mv a0 ; mv a2 ; mv a3 ; jal dsl_vnote *)
        do 9 zstep. exact KL.
    - brF_f Br. clear Br.
      (* auipc ; add a1 (.str.13) ; j + 0x277c ; mv a0,s10 ; mv a2,s2 ; jal dsl_vnote *)
      do 6 zstep. unfold AVStmts.A_V_TFAIL, AU_FMT_LAST_UNKNOWN in KU. exact (KU GE4).
  Qed.

  (** [AU_tr_V3CMP] + 0x3350: beq s2,s3 -> the join ; j the fail tail (want in s2, got in s3; got is signed) *)
  Lemma AU_tr_V3CMP : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE want got : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 : word),
    -2^63 <= want < 2^63 -> -2^63 <= got < 2^63 ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 want)
                                  (Z_to_bv 64 got) x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 (if want =? got then ASpFrags.A_TR_JOIN else AVStmts.A_V_TFAIL)) fc None m
                           (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 want)
                                  (Z_to_bv 64 got) x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_V3CMP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RW RG K. unfold ASpInv.lregsA in *. unfold AU_TR_V3CMP.
    zstep.
    destruct (Z.eqb_spec want got) as [E|N].
    - brF_t_by Br ltac:(clear - Br E RW RG; wcmp_refute Br). all: try clear Br.
      unfold ASpFrags.A_TR_JOIN in K. exact K.
    - brF_f_by Br ltac:(clear - Br N RW RG; wcmp_refute Br). all: try clear Br.
      zstep. unfold AVStmts.A_V_TFAIL in K. exact K.
  Qed.

  (* ================================================================== *)
  (** [AU_tr_V4] the live arm + 0x24c0: fewer than 2 operand bytes -> the short note (a1 = .str.15, ra + 0x2554); else
      dsl_u8 (ra + 0x2708) *)
  (* ================================================================== *)
  Lemma AU_tr_V4 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= ArmStmtA.V_A F -> ArmStmtA.V_A F + VSIZE <= 2^64 -> VAT psegs m (ArmStmtA.V_A F) v -> vmc_wf v ->
    mv_pc v <= mv_frame_end v -> rng RNG (ArmStmtA.V_A F) VSIZE ->
    (mv_frame_end v - mv_pc v < 2 ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_VSJ) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 AU_FMT_LIVE_SHORT) x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (2 <= mv_frame_end v - mv_pc v ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_V4U8A) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 (mv_frame_end v - mv_pc v)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                     x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) FR (Z_to_bv 64 AVStmts.A_V_LIVE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. unfold ASpInv.lregsA. remember (ArmStmtA.V_A F) as V eqn:EV. clear EV.
    intros VI VB V0 WF LE RV KS KO. unfold VSIZE in *.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
    unfold AVStmts.A_V_LIVE. vat_open V0.
    (* ld pc ; ld fe ; sub a1 ; bltu s8,a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 2) as [LT|GE].
    - brF_f Br. clear Br. (* auipc ; add a1 ; j + 0x254c ; mv a0,s10 ; jal dsl_vnote *)
      zstep. zstep. zstep. zstep. zstep. unfold AU_TR_VSJ, AU_FMT_LIVE_SHORT in KS. exact (KS LT).
    - brF_t Br. clear Br. (* + 0x2700: mv a0,s10 ; jal dsl_u8 *)
      zstep. zstep. unfold AU_TR_V4U8A in KO. exact (KO GE).
  Qed.

  (** [AU_tr_V4k] + 0x2708, back from dsl_u8 (a0 = kind k): s2 = k ; a0 = V ; jal dsl_u8 (ra + 0x2714) *)
  Lemma AU_tr_V4k : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_V4U8B) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F)) x11
                                  x12 x13 x14 x15 x16 x17 x10 x19 x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) FR (Z_to_bv 64 AU_TR_V4U8A) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold ASpInv.lregsA in *. unfold AU_TR_V4U8A.
    (* mv s2,a0 ; mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep. zstep. unfold AU_TR_V4U8B in K. exact K.
  Qed.

  (* ================================================================== *)
  (** [AU_tr_V4w] + 0x2714, back from dsl_u8 (a0 = want w, s2 = kind k): k > 64 -> the range FAIL note (a1 = .str.16,
      a2 = k, ra = the fail tail); else s4 = 0 ; a0 = slot 456 = &V.h[0] ; the count loop's head *)
  (* ================================================================== *)
  Lemma AU_tr_V4w : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE k w : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    0 <= k < 256 -> 0 <= w < 256 -> 0 <= ArmStmtA.ac_s1 F -> ArmStmtA.ac_s1 F + 464 <= 2^64 ->
    0 <= ArmStmtA.V_A F -> ArmStmtA.V_A F + VSIZE <= 2^64 ->
    rw_cells psegs m (ArmStmtA.ac_s1 F + 456) [C8 (Z_to_bv 64 (ArmStmtA.V_A F + 192))] -> rng RNG (ArmStmtA.ac_s1 F + 456) 8 ->
    (64 < k ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AVStmts.A_V_TFAIL) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 AU_FMT_LIVE_RANGE) (Z_to_bv 64 k) x13 x14 x15 x16 x17 (Z_to_bv 64 k) (Z_to_bv 64 w)
                                     x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (k <= 64 ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F + 192)) x11 x12 x13 x14 x15 x16 x17
                                     (Z_to_bv 64 k) (Z_to_bv 64 w) (Z_to_bv 64 0) x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AU_TR_V4LOOP) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 w) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 k) x19 x20
                                  x22 x25 x28 x29 x30 x31) FR (Z_to_bv 64 AU_TR_V4U8B) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. unfold ASpInv.lregsA. intros KR WR S10 S1B V0 VB S456 R456 KG KC. unfold VSIZE in *.
    unfold AU_TR_V4U8B.
    (* mv s3,a0 ; li a0,64 ; bgeu a0,s2 *)
    zstep. zstep. zstep.
    destruct (Z.le_gt_cases k 64) as [KLE|KGT].
    - brF_t Br. clear Br. (* + 0x2f2c: li s4,0 ; ld a0,456(s1) *)
      zstep. zstep. unfold AU_TR_V4LOOP in KC. exact (KC KLE).
    - brF_f Br. clear Br. (* auipc ; add a1 (.str.16) ; j + 0x277c ; mv a0,s10 ; mv a2,s2 ; jal dsl_vnote *)
      do 6 zstep. unfold AVStmts.A_V_TFAIL, AU_FMT_LIVE_RANGE in KG. exact (KG KGT).
  Qed.

  (* ================================================================== *)
  (** [AU_tr_V4loop] the count loop + 0x2f34 .. + 0x2f58 over V.h[] (11-15 tr_live_loop): a0 walks the 24-byte cells from
      &V.h[|pre|] to &V.h[16] = s11 (= V + 576), s4 accumulates, s2 = kind; a1 a2 a3 scratch; exits to + 0x2f5c *)
  (* ================================================================== *)
  Lemma AU_tr_V4loop : forall (post pre : list (Z * Z * Z)) (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA)
      (SPE hA kind acc : Z) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x22 x25 x28 x29 x30 x31 : word),
    0 <= ArmStmtA.V_A F -> ArmStmtA.V_A F + VSIZE <= 2^64 -> rng RNG (ArmStmtA.V_A F) VSIZE ->
    hA = ArmStmtA.V_A F + 192 + 24 * Z.of_nat (length pre) ->
    rw_cells psegs m hA (hcells post) ->
    (length pre + length post = 16)%nat -> post <> [] ->
    Forall (fun e : Z * Z * Z => let '(kd, _, _) := e in 0 <= kd < 2^31) post ->
    0 <= kind < 256 -> 0 <= acc <= Z.of_nat (length pre) ->
    (forall y11 y12 y13 : word,
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F + 576)) y11 y12 y13 x14 x15 x16 x17
                                     (Z_to_bv 64 kind) x19 (Z_to_bv 64 (acc + live_cnt kind post)) x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AU_TR_V4DONE) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 hA) x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 kind) x19 (Z_to_bv 64 acc) x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_V4LOOP) fc None m (seg_rom psegs)).
  Proof.
    induction post as [|e post IH]; intros pre RNG Q F SPE hA kind acc m FR fc x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x22 x25
      x28 x29 x30 x31 V0 VB RV EhA RW LEN NE FA KI ACC K; [exfalso; apply NE; reflexivity|].
    unfold ASpInv.lregsA in *. unfold VSIZE in *. unfold AU_TR_V4LOOP, AU_TR_V4DONE in *.
    change (e :: post) with ([] ++ e :: post) in RW. apply (proj1 (hcells_split3 psegs _ _ [] e post)) in RW.
    destruct RW as (_ & VE & RW2).
    cbn [Datatypes.length Z.of_nat] in VE, RW2.
    rewrite Z.mul_0_r, Z.add_0_r in VE, RW2. unfold hcell in VE.
    destruct e as [[kd p] n]. apply Forall_cons_iff in FA. destruct FA as [KD FA]. cbn [fst snd] in KD.
    cbn [Datatypes.length] in LEN.
    assert (HR : ArmStmtA.V_A F + 192 <= hA /\ hA + 24 <= ArmStmtA.V_A F + 576) by (subst hA; lia).
    (* lw ; seqz ; snez ; xor ; seqz ; or ; and ; add ; addw *)
    zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (live_bit_eq kind kd) by lia.
    set (b := if live_hit kind kd then 1 else 0) in *.
    assert (BR : 0 <= b <= 1) by (subst b; destruct (live_hit kind kd); lia).
    rewrite (swrap32_id (acc + b)) by lia.
    (* bne a0,s11 *)
    zstep.
    destruct post as [|e' post'].
    - (* the last cell: fall through *)
      cbn [Datatypes.length Nat.add] in LEN.
      brF_f_by Br ltac:(clear - Br EhA LEN V0 VB; subst hA; cbn [Datatypes.length] in *; Z.div_mod_to_equations; lia).
      all: try clear Br.
      cbn [live_cnt] in K. rewrite Z.add_0_r in K. subst b.
      replace (hA + 24) with (ArmStmtA.V_A F + 576) by (subst hA; lia). apply K.
    - cbn [Datatypes.length Nat.add] in LEN.
      brF_t_by Br ltac:(clear - Br EhA LEN V0 VB; subst hA; cbn [Datatypes.length] in *; Z.div_mod_to_equations; lia).
      all: try clear Br.
      eapply (IH (pre ++ [(kd, p, n)]) RNG Q F SPE (hA + 24)); try first [exact V0| exact VB| exact RV| discriminate| exact FA| lia].
      + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
      + replace (hA + 24) with (hA + Z.of_nat 24) by lia. exact RW2.
      + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
      + rewrite length_app. cbn [Datatypes.length Nat.add]. pose proof (live_cnt_range kind (e' :: post')) as LR. lia.
      + intros y11 y12 y13. cbn [live_cnt] in K. subst b. rewrite <- Z.add_assoc. apply K.
  Qed.

  (* ================================================================== *)
  (** [AU_tr_V4cmp] + 0x2f5c (s2 = kind k, s3 = want w, s4 = got g): the line: a1 = .str.17, a2 = k, a3 = w, a4 = g,
      a5 = pass / FAIL ; jal dsl_vnote (ra + 0x3390) *)
  (* ================================================================== *)
  Lemma AU_tr_V4cmp : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE k w g : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x25 x28 x29 x30 x31 : word),
    0 <= w < 2^64 -> 0 <= g < 2^64 ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_V4CMP) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                  (Z_to_bv 64 AU_FMT_LIVE) (Z_to_bv 64 k) (Z_to_bv 64 w) (Z_to_bv 64 g)
                                  (Z_to_bv 64 (au_pf_str (w =? g))) x16 x17 (Z_to_bv 64 k) (Z_to_bv 64 w) (Z_to_bv 64 g)
                                  x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 k) (Z_to_bv 64 w)
                                  (Z_to_bv 64 g) x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_V4DONE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros WR GR K. unfold ASpInv.lregsA in *. unfold AU_TR_V4DONE.
    unfold au_pf_str, AU_TR_V4CMP, AU_FMT_LIVE in K.
    zstep.   (* beq s3,s4 *)
    destruct (Z.eqb_spec w g) as [E|N].
    - brF_t Br. clear Br.
      (* + 0x3358: auipc ; add a5 (pass) ; + 0x3360: auipc ; add a1 ; j + 0x337c ; mv a0 ; mv a2 ; mv a3 ; mv a4 ; jal *)
      do 10 zstep. exact K.
    - brF_f Br. clear Br.
      (* auipc ; add a5 (FAIL) ; j + 0x3360 ; auipc ; add a1 ; j + 0x337c ; mv a0 ; mv a2 ; mv a3 ; mv a4 ; jal *)
      do 11 zstep. exact K.
  Qed.

  (** [AU_tr_V4CMP] + 0x3390: beq s3,s4 -> the join ; j the fail tail (want in s3, got in s4) *)
  Lemma AU_tr_V4CMP : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE want got : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x25 x28 x29 x30 x31 : word),
    0 <= want < 2^64 -> 0 <= got < 2^64 ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 want)
                                  (Z_to_bv 64 got) x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 (if want =? got then ASpFrags.A_TR_JOIN else AVStmts.A_V_TFAIL)) fc None m
                           (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 want)
                                  (Z_to_bv 64 got) x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_V4CMP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RW RG K. unfold ASpInv.lregsA in *. unfold AU_TR_V4CMP.
    zstep.
    destruct (Z.eqb_spec want got) as [E|N].
    - brF_t Br. clear Br. unfold ASpFrags.A_TR_JOIN in K. exact K.
    - brF_f Br. clear Br. zstep. unfold AVStmts.A_V_TFAIL in K. exact K.
  Qed.
End TrAUV3.
