(*                        (successor of          ;              ;             ,     ,    ): the MACHINE WALK of target_run
   segment AU_A15 = ARM 15 (inf_reset) on the r2 ASAN+UBSAN pin (api r2         ,             asan-ubsan 82286177, lps
   7706b902), in the footprint form (LibA/ExecF.evtF over a footprint RNG, DUA/Sp/FpKitA), as the arm statement
   D17b/DUAU/Tr2/ArmStmtA.arm_stmtA is. Route: the 11-15 ASan+UBSan ("Both") arm-15 walk pieces, replay-free copies
                                                                     (tr_R0A, tr_RcA, tr_RrA, tr_RnA), A_tr_RS1A.v
   (tr_R1A), A_tr_RS2A.v (tr_R2aA), A_tr_RS4A.v (tr_R2bA), A_tr_RS3A.v (tr_R2cA, tr_R2dA), A_tr_RS6A.v (tr_R3A, tr_RnfA,
   tr_RnoteA), carried to r2: dsl_step is INLINED in target_run (entry = op-table word 15, the arm runs to the shared
   accounting tail target_run+0x35e4, rc in s4, op in s6), the r2 op has no inflateResetKeep (which = byte & 1, dsl.c
           ; DslSpec/ZArmsGen.op_inf_reset_r2), the AU register roles (           item 9: V = s10, slot base s1, op k in
   s6; this arm: the stream in s3, which in s2, wb in s4, nwb in s5, rc in s6, the op saved in s9), the hn word in slot
   s1 + 504. dsl_u8 is a CALL, cited through the AU site                                    (Section Hypothesis
   dsl_u8_specA_r2, as the 11-15 pieces cite A_u8FW.dsl_u8_specA); every other callee (want_inf, inflateReset,
   inflateReset2, dsl_hset, dsl_note) and the accounting tail (AU_H1_ACCT) are the composition's: those pieces end at the
   callee's entry with its return address in ra, or at the tail. Symbol + offset only.
   The r2 AU code (             asan-ubsan target_run; reach                     , 106 instructions with the tail):
     +0x1210 sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_inf                                  (au15_entry)
     +0x1220 mv s3,a0 ; mv a0,s10 ; jal dsl_u8                                                            (au15_wback)
     +0x122c bnez s3 ; NULL: j +0x2484 ; li s4,2 ; j +0x35e4 ;
             +0x1234 lbu a1,504(s1) ; and s2,a0,1 ; add s4,a1,-64 ; beqz s2 ;
             which 0: +0x1248 mv s9,s6 ; mv a0,s3 ; jal inflateReset ; which 1: +0x1244 j +0x2664          (au15_pick)
     +0x2664 mv a0,s10 ; jal dsl_u8 ; and s5,a0,7                                                         (au15_r2a)
     +0x2670 mv a0,s10 ; jal dsl_u8 ; zext.b a1,a0 ; li a2,205 ; mul ; srl a1,10 ; sll a2,a1,2 ; subw ; subw ;
             zext.b a0,a0 (a0 = byte mod 5)                                                               (au15_r2b)
     +0x2698 the mode switch (+0x26a0.., +0x2a5c.., +0x33c4 / +0x33d0 / +0x33d8; each path mv s9,s6) ;
             +0x33e0 mv a0,s3 ; mv a1,s5 ; jal inflateReset2                                              (au15_r2c)
     +0x33ec mv s6,a0 ; bnez a0 -> +0x3414 ; rc = 0: add a4,s5,64 ; li a1,4 ; mv a0,s10 ; mv a2,s3 ; mv a3,s3 ;
             jal dsl_hset                                                                                 (au15_r2back)
     +0x340c li s6,0 ; mv s4,s5                                                                           (au15_hsback)
     +0x3414 auipc/add a1 = fmt (AddrAU.d___str__57, "inf_reset which=%u wb=%d rc=%d\n") ; mv a0,s10 ; mv a2,s2 ;
             mv a3,s4 ; mv a4,s6 ; jal dsl_note                                                           (au15_note)
     +0x1254 mv s6,a0 ; j +0x3414 ; the note                                                              (au15_r0back)
     +0x3430 snez s4,s6 ; ld s5,368(s1) (F + 160) ; mv s6,s9 ; j +0x35e4                                  (au15_post) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import dsl_u8_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation wz z := (Z_to_bv 64 z).

(** ** the arm's labels (symbol + offset), its string *)
Definition AU15_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x1210)).      (** op-table word 15 *)
Definition AU15_RET_WI : Z := (addr! (AddrAU.f_target_run + 0x1220)).     (** ra of [jal want_inf] *)
Definition AU15_RET_U8A : Z := (addr! (AddrAU.f_target_run + 0x122c)).    (** ra of the which byte's [jal dsl_u8] *)
Definition AU15_RET_R0 : Z := (addr! (AddrAU.f_target_run + 0x1254)).     (** ra of [jal inflateReset] *)
Definition AU15_R2 : Z := (addr! (AddrAU.f_target_run + 0x2664)).         (** the Reset2 path *)
Definition AU15_BASED : Z := (addr! (AddrAU.f_target_run + 0x2670)).      (** s5 = base byte & 7 *)
Definition AU15_MODED : Z := (addr! (AddrAU.f_target_run + 0x2698)).      (** a0 = mode byte mod 5, s5 = base *)
Definition AU15_RET_R2 : Z := (addr! (AddrAU.f_target_run + 0x33ec)).     (** ra of [jal inflateReset2] *)
Definition AU15_RET_HS : Z := (addr! (AddrAU.f_target_run + 0x340c)).     (** ra of [jal dsl_hset] *)
Definition AU15_NOTE : Z := (addr! (AddrAU.f_target_run + 0x3414)).       (** the note's arguments *)
Definition AU15_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x3430)).   (** ra of [jal dsl_note] *)
Definition AU15_TAIL : Z := (addr! (AddrAU.f_target_run + 0x35e4)).       (** the shared accounting tail (rc in s4, op in s6) *)
Definition AU15_FMT : Z := AddrAU.d___str__57.                            (** "inf_reset which=%u wb=%d rc=%d\n" *)

(** the window bits of the Reset2 path: the r2 model's nwb (ZArmsGen.op_inf_reset_r2: iwb_of (8 + bs) md), as 11-15
    A_tr_RS3A.r2_wbA *)
Definition r2_wbA (bs md : Z) : Z := ZArmsGen.iwb_of (8 + bs) (Z.to_N md).

(** ** small pure lemmas (RULING    ; their 11-15 sources named) *)
(** 11-15 Both A_tr_RSA.c8_split1A: a word cell as its low byte and the seven others (for an [lbu] of the low byte) *)
Lemma c8_split1A : forall segs m A (w : word),
  rw_cells segs m A [C8 w] -> rw_cells segs m A [CB 1 [Z_to_bv 8 (bv_unsigned w)]; CB 7 (Z_to_le_bytes 7 (Z.shiftr (bv_unsigned w) 8))].
Proof.
  intros segs m A w H. eapply rw_cells_recast; [exact H| | |].
  - cbn. repeat split; try reflexivity; try apply length_Z_to_le_bytes.
  - cbn [cells_bytes cbytes app]. unfold le8, word_to_le_bytes. cbn [Z_to_le_bytes]. rewrite app_nil_r. reflexivity.
  - reflexivity.
Qed.
(** 11-15 Both A_tr_RS2A.land7_mod8A *)
Lemma land7_mod8A : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
(** the r2 which = byte & 1 (in place of the 11-15 byte mod 3) *)
Lemma land1_mod2A : forall b, 0 <= b -> Z.land b 1 = b mod 2.
Proof. intros b Hb. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.
(** 11-15 Both A_tr_RS3A.bv_lts_smallA *)
Lemma bv_lts_smallA : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed, !unsigned_lit by lia.
  destruct (Z.ltb_spec0 a (2^63)); destruct (Z.ltb_spec0 b (2^63)); lia.
Qed.
(** 11-15 Both A_tr_RS3A.r2_wb1_wordA: mode 1's window bits, any 64-bit rendering of - (8 + base) *)
Lemma r2_wb1_wordA : forall bs z, (exists k, z = - (8 + bs) + k * 18446744073709551616) ->
  Z_to_bv 64 z = Z_to_bv 64 (r2_wbA bs 1).
Proof.
  intros bs z [k ->]. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, r2_wbA, ZArmsGen.iwb_of.
  cbn [Z.to_N N.eqb Pos.eqb]. change (bv_modulus 64) with 18446744073709551616.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Section ArmAU15.
  Context {rc : RunConst.runConstT}.
  (** the AU dsl_u8 contract (                                  ; 11-15 Both A_u8FW.dsl_u8_specA) *)
  Hypothesis dsl_u8_specA_r2 : dsl_u8_specA_r2_stmt.

  (* ====================================================================== *)
  (** ** au15_entry (11-15 tr_R0A): +0x1210 sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_inf *)
  (* ====================================================================== *)
  Lemma au15_entry : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (S1 vA : Z) (hv : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 504) [C8 hv] -> Mem.mem_inv psegs m -> 0 <= S1 -> S1 + 536 <= 2^64 -> LibA.ExecF.rng RNG S1 536 ->
    (forall m' : word -> option byte,
       rw_cells psegs m' (S1 + 504) [C8 (wz 0)] -> Mem.mem_inv psegs m' -> munch [(S1 + 504, S1 + 512)] m m' -> wmono psegs m m' ->
       LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR (wz AU15_RET_WI) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 504)) x12 x13 x14
                                   x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                     F (wz AddrAU.f_want_inf) fc None m' (PropExec.seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                  F (wz AU15_ENTRY) fc None m (PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros RC MI S0 S1B FR K. unfold AU15_ENTRY, AU15_RET_WI in *.
    pose proof (munch_refl [(S1 + 504, S1 + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. zstep. zstep. zstep.
    eapply K; try eassumption.
  Qed.

  (* ====================================================================== *)
  (** ** au15_wback (11-15 tr_R1A): back from want_inf (+0x1220, a0 = the stream word pv): mv s3,a0 ; mv a0,s10 ;
      jal dsl_u8 (the AU site) ; at +0x122c a0 = the which byte *)
  (* ====================================================================== *)
  Lemma au15_wback : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (sp vA lo pv : Z) (v : vmc) (P : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> Mem.mem_inv psegs m -> u8_pre vA v P ->
    stk psegs m lo sp -> lo + 16 <= sp -> RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 16) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    ShadowA.shbase_ok psegs m -> ShadowA.shz0 psegs m vA VSIZE -> ShadowA.shz psegs m (mv_prog v) (mv_prog_len v) ->
    LayoutA.amem_rng vA VSIZE -> LayoutA.amem_rng (mv_prog v) (mv_prog_len v) -> AddrAU.img_hi <= vA ->
    LibA.ExecF.rng RNG lo (sp - lo) ->
    LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    LibA.ExecF.rng RNG vA VSIZE -> LibA.ExecF.rng RNG (ShadowA.shadow_of vA) (Z.of_nat (ShadowA.nshz vA VSIZE)) ->
    LibA.ExecF.rng RNG (mv_prog v) (mv_prog_len v) ->
    LibA.ExecF.rng RNG (ShadowA.shadow_of (mv_prog v)) (Z.of_nat (ShadowA.nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : word -> option byte) (y1 y11 y12 y13 y14 y15 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> Mem.mem_inv psegs m' -> stk psegs m' lo sp ->
       ShadowA.shbase_ok psegs m' -> ShadowA.shz0 psegs m' vA VSIZE -> ShadowA.shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (sp - 16, sp)] m m' -> wmono psegs m m' ->
       LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR y1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (u8_val v P)) y11 y12 y13 y14 y15 x16 x17
                                   x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                     F (wz AU15_RET_U8A) fc None m' (PropExec.seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                  F (MState.ret_pc (wz AU15_RET_WI)) fc None m (PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros PVR V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS K.
    unfold AU15_RET_WI, AU15_RET_U8A in *.
    rewrite (MState.ret_pc_even (addr! (AddrAU.f_target_run + 0x1220))) by (cbn; lia).
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv s3,a0 ; mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep. zstep.
    call (dsl_u8_specA_r2 RNG sp vA v P lo);
      [exact V| exact PB| exact MI| exact PRE| exact ST| exact LO| exact LOA| exact SEPV| exact SEPP| exact PLP| exact SHB0
      | exact SZV| exact SZP| exact RV| exact RP| exact VIM|].
    rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
    eapply K; [exact V2| exact PB2| exact MI0| exact ST2| exact SHB2| exact SZV2| exact SZP2| exact MU| exact WM].
  Qed.

  (* ====================================================================== *)
  (** ** au15_pick (11-15 tr_RcA, r2: which = byte & 1, no inflateResetKeep): at +0x122c (a0 = the which byte b, s3 = d):
      d = 0: s4 := 2, the tail | lbu a1 = hn's low byte ; s2 := b & 1 ; s4 := low byte - 64 ;
      which 0: s9 := s6 ; inflateReset(d) | which 1: the Reset2 path (+0x2664) *)
  (* ====================================================================== *)
  Lemma au15_pick : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (S1 d hn b : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= d < 2^64 -> 0 <= hn < 2^64 -> 0 <= b < 256 ->
    rw_cells psegs m (S1 + 504) [C8 (wz hn)] -> Mem.mem_inv psegs m -> 0 <= S1 -> S1 + 536 <= 2^64 -> LibA.ExecF.rng RNG S1 536 ->
    (d = 0 ->
       LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz b) x11 x12 x13 x14 x15 x16 x17
                                   x18 (wz d) (wz 2) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (wz AU15_TAIL) fc None m (PropExec.seg_rom psegs))) ->
    (d <> 0 -> b mod 2 = 0 ->
       LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR (wz AU15_RET_R0) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz d) (wz (hn mod 256)) x12 x13 x14
                                   x15 x16 x17 (wz (b mod 2)) (wz d) (wz (hn mod 256 - 64)) x21 x22 x23 x24 x22 x26 x27 x28 x29 x30 x31)
                     F (wz AddrAU.f_inflateReset) fc None m (PropExec.seg_rom psegs))) ->
    (d <> 0 -> b mod 2 = 1 ->
       LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz b) (wz (hn mod 256)) x12 x13 x14
                                   x15 x16 x17 (wz (b mod 2)) (wz d) (wz (hn mod 256 - 64)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (wz AU15_R2) fc None m (PropExec.seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz b) x11 x12 x13 x14 x15 x16 x17
                                x18 (wz d) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (wz AU15_RET_U8A) fc None m (PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros DR HR BR RC MI S0 S1B FR KS K0 K1.
    unfold AU15_RET_U8A, AU15_TAIL, AU15_RET_R0, AU15_R2 in *.
    pose proof (c8_split1A psegs m (S1 + 504) _ RC) as RB. rewrite unsigned_lit in RB by lia.
    (* bnez s3 *)
    zstep.
    destruct (Z.eq_dec d 0) as [->|ND].
    - first [brF_f Br; try clear Br| if_false].
      (* j +0x2484 ; li s4,2 ; j +0x35e4 *)
      zstep. zstep. zstep. apply KS. reflexivity.
    - first [brF_t Br; try clear Br| if_true].
      (* lbu a1,504(s1) ; and s2,a0,1 ; add s4,a1,-64 *)
      zstep.
      replace (bv_unsigned (Z_to_bv 8 hn)) with (hn mod 256)
        by (rewrite Z_to_bv_unsigned; change (bv_wrap 8 hn) with (hn mod 2^8); reflexivity).
      zstep. rewrite (land1_mod2A b) by lia.
      pose proof (Z.mod_pos_bound b 2 ltac:(lia)) as WR.
      zstep. replace (hn mod 256 + -64) with (hn mod 256 - 64) by lia.
      (* beqz s2 *)
      zstep.
      destruct (Z.eq_dec (b mod 2) 0) as [W0|W0].
      + first [brF_t Br; try clear Br| if_true].
        (* mv s9,s6 ; mv a0,s3 ; jal inflateReset *)
        zstep. zstep. zstep. apply K0; [exact ND| exact W0].
      + first [brF_f Br; try clear Br| if_false].
        (* j +0x2664 *)
        zstep. apply K1; [exact ND| lia].
  Qed.

  (* ====================================================================== *)
  (** ** au15_r2a (11-15 tr_R2aA): +0x2664 mv a0,s10 ; jal dsl_u8 (the base byte) ; and s5,a0,7 *)
  (* ====================================================================== *)
  Lemma au15_r2a : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (sp vA lo : Z) (v : vmc) (P : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> Mem.mem_inv psegs m -> u8_pre vA v P ->
    stk psegs m lo sp -> lo + 16 <= sp -> RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 16) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    ShadowA.shbase_ok psegs m -> ShadowA.shz0 psegs m vA VSIZE -> ShadowA.shz psegs m (mv_prog v) (mv_prog_len v) ->
    LayoutA.amem_rng vA VSIZE -> LayoutA.amem_rng (mv_prog v) (mv_prog_len v) -> AddrAU.img_hi <= vA ->
    LibA.ExecF.rng RNG lo (sp - lo) ->
    LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    LibA.ExecF.rng RNG vA VSIZE -> LibA.ExecF.rng RNG (ShadowA.shadow_of vA) (Z.of_nat (ShadowA.nshz vA VSIZE)) ->
    LibA.ExecF.rng RNG (mv_prog v) (mv_prog_len v) ->
    LibA.ExecF.rng RNG (ShadowA.shadow_of (mv_prog v)) (Z.of_nat (ShadowA.nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : word -> option byte) (y1 y11 y12 y13 y14 y15 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> Mem.mem_inv psegs m' -> stk psegs m' lo sp ->
       ShadowA.shbase_ok psegs m' -> ShadowA.shz0 psegs m' vA VSIZE -> ShadowA.shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (sp - 16, sp)] m m' -> wmono psegs m m' ->
       LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR y1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (u8_val v P)) y11 y12 y13 y14 y15 x16 x17
                                   x18 x19 x20 (wz (u8_val v P mod 8)) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                     F (wz AU15_BASED) fc None m' (PropExec.seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                  F (wz AU15_R2) fc None m (PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS K.
    unfold AU15_R2, AU15_BASED in *.
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep.
    call (dsl_u8_specA_r2 RNG sp vA v P lo);
      [exact V| exact PB| exact MI| exact PRE| exact ST| exact LO| exact LOA| exact SEPV| exact SEPP| exact PLP| exact SHB0
      | exact SZV| exact SZP| exact RV| exact RP| exact VIM|].
    rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
    pose proof (u8_val_range v P) as XR.
    (* and s5,a0,7 *)
    zstep. rewrite (land7_mod8A (u8_val v P)) by lia.
    eapply K; [exact V2| exact PB2| exact MI0| exact ST2| exact SHB2| exact SZV2| exact SZP2| exact MU| exact WM].
  Qed.

  (* ====================================================================== *)
  (** ** au15_r2b (11-15 tr_R2bA): +0x2670 mv a0,s10 ; jal dsl_u8 (the mode byte) ; clang's byte mod 5 *)
  (* ====================================================================== *)
  Lemma au15_r2b : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (sp vA lo bs : Z) (v : vmc) (P : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> Mem.mem_inv psegs m -> u8_pre vA v P ->
    stk psegs m lo sp -> lo + 16 <= sp -> RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 16) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    ShadowA.shbase_ok psegs m -> ShadowA.shz0 psegs m vA VSIZE -> ShadowA.shz psegs m (mv_prog v) (mv_prog_len v) ->
    LayoutA.amem_rng vA VSIZE -> LayoutA.amem_rng (mv_prog v) (mv_prog_len v) -> AddrAU.img_hi <= vA ->
    LibA.ExecF.rng RNG lo (sp - lo) ->
    LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    LibA.ExecF.rng RNG vA VSIZE -> LibA.ExecF.rng RNG (ShadowA.shadow_of vA) (Z.of_nat (ShadowA.nshz vA VSIZE)) ->
    LibA.ExecF.rng RNG (mv_prog v) (mv_prog_len v) ->
    LibA.ExecF.rng RNG (ShadowA.shadow_of (mv_prog v)) (Z.of_nat (ShadowA.nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : word -> option byte) (y1 y11 y12 y13 y14 y15 : word),
       VAT psegs m' vA (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> Mem.mem_inv psegs m' -> stk psegs m' lo sp ->
       ShadowA.shbase_ok psegs m' -> ShadowA.shz0 psegs m' vA VSIZE -> ShadowA.shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (sp - 16, sp)] m m' -> wmono psegs m m' ->
       LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR y1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (u8_val v P mod 5)) y11 y12 y13 y14 y15 x16 x17
                                   x18 x19 x20 (wz bs) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                     F (wz AU15_MODED) fc None m' (PropExec.seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 (wz bs) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                  F (wz AU15_BASED) fc None m (PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS K.
    unfold AU15_BASED, AU15_MODED in *.
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep.
    call (dsl_u8_specA_r2 RNG sp vA v P lo);
      [exact V| exact PB| exact MI| exact PRE| exact ST| exact LO| exact LOA| exact SEPV| exact SEPP| exact PLP| exact SHB0
      | exact SZV| exact SZP| exact RV| exact RP| exact VIM|].
    rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
    pose proof (u8_val_range v P) as XR. remember (u8_val v P) as X eqn:EX.
    (* zext.b a1,a0 ; li a2,205 ; mul ; srl a1,10 ; sll a2,a1,2 ; subw ; subw ; zext.b a0,a0 *)
    do 8 zstep.
    match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
      let Fb := (eval pattern X in (Z.land e 255)) in
      lazymatch Fb with ?f _ =>
        pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 5)) ltac:(vm_compute; reflexivity) X XR) as E5;
        cbv beta in E5; apply Z.eqb_eq in E5; rewrite E5
      end
    end.
    subst X.
    eapply K; [exact V2| exact PB2| exact MI0| exact ST2| exact SHB2| exact SZV2| exact SZP2| exact MU| exact WM].
  Qed.

  (* ====================================================================== *)
  (** ** au15_r2c (11-15 tr_R2cA + tr_R2dA): +0x2698 the mode switch (each path mv s9,s6), then the join
      +0x33e0 mv a0,s3 ; mv a1,s5 ; jal inflateReset2 with s5 = a1 = r2_wbA bs md *)
  (* ====================================================================== *)
  Lemma au15_r2c : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (d bs md : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= bs < 8 -> 0 <= md < 5 ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR (wz AU15_RET_R2) x2 x3 x4 x5 x6 x7 x8 x9 (wz d) (wz (r2_wbA bs md)) x12 x13 x14
                                x15 x16 x17 x18 (wz d) x20 (wz (r2_wbA bs md)) x22 x23 x24 x22 x26 x27 x28 x29 x30 x31)
                  F (wz AddrAU.f_inflateReset2) fc None m (PropExec.seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz md) x11 x12 x13 x14 x15 x16 x17
                                x18 (wz d) x20 (wz bs) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (wz AU15_MODED) fc None m (PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros BR MR K. unfold AU15_MODED, AU15_RET_R2 in *.
    (* li a1,1 ; blt a1,a0 *)
    zstep. zstep. rewrite (bv_lts_smallA 1 md) by lia.
    destruct (Z.lt_ge_cases 1 md) as [GT|LE].
    - first [brF_t B3; try clear B3| if_true].
      (* +0x2a5c: li a1,2 ; beq a0,a1 *)
      zstep. zstep.
      destruct (Z.eq_dec md 2) as [->|N2].
      + first [brF_t B4; try clear B4| if_true].
        (* +0x33d8: mv s9,s6 ; add s5,s5,24 ; the join *)
        zstep. zstep. zstep. zstep. zstep.
        replace (bs + 24) with (r2_wbA bs 2) by (unfold r2_wbA, ZArmsGen.iwb_of; cbn; lia).
        exact K.
      + first [brF_f B4; try clear B4| if_false].
        (* li a1,3 ; bne a0,a1 *)
        zstep. zstep.
        destruct (Z.eq_dec md 3) as [->|N3].
        * first [brF_f B5; try clear B5| if_false].
          (* +0x2a6c: mv s9,s6 ; add s5,s5,40 ; j ; the join *)
          zstep. zstep. zstep. zstep. zstep. zstep.
          replace (bs + 40) with (r2_wbA bs 3) by (unfold r2_wbA, ZArmsGen.iwb_of; cbn; lia).
          exact K.
        * assert (E4 : md = 4) by lia. subst md.
          first [brF_t B5; try clear B5| if_true].
          (* +0x33c4: mv s9,s6 ; li s5,0 ; j ; the join *)
          zstep. zstep. zstep. zstep. zstep. zstep.
          replace 0 with (r2_wbA bs 4) by (unfold r2_wbA, ZArmsGen.iwb_of; cbn; reflexivity).
          exact K.
    - first [brF_f B3; try clear B3| if_false].
      (* add s5,s5,8 ; beqz a0 *)
      zstep. zstep.
      destruct (Z.eq_dec md 0) as [->|N0].
      + first [brF_t B4; try clear B4| if_true].
        (* +0x33d0: mv s9,s6 ; j ; the join *)
        zstep. zstep. zstep. zstep. zstep.
        replace (bs + 8) with (r2_wbA bs 0) by (unfold r2_wbA, ZArmsGen.iwb_of; cbn; lia).
        exact K.
      + assert (E1 : md = 1) by lia. subst md.
        first [brF_f B4; try clear B4| if_false].
        (* li a1,1 ; bne a0,a1 ; mv s9,s6 ; neg s5,s5 ; j ; the join *)
        zstep. zstep. first [brF_f B5; try clear B5| if_false].
        zstep. zstep. zstep. zstep. zstep. zstep.
        first [ rewrite (r2_wb1_wordA bs (0 - (bs + 8))) by (exists 0; lia)
              | rewrite (r2_wb1_wordA bs (- (bs + 8))) by (exists 0; lia)
              | rewrite (r2_wb1_wordA bs (18446744073709551616 - (bs + 8))) by (exists 1; lia)
              | rewrite (r2_wb1_wordA bs (18446744073709551608 - bs)) by (exists 1; lia) ].
        exact K.
  Qed.

  (* ====================================================================== *)
  (** ** au15_r2back (11-15 tr_R3A): back from inflateReset2 (+0x33ec, a0 = rc): mv s6,a0 ; rc <> 0: the note (+0x3414) |
      rc = 0: add a4,s5,64 ; li a1,4 (K_INF) ; mv a0,s10 ; mv a2,s3 ; mv a3,s3 ; jal dsl_hset *)
  (* ====================================================================== *)
  Lemma au15_r2back : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (rcv wb vA : Z) (dw : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= rcv < 2^64 ->
    (rcv <> 0 ->
       LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz rcv) x11 x12 x13 x14 x15 x16 x17
                                   x18 dw x20 (wz wb) (wz rcv) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                     F (wz AU15_NOTE) fc None m (PropExec.seg_rom psegs))) ->
    (rcv = 0 ->
       LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR (wz AU15_RET_HS) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 4) dw dw (wz (wb + 64))
                                   x15 x16 x17 x18 dw x20 (wz wb) (wz 0) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                     F (wz AddrAU.f_dsl_hset) fc None m (PropExec.seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz rcv) x11 x12 x13 x14 x15 x16 x17
                                x18 dw x20 (wz wb) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                  F (MState.ret_pc (wz AU15_RET_R2)) fc None m (PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros RR K1 K0. unfold AU15_RET_R2, AU15_NOTE, AU15_RET_HS in *.
    rewrite (MState.ret_pc_even (addr! (AddrAU.f_target_run + 0x33ec))) by (cbn; lia).
    (* mv s6,a0 ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec rcv 0) as [->|NZ].
    - first [brF_f Bx; try clear Bx| if_false]. zstep. zstep. zstep. zstep. zstep. zstep. apply K0. reflexivity.
    - first [brF_t Bx; try clear Bx| if_true]. apply K1. exact NZ.
  Qed.

  (* ====================================================================== *)
  (** ** au15_hsback (11-15 tr_RnfA): back from dsl_hset (+0x340c): li s6,0 ; mv s4,s5 ; to the note (+0x3414) *)
  (* ====================================================================== *)
  Lemma au15_hsback : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x21 x21 (wz 0) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (wz AU15_NOTE) fc None m (PropExec.seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (MState.ret_pc (wz AU15_RET_HS)) fc None m (PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU15_RET_HS, AU15_NOTE in *.
    rewrite (MState.ret_pc_even (addr! (AddrAU.f_target_run + 0x340c))) by (cbn; lia).
    zstep. zstep. exact K.
  Qed.

  (* ====================================================================== *)
  (** ** au15_note (11-15 tr_RnoteA): +0x3414 the format ; mv a0,s10 ; mv a2,s2 (which) ; mv a3,s4 (wb) ; mv a4,s6 (rc) ;
      jal dsl_note *)
  (* ====================================================================== *)
  Lemma au15_note : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (vA : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR (wz AU15_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz AU15_FMT) x18 x20 x22 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                  F (wz AddrAU.f_dsl_note) fc None m (PropExec.seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                  F (wz AU15_NOTE) fc None m (PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU15_NOTE, AU15_RET_NOTE, AU15_FMT in *.
    do 7 zstep. exact K.
  Qed.

  (* ====================================================================== *)
  (** ** au15_r0back (11-15 tr_RrA): back from inflateReset (+0x1254, a0 = rc): mv s6,a0 ; j +0x3414 ; the note *)
  (* ====================================================================== *)
  Lemma au15_r0back : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (vA : Z) (rv : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR (wz AU15_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz AU15_FMT) x18 x20 rv x15 x16 x17
                                x18 x19 x20 x21 rv x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                  F (wz AddrAU.f_dsl_note) fc None m (PropExec.seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 rv x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                  F (MState.ret_pc (wz AU15_RET_R0)) fc None m (PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU15_RET_R0 in *.
    rewrite (MState.ret_pc_even (addr! (AddrAU.f_target_run + 0x1254))) by (cbn; lia).
    (* mv s6,a0 ; j +0x3414 *)
    zstep. zstep. fold AU15_NOTE. apply au15_note. exact K.
  Qed.

  (* ====================================================================== *)
  (** ** au15_post (11-15 tr_RnA): back from the note (+0x3430): snez s4,s6 ; ld s5,368(s1) (F + 160) ; mv s6,s9 (the op) ;
      j +0x35e4 (the accounting tail, rc in s4) *)
  (* ====================================================================== *)
  Lemma au15_post : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (S1 rcv : Z) (w5 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= rcv < 2^64 ->
    rw_cells psegs m (S1 + 368) [C8 w5] -> Mem.mem_inv psegs m -> 0 <= S1 -> S1 + 536 <= 2^64 -> LibA.ExecF.rng RNG S1 536 ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 (wz (if rcv =? 0 then 0 else 1)) w5 x25 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (wz AU15_TAIL) fc None m (PropExec.seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MState.MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 (wz rcv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (MState.ret_pc (wz AU15_RET_NOTE)) fc None m (PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros RR RC MI S0 S1B FR K. unfold AU15_RET_NOTE, AU15_TAIL in *.
    rewrite (MState.ret_pc_even (addr! (AddrAU.f_target_run + 0x3430))) by (cbn; lia).
    (* snez s4,s6 *)
    zstep.
    replace (Z.b2z (0 <? rcv)) with (if rcv =? 0 then 0 else 1)
      by (destruct (Z.eqb_spec rcv 0) as [->|NE]; [reflexivity| destruct (Z.ltb_spec 0 rcv); [reflexivity| lia]]).
    (* ld s5,368(s1) ; mv s6,s9 ; j +0x35e4 *)
    zstep. zstep. zstep. exact K.
  Qed.
End ArmAU15.
