(*                           (                  ; api r2          ASAN+UBSAN, pin                     , lps         ): the MACHINE
   WALKS of row AU_V4_SUB14 (AVStmts.V_check_stmtA 2 "count", entry AVStmts.A_V_COUNT = target_run+0x24ec, and 5 "slot",
   AVStmts.A_V_SLOT = target_run+0x248c; statement                       06771c19), footprint form (LibA/ExecF.evtF over
   DAUImg.psegs, DUA/Sp/FpKitA last), over ASpInv.lregsA (V = s10, s8 = 1, s1 = the slot base). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V4_SUB14_wF. Shape:              's AU_V2_SUB0_wF (every out-of-line
   call ends a lemma at the callee with ra fixed; the short lines end at AVStmts.A_V_NOTE_FAIL, AVfr_lib.T_shortA's start).
   AU code (            dis/target_run.rel.dis; my notes                 ):
     count +0x24ec  ld pc ; ld fe ; sub a1 = avail ; li s4,4 ; bltu s4,a1 -> +0x275c ; else a1 = .str.9, j +0x254c
           +0x275c  mv a0,s10 ; jal dsl_u8 (ra +0x2764) ; +0x2764 mv s2,a0 (sel) ; mv a0,s10 ; jal dsl_u32 (ra +0x2770)
           +0x2770  bltu s2,s4 -> +0x2f80 ; else a1 = .str.10, +0x277c a0 = V, a2 = sel, jal dsl_vnote (ra +0x2788)
           +0x2f80  s3 = want ; a0 = &counter[sel] from the slot words 448 / 352 / 0 / 344 (s1) (sel 0 / 1 / 2 / 3) ; the
                    counter's shadow byte (392(s1) + a0 >> 3) is 0 ; ld s4 (got) ; a5 = pass / FAIL ; +0x3374 a1 = .str.11,
                    a0 = V, a2..a4 = sel, want, got ; jal dsl_vnote (ra +0x3390) ; +0x3390 beq s3,s4 -> join ; j +0x2788
     slot  +0x248c  ld pc ; ld fe ; sub ; bltu s8 (= 1),avail -> +0x26bc ; else a1 = .str.18, j +0x254c
           +0x26bc  dsl_u8 (ra +0x26c4) ; +0x26c4 mv s2,a0 (slot) ; dsl_u8 (ra +0x26d0)
           +0x26d0  bltu s2,s4 (= 16) -> +0x2ec0 ; else a1 = .str.19, +0x277c ... jal dsl_vnote (ra +0x2788)
           +0x2ec0  s3 = want ; a1 = 24 * slot ; ld a0,8(s1) (= ~(V + 192)) ; bltu a0,a1 -> the UBSan trap (not taken) ;
                    a0 = 456(s1) (= V + 192) + 24 * slot ; its shadow byte is 0 ; lw s4 = h[slot].kind ; ld s5,368(s1)
                    (= F + 160) ; beq s4,s3 -> a5 = pass, else FAIL ; +0x33a0 a1 = .str.20, a2..a4 = slot, want, kind ;
                    jal dsl_vnote (ra +0x33bc) ; +0x33bc beq s4,s3 -> join ; j +0x2788
   The slot words are ASpFrame.trslotsA's (ta_vp80 / ta_vp88 / ta_vp96 / ta_vp104 / ta_nvh / ta_vh / ta_shoff / ta_dlen223).
   Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA RTlsA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import A_u16.   (* shr3_add, shr3_mono, shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA ASpInv ASpFrags AVStmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the arms' return points (target_run + offset) *)
Definition AU_TR_VCNR1 : Z := (addr! (AddrAU.f_target_run + 0x2764)).  (** count: after dsl_u8 (sel) *)
Definition AU_TR_VCNR2 : Z := (addr! (AddrAU.f_target_run + 0x2770)).  (** count: after dsl_u32 (want) *)
Definition AU_TR_VCMP2 : Z := (addr! (AddrAU.f_target_run + 0x3390)).  (** count: after the line, beq s3,s4 *)
Definition AU_TR_VSLR1 : Z := (addr! (AddrAU.f_target_run + 0x26c4)).  (** slot: after the first dsl_u8 (slot) *)
Definition AU_TR_VSLR2 : Z := (addr! (AddrAU.f_target_run + 0x26d0)).  (** slot: after the second dsl_u8 (want) *)
Definition AU_TR_VCMP5 : Z := (addr! (AddrAU.f_target_run + 0x33bc)).  (** slot: after the line, beq s4,s3 *)

(** the count arm's counter by sel (dsl.h: steps / n_ok / n_liberr / n_skip at V + 80 + 8 sel) *)
Definition au_count_got (sel : Z) (v : vmc) : Z :=
  if sel =? 0 then mv_steps v else if sel =? 1 then mv_n_ok v else if sel =? 2 then mv_n_liberr v else mv_n_skip v.

(** the count arm's tail once the counter's address V + 8 k is in a0 (+ 0x2fa4): srl a1,a0,3 ; ld a2,392(s1) (the shadow
    offset) ; add a1,a1,a2 ; lbu (the counter's shadow byte, zero) ; beqz (taken) ; ld s4,0(a0) (the counter) *)
Local Ltac au_vcn_fin SZVo k :=
  zstep; zstep; zstep;
  lazymatch goal with |- context [Z.shiftr (?V0 + ?off) 3 + ?B] =>
    replace (Z.shiftr (V0 + off) 3 + B) with (Z.shiftr V0 3 + B + k)
      by (replace (V0 + off) with (V0 + 8 * k) by lia; rewrite shr3_add by lia; ring) end;
  shz_rd SZVo k;
  zstep; zstep; first [if_true | let B0 := fresh "B0" in brF_t B0; try clear B0];
  zstep.

(** the want/got note of either arm: beq -> pass | FAIL ; the format ; a0 = V ; a2..a4 ; jal dsl_vnote (9 / 10 steps).
    Leaves the continuation goal to the caller *)
Local Ltac au_v_note a b KN :=
  let EWG := fresh "EWG" in let NWG := fresh "NWG" in let BrWG := fresh "BrWG" in
  zstep;
  destruct (Z.eqb_spec a b) as [EWG|NWG];
  [ first [brF_t BrWG; try clear BrWG | if_true];
    do 9 zstep;
    try (replace (a =? b) with true in KN by (symmetry; apply Z.eqb_eq; exact EWG))
  | first [brF_f BrWG; try clear BrWG | if_false];
    do 10 zstep;
    try (replace (a =? b) with false in KN by (symmetry; apply Z.eqb_neq; exact NWG)) ].

Section TrAUV4.
  Context {rc : runConstT}.

  (** ** count, + 0x24ec: avail <= 4 -> the short tail (a1 = .str.9) ; else dsl_u8 (ra + 0x2764). s4 := 4 on both paths *)
  Lemma AU_tr_VCN : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= ArmStmtA.V_A F -> ArmStmtA.V_A F + VSIZE <= 2^64 -> VAT psegs m (ArmStmtA.V_A F) v -> vmc_wf v ->
    mv_pc v <= mv_frame_end v -> rng RNG (ArmStmtA.V_A F) VSIZE ->
    (forall y10 : word, mv_frame_end v - mv_pc v <= 4 ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 y10 (Z_to_bv 64 AddrAU.d_dsl____str__9) x12 x13 x14 x15
                                     x16 x17 x18 x19 (Z_to_bv 64 4) x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AVStmts.A_V_NOTE_FAIL) fc None m (seg_rom psegs))) ->
    (4 < mv_frame_end v - mv_pc v ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_VCNR1) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 (mv_frame_end v - mv_pc v)) x12 x13 x14 x15 x16 x17 x18 x19
                                     (Z_to_bv 64 4) x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) FR (Z_to_bv 64 AVStmts.A_V_COUNT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. unfold ASpInv.lregsA. remember (ArmStmtA.V_A F) as V eqn:EV. clear EV.
    intros VI VB V0 WF LE RV KS KL. unfold VSIZE in *.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2.
    unfold zu64 in R1, R2.
    unfold AVStmts.A_V_COUNT. vat_open V0.
    (* ld pc ; ld fe ; sub ; li s4,4 ; bltu s4,a1 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.le_gt_cases (mv_frame_end v - mv_pc v) 4) as [LE4|GT4].
    - brF_f Br. clear Br. (* auipc ; add a1 ; j + 0x254c *)
      zstep. zstep. zstep. unfold AVStmts.A_V_NOTE_FAIL in KS. eapply KS. exact LE4.
    - brF_t Br. clear Br. (* mv a0,s10 ; jal dsl_u8 *)
      zstep. zstep. unfold AU_TR_VCNR1 in KL. exact (KL GT4).
  Qed.

  (** count, after dsl_u8 (a0 = sel), + 0x2764: mv s2,a0 ; mv a0,s10 ; jal dsl_u32 (ra + 0x2770) *)
  Lemma AU_tr_VCN1 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_VCNR2) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F)) x11
                                  x12 x13 x14 x15 x16 x17 x10 x19 x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AddrAU.f_dsl_u32) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) FR (Z_to_bv 64 AU_TR_VCNR1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold ASpInv.lregsA in *. unfold AU_TR_VCNR1.
    zstep. zstep. zstep. unfold AU_TR_VCNR2 in K. exact K.
  Qed.

  (** count, after dsl_u32 (a0 = want, s2 = sel, s4 = 4), + 0x2770: sel >= 4 -> the unknown line (a1 = .str.10, a2 = sel,
      ra = the fail tail) ; else the counter V + 80 + 8 sel by the slot words 448 / 0 / 352 / 344 (s1), its zero shadow
      byte, got := the counter, a5 = pass / FAIL, the line (a1 = .str.11, a2..a4 = sel, want, got, ra = + 0x3390) *)
  Lemma AU_tr_VCN2 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE sel want : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x22 x25 x28 x29 x30 x31 : word),
    amem_rng (ArmStmtA.V_A F) VSIZE -> AddrAU.img_hi <= ArmStmtA.V_A F -> ArmStmtA.V_A F mod 8 = 0 ->
    VAT psegs m (ArmStmtA.V_A F) v -> vmc_wf v -> shz0 psegs m (ArmStmtA.V_A F) VSIZE ->
    rng RNG (ArmStmtA.V_A F) VSIZE -> rng RNG (shadow_of (ArmStmtA.V_A F)) (Z.of_nat (nshz (ArmStmtA.V_A F) VSIZE)) ->
    0 <= ArmStmtA.ac_s1 F -> ArmStmtA.ac_s1 F + 480 <= 2^64 -> rng RNG (ArmStmtA.ac_s1 F) 480 ->
    rw_cells psegs m (ArmStmtA.ac_s1 F) [C8 (Z_to_bv 64 (ArmStmtA.V_A F + 96))] ->
    rw_cells psegs m (ArmStmtA.ac_s1 F + 344) [C8 (Z_to_bv 64 (ArmStmtA.V_A F + 104)); C8 (Z_to_bv 64 (ArmStmtA.V_A F + 88))] ->
    rw_cells psegs m (ArmStmtA.ac_s1 F + 392) [C8 (Z_to_bv 64 SHB)] ->
    rw_cells psegs m (ArmStmtA.ac_s1 F + 448) [C8 (Z_to_bv 64 (ArmStmtA.V_A F + 80)); C8 (Z_to_bv 64 (ArmStmtA.V_A F + 192))] ->
    0 <= sel < 256 -> 0 <= want < 2^64 ->
    (4 <= sel ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AVStmts.A_V_TFAIL) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 AddrAU.d_dsl____str__10) (Z_to_bv 64 sel) x13 x14 x15 x16 x17
                                     (Z_to_bv 64 sel) x19 (Z_to_bv 64 4) x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (sel < 4 ->
       let got := au_count_got sel v in
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_VCMP2) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 AddrAU.d_dsl____str__11) (Z_to_bv 64 sel) (Z_to_bv 64 want) (Z_to_bv 64 got)
                                     (Z_to_bv 64 (if want =? got then AddrAU.d_dsl____str__7 else AddrAU.d_dsl____str__8))
                                     x16 x17 (Z_to_bv 64 sel) (Z_to_bv 64 want) (Z_to_bv 64 got) x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 want) x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 sel) x19 (Z_to_bv 64 4) x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VCNR2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. unfold ASpInv.lregsA.
    remember (ArmStmtA.V_A F) as V eqn:EV. clear EV. remember (ArmStmtA.ac_s1 F) as S1 eqn:ES1. clear ES1.
    intros VAM VI V8 V0 WF SZV RV RVS S1P S1B RS1 C0 C344 C392 C448 SR WR KU KN.
    unfold VSIZE in *. unfold SHB in *.
    pose proof (wf_steps v WF) as G0. pose proof (wf_n_ok v WF) as G1. pose proof (wf_n_liberr v WF) as G2.
    pose proof (wf_n_skip v WF) as G3. unfold zu64 in G0, G1, G2, G3.
    assert (VB47 : 0 <= V /\ V + 648 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in VAM; lia).
    assert (N81 : nshz V 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((V + 648 - 1) / 8 - V / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SZV as SZVo. unfold shz0 in SZVo. rewrite N81 in SZVo. unfold shadow_of, SHB in SZVo.
    pose proof RVS as RVSk. rewrite N81 in RVSk. unfold shadow_of, SHB in RVSk. change (Z.of_nat 81) with 81 in RVSk.
    unfold AU_TR_VCNR2.
    (* bltu s2,s4 *)
    zstep.
    destruct (Z.lt_ge_cases sel 4) as [LT4|GE4].
    - brF_t Br. clear Br.
      pose proof (KN LT4) as KN'. clear KN. cbv zeta in KN'.
      set (got := au_count_got sel v) in *.
      unfold AU_TR_VCMP2 in KN'.
      vat_open V0.
      (* mv s3,a0 ; ld a0,448(s1) ; beqz s2 *)
      zstep. zstep. zstep.
      destruct (Z.eq_dec sel 0) as [S0|S0].
      + brF_t Br. clear Br.
        assert (EG : mv_steps v = got) by (subst got; unfold au_count_got; rewrite S0; reflexivity).
        au_vcn_fin SZVo 10. rewrite EG.
        au_v_note want got KN'; exact KN'.
      + brF_f Br. clear Br.
        (* ld a0,0(s1) ; li a1,2 ; beq s2,a1 *)
        zstep. zstep. zstep.
        destruct (Z.eq_dec sel 2) as [S2|S2].
        * brF_t Br. clear Br.
          assert (EG : mv_n_liberr v = got) by (subst got; unfold au_count_got; rewrite S2; reflexivity).
          au_vcn_fin SZVo 12. rewrite EG.
          au_v_note want got KN'; exact KN'.
        * brF_f Br. clear Br.
          (* ld a0,352(s1) ; beq s2,s8 (= 1) *)
          zstep. zstep.
          destruct (Z.eq_dec sel 1) as [S1e|S1e].
          -- brF_t Br. clear Br.
             assert (EG : mv_n_ok v = got) by (subst got; unfold au_count_got; rewrite S1e; reflexivity).
             au_vcn_fin SZVo 11. rewrite EG.
             au_v_note want got KN'; exact KN'.
          -- brF_f Br. clear Br.
             (* ld a0,344(s1) *)
             zstep.
             assert (S3 : sel = 3) by lia.
             assert (EG : mv_n_skip v = got) by (subst got; unfold au_count_got; rewrite S3; reflexivity).
             au_vcn_fin SZVo 13. rewrite EG.
             au_v_note want got KN'; exact KN'.
    - brF_f Br. clear Br.
      (* auipc ; add a1 ; mv a0,s10 ; mv a2,s2 ; jal dsl_vnote *)
      zstep. zstep. zstep. zstep. zstep. unfold AVStmts.A_V_TFAIL in KU. exact (KU GE4).
  Qed.

  (** count, the compare site + 0x3390: beq s3,s4 -> the join ; j the fail tail ([want] in s3, [got] in s4) *)
  Lemma AU_tr_VCMP2 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE want got : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x25 x28 x29 x30 x31 : word),
    0 <= want < 2^64 -> 0 <= got < 2^64 ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 want)
                                  (Z_to_bv 64 got) x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 (if want =? got then ASpFrags.A_TR_JOIN else AVStmts.A_V_TFAIL)) fc None m
                           (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 want)
                                  (Z_to_bv 64 got) x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VCMP2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RW RG K. unfold ASpInv.lregsA in *. unfold AU_TR_VCMP2.
    zstep.
    destruct (Z.eqb_spec want got) as [E|N].
    - brF_t Br. clear Br. unfold ASpFrags.A_TR_JOIN in K. exact K.
    - brF_f Br. clear Br. zstep. unfold AVStmts.A_V_TFAIL in K. exact K.
  Qed.

  (** ** slot, + 0x248c: avail <= 1 -> the short tail (a1 = .str.18) ; else dsl_u8 (ra + 0x26c4) *)
  Lemma AU_tr_VSL : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    AddrAU.img_hi <= ArmStmtA.V_A F -> ArmStmtA.V_A F + VSIZE <= 2^64 -> VAT psegs m (ArmStmtA.V_A F) v -> vmc_wf v ->
    mv_pc v <= mv_frame_end v -> rng RNG (ArmStmtA.V_A F) VSIZE ->
    (forall y10 : word, mv_frame_end v - mv_pc v <= 1 ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 y10 (Z_to_bv 64 AddrAU.d_dsl____str__18) x12 x13 x14 x15
                                     x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AVStmts.A_V_NOTE_FAIL) fc None m (seg_rom psegs))) ->
    (1 < mv_frame_end v - mv_pc v ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_VSLR1) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 (mv_frame_end v - mv_pc v)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                     x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) FR (Z_to_bv 64 AVStmts.A_V_SLOT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. unfold ASpInv.lregsA. remember (ArmStmtA.V_A F) as V eqn:EV. clear EV.
    intros VI VB V0 WF LE RV KS KL. unfold VSIZE in *.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2.
    unfold zu64 in R1, R2.
    unfold AVStmts.A_V_SLOT. vat_open V0.
    (* ld pc ; ld fe ; sub ; bltu s8 (= 1),a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.le_gt_cases (mv_frame_end v - mv_pc v) 1) as [LE1|GT1].
    - brF_f Br. clear Br. (* auipc ; add a1 ; j + 0x254c *)
      zstep. zstep. zstep. unfold AVStmts.A_V_NOTE_FAIL in KS. eapply KS. exact LE1.
    - brF_t Br. clear Br. (* mv a0,s10 ; jal dsl_u8 *)
      zstep. zstep. unfold AU_TR_VSLR1 in KL. exact (KL GT1).
  Qed.

  (** slot, after the first dsl_u8 (a0 = slot), + 0x26c4: mv s2,a0 ; mv a0,s10 ; jal dsl_u8 (ra + 0x26d0) *)
  Lemma AU_tr_VSL1 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_VSLR2) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F)) x11
                                  x12 x13 x14 x15 x16 x17 x10 x19 x20 x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AddrAU.f_dsl_u8) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                  x28 x29 x30 x31) FR (Z_to_bv 64 AU_TR_VSLR1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold ASpInv.lregsA in *. unfold AU_TR_VSLR1.
    zstep. zstep. zstep. unfold AU_TR_VSLR2 in K. exact K.
  Qed.

  (** slot, after the second dsl_u8 (a0 = want, s2 = slot, s4 = 16), + 0x26d0: slot >= 16 -> the range line (a1 = .str.19,
      a2 = slot, ra = the fail tail) ; else 24 slot against the slot word 8(s1) = ~(V + 192) (the UBSan bound, never
      broken), &h[slot] = 456(s1) (= V + 192) + 24 slot, its zero shadow byte, kd := h[slot].kind, s5 := 368(s1) (= F + 160),
      a5 = pass / FAIL, the line (a1 = .str.20, a2..a4 = slot, want, kd, ra = + 0x33bc) *)
  Lemma AU_tr_VSL2 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE slot want : Z) (v : vmc)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x22 x25 x28 x29 x30 x31 : word),
    amem_rng (ArmStmtA.V_A F) VSIZE -> AddrAU.img_hi <= ArmStmtA.V_A F -> ArmStmtA.V_A F mod 8 = 0 ->
    VAT psegs m (ArmStmtA.V_A F) v -> vmc_wf v -> shz0 psegs m (ArmStmtA.V_A F) VSIZE ->
    rng RNG (ArmStmtA.V_A F) VSIZE -> rng RNG (shadow_of (ArmStmtA.V_A F)) (Z.of_nat (nshz (ArmStmtA.V_A F) VSIZE)) ->
    0 <= ArmStmtA.ac_s1 F -> ArmStmtA.ac_s1 F + 480 <= 2^64 -> rng RNG (ArmStmtA.ac_s1 F) 480 ->
    rw_cells psegs m (ArmStmtA.ac_s1 F + 8) [C8 (Z_to_bv 64 (18446744073709551615 - (ArmStmtA.V_A F + 192)))] ->
    rw_cells psegs m (ArmStmtA.ac_s1 F + 368) [C8 (Z_to_bv 64 (ArmStmtA.ac_fr F + 160))] ->
    rw_cells psegs m (ArmStmtA.ac_s1 F + 392) [C8 (Z_to_bv 64 SHB)] ->
    rw_cells psegs m (ArmStmtA.ac_s1 F + 448) [C8 (Z_to_bv 64 (ArmStmtA.V_A F + 80)); C8 (Z_to_bv 64 (ArmStmtA.V_A F + 192))] ->
    0 <= slot < 256 -> 0 <= want < 256 ->
    (16 <= slot ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AVStmts.A_V_TFAIL) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 AddrAU.d___str__19) (Z_to_bv 64 slot) x13 x14 x15 x16 x17
                                     (Z_to_bv 64 slot) x19 (Z_to_bv 64 16) x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    (forall (kd p n : Z), slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (kd, p, n) ->
       ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE (Z_to_bv 64 AU_TR_VCMP5) x5 x6 x7 (Z_to_bv 64 (ArmStmtA.V_A F))
                                     (Z_to_bv 64 AddrAU.d___str__20) (Z_to_bv 64 slot) (Z_to_bv 64 want) (Z_to_bv 64 kd)
                                     (Z_to_bv 64 (if kd =? want then AddrAU.d_dsl____str__7 else AddrAU.d_dsl____str__8))
                                     x16 x17 (Z_to_bv 64 slot) (Z_to_bv 64 want) (Z_to_bv 64 kd) x22 x25 x28 x29 x30 x31)
                              FR (Z_to_bv 64 AddrAU.f_dsl_vnote) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 want) x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 slot) x19 (Z_to_bv 64 16) x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VSLR2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. unfold ASpInv.lregsA.
    remember (ArmStmtA.V_A F) as V eqn:EV. clear EV. remember (ArmStmtA.ac_s1 F) as S1 eqn:ES1. clear ES1.
    intros VAM VI V8 V0 WF SZV RV RVS S1P S1B RS1 C8n C368 C392 C448 SR WR KR KN.
    unfold VSIZE in *. unfold SHB in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    assert (VB47 : 0 <= V /\ V + 648 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in VAM; lia).
    assert (N81 : nshz V 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((V + 648 - 1) / 8 - V / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SZV as SZVo. unfold shz0 in SZVo. rewrite N81 in SZVo. unfold shadow_of, SHB in SZVo.
    pose proof RVS as RVSk. rewrite N81 in RVSk. unfold shadow_of, SHB in RVSk. change (Z.of_nat 81) with 81 in RVSk.
    unfold AU_TR_VSLR2.
    (* bltu s2,s4 *)
    zstep.
    destruct (Z.lt_ge_cases slot 16) as [LT16|GE16].
    - brF_t Br. clear Br.
      (* + 0x2ec0 mv s3,a0 ; sll ; sll ; sub (24 slot) ; ld a0,8(s1) ; bltu a0,a1 (the UBSan bound) *)
      zstep. zstep. zstep. zstep. zstep.
      rewrite !Z.shiftl_mul_pow2 by lia. change (2^3) with 8 in *. change (2^5) with 32 in *.
      change 18446744073709551615 with (Z.ones 64) in *. rewrite !Z.land_ones by lia.
      rewrite !(Z.mod_small _ (2^64)) by lia. change (Z.ones 64) with 18446744073709551615 in *.
      zstep. brF_f Br. clear Br.
      (* sll ; sll ; sub ; ld a1,456(s1) ; add a0,a1,a0 (&h[slot]) *)
      zstep. zstep. zstep. zstep. zstep.
      rewrite !Z.shiftl_mul_pow2 by lia. change (2^3) with 8 in *. change (2^5) with 32 in *.
      change 18446744073709551615 with (Z.ones 64) in *. rewrite !Z.land_ones by lia.
      rewrite !(Z.mod_small _ (2^64)) by lia. change (Z.ones 64) with 18446744073709551615 in *.
      replace (V + 192 + (slot * 32 - slot * 8)) with (V + 192 + 24 * slot) by lia.
      assert (SHh : Z.shiftr (V + 192 + 24 * slot) 3 = Z.shiftr V 3 + (24 + 3 * slot))
        by (rewrite <- (shr3_add V (24 + 3 * slot)) by lia; f_equal; lia).
      (* srl ; ld a2,392(s1) ; add ; lb (the zero shadow byte) ; bnez (not taken) *)
      zstep. zstep. zstep. try rewrite SHh.
      lazymatch goal with |- context [Z.shiftr V 3 + (24 + 3 * slot) + ?B] =>
        replace (Z.shiftr V 3 + (24 + 3 * slot) + B) with (Z.shiftr V 3 + B + (24 + 3 * slot)) by ring end.
      shz_rd SZVo (24 + 3 * slot). zstep. zstep. first [if_false | let B0 := fresh "B0" in brF_f B0; try clear B0].
      (* open h[slot] *)
      pose proof V0 as V0c.
      apply (proj1 (VAT_hsplit psegs _ V v HL)) in V0.
      destruct V0 as (VLO & VH & VHI).
      destruct (nth_error (mv_h v) (Z.to_nat slot)) as [[[kd p] n]|] eqn:NTH.
      2:{ exfalso. apply nth_error_None in NTH. unfold NHANDLES in HL. lia. }
      pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
      destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
      apply (proj1 (hcells_split3 psegs _ (V + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
      rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE. clear VH1 VH2.
      remember (V + 192 + 24 * slot) as hA eqn:EhA.
      (* lw s4 = kd ; ld s5,368(s1) ; beq s4,s3 *)
      zstep. rewrite (sx32_small kd) by lia. subst hA.
      zstep.
      pose proof (KN kd p n LT16 ltac:(first [exact NTH | reflexivity])) as KN'. clear KN. unfold AU_TR_VCMP5 in KN'.
      au_v_note kd want KN'; exact KN'.
    - brF_f Br. clear Br.
      (* auipc ; add a1 ; j + 0x277c ; mv a0,s10 ; mv a2,s2 ; jal dsl_vnote *)
      zstep. zstep. zstep. zstep. zstep. zstep. unfold AVStmts.A_V_TFAIL in KR. exact (KR GE16).
  Qed.

  (** slot, the compare site + 0x33bc: beq s4,s3 -> the join ; j the fail tail ([kind] in s4, [want] in s3) *)
  Lemma AU_tr_VCMP5 : forall (RNG : footprint) (Q : machine_state -> Prop) (F : ArmStmtA.actxA) (SPE kd want : Z)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x25 x28 x29 x30 x31 : word),
    0 <= kd < 2^64 -> 0 <= want < 2^64 ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 want)
                                  (Z_to_bv 64 kd) x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 (if kd =? want then ASpFrags.A_TR_JOIN else AVStmts.A_V_TFAIL)) fc None m
                           (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 want)
                                  (Z_to_bv 64 kd) x22 x25 x28 x29 x30 x31)
                           FR (Z_to_bv 64 AU_TR_VCMP5) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RK RW K. unfold ASpInv.lregsA in *. unfold AU_TR_VCMP5.
    zstep.
    destruct (Z.eqb_spec kd want) as [E|N].
    - brF_t Br. clear Br. unfold ASpFrags.A_TR_JOIN in K. exact K.
    - brF_f Br. clear Br. zstep. unfold AVStmts.A_V_TFAIL in K. exact K.
  Qed.
End TrAUV4.
