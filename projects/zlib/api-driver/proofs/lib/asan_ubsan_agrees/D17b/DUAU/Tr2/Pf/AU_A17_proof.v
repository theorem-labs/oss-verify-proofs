(*                         (row AU_A17,                            , successor of          ;                       /          ):
   THE AU_A17 ROW PROOF, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A17_proof. Top theorem AU_A17_proof :
   D17b.DUAU.Tr2.Seg.AU_A17.AU_A17_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA (the placed RA-1
   edition 2,           at LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA and LibRepA.hpA), in Section
   Arm17AI, lifted by ArmBudA.arm_stmtAxB_of0 from getdict17_A_r2 (arm_stmtA 17 at the free srep_* and hp, Section Arm17A).
   ARM 17 (OP_INF_GETDICT) of the r2 ASan+UBSan target_run; symbol plus offset only. One self-contained file in the form of
              's placed                 (852d0400; arm 7, OP_DEF_GETDICT, the same model shape: ZArmsGen.op_inf_getdict is
   op_def_getdict_r2 with want_inf / inflateGetDictionary_m / the inf_getdict note), ported to arm 17 by                      
   (literal rules with counts + hand blocks au17/tools/a17_blocks):
   (1)          's walk au_s0 .. au_s5, au_x74 (src/AU_A17_walk.v         , the 11-15 Both route; handed over          ),
       verbatim, FIRST and under its own import list; then AU_A07's au_clamp (the shared tail's rc clamp, verbatim);
   (2) image-free helpers,     copies, each with its source in its comment: arm 17's dlen699 at fr + 240 (slot 216, run 2:
       run2_slot17) and its shadow byte at SHO fr + 30 (fkband_sh index 26), so the locals band cuts as 208 / 4 / 236 and its
       shadow as 26 / 1 / 29 cells; the inflate model's empty dictionary on failure (gd_fail_nil17,          's ASan
       getdict_err_nil17); want_inf's meter is 1 (want_def's 6), so the note / report / keep meters are 2 / 3 / 3;
   (3) the arm top, under its own import list: the AU sites want_inf_siteA_r2 (stmt3), inflateGetDictionary_siteA_r2 (mine,
                       ,         , proof         ), note_siteA_r2, report_siteGP_r2, A_ksiteS.keep_siteA_stmt and
       acct_post_r2.acct_post_generic_r2A_stmt; no patch-13x premise (arm 7's LR_SER_NOWIN13 is gone: the inflate site has none).
   Section hypotheses of Arm17AI, all at the instance: Z17, LR_FRAMEc, LR_VM, GS_FRAME, ACI_FILE, ACI_BUF, HEAPFK, the six
   sites, BK17 and BKK17 (   ).
   Hand edits after the generator, all marked in place: the inflate site's stream variable (ist); three      splits (the
   au_s3 / au_s4 / keep calls with their side goals one sentence each). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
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

Definition AU_GI_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x13e0)).
Definition AU_GI_RET_WI : Z := (addr! (AddrAU.f_target_run + 0x13ec)).
Definition AU_GI_CHK : Z := (addr! (AddrAU.f_target_run + 0x1404)).
Definition AU_GI_RET_GET : Z := (addr! (AddrAU.f_target_run + 0x141c)).
Definition AU_GI_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x1438)).
Definition AU_GI_RET_REPORT : Z := (addr! (AddrAU.f_target_run + 0x1464)).
Definition AU_GI_RET_KEEP : Z := (addr! (AddrAU.f_target_run + 0x1478)).   (** = the snez *)
Definition AU_GI_X74 : Z := (addr! (AddrAU.f_target_run + 0x147c)).        (** poison dlen, then the tail *)
Definition AU_ACCT : Z := (addr! (AddrAU.f_target_run + 0x35e4)).
Definition AU_FMT_inf_getdict : Z := AddrAU.d___str__59.   (** "inf_getdict rc=%d n=%u\n" *)
Definition AU_W_dict : Z := AddrAU.d___str__49.           (** "  dict" *)

(** (11-15                             le1_Z,             no r2 twin built) the low byte of a 64-bit literal *)
Lemma le1_Z : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

(** the poisoned shadow byte of [li a0,-8 ; sb a0,30(s7)], whatever closed form the kit left for the stored byte *)
Ltac shadow_f8 :=
  lazymatch goal with
  | H : rw_cells _ _ ?A [C1 ?b] |- rw_cells _ _ ?A [C1 (Z_to_bv 8 (-8))] =>
      replace (Z_to_bv 8 (-8)) with b; [exact H| apply bv_eq; vm_compute; reflexivity]
  end.

(** (11-15 P_getdict_head.land64_nzO, unchanged) *)
Lemma land64_nzA : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (SP vA B : Z).
  Let SB : Z := shadow_of B.

  (** [au_s0]: a0 = V ; a1 = NULL ; jal want_inf *)
  Lemma au_s0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_GI_RET_WI) (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_want_inf) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_GI_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold AU_GI_ENTRY, AU_GI_RET_WI in *.
    (* mv a0,s10 ; li a1,0 ; jal want_inf *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [au_s1a]: back from want_inf (a0 = s): unpoison dlen (sb 4) ; a1 = slot 216 = F + 240 ; dlen = 0 ; s4 = 2 ;
      s == NULL -> + 0x147c | else + 0x1404 *)
  Lemma au_s1a : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pv : Z) (b30 : byte) (j4 : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 <= SP -> SP + 224 <= 2^64 -> 0 <= SB -> SB + 31 <= 2^64 -> 0 <= B -> B + 244 <= 2^64 ->
    (SB + 31 <= SP + 216 \/ SP + 224 <= SB + 30) -> (SB + 31 <= B + 240 \/ B + 244 <= SB + 30) ->
    mem_inv psegs m ->
    rw_cells psegs m (SB + 30) [C1 b30] -> rw_cells psegs m (SP + 216) [C8 (wz (B + 240))] -> rw_cells psegs m (B + 240) [CB 4 j4] ->
    LibA.ExecF.rng RNG (SB + 30) 1 -> LibA.ExecF.rng RNG (B + 240) 4 -> LibA.ExecF.rng RNG (SP + 216) 8 ->
    (forall m', pv = 0 -> munch [(SB + 30, SB + 31); (B + 240, B + 244)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 30) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' (B + 240) [C4 (wz 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz pv) (wz (B + 240)) x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz 2) x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AU_GI_X74) fc None m' (seg_rom psegs))) ->
    (forall m', pv <> 0 -> munch [(SB + 30, SB + 31); (B + 240, B + 244)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 30) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' (B + 240) [C4 (wz 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz pv) (wz (B + 240)) x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz 2) x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AU_GI_CHK) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU_GI_RET_WI) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR SP0 SPB SB0 SBB B0 BB SEP SEP2 MI C30 S216 CD R30 RD R216 KS KC. unfold AU_GI_RET_WI, AU_GI_X74, AU_GI_CHK in *.
    pose proof (munch_refl [(SB + 30, SB + 31); (B + 240, B + 244)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a1,4 ; sb a1,30(s7) ; ld a1,216(s1) ; sw zero,0(a1) ; li s4,2 ; beqz a0 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_t B2. try clear B2.
      eapply KS; [reflexivity| eassumption| eassumption| eassumption| eassumption| eassumption].
    - brF_f B2. try clear B2.
      eapply KC; [exact P1| eassumption| eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** [au_s1b]: + 0x1404: the sc_dict test (nonzero: the scratch layer) ; s3 = slot 216 = F + 240 ;
      inflateGetDictionary(s, sc_dict, &dlen) *)
  Lemma au_s1b : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pv SCD sdict : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 <= SP -> SP + 424 <= 2^64 -> 0 <= SCD -> SCD + 1248 <= 2^64 -> 0 < sdict < 2^64 -> 0 <= B -> B + 244 <= 2^64 ->
    mem_inv psegs m ->
    rw_cells psegs m (SP + 416) [C8 (wz SCD)] -> rw_cells psegs m (SCD + 1240) [C8 (wz sdict)] -> rw_cells psegs m (SP + 216) [C8 (wz (B + 240))] ->
    LibA.ExecF.rng RNG (SP + 416) 8 -> LibA.ExecF.rng RNG (SCD + 1240) 8 -> LibA.ExecF.rng RNG (SP + 216) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_GI_RET_GET) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz pv) (wz sdict) (wz (B + 240)) x13 x14 x15 x16 x17
                              x18 (wz (B + 240)) x20 x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_inflateGetDictionary) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU_GI_CHK) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR SP0 SPB SCD0 SCDB SDR B0 BB MI S416 SD S216 R416 RSD R216 K. unfold AU_GI_CHK, AU_GI_RET_GET in *.
    (* ld a1,416(s1) ; ld a1,1240(a1) ; beqz a1 *)
    zstep. zstep. zstep. brF_f B1. try clear B1.
    (* ld s3,216(s1) ; mv a2,s3 ; jal inflateGetDictionary *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [au_s2]: + 0x141c, back from inflateGetDictionary (rc in a0, dlen written at F + 240): a3 = dlen ; s2 = rc ;
      dsl_note(V, "inf_getdict rc=%d n=%u\n", rc, dlen) *)
  Lemma au_s2 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (rcz dlen : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> 0 <= B -> B + 244 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (B + 240) [C4 (wz dlen)] -> LibA.ExecF.rng RNG (B + 240) 4 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_GI_RET_NOTE) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU_FMT_inf_getdict) (wz rcz) (wz dlen)
                              x14 x15 x16 x17 (wz rcz) (wz (B + 240)) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz rcz) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz (B + 240)) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_GI_RET_GET) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC DL B0 BB MI DC RD K. unfold AU_GI_RET_GET, AU_GI_RET_NOTE, AU_FMT_inf_getdict in *.
    (* lw a3,0(s3) ; mv s2,a0 ; auipc a0 ; add a1,a0,fmt ; mv a0,s10 ; mv a2,s2 ; jal dsl_note *)
    zstep. rewrite (sx32_small dlen) by lia || idtac.
    do 6 zstep. exact K.
  Qed.

  (** [au_s3]: + 0x1438, back from the note: rc != 0 or dlen > 32768 -> + 0x1478 | else s4 = slot 416 ;
      dsl_report(V, "  dict", 0, sc_dict, dlen) *)
  Lemma au_s3 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (rcz dlen SCD sdict : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> 0 <= B -> B + 244 <= 2^64 -> 0 <= SP -> SP + 424 <= 2^64 ->
    0 <= SCD -> SCD + 1248 <= 2^64 -> 0 <= sdict < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (B + 240) [C4 (wz dlen)] -> LibA.ExecF.rng RNG (B + 240) 4 ->
    rw_cells psegs m (SP + 416) [C8 (wz SCD)] -> LibA.ExecF.rng RNG (SP + 416) 8 ->
    rw_cells psegs m (SCD + 1240) [C8 (wz sdict)] -> LibA.ExecF.rng RNG (SCD + 1240) 8 ->
    (~ (rcz = 0 /\ dlen <= 32768) ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz (if rcz =? 0 then 32768 else bv_unsigned x10)) x11 x12 x13
                                 (wz (if rcz =? 0 then dlen else bv_unsigned x14)) x15 x16 x17 (wz rcz) (wz (B + 240)) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AU_GI_RET_KEEP) fc None m (seg_rom psegs))) ->
    (rcz = 0 -> dlen <= 32768 ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_GI_RET_REPORT) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU_W_dict) (wz 0) (wz sdict) (wz dlen)
                                 x15 x16 x17 (wz rcz) (wz (B + 240)) (wz SCD) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_report) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz rcz) (wz (B + 240)) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_GI_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC DL B0 BB SP0 SPB SCD0 SCDB SDR MI DC RD S416 R416 SD RSD KF KR.
    unfold AU_GI_RET_NOTE, AU_GI_RET_KEEP, AU_GI_RET_REPORT, AU_W_dict in *.
    (* bnez s2,+0x1478 *)
    zstep.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    - subst rcz. brF_f B0'. try clear B0'.
      (* lw a4,0(s3) ; lui a0,0x8 ; bltu a0,a4,+0x1478 *)
      zstep. rewrite (sx32_small dlen) by lia || idtac. zstep. zstep.
      destruct (Z.lt_ge_cases 32768 dlen) as [GT|LE].
      + brF_t B1. try clear B1. cbn [Z.eqb] in KF. apply KF. lia.
      + brF_f B1. try clear B1.
        (* ld s4,416(s1) ; ld a3,1240(s4) ; auipc a0 ; add a1,"  dict" ; mv a0,s10 ; li a2,0 ; jal dsl_report *)
        do 7 zstep. apply KR; [reflexivity| exact LE].
    - brF_t_by B0' ltac:(clear - B0' RC RNZ; Z.div_mod_to_equations; lia). all: try clear B0'.
      replace (rcz =? 0) with false in KF by (symmetry; apply Z.eqb_neq; exact RNZ).
      rewrite !MState.Z_to_bv_bv_unsigned in KF.
      apply KF. lia.
  Qed.

  (** [au_s4]: + 0x1464, back from the report: keep(V, K_RAW, sc_dict, dlen) (keep returns to + 0x1478) *)
  Lemma au_s4 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (dlen SCD sdict : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= dlen < 2^31 -> 0 <= B -> B + 244 <= 2^64 -> 0 <= SCD -> SCD + 1248 <= 2^64 -> 0 <= sdict < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (B + 240) [C4 (wz dlen)] -> LibA.ExecF.rng RNG (B + 240) 4 ->
    rw_cells psegs m (SCD + 1240) [C8 (wz sdict)] -> LibA.ExecF.rng RNG (SCD + 1240) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU_GI_RET_KEEP) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz 1) (wz sdict) (wz dlen)
                              x14 x15 x16 x17 x18 (wz (B + 240)) (wz SCD) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_keep) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz (B + 240)) (wz SCD) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU_GI_RET_REPORT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DL B0 BB SCD0 SCDB SDR MI DC RD SD RSD K. unfold AU_GI_RET_REPORT, AU_GI_RET_KEEP in *.
    (* ld a2,1240(s4) ; lwu a3,0(s3) ; li a1,1 ; mv a0,s10 ; jal keep *)
    zstep. zstep.
    replace (zx32 (wz dlen)) with (wz dlen) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
    zstep. zstep. zstep. exact K.
  Qed.

  (** [au_x74]: + 0x147c: poison dlen again (sb 0xf8) ; j + 0x35e4 (the accounting tail) *)
  Lemma au_x74 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (b30 : byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 31 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 30) [C1 b30] -> LibA.ExecF.rng RNG (SB + 30) 1 ->
    (forall m', munch [(SB + 30, SB + 31)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 30) [C1 (Z_to_bv 8 (-8))] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AU_ACCT) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU_GI_X74) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB MI C30 R30 K. unfold AU_GI_X74, AU_ACCT in *.
    pose proof (munch_refl [(SB + 30, SB + 31)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,30(s7) ; j +0x35e4 *)
    (* (giA_t74's normalisation of the stored byte: le1_Z, mem_after_store) *)
    zstep. zstep. rewrite le1_Z. mem_after_store. zstep. eapply K; first [eassumption| shadow_f8].
  Qed.

  (** [au_s5]: + 0x1478 (also keep's return): s4 = (s2 != 0), then [au_x74] *)
  Lemma au_s5 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (rcz : Z) (b30 : byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 -> 0 <= SB -> SB + 31 <= 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 30) [C1 b30] -> LibA.ExecF.rng RNG (SB + 30) 1 ->
    (forall m', munch [(SB + 30, SB + 31)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 30) [C1 (Z_to_bv 8 (-8))] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 (wz rcz) x19 (wz (if rcz =? 0 then 0 else 1)) x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AU_ACCT) fc None m' (seg_rom psegs))) ->
    forall x20 : word,
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz rcz) x19 x20 x21 x22 (wz SB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU_GI_RET_KEEP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RC SB0 SBB MI C30 R30 K x20. unfold AU_GI_RET_KEEP, AU_ACCT in *.
    pose proof (munch_refl [(SB + 30, SB + 31)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* snez s4,s2 *)
    zstep.
    (* the snez value, whichever zified form the kit left (Z.land rcz (2^64-1) or rcz mod 2^64) *)
    lazymatch goal with |- context [Z.b2z ?c] =>
      replace (Z.b2z c) with (if rcz =? 0 then 0 else 1);
      [| destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|];
         replace c with true; [reflexivity| symmetry; apply Z.ltb_lt;
           first [ (pose proof (land64_nzA rcz ltac:(lia) NE); pose proof (Z.land_nonneg rcz 18446744073709551615); lia)
                 | (clear - RC NE; Z.div_mod_to_equations; lia) ]]]
    end.
    (* +0x147c: li a0,-8 ; sb a0,30(s7) ; j +0x35e4 (giA_t74's normalisation of the stored byte) *)
    zstep. zstep. rewrite le1_Z. mem_after_store. zstep. eapply K; first [eassumption| shadow_f8].
  Qed.
End Seg.

(** [au_clamp]: the accounting tail's rc clamp (acct_tailK_r2.A_TAIL_CLAMP, target_run+0x35e4): li a0,2 ; bltu s4,a0 ->
    +0x35f0 ; li s4,2. With s4 = r in [0, 2] the fold at +0x35f0 (acct_tailK_r2.A_TAIL_GENERIC) starts with s4 = r *)
Definition AU_TAILG : Z := (addr! (AddrAU.f_target_run + 0x35f0)).
Section SegClamp.
  Context {rc : runConstT}.
  Lemma au_clamp : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (m : mem) (r : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= r <= 2 ->
    (forall x10' : word, LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10' x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz r) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU_TAILG) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz r) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AU_ACCT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros R K. unfold AU_ACCT, AU_TAILG in *.
    (* li a0,2 ; bltu s4,a0 *)
    zstep. zstep.
    destruct (Z.lt_ge_cases r 2) as [LT|GE].
    - brF_t B1. try clear B1. apply K.
    - brF_f B1. try clear B1. assert (E : r = 2) by lia. subst r.
      (* li s4,2 *)
      zstep. apply K.
  Qed.
End SegClamp.

(* ====== the arm top, under its own import list (the walk above keeps the walk list) ====== *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS AKitDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZArmsD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A17.   (* the row statement, RA-1 ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlines.   (* image free: the note line's renders *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_inf_siteA_r2 inflateGetDictionary_siteA_r2
  note_siteA_r2 report_siteGP_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA A_zallocA AFpZoneA ArmKit25A ArmKitM1A ArmKitM2A A_ksiteA ArmBandA A_rsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A02_proof.   (*          's carry kit: scrkA, pslotsA_munchA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Ltac zlenS := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ===================================================================== *)
(** ** the note's line (    copies of          's AU_A06_proof l.281-293, there from my U_A06_proof l.261-310) *)
(* ===================================================================== *)
Lemma udigits_aux_length7 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length7 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length7 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length7 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length7 (- v)). pose proof (udecZ_length7 v). destruct (v <? 0); cbn [length]; lia. Qed.

(** dsl.c "inf_getdict rc=%d n=%u\n" (ZArmsGen.op_inf_getdict's note) *)
Definition gd_line7 (rcx n : Z) : list Z :=
  DslBytes.s "inf_getdict rc="%string ++ sdecZ rcx ++ DslBytes.s " n="%string ++ udecZ n ++ DslZlib.nl.
Lemma gd_line7_len : forall rcx n, 1 <= zlength (gd_line7 rcx n) <= 239.
Proof.
  intros rcx n. unfold gd_line7, zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length7 rcx) as L1. pose proof (udecZ_length7 n) as L2.
  cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ rcx). generalize dependent (udecZ n). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.
Lemma gd_line7_bytes : forall rcx n, Forall (fun ch => 0 <= ch < 256) (gd_line7 rcx n).
Proof.
  intros. unfold gd_line7, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** (11-15 D17b/DP/Sp/A6PO.v:163;          's mod64_mod32_6) *)
Lemma mod64_mod32_7 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** the entry: op-table word 17 *)
Lemma A17_ENTRY_arm : AU_GI_ENTRY = A_ARM_ENTRY 17.
Proof. vm_compute. reflexivity. Qed.

(** a site's stack room from the arm's (         's stk_room_sub6, there          's stk_room_subA,    ) *)
Lemma stk_room_sub7 {rc : runConstT} : forall (m : word -> option byte) sp STK STK', 0 < STK' <= STK -> STK <= sp -> sp <= 2^60 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m sp STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp STK'
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m sp STK'.
Proof.
  intros m sp STK STK' H1 H2 H3 Z0 W0.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw in *.
  split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact Z0]
         | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub psegs); [| | | | | exact W0]]; lia.
Qed.

(** slot run 4 (s1 + 368) word by word (         's run4_slot6,    ) *)
Lemma run4_slot7 {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 368) [C8 (wz (ac_fr F + 160))]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 392) [C8 (wz SHB)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 416)
       [C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE)].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  unfold slots_ctxA in SC. cbv zeta in SC.
  assert (E0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_dlen223 s = ac_fr F + 160) by tauto.
  assert (E3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_shoff s = SHB) by tauto.
  assert (E6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_scd s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE)
    by tauto.
  clear SC.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R4.
  cbn [map] in R4.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R4.
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4) as [W0 R4a].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_; _; _] _) R4) as [_ R4b].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4b) as [W3 _].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_; _; _; _; _; _] _) R4) as [_ R4c].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4c) as [W6 _].
  rewrite E0 in W0. rewrite E3 in W3. rewrite E6 in W6.
  cbn [cells_size csize Nat.add] in W3, W6.
  replace (ac_s1 F + 368 + Z.of_nat 24) with (ac_s1 F + 392) in W3 by lia.
  replace (ac_s1 F + 368 + Z.of_nat 48) with (ac_s1 F + 416) in W6 by lia.
  split; [exact W0| split; [exact W3| exact W6]].
Qed.

(** slot run 2 (s1 + 176): its sixth word, slot 216, holds dlen699's address F + 240 (ASpFrame.ta_dlen699; the AU walk's
    au_s1a / au_s1b read it; run4_slot7's form) *)
Lemma run2_slot17 {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 216) [C8 (wz (ac_fr F + 240))].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  unfold slots_ctxA in SC. cbv zeta in SC.
  assert (E5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_dlen699 s = ac_fr F + 240) by tauto.
  clear SC.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R2.
  cbn [map] in R2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2 in R2.
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_; _; _; _; _] _) R2) as [_ R2b].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R2b) as [W5 _].
  rewrite E5 in W5.
  cbn [cells_size csize Nat.add] in W5.
  replace (ac_s1 F + 176 + Z.of_nat 40) with (ac_s1 F + 216) in W5 by lia.
  exact W5.
Qed.

(** V lies in the arm's fake frame, below ATOP (         's Vtop_6, there          's Vtop_A,    ) *)
Lemma Vtop_7 {rc : runConstT} : forall F, actx_okA F -> V_A F + A_V_SIZE <= ATOP.
Proof.
  intros F AOK. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & (cf & INF & VSZ) & _).
  pose proof (FKA _ INF) as BK.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
  pose proof (@ATOP_lo rc) as AL. unfold V_A in *. lia.
Qed.

(** the sites' meter (A_ksiteS.mfA) is ArmKit25A's mf (         's mf_of_mfA6,    ) *)
Lemma mf_of_mfA7 : forall k (d d' : DS),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf k d d'.
Proof. intros k d d' []. constructor; assumption. Qed.

(** ZArmsD's return code of a library call, as target_run+0x1368's snez computes it *)
Lemma rc_okZ_cases7 : forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ r = if r =? 0 then 0 else 1.
Proof. intros r. reflexivity. Qed.

(** the model's dictionary is empty when the call fails (InflateApi2.inflateGetDictionary_m;          's ASan
    A_A17_proof.getdict_err_nil17,    , in arm 7's gd_fail_nil7 form) *)
Lemma gd_fail_nil17 : forall st, fst (InflateApi2.inflateGetDictionary_m st) <> Z_OK -> snd (InflateApi2.inflateGetDictionary_m st) = [].
Proof.
  intros st H. destruct (InflateApi2.inflateGetDictionary_m st) as [rcv dd] eqn:E. cbn [fst snd] in *.
  unfold InflateApi2.inflateGetDictionary_m in E.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate.inflateStateCheck st); [inversion E; reflexivity|].
  destruct (is_whave st =? 0); inversion E; subst; exfalso; apply H; reflexivity.
Qed.

(* ===================================================================== *)
(** ** the locals band and its shadow around the dlen word (pscratchA's two band clauses;          's AU_A02_proof
       band_sh_zeroA form): dlen699 at fr + 240 (4 bytes) and its shadow byte at SHO fr + 30 (fkband_sh index 26) *)
(* ===================================================================== *)
(** two byte cells read as one (my sites/au/inflateGetDictionary_siteA_r2_proof.rw_cells_CB2I,    ) *)
Lemma rw_cells_CB2_7 : forall (m : word -> option byte) A a b (x y : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [CB a x; CB b y] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [CB (a + b) (x ++ y)].
Proof.
  intros m A a b x y [[WF BA] WR].
  cbn [cells_wf cell_wf] in WF. destruct WF as (Lx & Ly & _).
  cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
  cbn [cells_size csize] in WR. rewrite Nat.add_0_r in WR.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite length_app; lia| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact BA.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact WR.
Qed.

(** one byte cell read as two *)
Lemma rw_cells_CB_split7 : forall (m : word -> option byte) A a b (l : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [CB (a + b) l] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [CB a (firstn a l); CB b (skipn a l)].
Proof.
  intros m A a b l [[WF BA] WR].
  cbn [cells_wf cell_wf] in WF. destruct WF as (Ll & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn. split; [lia| split; [lia| exact I]].
  - cbn [cells_bytes cbytes] in BA |- *. rewrite app_nil_r in BA |- *. rewrite firstn_skipn. exact BA.
  - cbn [cells_size csize] in WR |- *. rewrite Nat.add_0_r in WR |- *. exact WR.
Qed.

(** a word cell as its four bytes *)
Lemma rw_cells_C4_CB7 : forall (m : word -> option byte) A w,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C4 w] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [CB 4 (cbytes (C4 w))].
Proof.
  intros m A w [[_ BA] WR]. split; [split|].
  - split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes_length (C4 w) I)| exact I].
  - exact BA.
  - exact WR.
Qed.

(** the locals band [B + 32, B + 480) cut at the dlen word [B + 240, B + 244) *)
Lemma band_split7 : forall (m : word -> option byte) B (j : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (B + 32) [CB 448 j] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (B + 32) [CB 208 (firstn 208 j)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (B + 240) [CB 4 (firstn 4 (skipn 208 j))]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (B + 244) [CB 236 (skipn 4 (skipn 208 j))].
Proof.
  intros m B j H.
  replace 448%nat with (208 + 240)%nat in H by reflexivity.
  apply rw_cells_CB_split7 in H.
  change [CB 208 (firstn 208 j); CB 240 (skipn 208 j)] with ([CB 208 (firstn 208 j)] ++ [CB 240 (skipn 208 j)]) in H.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H0 H].
  cbn [cells_size csize Nat.add] in H. replace (B + 32 + Z.of_nat 208) with (B + 240) in H by lia.
  replace 240%nat with (4 + 236)%nat in H by reflexivity.
  apply rw_cells_CB_split7 in H.
  change [CB 4 (firstn 4 (skipn 208 j)); CB 236 (skipn 4 (skipn 208 j))]
    with ([CB 4 (firstn 4 (skipn 208 j))] ++ [CB 236 (skipn 4 (skipn 208 j))]) in H.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H1 H2].
  cbn [cells_size csize Nat.add] in H2. replace (B + 240 + Z.of_nat 4) with (B + 244) in H2 by lia.
  split; [exact H0| split; [exact H1| exact H2]].
Qed.

(** ... and joined again, whatever the four dlen bytes *)
Lemma band_join7 : forall (m : word -> option byte) B (x y z : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (B + 32) [CB 208 x] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (B + 240) [CB 4 y] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (B + 244) [CB 236 z] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (B + 32) [CB 448 (x ++ y ++ z)].
Proof.
  intros m B x y z H0 H1 H2.
  assert (H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (B + 240) [CB (4 + 236) (y ++ z)]).
  { apply rw_cells_CB2_7. change [CB 4 y; CB 236 z] with ([CB 4 y] ++ [CB 236 z]).
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)).
    split; [exact H1|]. cbn [cells_size csize Nat.add].
    replace (B + 240 + Z.of_nat 4) with (B + 244) by lia. exact H2. }
  replace 448%nat with (208 + (4 + 236))%nat by reflexivity.
  apply rw_cells_CB2_7. change [CB 208 x; CB (4 + 236) (y ++ z)] with ([CB 208 x] ++ [CB (4 + 236) (y ++ z)]).
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)).
  split; [exact H0|]. cbn [cells_size csize].
  replace (B + 32 + Z.of_nat (208 + 0)) with (B + 240) by lia. exact H12.
Qed.

(** the locals band's shadow cut at dlen699's byte (SB + 30, fkband_sh index 26 = 0xf8) *)
Lemma shband_split7 : forall (m : word -> option byte) SB,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 4) (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 30) [C1 (Z_to_bv 8 248)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 31) (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells).
Proof.
  intros m SB H.
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells
              = firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells ++ [C1 (Z_to_bv 8 248)]
                ++ skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) by reflexivity.
  assert (S0 : cells_size (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) = 26%nat) by reflexivity.
  assert (S1 : cells_size [C1 (Z_to_bv 8 248)] = 1%nat) by reflexivity.
  rewrite E in H.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H0 H].
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H1 H2].
  rewrite S0 in H1, H2. rewrite S1 in H2.
  split; [exact H0|]. split.
  - replace (SB + 30) with (SB + 4 + Z.of_nat 26) by lia. exact H1.
  - replace (SB + 31) with (SB + 4 + Z.of_nat 26 + Z.of_nat 1) by lia. exact H2.
Qed.

Lemma shband_join7 : forall (m : word -> option byte) SB b, b = Z_to_bv 8 248 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 4) (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 30) [C1 b] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 31) (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells.
Proof.
  intros m SB b -> H0 H1 H2.
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells
              = firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells ++ [C1 (Z_to_bv 8 248)]
                ++ skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) by reflexivity.
  assert (S0 : cells_size (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) = 26%nat) by reflexivity.
  assert (S1 : cells_size [C1 (Z_to_bv 8 248)] = 1%nat) by reflexivity.
  rewrite E.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)). split; [exact H0|].
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)). rewrite S0, S1.
  split.
  - replace (SB + 4 + Z.of_nat 26) with (SB + 30) by lia. exact H1.
  - replace (SB + 4 + Z.of_nat 26 + Z.of_nat 1) with (SB + 31) by lia. exact H2.
Qed.

(** the locals band's shadow is writable (the igd site's premise) from the three pieces of the band's shadow, whatever
    dlen699's byte holds *)
Lemma shw_band7 : forall (m : word -> option byte) fr b, fr = 8 * (fr / 8) -> 0 <= fr ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (shadow_of fr + 4) (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (shadow_of fr + 30) [C1 b] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (shadow_of fr + 31) (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (fr + 32) 448.
Proof.
  intros m fr b F8 F0 [_ (W0a & W0b & W0)] [_ (W1a & W1b & W1)] [_ (W2a & W2b & W2)].
  change (cells_size (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 26%nat in W0b, W0.
  change (cells_size (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 29%nat in W2b, W2.
  cbn [cells_size csize Nat.add] in W1b, W1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
  assert (E1 : shadow_of (fr + 32) = shadow_of fr + 4)
    by (rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; clear - F8 F0; Z.div_mod_to_equations; lia).
  assert (E2 : (fr + 32 + 448 - 1) / 8 - (fr + 32) / 8 + 1 = 56) by (clear - F8 F0; Z.div_mod_to_equations; lia).
  rewrite E1, E2.
  split; [lia|]. split; [lia|].
  intros i Hi.
  destruct (Z.lt_ge_cases i 26) as [L1|G1]; [apply W0; lia|].
  destruct (Z.lt_ge_cases i 27) as [L2|G2].
  - replace (shadow_of fr + 4 + i) with (shadow_of fr + 30 + 0) by lia. apply W1. lia.
  - replace (shadow_of fr + 4 + i) with (shadow_of fr + 31 + (i - 27)) by lia. apply W2. lia.
Qed.

(** the poisoned byte li a0,-8 stores is 0xf8 *)
Lemma bv8_m8_f8 : Z_to_bv 8 (-8) = Z_to_bv 8 248.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** ARM 17, the fragment (srep_* / hp free, LIB := librepA over them) *)
(* ===================================================================== *)
Section Arm17A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable srep_defA : mem -> (N -> option (aptrA * Z * Z)) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option (aptrA * Z * Z)) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list (aptrA * Z * Z) -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list (aptrA * Z * Z) -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA).
  (** the arm family's equation: the r2 op 7 (ZArmsGen l.1077: op_inf_getdict, no patch-13x refusal) *)
  Hypothesis Z17 : zstepD 17%N = ZArmsGen.op_inf_getdict (amallocD RESV) afreeD psa_so set_so_psa.
  (** the laws the accounting tail takes (acct_post_r2) *)
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIB.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIB.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACI_FILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACI_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  (* (arm 7's LR_SER_NOWIN13 is not needed: the inflate site has no patch-13x premise) *)
  (** the tops' allocator law HEAPFK (                  ; word for word the conclusion of          's
      D17b/DUAU/Tr2/AsanLawsAIH.heapfkI, the form AU_A02's CALL site takes): a live heap block lies apart from the fake
      region. The note's write set (note_siteA_r2.noteWA) names the whole fake region, so without it the dictionary's
      bytes in sc_dict would not survive the note before dsl_report and keep *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  (** the sites (AU, at LIB / hp); want_def at ed.3's stmt3 *)
  Hypothesis want_inf_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt3 RESV LIB hp AI glob_shzA.
  Hypothesis inflateGetDictionary_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.inflateGetDictionary_siteA_r2_stmt LIB hp AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hp AI glob_shzA.
  Hypothesis report_siteGP_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.report_siteGP_r2_stmt LIB hp AI glob_shzA.
  Hypothesis KEEP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.keep_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis ACCT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt LIB hp AI glob_shzA.
  (** the B form's two model laws at 7 (   ) *)
  Hypothesis BK17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 17%N.
  Hypothesis BKK17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 17%N.

  (** an exit through the accounting tail (s4 = rcv, s6 = 7): the arm's post, by ACCT (         's acct_exitA6 at 7) *)
  Lemma acct_exitA7 : forall F RNG RNG4 (d d4 : DS) m m4 s4 c4 rcv
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) FR fc,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA LIB hp AI glob_shzA F RNG4 17%N d d4 m m4 s4 c4 rcv fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG4
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 17) rcv d4) s4
                    (fun r s' RNG' ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                       /\ arm_postA LIB hp AI glob_shzA F 17%N d m (wz (ac_gp F)) (wz RATP_A) s0 r s' RNG' ms'') ms')
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcv) (wz (Z.of_N 17)) s9 t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC) fc None m4 (seg_rom psegs)).
  Proof.
    intros until fc. intros FPK PRE.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono;
      [exact (ACCT LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG4 17%N d d4 m m4 s4 c4 rcv
                ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc PRE)|].
    intros ms' G. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_goalA in G.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run RNG4 _
             (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 17) rcv d0)));
      [intros s0'; reflexivity|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. split; [exact FPK| exact G].
  Qed.

  (** acct_exitA7 with the slot base written as sp (arm_stmtA's ac_s1 F = ac_sp F), the form the walk leaves *)
  Lemma acct_exitA7s : forall F RNG RNG4 (d d4 : DS) m m4 s4 c4 rcv
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) FR fc,
    ac_s1 F = ac_sp F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA LIB hp AI glob_shzA F RNG4 17%N d d4 m m4 s4 c4 rcv fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG4
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 17) rcv d4) s4
                    (fun r s' RNG' ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                       /\ arm_postA LIB hp AI glob_shzA F 17%N d m (wz (ac_gp F)) (wz RATP_A) s0 r s' RNG' ms'') ms')
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz (ac_sp F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcv)
               (wz (ac_fr F + 160)) (wz (Z.of_N 17)) (wz (shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC) fc None m4 (seg_rom psegs)).
  Proof.
    intros until fc. intros ES1 FPK PRE.
    pose proof (acct_exitA7 F RNG RNG4 d d4 m m4 s4 c4 rcv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc FPK PRE) as X.
    unfold arm_regsA in X. rewrite ES1 in X. exact X.
  Qed.

  (** a walk step that writes only into the locals band or its shadow band (ArmBandA.bandA): the relation, the slots, the
      scratch runs (         's AU_A02_proof.scrkA) and the arm's window carry across it *)
  Lemma band_step7 : forall F RNG d s c (mA mB : mem) W,
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    MemInvAc LIB hp AI glob_shzA F RNG d s mA c -> pslotsA F mA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.scrkA F mA ->
    munch W mA mB -> wmono psegs mA mB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.bandA F W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs mB ->
    MemInvAc LIB hp AI glob_shzA F RNG d s mB c /\ pslotsA F mB
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.scrkA F mB /\ presFA AI F (winArmA F) mA mB.
  Proof.
    intros F RNG d s c mA mB W AOK ES1 S1T MC PSL SK MU WM BW MIB.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOKs as (A32 & ALO & LOS & _).
    unfold ARM_STACK_A in LOS.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG d s mA c) MC)
      as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) in HP.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.frA_facts F AOKs) as (cf & INF & FSZ & FBK & F8).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FBK.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.fk_fsize_2048 cf FSZ) as F2048.
    assert (SHF : forall x, shadow_of x = x / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
      by (intros x; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div).
    (* the two bands lie below the real frame [s1, s1 + 536) and below its shadow *)
    assert (BND : forall iv, (ac_fr F + 32 <= fst iv /\ snd iv <= ac_fr F + 480)
                           \/ (shadow_of (ac_fr F) + 4 <= fst iv /\ snd iv <= shadow_of (ac_fr F) + 60) ->
                  snd iv <= ac_s1 F /\ (snd iv <= shadow_of (ac_s1 F) \/ shadow_of (ac_s1 F) + 68 <= fst iv)).
    { intros [lo hi] HIV. cbn [fst snd] in *. rewrite !SHF in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
      clear - HIV FBK F2048 AL AH ALO LOS ES1 S1T. Z.div_mod_to_equations. lia. }
    assert (DJ1 : disjoint_from W (ac_s1 F) 536).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.disjoint_of_ForallA; [exact BW|].
      intros iv HIV. left. exact (proj1 (BND iv HIV)). }
    assert (DJ2 : disjoint_from W (shadow_of (ac_s1 F)) 68).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.disjoint_of_ForallA; [exact BW|].
      intros iv HIV. exact (proj2 (BND iv HIV)). }
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.minvc_bandA LIB hp AI glob_shzA LR_FRAMEc GS_FRAME
                     F RNG d s mA mB c W MC AOKs MU WM BW MIB)|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.pslotsA_munchA F mA mB W PSL MU WM DJ1)|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.scrkA_munchA;
        [exact SK| exact MU| exact WM| lia| rewrite ES1; clear - A32; Z.div_mod_to_equations; lia| exact DJ1| exact DJ2]. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.presFA_band_closeA; [exact AOKs|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.presFA_bandA; [exact HP| exact AOKs| exact MU| exact WM| exact BW].
  Qed.

  #[local] Ltac scr_lia7 :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in *;
    first [lia| Z.div_mod_to_equations; lia].

  (** the scratch runs and their shadow ride through a step that keeps the client addresses outside a window missing the
      real frame [s1, s1 + 536) (AU_A21_libF.pscratchA_presFA without the two bands, which arm 7 carries apart) *)
  Lemma scrk_presF7 : forall F (W : Z -> Prop) m m', actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ W a) -> presFA AI F W m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.scrkA F m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.scrkA F m'.
  Proof.
    intros F W m m' AOK S1 TOP NWs P (P1 & P2 & P3 & P4 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc). unfold ARM_STACK_A in ALS.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
    split; [destruct P1 as (j & P1); exists j; eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI);
            [exact P| |exact P1]; intros a Ha; change (Z.of_nat _) with 64 in Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk AI); [scr_lia7| apply NWs; scr_lia7]|].
    split; [destruct P2 as (j & P2); exists j; eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI);
            [exact P| |exact P2]; intros a Ha; change (Z.of_nat _) with 8 in Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk AI); [scr_lia7| apply NWs; scr_lia7]|].
    split; [destruct P3 as (j & P3); exists j; eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI);
            [exact P| |exact P3]; intros a Ha; change (Z.of_nat _) with 8 in Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk AI); [scr_lia7| apply NWs; scr_lia7]|].
    split; [destruct P4 as (j & P4); exists j; eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI);
            [exact P| |exact P4]; intros a Ha; change (Z.of_nat _) with 32 in Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk AI); [scr_lia7| apply NWs; scr_lia7]|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.bytes_at_presFA AI); [exact P| |exact Z1]; intros a Ha;
            rewrite repeat_length in Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W
                     (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a);
            [scr_lia7| scr_lia7| scr_lia7| scr_lia7| lia| intros x Hx; apply NWs; scr_lia7| exact Ha]|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.wr_at_presFA AI); [exact P| |exact W1]; intros a Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W
                     (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a);
            [scr_lia7| scr_lia7| scr_lia7| scr_lia7| lia| intros x Hx; apply NWs; scr_lia7| exact Ha]|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.bytes_at_presFA AI); [exact P| |exact Z2]; intros a Ha;
            rewrite repeat_length in Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W
                     (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a);
            [scr_lia7| scr_lia7| scr_lia7| scr_lia7| lia| intros x Hx; apply NWs; scr_lia7| exact Ha]|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.wr_at_presFA AI); [exact P| |exact W2]; intros a Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W
                     (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a);
            [scr_lia7| scr_lia7| scr_lia7| scr_lia7| lia| intros x Hx; apply NWs; scr_lia7| exact Ha]|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.bytes_at_presFA AI); [exact P| |exact Z3]; intros a Ha;
            rewrite repeat_length in Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W
                     (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a);
            [scr_lia7| scr_lia7| scr_lia7| scr_lia7| lia| intros x Hx; apply NWs; scr_lia7| exact Ha]|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.wr_at_presFA AI); [exact P| |exact W3]; intros a Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W
                     (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a);
            [scr_lia7| scr_lia7| scr_lia7| scr_lia7| lia| intros x Hx; apply NWs; scr_lia7| exact Ha]|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.bytes_at_presFA AI); [exact P| |exact Z4]; intros a Ha;
            rewrite repeat_length in Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W
                     (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32 a);
            [scr_lia7| scr_lia7| scr_lia7| scr_lia7| lia| intros x Hx; apply NWs; scr_lia7| exact Ha]|].
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.wr_at_presFA AI); [exact P| |exact W4]; intros a Ha;
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W
               (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32 a);
      [scr_lia7| scr_lia7| scr_lia7| scr_lia7| lia| intros x Hx; apply NWs; scr_lia7| exact Ha].
  Qed.

  (** an address of target_run's fake frame (the locals band) outside a window is a client address *)
  Lemma fk_client7 : forall F (W : Z -> Prop) a cf,
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf)
          (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (ac_fk F) ->
    1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf ->
    ac_fr F <= a < ac_fr F + 1128 -> ~ W a -> aclientA AI F W a.
  Proof.
    intros F W a cf INF FS Ha NW. right; right; left. eexists. split; [exact INF|].
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
    split; [lia| exact NW].
  Qed.

  (** a slice of a live heap block: its shadow zero, it and its shadow in the footprint (the ASan twin's slice_any7,
            D17b/DUA/Tr2/Pf/A_A07_proof l.417-457, at the AU names) *)
  Lemma slice_any7 : forall L RNG st LB (m : mem) p A k P n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k) LB ->
    A <= P -> P mod 8 = 0 -> 0 <= n -> P + n <= A + k -> P + 8 <= A + k ->
    shz psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P n
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
  Proof.
    intros L RNG st LB m p A k P n HP IN H1 H8 H2 H3 H4.
    assert (P0 : 0 <= P).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & _).
      cbn in B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    assert (SHD : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = x / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
      by (intros x; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB;
          rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m p A k P 8 HP IN H1 H4 ltac:(lia))
      as (SZ8 & _ & R8 & W8).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in W8. rewrite !SHD in W8.
    destruct (Z.eq_dec n 0) as [->|NZ].
    - destruct SZ8 as (r & SL & U).
      assert (N8 : nshz P 8 = 1%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((P + 8 - 1) / 8) with (P / 8) by (clear - H8 P0; Z.div_mod_to_equations; lia).
        replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
      assert (N0 : nshz P 0 = 0%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((P + 0 - 1) / 8) with (P / 8 - 1) by (clear - H8 P0; Z.div_mod_to_equations; lia).
        replace (P / 8 - 1 - P / 8 + 1) with 0 by lia. reflexivity. }
      unfold shz_bytes in U. rewrite N8 in U. cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0).
      { unfold shz_last_ok in SL. destruct SL as [SL|SL]; [exact SL| clear - SL H8 P0; Z.div_mod_to_equations; lia]. }
      subst r. split; [| split].
      + exists 0. split; [left; reflexivity|]. unfold shz_bytes. rewrite N0. cbn [Nat.pred repeat app]. exact U.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R8| lia| lia].
      + rewrite N0. cbn [Z.of_nat]. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact W8| |];
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; clear - H8 P0; Z.div_mod_to_equations; lia.
    - destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m p A k P n HP IN H1 H3 ltac:(lia))
        as (SZn & _ & Rn & Wn).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in Wn. rewrite !SHD in Wn.
      split; [exact SZn|]. split; [exact Rn|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact Wn| |].
      + rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. clear - H8 P0 H2 NZ. Z.div_mod_to_equations. lia.
      + rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - H8 P0 H2 NZ; Z.div_mod_to_equations; lia).
        clear - H8 P0 H2 NZ. Z.div_mod_to_equations. lia.
  Qed.

  (** the six pieces of the two bands ride through a step that keeps the client addresses outside V (the note's, the
      report's and keep's presFA (winVA F)) *)
  Lemma band_presF7 : forall F (mA mB : mem) cf (jb : list byte) wd b20,
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf)
          (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (ac_fk F) ->
    1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf ->
    ac_fr F = 8 * (ac_fr F / 8) -> 0 <= ac_fr F /\ ac_fr F + 2048 <= ATOP ->
    presFA AI F (winVA F) mA mB ->
    rw_cells psegs mA (ac_fr F + 32) [CB 208 (firstn 208 jb)] ->
    rw_cells psegs mA (ac_fr F + 240) [C4 wd] ->
    rw_cells psegs mA (ac_fr F + 244) [CB 236 (skipn 4 (skipn 208 jb))] ->
    rw_cells psegs mA (shadow_of (ac_fr F) + 4) (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) ->
    rw_cells psegs mA (shadow_of (ac_fr F) + 30) [C1 b20] ->
    rw_cells psegs mA (shadow_of (ac_fr F) + 31) (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) ->
    rw_cells psegs mB (ac_fr F + 32) [CB 208 (firstn 208 jb)]
    /\ rw_cells psegs mB (ac_fr F + 240) [C4 wd]
    /\ rw_cells psegs mB (ac_fr F + 244) [CB 236 (skipn 4 (skipn 208 jb))]
    /\ rw_cells psegs mB (shadow_of (ac_fr F) + 4) (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)
    /\ rw_cells psegs mB (shadow_of (ac_fr F) + 30) [C1 b20]
    /\ rw_cells psegs mB (shadow_of (ac_fr F) + 31) (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells).
  Proof.
    intros F mA mB cf jb wd b20 INF FSZ F8 FRB P B0 BD B1 S0 S20 S1.
    assert (NWfk : forall a, ac_fr F <= a < ac_fr F + 480 -> ~ winVA F a)
      by (intros a Ha HV; unfold winVA, V_A, A_V_OFF in HV; lia).
    assert (SHK : forall A n a, (A - ac_fr F) mod 8 = 0 -> ac_fr F + 32 <= A -> A + n <= ac_fr F + 480 -> 0 < n ->
              shadow_of A <= a < shadow_of A + Z.of_nat (nshz A n) -> aclientA AI F (winVA F) a).
    { intros A n a EA H1 H2 H3 Ha.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_fk AI F _ _ A n a INF);
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      - lia.
      - lia.
      - clear - EA F8. Z.div_mod_to_equations. lia.
      - lia.
      - lia.
      - intros x Hx. apply NWfk. lia.
      - exact Ha. }
    split; [| split; [| split; [| split; [| split]]]].
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact P| |exact B0].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply (fk_client7 F _ a cf INF FSZ); [lia| apply NWfk; lia].
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact P| |exact BD].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply (fk_client7 F _ a cf INF FSZ); [lia| apply NWfk; lia].
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact P| |exact B1].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply (fk_client7 F _ a cf INF FSZ); [lia| apply NWfk; lia].
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact P| |exact S0].
      intros a Ha.
      change (Z.of_nat (cells_size (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))) with 26 in Ha.
      apply (SHK (ac_fr F + 32) 208 a); [replace (ac_fr F + 32 - ac_fr F) with 32 by lia; reflexivity| lia| lia| lia|].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. clear - Ha F8 FRB. Z.div_mod_to_equations. lia.
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact P| |exact S20].
      intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply (SHK (ac_fr F + 240) 8 a); [replace (ac_fr F + 240 - ac_fr F) with 240 by lia; reflexivity| lia| lia| lia|].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. clear - Ha F8 FRB. Z.div_mod_to_equations. lia.
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact P| |exact S1].
      intros a Ha.
      change (Z.of_nat (cells_size (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))) with 29 in Ha.
      apply (SHK (ac_fr F + 248) 232 a); [replace (ac_fr F + 248 - ac_fr F) with 248 by lia; reflexivity| lia| lia| lia|].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. clear - Ha F8 FRB. Z.div_mod_to_equations. lia.
  Qed.

  (** one word read two ways (my dgd site proof's rw_cells_C8_eqG,    ) *)
  Lemma rw_cells_C8_eq7 : forall (m : mem) A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
  Proof.
    intros m A x y R1 R2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
    cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
    assert (E : Mem.le8 x = Mem.le8 y).
    { apply List.nth_error_ext. intros i. pose proof (Mem.length_le8 x) as Lx. pose proof (Mem.length_le8 y) as Ly.
      destruct (Nat.lt_ge_cases i 8) as [LT|GE].
      - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
      - rewrite !(proj2 (nth_error_None _ _)) by lia. reflexivity. }
    rewrite <- (Mem.le_bytes_to_word_le8 x), <- (Mem.le_bytes_to_word_le8 y), E. reflexivity.
  Qed.

  Theorem getdict17_A_r2 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 17%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK ES1 S1T FP [c MC] PSL PSC DI ROOM ARS NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt3_to_stmt
                  RESV LIB hp AI glob_shzA want_inf_siteA_r2) as WDS.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF3x & U2 & U1 & VR & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    unfold ARM_STACK_A in LOS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFK & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct ROOM as (ROOM0 & PRG).
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC)
      as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 17%N d)
      with (zstepD 17%N d).
    rewrite Z17. unfold ZArmsGen.op_inf_getdict.
    change (ZArmsGen.want_inf (amallocD RESV) afreeD psa_so set_so_psa)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_infA RESV).
    unfold arm_regsA. rewrite <- A17_ENTRY_arm.
    (* ==== target_run+0x12d8: want_def(V, NULL) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (au_s0 FR fc (ac_sp F) (V_A F) _ RNG m). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    destruct (stk_room_sub7 m (ac_sp F) ARM_STACK_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A
                ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.WI_STACK_A, KILL_STACK_A in *; lia)
                ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) SZS0 SW0) as (SZWD & SWWD).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (WDS F RNG d s m c LA LBL errv 0);
        first [ exact AOKs | exact FP | exact MO | exact DI | exact SMF0 | exact SMF3x | exact PRG | exact ROOM0 | exact ARS
              | exact ES1 | exact SZWD | exact SWWD | (left; reflexivity) | exact FRM
              | (apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity])
              | (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS;
                 repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; tauto]|]); apply Forall_nil)
              | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
    cbv beta. intros [w d2] st2 RNG2 ms2 (FPLE2 & PO2).
    cbv beta iota in PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2
                     & PR2 & DI2 & MF2 & WVW & HNC & WRES).
    (* ==== t <- tget ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 _ (fun d0 => (d_t d0, d0)));
      [intros s0'; reflexivity|].
    cbn [fst snd].
    (* ---- re-open at m2; the frame facts from want_def's presFA (         's AU_A06 l.516-555) ---- *)
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG2 d2 st2 m2 c2) MC2)
      as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & SPC2 & MI2
                       & STK2 & AUX2 & RT2 & SZS2 & SW2 & SZV2 & GS2 & VH2 & PEN2).
    pose proof (Vtop_7 F AOK) as VT.
    assert (S1T47 : ac_s1 F + 536 <= 2^47) by lia.
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha HV; unfold winVA in HV; lia).
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a)
      by (intros a Ha HV; unfold winVA, V_A, A_V_OFF in HV; lia).
    assert (PR02 : presFA AI F (winVA F) m m2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR2].
      intros x [X|[X _]]; [exact X| exfalso; exact (X eq_refl)]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m m2 ES1 S1T47 NWs PR02 PSL)
      as PSL2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pscratchA_presFA AI F (winVA F) m m2 AOK ES1 S1T47 NWs NWf
                  PR02 PSC) as PSC2.
    assert (FP2 : fpA F RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG2 RNG _ _ m AOKs HP FPLE2 FP).
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & FFK2 & FV2 & FVS2 & FFR2 & FFRS2).
    assert (AF2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact (mf_of_mfA7 _ _ _ MF2)|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
    (* ---- the statics: sc_dict's base slot and cell (scratch_okA's third conjunct: zt_dict_ok) ---- *)
    pose proof (run4_slot7 F m2 PSL2) as (_ & _ & SD416).
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                        & SCI2 & SCO2 & SCD2 & SCW2 & SJ12 & SJ22 & SJ32).
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA2 LBL2 m2 _ HP2 IN3L) as (Z1 & Z2 & Z3).
    unfold ab3_addr, ab3_size in Z1, Z2, Z3. cbn [fst snd] in Z1, Z2, Z3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Z1.
    assert (Z1' : AddrAU.img_hi <= A3) by lia.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    (* ---- target_run's fake frame and the two bands around dlen223 ---- *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.frA_facts F AOKs) as (cf & INF & FSZ & FBK & F8).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FBK.
    assert (SHF : shadow_of (ac_fr F) = ac_fr F / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
      by apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SHF.
    assert (FRB : 0 <= ac_fr F /\ ac_fr F + 2048 <= ATOP).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.fk_fsize_2048 cf FSZ) as F2048. clear - FBK AL F2048. lia. }
    assert (SBR : 0 <= shadow_of (ac_fr F) /\ shadow_of (ac_fr F) + 256 <= 2^47)
      by (rewrite SHF; clear - FRB AH; Z.div_mod_to_equations; lia).
    assert (SEP7 : shadow_of (ac_fr F) + 31 <= ac_fr F + 240 \/ ac_fr F + 244 <= shadow_of (ac_fr F) + 30)
      by (rewrite SHF; clear - FBK FRB FSZ AL; Z.div_mod_to_equations; lia).
    assert (SEPB : shadow_of (ac_fr F) + 60 <= ac_fr F + 32 \/ ac_fr F + 480 <= shadow_of (ac_fr F) + 4)
      by (rewrite SHF; clear - FBK FRB FSZ AL; Z.div_mod_to_equations; lia).
    assert (PRA2 : presFA AI F (winArmA F) m m2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR02].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.scrkA_of_pscratchA F m2 PSC2) as SK2.
    assert (BW3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.bandA F
                    [(shadow_of (ac_fr F) + 30, shadow_of (ac_fr F) + 31); (ac_fr F + 240, ac_fr F + 244)]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.bandA.
      constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (BW4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.bandA F
                    [(shadow_of (ac_fr F) + 30, shadow_of (ac_fr F) + 31)]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.bandA.
      constructor; [right; cbn [fst snd]; lia| constructor]. }
    pose proof PSC2 as (_ & _ & _ & _ & (jb & BAND) & SHB0 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in BAND.
    destruct (band_split7 m2 (ac_fr F) jb BAND) as (BA0 & BAD & BA1).
    destruct (shband_split7 m2 (shadow_of (ac_fr F)) SHB0) as (SH0 & SH20 & SH1).
    (* ==== target_run+0x12e4: unpoison dlen (its shadow byte := 4), dlen := 0, s4 := 2, the NULL test ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    rewrite ES1.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_GI_RET_WI)
      by (unfold AU_GI_RET_WI; first [lia| vm_compute; reflexivity]).
    (* arm 17 reads dlen699's address from slot 216 (run 2), apart from dlen's shadow byte *)
    pose proof (run2_slot17 F m2 PSL2) as S216_2. rewrite ES1 in S216_2.
    assert (SEPS : shadow_of (ac_fr F) + 31 <= ac_sp F + 216 \/ ac_sp F + 224 <= shadow_of (ac_fr F) + 30)
      by (rewrite SHF; clear - FBK FRB FSZ AL AH ALO LOS SPAB AB47; Z.div_mod_to_equations; lia).
    eapply (au_s1a FR2 fc2 (ac_sp F) (ac_fr F) _ RNG2 m2 pv (Z_to_bv 8 248) (firstn 4 (skipn 208 jb)));
      [ exact PVR | lia | lia | lia | lia | lia | lia | exact SEPS | exact SEP7 | exact MI2 | exact SH20 | exact S216_2 | exact BAD
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS2| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR2| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia] | | ].
    - (* ===== want_def gave NULL: the band stores, then dlen poisoned again and the accounting tail with rc 2 ===== *)
      intros m3 PV0 MU3 WM3 MI3 SH20' DL3.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      destruct (band_step7 F RNG2 d2 st2 c2 m2 m3 _ AOK ES1 S1T47 MC2 PSL2 SK2 MU3 WM3 BW3 MI3) as (MC3 & PSL3 & SK3 & PRA23).
      assert (BA0' : rw_cells psegs m3 (ac_fr F + 32) [CB 208 (firstn 208 jb)])
        by (eapply rw_cells_transport; [exact BA0| exact MU3| exact WM3|]; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB; lia).
      assert (BA1' : rw_cells psegs m3 (ac_fr F + 244) [CB 236 (skipn 4 (skipn 208 jb))])
        by (eapply rw_cells_transport; [exact BA1| exact MU3| exact WM3|]; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB; lia).
      assert (SH0' : rw_cells psegs m3 (shadow_of (ac_fr F) + 4) (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))
        by (eapply rw_cells_transport; [exact SH0| exact MU3| exact WM3|];
            change (cells_size (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 26%nat;
            cbn [disjoint_from]; clear - SEPB; lia).
      assert (SH1' : rw_cells psegs m3 (shadow_of (ac_fr F) + 31) (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))
        by (eapply rw_cells_transport; [exact SH1| exact MU3| exact WM3|];
            change (cells_size (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 29%nat;
            cbn [disjoint_from]; clear - SEPB; lia).
      (* ==== target_run+0x136c: dlen's shadow byte := 0xf8 ; j +0x35e4 ==== *)
      eapply (au_x74 FR2 fc2 (ac_sp F) (ac_fr F) _ RNG2 m3 (Z_to_bv 8 4));
        [ lia | lia | exact MI3 | exact SH20' | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS2| lia| lia] | ].
      intros m4 MU4 WM4 MI4 SH20''.
      destruct (band_step7 F RNG2 d2 st2 c2 m3 m4 _ AOK ES1 S1T47 MC3 PSL3 SK3 MU4 WM4 BW4 MI4) as (MC4 & PSL4 & SK4 & PRA34).
      assert (BA0'' : rw_cells psegs m4 (ac_fr F + 32) [CB 208 (firstn 208 jb)])
        by (eapply rw_cells_transport; [exact BA0'| exact MU4| exact WM4|]; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB; lia).
      assert (BA1'' : rw_cells psegs m4 (ac_fr F + 244) [CB 236 (skipn 4 (skipn 208 jb))])
        by (eapply rw_cells_transport; [exact BA1'| exact MU4| exact WM4|]; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB; lia).
      assert (DL4 : rw_cells psegs m4 (ac_fr F + 240) [C4 (wz 0)])
        by (eapply rw_cells_transport; [exact DL3| exact MU4| exact WM4|]; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB; lia).
      assert (SH0'' : rw_cells psegs m4 (shadow_of (ac_fr F) + 4) (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))
        by (eapply rw_cells_transport; [exact SH0'| exact MU4| exact WM4|];
            change (cells_size (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 26%nat;
            cbn [disjoint_from]; lia).
      assert (SH1'' : rw_cells psegs m4 (shadow_of (ac_fr F) + 31) (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))
        by (eapply rw_cells_transport; [exact SH1'| exact MU4| exact WM4|];
            change (cells_size (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 29%nat;
            cbn [disjoint_from]; lia).
      assert (PSC4 : pscratchA F m4).
      { destruct SK4 as (R1 & R2 & R3 & R4 & Z1s & W1s & Z2s & W2s & Z3s & W3s & Z4s & W4s).
        refine (conj R1 (conj R2 (conj R3 (conj R4 (conj _ (conj _ (conj Z1s (conj W1s (conj Z2s (conj W2s (conj Z3s (conj W3s
                  (conj Z4s W4s))))))))))))).
        - exists (firstn 208 jb ++ cbytes (C4 (wz 0)) ++ skipn 4 (skipn 208 jb)).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS.
          apply band_join7; [exact BA0''| apply rw_cells_C4_CB7; exact DL4| exact BA1''].
        - exact (shband_join7 m4 (shadow_of (ac_fr F)) (Z_to_bv 8 (-8)) bv8_m8_f8 SH0'' SH20'' SH1''). }
      assert (PRA4 : presFA AI F (winArmA F) m m4).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PRA2|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PRA23| exact PRA34]. }
      (* ==== +0x35e4: the rc clamp (s4 = 2), then the fold: ret DSL_SKIP and the account ==== *)
      eapply (au_clamp _ RNG2 FR2 fc2 m4 2); [lia|]. intros x10'.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      change DSL_SKIP with 2.
      change (wz AU_TAILG) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC).
      eapply (acct_exitA7s F RNG RNG2 d d2 m m4 st2 c2 2); [exact ES1| exact FPLE2|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
      refine (conj AOK (conj ES1 (conj S1T (conj FP2 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC4 (conj PSL4 (conj PSC4
                (conj PRA4 (conj DI2 (conj AF2 FRM2))))))))))))))); lia.
    - (* ===== the stream at pv: sc_dict's test, deflateGetDictionary, the note, report + keep, the tail ===== *)
      intros m3 PNZ MU3 WM3 MI3 SH20' DL3.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2).
      destruct (band_step7 F RNG2 d2 st2 c2 m2 m3 _ AOK ES1 S1T47 MC2 PSL2 SK2 MU3 WM3 BW3 MI3) as (MC3 & PSL3 & SK3 & PRA23).
      assert (BA0' : rw_cells psegs m3 (ac_fr F + 32) [CB 208 (firstn 208 jb)])
        by (eapply rw_cells_transport; [exact BA0| exact MU3| exact WM3|]; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB; lia).
      assert (BA1' : rw_cells psegs m3 (ac_fr F + 244) [CB 236 (skipn 4 (skipn 208 jb))])
        by (eapply rw_cells_transport; [exact BA1| exact MU3| exact WM3|]; cbn [disjoint_from cells_size csize Nat.add];
            clear - SEPB; lia).
      assert (SH0' : rw_cells psegs m3 (shadow_of (ac_fr F) + 4) (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))
        by (eapply rw_cells_transport; [exact SH0| exact MU3| exact WM3|];
            change (cells_size (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 26%nat;
            cbn [disjoint_from]; clear - SEPB; lia).
      assert (SH1' : rw_cells psegs m3 (shadow_of (ac_fr F) + 31) (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))
        by (eapply rw_cells_transport; [exact SH1| exact MU3| exact WM3|];
            change (cells_size (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 29%nat;
            cbn [disjoint_from]; clear - SEPB; lia).
      pose proof (run4_slot7 F m3 PSL3) as (_ & _ & SD416').
      pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases as (_ & _ & ESCD & _).
      assert (SCD3 : rw_cells psegs m3 AddrAU.d_sc_dict [C8 (wz (A3 + 16))])
        by (eapply rw_cells_transport; [exact SCD2| exact MU3| exact WM3|]; cbn [disjoint_from cells_size csize Nat.add];
            rewrite SHF; clear - FBK FRB AL; Z.div_mod_to_equations; lia).
      (* ==== target_run+0x12f8: sc_dict's NULL test (not taken: an arena payload), deflateGetDictionary(s, sc_dict, &dlen) ==== *)
      pose proof (run2_slot17 F m3 PSL3) as S216_3.
      eapply (au_s1b FR2 fc2 (ac_sp F) (ac_fr F) _ RNG2 m3 pv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE (A3 + 16));
        [ exact PVR | lia | lia | first [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; lia]
        | first [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; lia] | lia | lia | lia
        | exact MI3 | rewrite <- ES1; exact SD416' | rewrite ESCD; exact SCD3 | rewrite <- ES1; exact S216_3
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]
        | rewrite ESCD; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG2| lia| lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia] | ].
      (* (no patch-13x window fact on inflate: the AU inflate site has no dslp_win13 premise) *)
      assert (SHW3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m3
                       (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS)
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N.
        exact (shw_band7 m3 (ac_fr F) (Z_to_bv 8 4) F8 (proj1 FRB) SH0' SH20' SH1'). }
      (* ==== deflateGetDictionary: my AU site (ed.2) ==== *)
      destruct (InflateApi2.inflateGetDictionary_m ist) as [rcv dd] eqn:EGD.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
      { rewrite <- PWS2.
        eapply (inflateGetDictionary_siteA_r2 F RNG2 d2 st2 m3 c2 slot z ist hnv (A3 + 16) (wz 0));
          [ exact AOKs | exact FP2 | exact MC3 | exact SLT | exact NTH2 | exact SCD3 | lia | exact DL3
          | exact SH20' | exact SHW3 | vm_compute; reflexivity | exact FRM2 ]. }
      intros ms4 PO4.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.igd_postA in PO4.
      rewrite EGD in PO4. cbv beta iota in PO4.
      destruct PO4 as (u0 & u1 & u2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & u3 & u4 & u5 & u6 & fc4 & m4 & -> & FRM4 & RCR
                       & MC4 & DL4 & SH4 & ZL & FBY & SCD4 & BYT & PR34).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_GI_RET_GET)
        by (unfold AU_GI_RET_GET; first [lia| vm_compute; reflexivity]).
      (* ---- the frame facts at m4 (the site's window is the dlen word) ---- *)
      assert (NWs4 : forall a, ac_s1 F <= a < ac_s1 F + 536 ->
                ~ (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.A_IGD_DLEN_OFF <= a
                   < ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.A_IGD_DLEN_OFF + 4))
        by (intros a Ha HX; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.A_IGD_DLEN_OFF in HX; lia).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F _ m3 m4 ES1 S1T47 NWs4 PR34 PSL3)
        as PSL4.
      pose proof (scrk_presF7 F _ m3 m4 AOK ES1 S1T47 NWs4 PR34 SK3) as SK4.
      assert (BA0d : rw_cells psegs m4 (ac_fr F + 32) [CB 208 (firstn 208 jb)]).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PR34| |exact BA0'].
        intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply (fk_client7 F _ a cf INF FSZ); [lia|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.A_IGD_DLEN_OFF; lia. }
      assert (BA1d : rw_cells psegs m4 (ac_fr F + 244) [CB 236 (skipn 4 (skipn 208 jb))]).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PR34| |exact BA1'].
        intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply (fk_client7 F _ a cf INF FSZ); [lia|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.A_IGD_DLEN_OFF; lia. }
      assert (SH0d : rw_cells psegs m4 (shadow_of (ac_fr F) + 4) (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PR34| |exact SH0'].
        intros a Ha.
        change (Z.of_nat (cells_size (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))) with 26 in Ha.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_fk AI F _ _ (ac_fr F + 32) 208 a INF);
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        - lia.
        - lia.
        - clear - F8. Z.div_mod_to_equations. lia.
        - lia.
        - lia.
        - intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.A_IGD_DLEN_OFF. lia.
        - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. clear - Ha F8 FRB. Z.div_mod_to_equations. lia. }
      assert (SH1d : rw_cells psegs m4 (shadow_of (ac_fr F) + 31) (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PR34| |exact SH1'].
        intros a Ha.
        change (Z.of_nat (cells_size (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))) with 29 in Ha.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_fk AI F _ _ (ac_fr F + 248) 232 a INF);
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        - lia.
        - lia.
        - clear - F8. Z.div_mod_to_equations. lia.
        - lia.
        - lia.
        - intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.A_IGD_DLEN_OFF. lia.
        - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. clear - Ha F8 FRB. Z.div_mod_to_equations. lia. }
      assert (PRA4 : presFA AI F (winArmA F) m m4).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PRA2|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PRA23|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR34].
        intros x Hx. unfold winArmA. right; right; right; right; right.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.A_IGD_DLEN_OFF in *. lia. }
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG2 d2 st2 m4 c2) MC4)
        as (LA4 & LBL4 & errv4 & MO4).
      pose proof MO4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI4 & _).
      (* the dlen word holds |d| (the model's dictionary is empty when the call fails) *)
      assert (DLZ : rw_cells psegs m4 (ac_fr F + 240) [C4 (wz (zlength dd))]).
      { destruct (rcv =? Z_OK) eqn:ER; [exact DL4|].
        assert (DN : dd = []).
        { pose proof (gd_fail_nil17 ist) as X. rewrite EGD in X. apply X. cbn [fst]. apply Z.eqb_neq. exact ER. }
        subst dd. exact DL4. }
      (* ==== target_run+0x130c: a3 := dlen ; s2 := rc ; dsl_note(V, fmt, rc, dlen) ==== *)
      eapply (au_s2 FR2 fc4 (ac_sp F) (V_A F) (ac_fr F) _ RNG2 m4 rcv (zlength dd));
        [ exact RCR | zlenS; lia | lia | lia | exact MI4 | exact DLZ
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR2| lia| lia] | ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite T3. cbn [negb].
      (* ==== dsl_note(V, "def_getdict rc=%d n=%u\n", rc, dlen) (         's AU note site) ==== *)
      pose proof ROOM0 as (RM1 & RM2 & RM3).
      assert (OB2 : d_out_bytes d2 + 239 < 2^63).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ (mf_of_mfA7 _ _ _ MF2)).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3.
        lia. }
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (note_siteA_r2 F RNG2 d2 st2 m4 c2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_getdict_rc _
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i rcv;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_u (zlength dd)]
                  AU_FMT_inf_getdict (ac_sp F) []);
          [ exact AOKs | exact FP2 | exact MC4
          | first [exact SMF0 | exact SMF3x | exact SMF32] | first [exact SMF3x | exact SMF0 | exact SMF32]
          | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
          | clear - A32; Z.div_mod_to_equations; lia
          | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA app];
            rewrite !Z_to_bv_unsigned; change (bv_modulus 64) with (2^64);
            split; [split; [exact RCR| apply mod64_mod32_7]|];
            split; [| exact I]; zlenS; split; [lia| rewrite mod64_mod32_7, Z.mod_small by lia; reflexivity]
          | unfold DslZlib.nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.U_zlines.zline_inf_getdict; [exact RCR| zlenS; lia]
          | vm_compute; reflexivity
          | exact (gd_line7_len rcv (zlength dd))
          | exact (gd_line7_bytes rcv (zlength dd))
          | lia | exact FRM4 ]. }
      cbv beta. intros [[] d5n] st5 RNG5 ms5 (FPLE5 & PO5).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO5.
      destruct PO5 as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & FR5 & fc5 & m5 & -> & FRM5
                       & Ed5 & MC5 & PR45 & MU45 & WM45 & KP45).
      cbn [snd] in Ed5. subst d5n. cbn [fst snd]. cbv beta.
      match type of MC5 with context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l _] =>
        set (l1 := l) in * end.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l1 d2)
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d2) in *.
      set (d6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d2) in *.
      assert (LL1 : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l1 <= 239)
        by (subst l1; exact (gd_line7_len rcv (zlength dd))).
      assert (PC2 : d_pc d2 <= d_fe d2)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ (mf_of_mfA7 _ _ _ MF2)).
      assert (DI6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d6)
        by (subst d6; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv; [lia| lia| exact DI2]).
      assert (MF06 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 2 d d6).
      { subst d6. replace 2 with (1 + 1) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
          [exact (mf_of_mfA7 _ _ _ MF2)| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf; [lia| exact PC2]| lia| lia]. }
      assert (FP5 : fpA F RNG5)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG2 RNG5 RNG5 _ st5 m5 _
                    AOKs MC5 FPLE5 FP2).
      pose proof FP5 as (FSTK5 & FSTKS5 & FIMG5 & FIMGS5 & FFK5 & FV5 & FVS5 & FFR5 & FFRS5).
      assert (FPK5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG5)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE2| exact FPLE5]).
      (* ---- the frame facts at m5 (the note's window: V) ---- *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m4 m5 ES1 S1T47 NWs PR45 PSL4)
        as PSL5.
      pose proof (scrk_presF7 F (winVA F) m4 m5 AOK ES1 S1T47 NWs PR45 SK4) as SK5.
      assert (NWfk : forall a, ac_fr F <= a < ac_fr F + 480 -> ~ winVA F a)
        by (intros a Ha HV; unfold winVA, V_A, A_V_OFF in HV; lia).
      assert (BA0e : rw_cells psegs m5 (ac_fr F + 32) [CB 208 (firstn 208 jb)]).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PR45| |exact BA0d].
        intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply (fk_client7 F _ a cf INF FSZ); [lia| apply NWfk; lia]. }
      assert (BA1e : rw_cells psegs m5 (ac_fr F + 244) [CB 236 (skipn 4 (skipn 208 jb))]).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PR45| |exact BA1d].
        intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply (fk_client7 F _ a cf INF FSZ); [lia| apply NWfk; lia]. }
      assert (DLe : rw_cells psegs m5 (ac_fr F + 240) [C4 (wz (zlength dd))]).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PR45| |exact DLZ].
        intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply (fk_client7 F _ a cf INF FSZ); [lia| apply NWfk; lia]. }
      assert (SH0e : rw_cells psegs m5 (shadow_of (ac_fr F) + 4) (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PR45| |exact SH0d].
        intros a Ha.
        change (Z.of_nat (cells_size (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))) with 26 in Ha.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_fk AI F _ _ (ac_fr F + 32) 208 a INF);
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        - lia.
        - lia.
        - clear - F8. Z.div_mod_to_equations. lia.
        - lia.
        - lia.
        - intros x Hx. apply NWfk. lia.
        - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. clear - Ha F8 FRB. Z.div_mod_to_equations. lia. }
      assert (SH1e : rw_cells psegs m5 (shadow_of (ac_fr F) + 31) (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PR45| |exact SH1d].
        intros a Ha.
        change (Z.of_nat (cells_size (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))) with 29 in Ha.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_fk AI F _ _ (ac_fr F + 248) 232 a INF);
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        - lia.
        - lia.
        - clear - F8. Z.div_mod_to_equations. lia.
        - lia.
        - lia.
        - intros x Hx. apply NWfk. lia.
        - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. clear - Ha F8 FRB. Z.div_mod_to_equations. lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.A_IGD_DLEN_SHB in SH4.
      assert (SH20e : rw_cells psegs m5 (shadow_of (ac_fr F) + 30) [C1 (Z_to_bv 8 4)]).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PR45| |exact SH4].
        intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_fk AI F _ _ (ac_fr F + 240) 8 a INF);
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        - lia.
        - lia.
        - clear - F8. Z.div_mod_to_equations. lia.
        - lia.
        - lia.
        - intros x Hx. apply NWfk. lia.
        - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. clear - Ha F8 FRB. Z.div_mod_to_equations. lia. }
      assert (PRA5 : presFA AI F (winArmA F) m m5).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PRA4|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR45].
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG5 d6 st5 m5 _) MC5)
        as (LA5 & LBL5 & errv5 & MO5).
      pose proof MO5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI5 & _).
      (* ---- dd's bytes and sc_dict's cell at m5: sc_dict's block is apart from the note's writes (HEAPFK puts it outside the
              fake region) ---- *)
      pose proof MO4 as (_ & _ & _ & _ & SCR4 & HP4 & _).
      fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA4 LBL4) in HP4.
      pose proof SCR4 as (_ & _ & _ & _ & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA4 & _ & _ & SCDx & _).
      assert (IN34 : In (p3', A3', 32784) LA4) by (rewrite ELA4; apply in_or_app; right; right; left; reflexivity).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA4 LBL4 m4 _ HP4
                    ltac:(apply in_or_app; right; apply in_or_app; left; exact IN34)) as (B3K' & _ & B3T').
      unfold ab3_addr, ab3_size in B3K', B3T'. cbn [fst snd] in B3K', B3T'.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B3K'.
      assert (EA3 : A3' = A3).
      { pose proof (rw_cells_C8_eq7 m4 _ _ _ SCDx SCD4) as E. apply (f_equal bv_unsigned) in E.
        rewrite !unsigned_lit in E by (clear - B3K' B3T' Z1' Z3 AH; lia). clear - E; lia. }
      subst A3'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l F LA4 LBL4 (p3', A3, 32784)
                    ltac:(apply in_or_app; right; apply in_or_app; left; exact IN34)) as IN3B4.
      unfold to_ablock in IN3B4. cbn [fst snd] in IN3B4.
      pose proof (HEAPFK _ _ _ _ _ _ _ _ HP4 IN3B4) as FK3.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP4) as (_ & ZONE).
      pose proof (ZONE cf (ac_fr F) _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_fk F LA4 LBL4 _ INF)) as (ZF1 & ZF2 & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP4)
        as (_ & _ & _ & _ & _ & _ & AFK1 & AFK2).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AFK1.
      assert (DLe32 : Z.of_nat (length dd) <= 32768) by (zlenS; lia).
      assert (NWB : disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA F (ac_sp F)) (A3 + 16)
                      (Z.of_nat (length dd))).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
        cbn [disjoint_from]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, V_A, A_V_OFF in *.
        clear - FK3 Z1 Z1' Z3 DLe32 ZF1 ZF2 FSZ AFK1 AFK2 AL AH ALO LOS SPAB AB47.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (DB5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m5 (A3 + 16) (to_bytes dd)).
      { eapply bytes_at_transport; [exact BYT| exact MU45|]. unfold to_bytes; rewrite length_map. exact NWB. }
      assert (SCD5 : rw_cells psegs m5 AddrAU.d_sc_dict [C8 (wz (A3 + 16))]).
      { eapply rw_cells_transport; [exact SCD4| exact MU45| exact WM45|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
        cbn [disjoint_from cells_size csize Nat.add]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, V_A, A_V_OFF in *.
        clear - FBK ZF1 AFK1 AFK2 AL AH ALO LOS SPAB AB47. repeat split; try exact I; Z.div_mod_to_equations; lia. }
      pose proof (run4_slot7 F m5 PSL5) as (_ & _ & SD5).
      (* ==== target_run+0x1328: rc != 0 or dlen > 32768 -> +0x1368 | else dsl_report(V, "  dict", 0, sc_dict, dlen) ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_GI_RET_NOTE)
        by (unfold AU_GI_RET_NOTE; first [lia| vm_compute; reflexivity]).
      (*       the walk step and its 16 side goals in separate sentences (one sentence was 2.3 s u at load 86) *)
      eapply (au_s3 FR5 fc5 (ac_sp F) (V_A F) (ac_fr F) _ RNG5 m5 rcv (zlength dd)
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE (A3 + 16)).
      1: exact RCR. 1: zlenS; lia. 1: lia. 1: lia. 1: lia. 1: lia.
      1: first [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; lia].
      1: first [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; lia]. 1: lia.
      1: exact MI5. 1: exact DLe. 1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR5| lia| lia].
      1: rewrite <- ES1; exact SD5. 1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK5| lia| lia].
      1: rewrite ESCD; exact SCD5. 1: rewrite ESCD; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG5| lia| lia].
      assert (AF6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d6).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact MF06|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
      assert (RCB : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rcv <= 2)
        by (rewrite rc_okZ_cases7; destruct (rcv =? 0); lia).
      + (* ===== no report / keep: rc != Z_OK or |d| > 32768; dlen poisoned again, the tail with rc_okZ rc ===== *)
        intros NRK.
        eapply (au_s5 FR5 fc5 (ac_sp F) (ac_fr F) _ RNG5 m5 rcv (Z_to_bv 8 4));
          [ exact RCR | lia | lia | exact MI5 | exact SH20e
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS5| lia| lia] | ].
        intros m6 MU56 WM56 MI6 SH20f.
        destruct (band_step7 F RNG5 d6 st5 _ m5 m6 _ AOK ES1 S1T47 MC5 PSL5 SK5 MU56 WM56 BW4 MI6) as (MC6 & PSL6 & SK6 & PRA56).
        assert (BA0f : rw_cells psegs m6 (ac_fr F + 32) [CB 208 (firstn 208 jb)])
          by (eapply rw_cells_transport; [exact BA0e| exact MU56| exact WM56|]; cbn [disjoint_from cells_size csize Nat.add];
              clear - SEPB; lia).
        assert (BA1f : rw_cells psegs m6 (ac_fr F + 244) [CB 236 (skipn 4 (skipn 208 jb))])
          by (eapply rw_cells_transport; [exact BA1e| exact MU56| exact WM56|]; cbn [disjoint_from cells_size csize Nat.add];
              clear - SEPB; lia).
        assert (DLf : rw_cells psegs m6 (ac_fr F + 240) [C4 (wz (zlength dd))])
          by (eapply rw_cells_transport; [exact DLe| exact MU56| exact WM56|]; cbn [disjoint_from cells_size csize Nat.add];
              clear - SEPB; lia).
        assert (SH0f : rw_cells psegs m6 (shadow_of (ac_fr F) + 4) (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))
          by (eapply rw_cells_transport; [exact SH0e| exact MU56| exact WM56|];
              change (cells_size (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 26%nat;
              cbn [disjoint_from]; lia).
        assert (SH1f : rw_cells psegs m6 (shadow_of (ac_fr F) + 31) (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))
          by (eapply rw_cells_transport; [exact SH1e| exact MU56| exact WM56|];
              change (cells_size (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 29%nat;
              cbn [disjoint_from]; lia).
        assert (PSC6 : pscratchA F m6).
        { destruct SK6 as (R1 & R2 & R3 & R4 & Z1s & W1s & Z2s & W2s & Z3s & W3s & Z4s & W4s).
          refine (conj R1 (conj R2 (conj R3 (conj R4 (conj _ (conj _ (conj Z1s (conj W1s (conj Z2s (conj W2s (conj Z3s (conj W3s
                    (conj Z4s W4s))))))))))))).
          - exists (firstn 208 jb ++ cbytes (C4 (wz (zlength dd))) ++ skipn 4 (skipn 208 jb)).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS.
            apply band_join7; [exact BA0f| apply rw_cells_C4_CB7; exact DLf| exact BA1f].
          - exact (shband_join7 m6 (shadow_of (ac_fr F)) (Z_to_bv 8 (-8)) bv8_m8_f8 SH0f SH20f SH1f). }
        assert (PRA6 : presFA AI F (winArmA F) m m6)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PRA5| exact PRA56]).
        (* ==== +0x35e4: the clamp (s4 = rc_okZ rc), then the fold; the model: no report, ret (rc_okZ rc), the account ==== *)
        eapply (au_clamp _ RNG5 FR5 fc5 m6 (if rcv =? 0 then 0 else 1)); [destruct (rcv =? 0); lia|]. intros x10'.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
        match goal with |- context [if ?c then _ else _] => destruct c eqn:EC end.
        { exfalso. apply NRK. apply andb_true_iff in EC as [E1 E2]. apply Z.eqb_eq in E1. apply Z.leb_le in E2.
          change (Z.of_N SC_DICT) with 32768 in E2. change Z_OK with 0 in E1. zlenS. split; [exact E1| lia]. }
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG5 _ (fun d0 => (tt, d0)));
          [intros s0'; reflexivity|].
        cbn [fst snd]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
        replace (if rcv =? 0 then 0 else 1) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rcv)
          by (symmetry; apply rc_okZ_cases7).
        change (wz AU_TAILG) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC).
        eapply (acct_exitA7s F RNG RNG5 d d6 m m6 st5 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rcv));
          [exact ES1| exact FPK5|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
        refine (conj AOK (conj ES1 (conj S1T (conj FP5 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC6 (conj PSL6 (conj PSC6
                  (conj PRA6 (conj DI6 (conj AF6 FRM5))))))))))))))); lia.
      + (* ===== rc = Z_OK and |d| <= 32768: dsl_report, keep ===== *)
        intros R0 DL32. subst rcv.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
        match goal with |- context [if ?c then _ else _] => replace c with true end;
          [| symmetry; apply andb_true_iff; split; [reflexivity| apply Z.leb_le; change (Z.of_N SC_DICT) with 32768; zlenS; lia]].
        cbv iota.
        (* ---- sc_dict's block at m5 (the note re-closed the invariant): the same block, by its pointer cell; its slice ---- *)
        pose proof MO5 as (_ & _ & _ & _ & SCR5 & HP5 & _).
        fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA5 LBL5) in HP5.
        pose proof SCR5 as (_ & _ & _ & _ & LA0'' & y1 & y2 & y3 & y4 & B1' & B2' & B3' & B4' & k1 & k2 & k3 & ELA5 & _ & _ & SCDy & _).
        assert (IN35 : In (y3, B3', 32784) LA5) by (rewrite ELA5; apply in_or_app; right; right; left; reflexivity).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA5 LBL5 m5 _ HP5
                      ltac:(apply in_or_app; right; apply in_or_app; left; exact IN35)) as (B3K'' & _ & B3T'').
        unfold ab3_addr, ab3_size in B3K'', B3T''. cbn [fst snd] in B3K'', B3T''.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B3K''.
        assert (EB3 : B3' = A3).
        { pose proof (rw_cells_C8_eq7 m5 _ _ _ SCDy SCD5) as E. apply (f_equal bv_unsigned) in E.
          rewrite !unsigned_lit in E by (clear - B3K'' B3T'' Z1' Z3 AH; lia). clear - E; lia. }
        subst B3'.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l F LA5 LBL5 (y3, A3, 32784)
                      ltac:(apply in_or_app; right; apply in_or_app; left; exact IN35)) as IN3B5.
        unfold to_ablock in IN3B5. cbn [fst snd] in IN3B5.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ y3 A3 32784 HP5 IN3B5)
          as (_ & (_ & _ & _ & A316) & _).
        assert (SA2 : (A3 + 16) mod 8 = 0) by (clear - A316; Z.div_mod_to_equations; lia).
        destruct (slice_any7 _ _ _ _ m5 _ _ _ (A3 + 16) (zlength dd) HP5 IN3B5 ltac:(lia) SA2 ltac:(zlenS; lia)
                    ltac:(zlenS; lia) ltac:(lia)) as (SZd & Rd & Rds).
        assert (PC6 : d_pc d6 <= d_fe d6) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF06).
        assert (OB6 : d_out_bytes d6 + 239 < 2^63).
        { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF06).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3.
          lia. }
        (* ==== dsl_report(V, "  dict", 0, sc_dict, dlen) (report_siteGP_r2) ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (report_siteGP_r2 F RNG5 d6 st5 m5 _ (DslBytes.s "  dict"%string) dd AU_W_dict (A3 + 16) 0 (ac_sp F) (wz 0));
            [ exact AOKs | exact FP5 | exact MC5
            | first [exact SMF0 | exact SMF3x | exact SMF32] | first [exact SMF3x | exact SMF0 | exact SMF32]
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A; lia
            | lia
            | clear - A32; Z.div_mod_to_equations; lia
            | vm_compute; reflexivity
            | vm_compute; discriminate
            | lia
            | rewrite unsigned_lit by lia; reflexivity
            | exact FBY
            | exact DB5
            | exact SZd
            | clear - Z1'; lia
            | zlenS; clear - Z3 AH DLe32; lia
            | left; zlenS; clear - Z3 DLe32 ALO AL; lia
            | exact Rd
            | exact Rds
            | exact OB6
            | exact FRM5 ]. }
        cbv beta. intros [uR d7] sR RNG7 ms7 [FPLE7 NP7].
        destruct NP7 as (r0' & r1' & r2' & ra0 & ra1 & ra2 & ra3 & ra4 & ra5 & ra6 & ra7 & r3' & r4' & r5' & r6' & FR7 & fc7 & m7
                         & -> & FRM7 & ED7 & MC7 & PR57 & MU57 & WM57 & KP57).
        cbn [snd] in ED7, MC7 |- *. subst d7.
        match type of MC7 with context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l _] =>
          set (line8 := l) in * end.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true line8 d6)
          with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true line8 d6) in *.
        set (d7 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true line8 d6) in *.
        assert (LL8 : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength line8 <= 239)
          by (subst line8; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_rsiteA.rpt_line_length; vm_compute; discriminate).
        assert (MF7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 3 d d7).
        { subst d7. replace 3 with (2 + 1) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
            [exact MF06| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf; [exact (proj2 LL8)| exact PC6]| lia| lia]. }
        assert (DI7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d7)
          by (subst d7; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv; [exact (proj2 LL8)| exact OB6| exact DI6]).
        assert (FP7 : fpA F RNG7)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG5 RNG7 RNG7 _ sR m7 _
                      AOKs MC7 FPLE7 FP5).
        pose proof FP7 as (FSTK7 & FSTKS7 & FIMG7 & FIMGS7 & FFK7 & FV7 & FVS7 & FFR7 & FFRS7).
        assert (FPK7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG7)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK5| exact FPLE7]).
        (* ---- the frame facts at m7 (the report's window: V) ---- *)
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m5 m7 ES1 S1T47 NWs PR57 PSL5)
          as PSL7.
        pose proof (scrk_presF7 F (winVA F) m5 m7 AOK ES1 S1T47 NWs PR57 SK5) as SK7.
        destruct (band_presF7 F m5 m7 cf jb _ _ INF FSZ F8 FRB PR57 BA0e DLe BA1e SH0e SH20e SH1e)
          as (BA0g & DLg & BA1g & SH0g & SH20g & SH1g).
        assert (PRA7 : presFA AI F (winArmA F) m m7).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PRA5|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR57].
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
        assert (DB7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m7 (A3 + 16) (to_bytes dd)).
        { eapply bytes_at_transport; [exact DB5| exact MU57|]. unfold to_bytes; rewrite length_map. exact NWB. }
        assert (SCD7 : rw_cells psegs m7 AddrAU.d_sc_dict [C8 (wz (A3 + 16))]).
        { eapply rw_cells_transport; [exact SCD5| exact MU57| exact WM57|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          cbn [disjoint_from cells_size csize Nat.add]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, V_A, A_V_OFF in *.
          clear - FBK ZF1 AFK1 AFK2 AL AH ALO LOS SPAB AB47. repeat split; try exact I; Z.div_mod_to_equations; lia. }
        destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG7 d7 sR m7 _) MC7)
          as (LA7 & LBL7 & errv7 & MO7).
        pose proof MO7 as (_ & _ & _ & _ & SCR7 & HP7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & _).
        fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA7 LBL7) in HP7.
        pose proof SCR7 as (_ & _ & _ & _ & LA0''' & u1' & u2' & u3' & u4' & C1' & C2' & C3' & C4' & h1 & h2 & h3 & ELA7 & _ & _ & SCDz & _).
        assert (IN37 : In (u3', C3', 32784) LA7) by (rewrite ELA7; apply in_or_app; right; right; left; reflexivity).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA7 LBL7 m7 _ HP7
                      ltac:(apply in_or_app; right; apply in_or_app; left; exact IN37)) as (B3K7 & _ & B3T7).
        unfold ab3_addr, ab3_size in B3K7, B3T7. cbn [fst snd] in B3K7, B3T7.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B3K7.
        assert (EC3 : C3' = A3).
        { pose proof (rw_cells_C8_eq7 m7 _ _ _ SCDz SCD7) as E. apply (f_equal bv_unsigned) in E.
          rewrite !unsigned_lit in E by (clear - B3K7 B3T7 Z1' Z3 AH; lia). clear - E; lia. }
        subst C3'.
        (* ==== target_run+0x1354: keep's arguments ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_GI_RET_REPORT)
          by (unfold AU_GI_RET_REPORT; first [lia| vm_compute; reflexivity]).
        (*       the walk step and its 11 side goals in separate sentences (one sentence was 2.4 s u at load 86) *)
        eapply (au_s4 FR7 fc7 (ac_sp F) (V_A F) (ac_fr F) _ RNG7 m7 (zlength dd)
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE (A3 + 16)).
        1: zlenS; lia. 1: lia. 1: lia.
        1: first [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; lia].
        1: first [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE; lia]. 1: lia.
        1: exact MI7. 1: exact DLg. 1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR7| lia| lia].
        1: rewrite ESCD; exact SCD7. 1: rewrite ESCD; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG7| lia| lia].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        (* ==== keep(V, K_RAW, sc_dict, dlen) (A_ksiteS.keep_siteA_stmt, KEEP) ==== *)
        assert (PG7 : d_prog d7 = d_prog d) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_prog _ _ _ MF7).
        assert (PC7 : d_pc d7 <= d_fe d7) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF7).
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { (*       keep's call and its side goals in separate sentences (one sentence was 1.8 s u at load 81) *)
          eapply (KEEP F RNG7 d7 sR m7 _ LA7 LBL7 errv7 K_RAW dd (A3 + 16) (u3', A3, 32784) (ac_sp F) []).
          1: exact AOKs. 1: exact FP7. 1: exact MO7. 1: exact DI7. 1: rewrite PG7; exact PRG. 1: exact PC7. 1: exact ARS.
          1: apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.rw_cells_nilA; lia.
          1: cbn [cells_size]; lia.
          1: clear - A32; Z.div_mod_to_equations; lia.
          1: unfold ARM_STACK_A, KILL_STACK_A; lia.
          1: left; reflexivity.
          1: exact FBY.
          1: zlenS; lia.
          1: exact DB7.
          1: apply in_or_app; right; apply in_or_app; left; exact IN37.
          1: unfold ab3_addr; cbn [fst snd]; lia.
          1: unfold ab3_addr, ab3_size; cbn [fst snd]; zlenS; lia.
          1: vm_compute; reflexivity.
          1: exact FRM7. }
        cbv beta. intros [uK d8] sK RNG8 ms8 [FPLE8 KP8].
        destruct KP8 as (kra & k0 & k1' & k2' & ka0 & ka1 & ka2 & ka3 & ka4 & ka5 & ka6 & ka7 & k3' & k4' & k5' & k6' & FR8 & fc8 & m8 & c8
                         & -> & FRM8 & MC8 & FRAME8 & PR78 & DI8 & MF78 & WMB8).
        cbn [snd] in MC8, DI8, MF78 |- *.
        (* ---- the frame facts at m8 (keep's window: V) ---- *)
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m7 m8 ES1 S1T47 NWs PR78 PSL7)
          as PSL8.
        pose proof (scrk_presF7 F (winVA F) m7 m8 AOK ES1 S1T47 NWs PR78 SK7) as SK8.
        destruct (band_presF7 F m7 m8 cf jb _ _ INF FSZ F8 FRB PR78 BA0g DLg BA1g SH0g SH20g SH1g)
          as (BA0h & DLh & BA1h & SH0h & SH20h & SH1h).
        assert (PRA8 : presFA AI F (winArmA F) m m8).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PRA7|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR78].
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
        assert (MF8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 3 d d8).
        { replace 3 with (3 + 0) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact MF7| exact (mf_of_mfA7 _ _ _ MF78)| lia| lia]. }
        assert (AF8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d8).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact MF8|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
        assert (FP8 : fpA F RNG8)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG7 RNG8 RNG8 _ sK m8 _
                      AOKs MC8 FPLE8 FP7).
        pose proof FP8 as (FSTK8 & FSTKS8 & FIMG8 & FIMGS8 & FFK8 & FV8 & FVS8 & FFR8 & FFRS8).
        assert (FPK8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG8)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK7| exact FPLE8]).
        destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG8 d8 sK m8 c8) MC8)
          as (LA8 & LBL8 & errv8 & MO8).
        pose proof MO8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI8 & _).
        (* ==== ret (rc_okZ 0); target_run+0x1368: snez s4,s2 ; dlen poisoned again ; the tail ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU_GI_RET_KEEP)
          by (unfold AU_GI_RET_KEEP; first [lia| vm_compute; reflexivity]).
        eapply (au_s5 FR8 fc8 (ac_sp F) (ac_fr F) _ RNG8 m8 0 (Z_to_bv 8 4));
          [ lia | lia | lia | exact MI8 | exact SH20h
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS8| lia| lia] | ].
        intros m9 MU89 WM89 MI9 SH20i.
        destruct (band_step7 F RNG8 d8 sK c8 m8 m9 _ AOK ES1 S1T47 MC8 PSL8 SK8 MU89 WM89 BW4 MI9) as (MC9 & PSL9 & SK9 & PRA89).
        assert (BA0i : rw_cells psegs m9 (ac_fr F + 32) [CB 208 (firstn 208 jb)])
          by (eapply rw_cells_transport; [exact BA0h| exact MU89| exact WM89|]; cbn [disjoint_from cells_size csize Nat.add];
              clear - SEPB; lia).
        assert (BA1i : rw_cells psegs m9 (ac_fr F + 244) [CB 236 (skipn 4 (skipn 208 jb))])
          by (eapply rw_cells_transport; [exact BA1h| exact MU89| exact WM89|]; cbn [disjoint_from cells_size csize Nat.add];
              clear - SEPB; lia).
        assert (DLi : rw_cells psegs m9 (ac_fr F + 240) [C4 (wz (zlength dd))])
          by (eapply rw_cells_transport; [exact DLh| exact MU89| exact WM89|]; cbn [disjoint_from cells_size csize Nat.add];
              clear - SEPB; lia).
        assert (SH0i : rw_cells psegs m9 (shadow_of (ac_fr F) + 4) (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))
          by (eapply rw_cells_transport; [exact SH0h| exact MU89| exact WM89|];
              change (cells_size (firstn 26 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 26%nat;
              cbn [disjoint_from]; lia).
        assert (SH1i : rw_cells psegs m9 (shadow_of (ac_fr F) + 31) (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells))
          by (eapply rw_cells_transport; [exact SH1h| exact MU89| exact WM89|];
              change (cells_size (skipn 27 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 29%nat;
              cbn [disjoint_from]; lia).
        assert (PSC9 : pscratchA F m9).
        { destruct SK9 as (R1 & R2 & R3 & R4 & Z1s & W1s & Z2s & W2s & Z3s & W3s & Z4s & W4s).
          refine (conj R1 (conj R2 (conj R3 (conj R4 (conj _ (conj _ (conj Z1s (conj W1s (conj Z2s (conj W2s (conj Z3s (conj W3s
                    (conj Z4s W4s))))))))))))).
          - exists (firstn 208 jb ++ cbytes (C4 (wz (zlength dd))) ++ skipn 4 (skipn 208 jb)).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS.
            apply band_join7; [exact BA0i| apply rw_cells_C4_CB7; exact DLi| exact BA1i].
          - exact (shband_join7 m9 (shadow_of (ac_fr F)) (Z_to_bv 8 (-8)) bv8_m8_f8 SH0i SH20i SH1i). }
        assert (PRA9 : presFA AI F (winArmA F) m m9)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PRA8| exact PRA89]).
        eapply (au_clamp _ RNG8 FR8 fc8 m9 (if 0 =? 0 then 0 else 1)); [cbn; lia|]. intros x10'.
        replace (if 0 =? 0 then 0 else 1) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ 0) by reflexivity.
        change (wz AU_TAILG) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC).
        eapply (acct_exitA7s F RNG RNG8 d d8 m m9 sK _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ 0));
          [exact ES1| exact FPK8|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
        refine (conj AOK (conj ES1 (conj S1T (conj FP8 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC9 (conj PSL9 (conj PSC9
                  (conj PRA9 (conj DI8 (conj AF8 FRM8))))))))))))))); rewrite ?rc_okZ_cases7; cbn [Z.eqb]; lia.
  Qed.
End Arm17A.

(* ===================================================================== *)
(** ** THE ROW (RA-1 edition 2): AU_A17_stmt at the instance LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA
       ZtRepA.tfpA / LibRepA.hpA. getdict17_A_r2 above stays at the free srep_* / hp; here every Section hypothesis is the
       same text at the instance, and the B form comes by ArmBudA.arm_stmtAxB_of0 (         's AU_A06_proof form) *)
(* ===================================================================== *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section Arm17AI.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  Hypothesis Z17 : zstepD 17%N = ZArmsGen.op_inf_getdict (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACI_FILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACI_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  (* (no LR_SER_NOWIN13 on inflate) *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  Hypothesis want_inf_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_inf_siteA_r2.want_inf_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  Hypothesis inflateGetDictionary_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateGetDictionary_siteA_r2.inflateGetDictionary_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis report_siteGP_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.report_siteGP_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis KEEP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.keep_siteA_stmt RESV LIBA HPA AI glob_shzA.
  Hypothesis ACCT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt LIBA HPA AI glob_shzA.
  Hypothesis BK17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 17%N.
  Hypothesis BKK17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 17%N.

  Theorem AU_A17_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A17.AU_A17_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
                           AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A17.AU_A17_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK17| exact BKK17|].
    eapply getdict17_A_r2; eassumption.
  Qed.
End Arm17AI.
