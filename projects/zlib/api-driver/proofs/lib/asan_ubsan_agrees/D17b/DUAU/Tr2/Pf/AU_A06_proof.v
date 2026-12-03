(*                      (row AU_A06,              ): THE AU_A06 ROW PROOF, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A06_proof (                    arm rows live in Pf/; plan approved).
   Top theorem AU_A06_proof : D17b.DUAU.Tr2.Seg.AU_A06.AU_A06_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA
   exit_kitA (RA-1 edition 2, at LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA and LibRepA.hpA), in
   Section Arm6AI, lifted by ArmBudA.arm_stmtAxB_of at PS := D17b.DslSpec.BudKeepC.PSd from setdict6_A_r2 (arm_stmtA 6 at the
   free srep_* and hp, Section Arm6A).
   EDITION 2 (SUPERSEDES         ;                   , the     's        scan, one form with DUA's lead-approved fix): edition 1's
   BKK6 at PS := (fun _ => True) is the STRONGEST blk keep and has no AU instance (the only one, DslSpec/BlkConcA.blk_keep_setdictA,
   is at BudKeepC.PSd). So BK6 / BKK6 are at PSd, the NEW Section hypothesis MPSd is arm_stmtAxB_of's first premise at PS := PSd
   word for word (the AU rows lift in-row, so MPSd is a hypothesis), and the lift is arm_stmtAxB_of PSd 6 MPSd AX BK6 BKK6 in place
   of arm_stmtAxB_of0. The unused BK6 / BKK6 at True of Section Arm6A are removed (they never reached setdict6_A_r2's type).
   Nothing else changes; the walk and setdict6_A_r2's proof are untouched.
   ARM 6 (OP_DEF_SETDICT) of the r2 ASan+UBSan target_run; symbol plus offset only.
   One self-contained file, in the form of          's placed                 (arm 16, the inflate twin), credit           
   (1) my walk a6_s0 .. a6_s4 (src/au/AU_A06_walk.v, rebuilt over             ), FIRST and under its own import list;
   (2) image-free helpers,     copies, each with its source in its comment;
   (3) the arm top, under the top's own import list: my AU sites want_def_siteA_r2 (ed.3 stmt3, hn = 0), stage_siteAo_r2
       (i = 2, K_RAW), deflateSetDictionary_siteA_r2 (its post carries the adler facts a6_s3 reads: UBSan's alignment check
       and ASan's shadow check of strm->adler), note_siteA_r2, and acct_post_r2.acct_post_generic_r2A_stmt (the accounting
       tail at target_run+0x35f0); the route of 11-15       Both DUA/Sp/A6_setdictA.v setdict6_A (read through the replay
       filter), with the r2 inlined arm in place of 11-15's dsl_step frame.
   Section hypotheses of Arm6AI, all at the instance: Z6 (the op's model equation), LR_FRAMEc, LR_VM, GS_FRAME, ACI_FILE,
   ACI_BUF (acct_post_r2's laws), the five sites, MPSd, BK6 and BKK6 at PSd (   ; edition 2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A6_ENTRY : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1acc)).      (** = A_ARM_ENTRY 6 *)
Definition A6_RET_WD : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1ad8)).     (** ra of [jal want_def] *)
Definition A6_RET_STAGE : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1b08)).  (** ra of [jal stage_bytes] *)
Definition A6_RET_SD : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1b20)).     (** ra of [jal deflateSetDictionary] *)
Definition A6_RET_NOTE : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1b68)).   (** ra of [jal dsl_note] *)
Definition A6_TAIL : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x35f0)).       (** the accounting tail, class in s4 *)
Definition A_FMT_def_setdictA : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__47.   (** auipc +0x1b50 - 812 *)

Lemma A_FMT_def_setdictA_at : A_FMT_def_setdictA = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.p_target_run__1b50 - 812.
Proof. vm_compute. reflexivity. Qed.

Section Seg.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (SP S1 vA : Z).

  (** [a6_s0] +0x1acc: a0 = V ; a1 = NULL ; jal want_def *)
  Lemma a6_s0 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz A6_RET_WD) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A6_ENTRY) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A6_ENTRY, A6_RET_WD in *.
    (* mv a0,s10 ; li a1,0 ; jal want_def *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a6_s1] back from want_def (a0 = s): s4 = 2 ; s == NULL -> the tail | s2 = s ; a1 = sc_dict (through the slot
      s1 + 416) ; sc_dict == NULL -> the tail | stage_bytes(V, sc_dict, 32768, K_RAW) *)
  Lemma a6_s1 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv D : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 <= D < 2^64 -> 0 <= S1 -> S1 + 536 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 416) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz D)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 416) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict 8 ->
    (pv = 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz 2) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A6_TAIL) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    (pv <> 0 -> D = 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE) (wz D) x12 x13 x14 x15 x16 x17
                                 (wz pv) x19 (wz 2) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A6_TAIL) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    (pv <> 0 -> D <> 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz A6_RET_STAGE) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz D) (wz 32768) (wz 1)
                                 x14 x15 x16 x17 (wz pv) x19 (wz 2) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_stage_bytes) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz A6_RET_WD)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros PVR DR S10 S1H CSC CD RSC RD K0 KD KS.
    unfold A6_RET_WD, A6_TAIL, A6_RET_STAGE in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    (* li s4,2 ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_f B0. try clear B0. (* j +0x35f0 *) zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
      (* mv s2,a0 ; ld a0,416(s1) ; ld a1,1240(a0) ; bnez a1 *)
      zstep. zstep. zstep. zstep.
      destruct (Z.eq_dec D 0) as [D0|D1].
      + subst D. brF_f B1. try clear B1. (* j +0x35f0 *) zstep. exact (KD P1 eq_refl).
      + brF_t B1. try clear B1.
        (* lui a2,0x8 ; li a3,1 ; mv a0,s10 ; jal stage_bytes *)
        zstep. zstep. zstep. zstep. exact (KS P1 D1).
  Qed.

  (** [a6_s2] back from stage_bytes (a0 = n): a1 = sc_dict ; s3 = n ; a2 = (int) n ; a0 = s ; jal deflateSetDictionary *)
  Lemma a6_s2 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv D n : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 <= D < 2^64 -> 0 <= n <= 32768 -> 0 <= S1 -> S1 + 536 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 416) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz D)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 416) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz A6_RET_SD) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz D) (wz n) x13 x14 x15 x16 x17
                              (wz pv) (wz n) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz n) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz A6_RET_STAGE)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros PVR DR NR S10 S1H CSC CD RSC RD K.
    unfold A6_RET_STAGE, A6_RET_SD in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    (* ld a1,416(s1) ; ld a1,1240(a1) ; mv s3,a0 ; sext.w a2,a0 *)
    zstep. zstep. zstep. zstep.
    first [ replace (bv_swrap 32 (n + 0)) with n
              by (rewrite Z.add_0_r; symmetry; apply bv_swrap_small; change (bv_half_modulus 32) with (2^31)%Z; lia)
          | replace (bv_swrap 32 n) with n
              by (symmetry; apply bv_swrap_small; change (bv_half_modulus 32) with (2^31)%Z; lia)
          | rewrite (swrap32_id n) by lia
          | idtac ].
    (* mv a0,s2 ; jal deflateSetDictionary *)
    zstep. zstep. exact K.
  Qed.

  (** [a6_s3] back from deflateSetDictionary (a0 = rc): and a1,s2,7 ; beqz (UBSan: s 8-aligned, not taken) ; s4 = rc ;
      the shadow check of strm->adler (shadow byte 0: not taken) ; a4 = s->adler ; dsl_note(V, fmt, n, rc, adler) *)
  Lemma a6_s3 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv n ad : Z) (rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < pv -> pv + 112 <= 2 ^ 47 -> pv mod 8 = 0 -> 0 <= S1 -> S1 + 536 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 392) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz SHB)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ad)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m (Z.shiftr (pv + 96) 3 + SHB) [Z_to_bv 8 0] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 392) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (pv + 96) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr (pv + 96) 3 + SHB) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz A6_RET_NOTE) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_def_setdictA) (wz n) rcw
                              (wz ad) x15 x16 x17 (wz pv) (wz n) rcw x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_note) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              (wz pv) (wz n) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz A6_RET_SD)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros PV0 PVH PV8 S10 S1H CSH CAD SH1 RSH R1 RS1 K.
    unfold A6_RET_SD, A6_RET_NOTE, A_FMT_def_setdictA in *.
    pose proof (Z.shiftr_nonneg (pv + 96) 3) as Q0.
    assert (Q1 : 8 * Z.shiftr (pv + 96) 3 <= pv + 96).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. apply Z.mul_div_le. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read psegs m (Z.shiftr (pv + 96) 3 + SHB) [Z_to_bv 8 0] 0 (Z_to_bv 8 0)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (Z.shiftr (pv + 96) 3 + SHB)) SH1 eq_refl ltac:(lia)
                  ltac:(rewrite Z.add_0_r; reflexivity)) as RD.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    (* and a1,s2,7 ; beqz a1 (UBSan: not taken) *)
    zstep. zstep. rewrite (land7_mod8 pv) by lia.
    first [ (brF_t U1; try clear U1) | (zstep; brF_t U1; try clear U1) ].
    (* mv s4,a0 ; add a0,s2,96 ; srl a1,a0,3 ; ld a2,392(s1) ; add a1,a1,a2 ; lbu a1,0(a1) ; beqz a1 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    first [ (brF_t B1; try clear B1)
          | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF ?s ?r ?q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
              change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF s r q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS R Fr a x y z w)) end
          | idtac ].
    (* ld a4,0(a0) ; auipc a0 ; add a1,a0,-812 ; mv a0,s10 ; mv a2,s3 ; mv a3,s4 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [snez] of a 32-bit rc in s4 (11-15 A7_segA.snez_int_nzA's case split, both forms the stepper leaves) *)
  Lemma a6_snez_mod64 : forall r, -2^31 <= r < 2^31 ->
    Z.b2z (0 <? r mod 18446744073709551616) = (if r =? 0 then 0 else 1).
  Proof.
    intros r RC. destruct (Z.eqb_spec r 0) as [->|NE]; [reflexivity|].
    change 18446744073709551616 with (2 ^ 64).
    assert (0 < r mod 2 ^ 64).
    { destruct (Z.lt_ge_cases r 0).
      - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    destruct (Z.ltb_spec 0 (r mod 2 ^ 64)); [reflexivity| lia].
  Qed.
  Lemma a6_snez_land64 : forall r, -2^31 <= r < 2^31 ->
    Z.b2z (0 <? Z.land r 18446744073709551615) = (if r =? 0 then 0 else 1).
  Proof.
    intros r RC. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    change (2 ^ 64) with 18446744073709551616. apply a6_snez_mod64. exact RC.
  Qed.

  (** [a6_s4] back from the note: snez s4,s4 ; j +0x20dc ; ld s5,368(s1) (F + 160) ; li s8,1 ; j +0x35f0 *)
  Lemma a6_s4 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (r FR : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> 0 <= S1 -> S1 + 536 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 368) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (FR + 160))] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 368) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz (if r =? 0 then 0 else 1)) (wz (FR + 160)) x22 x23 (wz 1) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A6_TAIL) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz r) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz A6_RET_NOTE)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros RR S10 S1H CS5 RS5 K. unfold A6_RET_NOTE, A6_TAIL in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    (* snez s4,s4 ; j +0x20dc ; ld s5,368(s1) ; li s8,1 ; j +0x35f0 *)
    zstep. zstep. zstep. zstep. zstep.
    first [ rewrite (a6_snez_mod64 r RR) | rewrite (a6_snez_land64 r RR) | idtac ]. exact K.
  Qed.
End Seg.

(* ====== the arm top, under its own import list (the walk above keeps the walk list) ====== *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
(* EDITION 2: PSd's home, used fully qualified only; Required early so that the later Requires keep their short names *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS AKitDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A06.   (* the row statement, RA-1 ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A6_line.   (* image free: the note line's renders *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2 stage_siteAo_r2 deflateSetDictionary_siteA_r2
  note_siteA_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA A_zallocA AFpZoneA ArmKit25A ArmKitM1A ArmKitM2A A_ksiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF.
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
(** ** the note's line (    copies, each with its            published UBSan row U_A06_proof          l.261-310, there from
       11-15 D17b/DU/Sp/U_fr_note.v:98-111, D17b/DP/Sp/P_dpushO.v:117-133, D17b/DP/Sp/A6PO.v:199-213) *)
(* ===================================================================== *)
Lemma udigits_aux_length6 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length6 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length6 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length6 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length6 (- v)). pose proof (udecZ_length6 v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hexdigits_aux_length6 : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|]. etransitivity; [apply IH|]. cbn. lia. Qed.
Lemma bytes_ok_hexdigits_aux6 : forall f v acc, KitFacts.bytes_ok acc -> KitFacts.bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma hexw_length6 : forall w v, (w <= 20)%nat -> (w <= length (DslZlib.hexw w v) <= 20)%nat.
Proof.
  intros w v Hw. unfold DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_length6 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Lemma bytes_ok_hexw6 : forall w v, KitFacts.bytes_ok (DslZlib.hexw w v).
Proof.
  intros w v. unfold DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_aux6; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
Qed.

(** dsl.c "def_setdict n=%lu rc=%d adler=%08lx\n" (ZArmsGen.op_def_setdict's note) *)
Definition sdict_line6 (n rcx adler : Z) : list Z :=
  DslBytes.s "def_setdict n="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ rcx ++ DslBytes.s " adler="%string
  ++ DslZlib.hex8 adler ++ DslZlib.nl.
Lemma sdict_line6_len : forall n rcx adler, 1 <= zlength (sdict_line6 n rcx adler) <= 239.
Proof.
  intros n rcx adler. unfold sdict_line6, zlength, DslZlib.nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (udecZ_length6 n) as L1. pose proof (sdecZ_length6 rcx) as L2. pose proof (hexw_length6 8 adler ltac:(lia)) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ n). generalize dependent (sdecZ rcx). generalize dependent (DslZlib.hexw 8 adler). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.
Lemma sdict_line6_bytes : forall n rcx adler, Forall (fun ch => 0 <= ch < 256) (sdict_line6 n rcx adler).
Proof.
  intros. unfold sdict_line6, DslZlib.nl, DslZlib.hex8.
  repeat first [apply bytes_ok_hexw6| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** (11-15 D17b/DP/Sp/A6PO.v:163; my U_A06_proof's mod64_mod32_sO) *)
Lemma mod64_mod32_6 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** the entry: op-table word 6 *)
Lemma A6_ENTRY_arm : A6_ENTRY = A_ARM_ENTRY 6.
Proof. vm_compute. reflexivity. Qed.

(** a site's stack room from the arm's (MemInvAo's ARM_STACK_A window) (         's AU_A16_proof stk_room_subA,    ) *)
Lemma stk_room_sub6 {rc : runConstT} : forall (m : word -> option byte) sp STK STK', 0 < STK' <= STK -> STK <= sp -> sp <= 2^60 ->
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

(** slot run 4 (s1 + 368, ASpFrame.slotsA_run4) word by word: [ta_dlen223 (= F + 160); ta_line; ta_fmt3; ta_shoff (= SHB);
    ta_varena; ta_scw; ta_scd (= A_SCD_BASE); ..] (slots_ctxA) *)
Lemma run4_slot6 {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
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

(** V lies in the arm's fake frame, below ATOP (         's Vtop_A,    ) *)
Lemma Vtop_6 {rc : runConstT} : forall F, actx_okA F -> V_A F + A_V_SIZE <= ATOP.
Proof.
  intros F AOK. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & (cf & INF & VSZ) & _).
  pose proof (FKA _ INF) as BK.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
  pose proof (@ATOP_lo rc) as AL. unfold V_A in *. lia.
Qed.

(** the sites' meter (A_ksiteS.mfA) is ArmKit25A's mf, field by field (         's mf_of_mfA,    ) *)
Lemma mf_of_mfA6 : forall k (d d' : DS),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf k d d'.
Proof. intros k d d' []. constructor; assumption. Qed.

(** ZArmsD's return code of a library call, as target_run+0x1b68's snez computes it *)
Lemma rc_okZ_cases6 : forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ r = if r =? 0 then 0 else 1.
Proof. intros r. reflexivity. Qed.

(* ===================================================================== *)
(** ** ARM 6, the fragment (                   /         srep_* / hp free, LIB := librepA over them)  *)
(* ===================================================================== *)
Section Arm6A.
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
  (** the arm family's equation (11-15 A6_setdictA l.118) *)
  Hypothesis Z6 : zstepD 6%N = ZArmsGen.op_def_setdict (amallocD RESV) afreeD psa_so set_so_psa.
  (** the laws the accounting tail takes (acct_post_r2) *)
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIB.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIB.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACI_FILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACI_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  (** the sites (AU, at LIB / hp); want_def at ed.3's stmt3 (                  ) *)
  Hypothesis want_def_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3 RESV LIB hp AI glob_shzA.
  Hypothesis stage_siteAo_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt LIB hp AI glob_shzA.
  Hypothesis deflateSetDictionary_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateSetDictionary_siteA_r2.deflateSetDictionary_siteA_r2_stmt LIB hp AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hp AI glob_shzA.
  Hypothesis ACCT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt LIB hp AI glob_shzA.
  (* EDITION 2 (                  ): edition 1's unused BK6 / BKK6 at (fun _ => True) are removed from this Section; they never
     reached setdict6_A_r2's type (round a82's Check @), and the B form's keeps are Arm6AI's, at BudKeepC.PSd *)

  (** an exit through the accounting tail target_run+0x35f0 (s4 = rcv, s6 = 6): the arm's post, by ACCT (         's
      acct_exitA16 at 6) *)
  Lemma acct_exitA6 : forall F RNG RNG4 (d d4 : DS) m m4 s4 c4 rcv
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) FR fc,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA LIB hp AI glob_shzA F RNG4 6%N d d4 m m4 s4 c4 rcv fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG4
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 6) rcv d4) s4
                    (fun r s' RNG' ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                       /\ arm_postA LIB hp AI glob_shzA F 6%N d m (wz (ac_gp F)) (wz RATP_A) s0 r s' RNG' ms'') ms')
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcv) (wz (Z.of_N 6)) s9 t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC) fc None m4 (seg_rom psegs)).
  Proof.
    intros until fc. intros FPK PRE.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono;
      [exact (ACCT LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG4 6%N d d4 m m4 s4 c4 rcv
                ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc PRE)|].
    intros ms' G. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_goalA in G.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run RNG4 _
             (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 6) rcv d0)));
      [intros s0'; reflexivity|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. split; [exact FPK| exact G].
  Qed.

  Theorem setdict6_A_r2 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 6%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK ES1 S1T FP [c MC] PSL PSC DI ROOM ARS NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3_to_stmt
                  RESV LIB hp AI glob_shzA want_def_siteA_r2) as WDS.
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
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 6%N d)
      with (zstepD 6%N d).
    rewrite Z6. unfold ZArmsGen.op_def_setdict.
    change (ZArmsGen.want_def (amallocD RESV) afreeD psa_so set_so_psa)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_defA RESV).
    unfold arm_regsA. rewrite <- A6_ENTRY_arm.
    (* ==== target_run+0x1acc: want_def(V, NULL) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (a6_s0 FR fc (ac_sp F) (ac_s1 F) (V_A F) _ RNG m). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    destruct (stk_room_sub6 m (ac_sp F) ARM_STACK_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.WD_STACK_A
                ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.WD_STACK_A, KILL_STACK_A in *; lia)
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
    (* (my walk pieces take ret_pc (wz <ra>) and rewrite ret_pc_even themselves) *)
    (* ==== t <- tget ==== *)
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 _ (fun d0 => (d_t d0, d0)));
      [intros s0'; reflexivity|].
    cbn [fst snd].
    (* ---- re-open at m2; the frame facts from want_def's presFA ---- *)
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG2 d2 st2 m2 c2) MC2)
      as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & SPC2 & MI2
                       & STK2 & AUX2 & RT2 & SZS2 & SW2 & SZV2 & GS2 & VH2 & PEN2).
    pose proof (Vtop_6 F AOK) as VT.
    assert (S1T47 : ac_s1 F + 536 <= 2^47) by lia.
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a)
      by (intros a Ha HV; unfold winVA in HV; unfold ARM_STACK_A in LOS; lia).
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a)
      by (intros a Ha HV; unfold winVA, V_A, A_V_OFF in HV; lia).
    assert (PR02 : presFA AI F (winVA F) m m2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR2].
      intros x [X|[X _]]; [exact X| exfalso; exact (X eq_refl)]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m m2 ES1 S1T47 NWs PR02 PSL)
      as PSL2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pscratchA_presFA AI F (winVA F) m m2 AOK ES1 S1T47 NWs NWf
                  PR02 PSC) as PSC2.
    assert (PRA2 : presFA AI F (winArmA F) m m2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR02].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
    assert (FP2 : fpA F RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG2 RNG _ _ m AOKs HP FPLE2 FP).
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & FFK2 & FV2 & FVS2 & FFR2 & FFRS2).
    assert (AF2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact (mf_of_mfA6 _ _ _ MF2)|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
    (* ---- the statics: sc_dict's base slot and cell (scratch_okA's third conjunct: zt_dict_ok) ---- *)
    pose proof (run4_slot6 F m2 PSL2) as (_ & _ & SD416).
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                        & C1 & C2 & C3 & C4 & B1 & B2 & B3).
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA2 LBL2 m2 _ HP2 IN3L) as (Z1 & Z2 & Z3).
    unfold ab3_addr, ab3_size in Z1, Z2, Z3. cbn [fst snd] in Z1, Z2, Z3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Z1.
    assert (Z1' : AddrAU.img_hi <= A3) by lia. clear Z1.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    (* ==== target_run+0x1ad8: s4 := 2 ; the NULL tests ; stage_bytes(V, sc_dict, 32768, K_RAW) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (a6_s1 FR2 fc2 (ac_sp F) (ac_s1 F) (V_A F) _ RNG2 m2 pv (A3 + 16));
      [ exact PVR | lia | lia | lia | exact SD416 | exact C3
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG2| lia| lia]
      | | | ].
    - (* ===== want_def gave NULL: the accounting tail with rc 2 ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbn [fst snd]. cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      change DSL_SKIP with 2.
      change (wz A6_TAIL) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC).
      eapply (acct_exitA6 F RNG RNG2 d d2 m m2 st2 c2 2); [exact FPLE2|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
      refine (conj AOK (conj ES1 (conj S1T (conj FP2 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC2 (conj PSL2 (conj PSC2
                (conj PRA2 (conj DI2 (conj AF2 FRM2))))))))))))))); lia.
    - (* sc_dict = NULL: impossible (it points into the arena, above the image) *)
      intros _ SZ. exfalso. lia.
    - (* ===== the stream at pv: stage, deflateSetDictionary (+ hstore), the note ===== *)
      intros PNZ _.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite T3. cbn [negb].
      pose proof ROOM0 as (RM1 & RM2 & RM3).
      (* ==== d <- stage SC_DICT K_RAW (sp = ac_sp F) ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (stage_siteAo_r2 F RNG2 d2 st2 m2 c2 LA2 LBL2 errv2 2%nat (A3 + 16) K_RAW (ac_sp F));
          [ exact AOKs | exact FP2 | exact MO2 | exact DI2
          | rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfa_prog _ _ _ MF2); exact PRG
          | lia | exact C3 | lia | left; reflexivity
          | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A; lia | lia
          | clear - A32; Z.div_mod_to_equations; lia
          | vm_compute; reflexivity | exact FRM2 ]. }
      cbv beta. intros [inb d3] st3 RNG3 ms3 (FPLE3 & ES3 & PO3). subst st3.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_postAo in PO3. cbv beta iota in PO3.
      destruct PO3 as (y0 & y1 & y2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & FR3 & fc3 & m3 & c3 & -> & FRM3 & MO3
                       & EH3 & EA3 & DK3 & MF23 & DI3 & ILEN & IBY & DICTB3 & PR23 & MU3 & WM3).
      cbn [fst snd].
      pose proof DK3 as (KP3 & KC3 & KF3 & KH3 & KT3 & KA3 & KB3 & KS3 & KN3 & KO3 & KW3 & KD3 & KTe3 & KL3 & KB3').
      change (Z.of_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.scr_capA 2)) with 32768 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      assert (NR : 0 <= zlength inb <= 32768) by (pose proof (ZIface.zlength_nonneg inb); zlenS; lia).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ FPLE3) as FPK23.
      assert (FP3 : fpA F RNG3)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG2 RNG3 RNG2 _ _ m2 AOKs HP2 FPK23 FP2).
      pose proof FP3 as (FSTK3 & FSTKS3 & FIMG3 & FIMGS3 & FFK3 & FV3 & FVS3 & FFR3 & FFRS3).
      pose proof MO3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & SPC3 & MI3
                         & STK3 & AUX3 & RT3 & SZS3 & SW3 & SZV3 & GS3 & VH3 & PEN3).
      pose proof (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG3 d3 st2 m3 c3)
                    (ex_intro _ LA2 (ex_intro _ LBL2 (ex_intro _ errv2 MO3)))) as MC3.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m2 m3 ES1 S1T47 NWs PR23 PSL2)
        as PSL3.
      pose proof (run4_slot6 F m3 PSL3) as (_ & _ & SD416').
      assert (C3m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 AddrAU.d_sc_dict [C8 (wz (A3 + 16))]).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact C3| exact MU3| exact WM3|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A.
        cbn [cells_size csize Nat.add OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from]. unfold V_A, A_V_OFF in *. lia. }
      (* ==== target_run+0x1b08: a1 := sc_dict ; s3 := n ; deflateSetDictionary(s, sc_dict, (int) n) ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (a6_s2 FR3 fc3 (ac_sp F) (ac_s1 F) (V_A F) _ RNG3 m3 pv (A3 + 16) (zlength inb));
        [ lia | lia | exact NR | lia | lia | exact SD416' | exact C3m
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG3| lia| lia] | ].
      (* ==== deflateSetDictionary: my AU site (evtF; the model's call is PURE), then the model's hstore ==== *)
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) inb) as [dsr zr] eqn:ER.
      assert (PWS3' : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWS2).
      destruct (stk_room_sub6 m3 (ac_sp F) ARM_STACK_A
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateSetDictionary_siteA_r2.SD_STACK_A
                  ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateSetDictionary_siteA_r2.SD_STACK_A; lia)
                  ltac:(unfold ARM_STACK_A; lia) ltac:(lia) SZS3 SW3) as (SZSD & SWSD).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
      { rewrite <- PWS3'.
        eapply (deflateSetDictionary_siteA_r2 F RNG3 d3 st2 m3 c3 slot hnv z ds (A3 + 16) inb);
          [ exact AOKs | exact FP3 | exact MC3 | exact DI3 | exact SLT | rewrite KH3; exact NTH2 | exact C3m
          | first [exact DICTB3 | exact IBY] | first [exact IBY | exact DICTB3] | first [exact ILEN | zlenS; lia]
          | exact SZSD | exact SWSD | vm_compute; reflexivity | exact FRM3 ]. }
      intros ms4 PO4. rewrite ER in PO4. cbv beta iota in PO4.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateSetDictionary_siteA_r2.dsetdict_postA_r2 in PO4. cbv zeta in PO4.
      rewrite PWS3' in PO4.
      destruct PO4 as (u0 & u1 & u2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & u3 & u4 & u5 & u6 & FR4 & fc4 & m4 & -> & FRM4 & RCR
                       & MC4 & PR34 & PV0' & PVH & PV8 & CAD4 & ADR & SAD4 & RQ96 & RQS96).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m3 m4 ES1 S1T47 NWs PR34 PSL3)
        as PSL4.
      pose proof (run4_slot6 F m4 PSL4) as (_ & SH392 & _).
      (* ==== target_run+0x1b20: UBSan's alignment check of s and ASan's shadow check of strm->adler (both not taken), the
              note's arguments ==== *)
      eapply (a6_s3 FR4 fc4 (ac_sp F) (ac_s1 F) (V_A F) _ RNG3 m4 pv (zlength inb) (zs_adler (zr_strm zr)) (wz (zr_rc zr)));
        [ lia | lia | exact PV8 | lia | lia | exact SH392 | exact CAD4 | exact SAD4
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| lia| lia]
        | exact RQ96 | exact RQS96 | ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      (* ==== hstore slot K_DEF (zr_strm zr, dsr) hn: my site's MemInvAc is at that state ==== *)
      unfold ZArmsGen.hstore. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_modify_bind. cbv beta.
      set (d5 := sd_h d3 _) in *.
      assert (MF02 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 6 d d3).
      { replace 6 with (6 + 0) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
          [exact (mf_of_mfA6 _ _ _ MF2)| exact (mf_of_mfA6 _ _ _ MF23)| lia| lia]. }
      assert (DI5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d5).
      { subst d5. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_dinv;
          [exact DI3| reflexivity| unfold K_DEF; lia| exact HNR]. }
      assert (MF05 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 6 d d5).
      { replace 6 with (6 + 0) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
          [exact MF02| subst d5; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_mf0; exact MF02| lia| lia]. }
      assert (PC5 : d_pc d5 <= d_fe d5) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF05).
      assert (OB5 : d_out_bytes d5 + 239 < 2^63).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF05).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3.
        lia. }
      (* ==== dsl_note(V, "def_setdict n=%lu rc=%d adler=%08lx\n", n, rc, adler) (         's AU note site) ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (note_siteA_r2 F RNG3 d5 st2 m4 c3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_setdict_n _
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (zlength inb);
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr);
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (zs_adler (zr_strm zr))]
                  A_FMT_def_setdictA (ac_sp F) []);
          [ exact AOKs | exact FP3 | exact MC4
          | first [exact SMF0 | exact SMF3x | exact SMF32] | first [exact SMF3x | exact SMF0 | exact SMF32]
          | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
          | clear - A32; Z.div_mod_to_equations; lia
          | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA app];
            rewrite !Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32_6;
            split; [split; [zlenS; lia| apply Z.mod_small; try change (bv_modulus 64) with (2^64); zlenS; lia]|];
            split; [split; [exact RCR| reflexivity]|];
            split; [split; [exact ADR| apply Z.mod_small; try change (bv_modulus 64) with (2^64); lia]| exact I]
          | unfold DslZlib.nl; apply A6_line.zline_def_setdict; [zlenS; lia| exact RCR| exact ADR]
          | vm_compute; reflexivity
          | exact (sdict_line6_len (zlength inb) (zr_rc zr) (zs_adler (zr_strm zr)))
          | exact (sdict_line6_bytes (zlength inb) (zr_rc zr) (zs_adler (zr_strm zr)))
          | lia | exact FRM4 ]. }
      cbv beta. intros [[] d5n] st5 RNG5 ms5 (FPLE5 & PO5).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO5.
      destruct PO5 as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & FR5 & fc5 & m5 & -> & FRM5
                       & Ed5 & MC5 & PR45 & MU5 & WM5 & KP5).
      cbn [snd] in Ed5. subst d5n. cbn [fst snd]. cbv beta.
      match type of MC5 with context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l _] =>
        set (l1 := l) in * end.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l1 d5)
        with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d5) in *.
      set (d6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d5) in *.
      assert (LL1 : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l1 <= 239)
        by (subst l1; exact (sdict_line6_len (zlength inb) (zr_rc zr) (zs_adler (zr_strm zr)))).
      assert (DI6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d6)
        by (subst d6; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv; [lia| lia| exact DI5]).
      assert (MF06 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 7 d d6).
      { subst d6. replace 7 with (6 + 1) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
          [exact MF05| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf; [lia| exact PC5]| lia| lia]. }
      assert (AF6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d6).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact MF06|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
      assert (FP5 : fpA F RNG5)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG3 RNG5 RNG5 _ st5 m5 _
                    AOKs MC5 FPLE5 FP3).
      pose proof FP5 as (FSTK5 & FSTKS5 & FIMG5 & FIMGS5 & FFK5 & FV5 & FVS5 & FFR5 & FFRS5).
      assert (FPK5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG5).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE2|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK23| exact FPLE5]. }
      (* ---- the window: V alone, from m to m5; the slots and the scratch statics kept ---- *)
      assert (PR05 : presFA AI F (winVA F) m m5).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR02|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR23|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR34| exact PR45]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winVA F) m m5 ES1 S1T47 NWs PR05 PSL)
        as PSL5.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pscratchA_presFA AI F (winVA F) m m5 AOK ES1 S1T47 NWs NWf
                    PR05 PSC) as PSC5.
      assert (PRA5 : presFA AI F (winArmA F) m m5).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR05].
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F). }
      pose proof (run4_slot6 F m5 PSL5) as (S368 & _ & _).
      assert (RCB : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ (zr_rc zr) <= 2)
        by (rewrite rc_okZ_cases6; destruct (zr_rc zr =? 0); lia).
      (* ==== ret (rc_okZ rc); target_run+0x1b68: snez s4,s4 ; +0x20dc: s5 := F + 160 ; s8 := 1 ; the accounting tail ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      eapply (a6_s4 FR5 fc5 (ac_sp F) (ac_s1 F) (V_A F) _ RNG5 m5 (zr_rc zr) (ac_fr F));
        [ exact RCR | lia | lia | exact S368 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK5| lia| lia] | ].
      replace (if zr_rc zr =? 0 then 0 else 1) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ (zr_rc zr))
        by (symmetry; apply rc_okZ_cases6).
      change (wz A6_TAIL) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_GENERIC).
      eapply (acct_exitA6 F RNG RNG5 d d6 m m5 st5 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ (zr_rc zr)));
        [exact FPK5|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
      refine (conj AOK (conj ES1 (conj S1T (conj FP5 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC5 (conj PSL5 (conj PSC5
                (conj PRA5 (conj DI6 (conj AF6 FRM5))))))))))))))); first [exact RCB| lia].
  Qed.
End Arm6A.

(* ===================================================================== *)
(** ** THE ROW (RA-1 edition 2): AU_A06_stmt at the instance LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA
       ZtRepA.tfpA / LibRepA.hpA. setdict6_A_r2 above stays at the free srep_* / hp; here every Section hypothesis is the
       same text at the instance, and the B form comes by ArmBudA.arm_stmtAxB_of at PS := BudKeepC.PSd with MPSd (EDITION 2;
       edition 1 used arm_stmtAxB_of0 at True,          's AU_A16_proof form) *)
(* ===================================================================== *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section Arm6AI.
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
  Hypothesis Z6 : zstepD 6%N = ZArmsGen.op_def_setdict (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACI_FILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACI_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  Hypothesis want_def_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  Hypothesis stage_siteAo_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis deflateSetDictionary_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateSetDictionary_siteA_r2.deflateSetDictionary_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis ACCT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_generic_r2A_stmt LIBA HPA AI glob_shzA.
  (* EDITION 2 (                  ): the keeps at BudKeepC.PSd, the PS of the only AU blk keep instance for arm 6
     (DslSpec/BlkConcA.blk_keep_setdictA), and MPSd, arm_stmtAxB_of's first premise at PS := PSd word for word *)
  Hypothesis MPSd : forall F RNG d s m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvA LIBA HPA AI glob_shzA F RNG d s m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd d.
  Hypothesis BK6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 6%N.
  Hypothesis BKK6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 6%N.

  Theorem AU_A06_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A06.AU_A06_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
                           AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A06.AU_A06_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of
      with (PS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd); [exact MPSd| | exact BK6| exact BKK6].
    eapply setdict6_A_r2; eassumption.
  Qed.
End Arm6AI.
