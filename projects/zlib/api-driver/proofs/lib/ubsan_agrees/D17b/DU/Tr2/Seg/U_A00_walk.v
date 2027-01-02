(*                      (api r2          UBSAN, pin                     , lps         ): the MACHINE WALK of arm 0 (OP_INFO)
   INLINED in the r2 UBSan target_run, its own instructions (symbol + offset), in the 11-15 route's style (11-15
   D17b/DP/Sp/P_infoO_head.v: op0_h / op0_s6 / op0_s8, the plain arm; the r2 UBSan arm calls dsl_u32 out of line, as the 11-15
   UBSan arm D17b/DU/Sp/U_info.v did). Callee walks are Section hypotheses (RULING R3, sites/du/*_r2.v); dsl_u32 is the BUILT
   r2 UBSan walk D17b/DU/Sp/U_u32.dsl_u32_spec (RULING    ).
     target_run+0x328 jal zlibVersion ; mv s0,a0 ; jal zlibCompileFlags ; mv s1,a0 ; add a0,sp,504 ; jal dsl_u32   (u0_h)
     target_run+0x340 ld a1,96(sp) (       , band A word 0) ; and a0,a0,a1 ; jal compressBound ; mv a3,a0 ;
                      a1 := the info format ; add a0,sp,504 ; mv a2,s1 ; jal dsl_note                               (u0_h)
     target_run+0x364 bnez s0 (taken: zlibVersion's string) ; mv a0,s0 ; jal strlen ; mv a4,a0 ; a1 := "  version" ;
                      add a0,sp,504 ; li a2,0 ; mv a3,s0 ; jal dsl_report                                          (u0_s6)
     target_run+0x390 j +0x2528 ; li s10,0 ; j +0x2944 (the accounting tail, sites/du/acct_tailK_r2)                (u0_s8) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc Deflate.
Import -(notations) ZIface ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 strlen_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U0_ENTRY : Z := (addr! (AddrU.f_target_run + 0x328)).      (** = P_ARM_ENTRY 0 *)
Definition U0_RET_U32 : Z := (addr! (AddrU.f_target_run + 0x340)).    (** ra of the jal dsl_u32 *)
Definition U0_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x364)).   (** ra of the jal dsl_note *)
Definition U0_RET_REP : Z := (addr! (AddrU.f_target_run + 0x390)).    (** ra of the jal dsl_report *)
Definition U0_NOTE : Z := AddrU.f_dsl_note.
Definition U0_REPORT : Z := AddrU.f_dsl_report.
Definition U0_FMT : Z := AddrU.a_target_run_8.            (** "info flags=%08lx cbound=%lu\n" *)
Definition U0_STR_VERSION : Z := AddrU.a_target_run_9.    (** "  version" *)

Lemma U0_ENTRY_arm : U0_ENTRY = P_ARM_ENTRY 0.
Proof. vm_compute. reflexivity. Qed.

Ltac ret_evenU :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?a)] => rewrite (ret_pc_even a) by (cbn; lia) end.

(** a       for a first build: what the stepper left (the tag is a number) *)
Ltac u0_probe tag :=
  idtac "U0-PROBE"; idtac tag;
  lazymatch goal with |- evt _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end; fail 1.

(** the 20-bit length the arm passes to compressBound *)
Lemma land20_range : forall x, 0 <= Z.land x 1048575 < 2^20.
Proof.
  intros x. change 1048575 with (Z.ones 20). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound x (2^20) ltac:(lia)). lia.
Qed.

(** the version string in the r2 UBSan image: "1.4", a NUL, then strlen's slack (11-15 D17b/DU/Sp/U_zmisc.v l.305-317
    zver_slack / zver_rom, RULING      restated here, the r2 bytes after the NUL are "def_pri" as in 11-15) *)
Definition zver_slack : list Z := [100;101;102;95;112;114;105].

Lemma zver_rom : forall m, mem_inv psegs m ->
  bytes_at psegs m A_ZVERSION (to_bytes zlibVersion_m ++ Z_to_bv 8 0 :: to_bytes zver_slack)
  /\ ~ In (Z_to_bv 8 0) (to_bytes zlibVersion_m) /\ length (to_bytes zlibVersion_m) = 3%nat.
Proof.
  intros m MI. split; [| split; [cbv; intros H; decompose [or] H; try discriminate; contradiction| reflexivity]].
  apply ro_bytes_at; [exact MI| cbv; discriminate| cbn; unfold A_ZVERSION; lia| apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.

Section Arm0WalkU.
  Hypothesis zlibVersion_seg_r2 : zlibVersion_seg_r2_stmt.
  Hypothesis zlibCompileFlags_seg_r2 : zlibCompileFlags_seg_r2_stmt.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  Hypothesis strlen_spec_r2 : strlen_spec_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.

  (* ===================================================================== *)
  (** ** target_run+0x328 .. the note's call                                *)
  (* ===================================================================== *)
  Lemma u0_h : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (P : list byte) (lo : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
    VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
    stk psegs m lo SP -> lo + 32 <= SP -> mv_prog v + mv_prog_len v <= lo ->
    rw_cells psegs m (SP + 96) [C8 (Z_to_bv 64 0xfffff)] ->
    (forall (m' : word -> option byte),
       VAT psegs m' (SP + 504) (set_pc v (u32_pc v P)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> stk psegs m' lo SP ->
       munch [(SP + 504 + 16, SP + 504 + 24); (SP - 32, SP)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 U0_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7
                            (Z_to_bv 64 A_ZVERSION) (Z_to_bv 64 zlibCompileFlags_m)
                            (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U0_FMT) (Z_to_bv 64 zlibCompileFlags_m)
                            (Z_to_bv 64 (compressBound_m (Z.land (u32_val v P) 1048575)))
                            x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U0_NOTE) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U0_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB V PB MI PRE ST LO PLO C96 K.
    unfold U0_ENTRY, U0_RET_NOTE, U0_NOTE, U0_FMT in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    (* jal zlibVersion *)
    zstep. eapply zlibVersion_seg_r2. ret_evenU.
    (* mv s0,a0 ; jal zlibCompileFlags *)
    zstep. zstep. eapply zlibCompileFlags_seg_r2. ret_evenU.
    (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u32 *)
    zstep. zstep. zstep.
    first [ eapply evt_cut;
            [ eapply (dsl_u32_spec SP (SP + 504) v P lo m F fc);
              [exact V| exact PB| exact MI| exact PRE| exact ST| exact LO| lia| exact PLO]
            | ]
          | u0_probe 1 ].
    cbv beta. intros ms' PO. unfold dsl_u32_post in PO.
    destruct PO as (z1 & z11 & z12 & z13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1).
    ret_evenU.
    assert (C96' : rw_cells psegs m1 (SP + 96) [C8 (Z_to_bv 64 0xfffff)])
      by (eapply rw_cells_transport; [exact C96| exact MU1| exact WM1| cbn; lia]).
    pose proof (u32_bounds (mv_frame_end v) P (mv_pc v) PCFE) as (UR & _).
    fold (u32_val v P) in UR.
    (* ld a1,96(sp) ; and a0,a0,a1 ; jal compressBound *)
    zstep. zstep. zstep.
    first [ eapply (compressBound_seg_r2 _ (Z.land (u32_val v P) 1048575)); [apply land20_range|]
          | u0_probe 2 ].
    intros y11 y12 y13. ret_evenU.
    (* mv a3,a0 ; auipc a0 ; add a1,a0,lo ; add a0,sp,504 ; mv a2,s1 ; jal dsl_note *)
    do 6 zstep.
    first [ exact (K m1 V1 PB1 MI1 ST1 MU1 WM1) | u0_probe 3 ].
  Qed.

  (* ===================================================================== *)
  (** ** target_run+0x364: strlen(the version string) ; the report's arguments ; jal dsl_report *)
  (* ===================================================================== *)
  Lemma u0_s6 : forall (Q : machine_state -> Prop) (SP : Z) (str slack : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SP < 2^64 - 1312 ->
    bytes_at psegs m A_ZVERSION (str ++ Z_to_bv 8 0 :: slack) -> ~ In (Z_to_bv 8 0) str ->
    (- (A_ZVERSION + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack) -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (z5 z6 z7 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [] m m' -> wmono psegs m m' -> mem_inv psegs m' -> bytes_at psegs m' A_ZVERSION (str ++ Z_to_bv 8 0 :: slack) ->
       evt psegs Q (MS (mkR (Z_to_bv 64 U0_RET_REP) (Z_to_bv 64 SP) x3 x4 z5 z6 z7 (Z_to_bv 64 A_ZVERSION) x9 (Z_to_bv 64 (SP + 504))
                            (Z_to_bv 64 U0_STR_VERSION) (Z_to_bv 64 0) (Z_to_bv 64 A_ZVERSION) (Z_to_bv 64 (Z.of_nat (length str))) z15 z16 z17
                            x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
             F (Z_to_bv 64 U0_REPORT) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A_ZVERSION) x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U0_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SPR BY NZ PAD MI K.
    unfold U0_RET_NOTE, U0_RET_REP, U0_REPORT, U0_STR_VERSION in *.
    assert (AR : 0 < A_ZVERSION < 2^64) by (unfold A_ZVERSION; lia).
    (* bnez s0 (taken) *)
    zstep. try first [br_t G; try clear G| if_true].
    (* mv a0,s0 ; jal strlen *)
    zstep. zstep.
    first [ eapply evt_cut;
            [ eapply strlen_spec_r2 with (a0 := Z_to_bv 64 A_ZVERSION) (str := str) (slack := slack);
              [rewrite unsigned_lit by lia; exact BY| exact NZ| rewrite unsigned_lit by lia; exact PAD| exact MI]
            | ]
          | u0_probe 4 ].
    cbv beta. intros ms' PO. unfold strlen_post_r2 in PO.
    destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MU2 & WM2 & MI2 & BY2).
    rewrite unsigned_lit in BY2 by lia.
    ret_evenU.
    (* mv a4,a0 ; auipc a0 ; add a1,a0,lo ; add a0,sp,504 ; li a2,0 ; mv a3,s0 ; jal dsl_report *)
    do 7 zstep.
    first [ eapply K; eassumption | u0_probe 5 ].
  Qed.

  (* ===================================================================== *)
  (** ** target_run+0x390: j +0x2528 ; li s10,0 ; j +0x2944 (the accounting tail, rc 0) *)
  (* ===================================================================== *)
  Lemma u0_s8 : forall (Q : machine_state -> Prop) (SPF cfg cfg_len : Z) (v : vmc) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x26 x28 x29 x30 x31 : word),
    vmc_wf v -> VAT psegs m (SPF + P_V_OFF) v -> prime_cell m SPF -> mem_inv psegs m ->
    tailK Q SPF cfg cfg_len v F fc m 0 0 x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 0) (Z_to_bv 64 0)
          x28 x29 x30 x31 ->
    evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 0) x26
                            x28 x29 x30 x31)
          F (Z_to_bv 64 U0_RET_REP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros WF V PC MI K.
    unfold U0_RET_REP, plregs in *.
    (* j +0x2528 ; li s10,0 ; j +0x2944 *)
    zstep. zstep. zstep.
    first [ refine (tail_generic_r2 Q SPF cfg cfg_len v F fc WF m 0 0 x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
                      x28 x29 x30 x31 ltac:(lia) ltac:(lia) V PC MI K)
          | u0_probe 6 ].
  Qed.
End Arm0WalkU.
