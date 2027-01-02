(*                         (row AU_A13,              ): THE AU_A13 ROW PROOF, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A13_proof. Top theorem AU_A13_proof :
   D17b.DUAU.Tr2.Seg.AU_A13.AU_A13_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA (RA-1 edition 2,
   c343c767, at LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA and LibRepA.hpA), lifted by
   ArmBudA.arm_stmtAxB_of0 from dreset_A_r2 (arm_stmtA 13 at the free srep_* and hp), as          's AU_A16_proof 8fb7c448.
   ARM 13 (OP_DEF_RESET) of the r2 ASan+UBSan target_run; symbol plus offset only. One self-contained file:
   (1) my walk au13_s1 .. au13_x (footprint form);
   (2) my model part:          's r2 note line (   , verbatim), rc_okZ_modA (11-15 Both A13_resetA l.110), and the budget
       bud_keep_13A / blk_keep_13A (Op13_r2_keep's generic kb / kk at the AU instance of RULING R4's Op13_r2.op_def_reset_r2);
   (3) the arm top: the AU sites want_def_siteA_r2 ED.3 (want_def_siteA_r2_stmt3, e51d6b11; hn = s1 + A_SCR4),
       deflateReset_siteO_r2 (           the slot re-filed at the OLD n), on Z_OK          's proved kit
       Sp/LibRepDefA.minvc_hn_clearA (        ; the n with DEF_USED cleared) and          's hset_siteA_r2 (dsl_hset at sp),
       note_siteA_r2, acct_post_r2.acct_post_clamp_r2A_stmt (the accounting tail at target_run+0x35e4); the hn word's frame
       facts by          's Sp/A_hnslotA; the route of 11-15 Both A13_resetA dreset_AP, re-cut for r2.
   Section hypotheses of Arm13AI, all at the instance (           's design (B), as AU_A16 / AU_A14): Z13 (RULING R4's r2 op),
   LR_FRAMEc, LR_VM, GS_FRAME, ACI_FILE, ACI_BUF (acct_post_r2's laws), the five sites WSITE, DRESET, NSITE, ACCT, HSITE.
   Discharged at the instance: SREP_DA (iff_refl), LR_HP_SOME (hpA), REPL (         's LibRepFullA.rep_lawsA_full), and the
   B form's BK / BKK (bud_keep_13A / blk_keep_13A from Z13).                       
       copies of          's AU_A16_proof helpers (stk_room_subA, Vtop_A, mf_of_mfA, mod64_mod32SD, rc_okZ_casesSD): lemmas, not
   Definitions; if a third row needs them they are lifted into one Sp lib text then (                  ). *)

(* ====== (1) the walk (my au_a13/src/AU_A13_walk.v, verbatim from its import list on) ====== *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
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

Definition AU13_ENTRY : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1a44)).
Definition AU13_RET_WD : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1a54)).    (** ra of [jal want_def] *)
Definition AU13_RET_RESET : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1a60)). (** ra of [jal deflateReset] *)
Definition AU13_N : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1a84)).         (** the note's block; ra of [jal dsl_hset] *)
Definition AU13_RET_NOTE : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1ac8)).  (** ra of [jal dsl_note] *)
Definition AU_ACCT : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x35e4)).        (** the accounting tail (rc clamp) *)
Definition AU_FMT_def_reset : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__55.                   (** "def_reset rc=%d adler=%08lx\n" *)

(** [snez] of a u64 as the stepper renders it (11-15 A13_segA.snez_u64A, restated: that text is image-bound) *)
Lemma snez_u64A : forall r, 0 <= r -> Z.b2z (0 <? r) = if r =? 0 then 0 else 1.
Proof.
  intros r Hr. destruct (Z.eqb_spec r 0) as [->|NZ]; [reflexivity|]. rewrite (proj2 (Z.ltb_lt 0 r)) by lia. reflexivity.
Qed.

(** 11-15 A7_segA.shr3_leA, restated *)
Lemma shr3_leA : forall x, 0 <= x -> 0 <= Z.shiftr x 3 /\ 8 * Z.shiftr x 3 <= x.
Proof.
  intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
  apply Z.mul_div_le. lia.
Qed.

(** 11-15 A8_segA.land_m257A, restated *)
Lemma land_m257A : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

(* 11-15 A7_segA.sh1: a read fact for a one-byte shadow cell (the u8ro form) *)
Ltac sh1 H :=
  lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro ?segs ?m ?A [?b] =>
    let RD := fresh "RD" in
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read segs m A [b] 0 b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa A) H eq_refl ltac:(lia) ltac:(rewrite Z.add_0_r; reflexivity)) as RD
  end.

(* a check's beqz that the stepper may already have resolved: taken *)
Ltac brF_t0 K :=
  first [ brF_t K; try clear K
        | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF ?s ?r ?q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF s r q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS R Fr a x y z w)) end
        | if_true
        | idtac ].

Section Seg.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variables (FR : bvmap 5 word) (fc : bv 32).
  Variables (SP S1 vA : Z).

  (** [au13_s1] entry +0x1a44: sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def *)
  Lemma au13_s1 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (j8 : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 504) 8 ->
    (forall m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S1 + 504, S1 + 512)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (S1 + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz AU13_RET_WD) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 504)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (wz AU13_ENTRY) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH MI CL RF K. unfold AU13_ENTRY, AU13_RET_WD in *.
    pose proof (munch_refl [(S1 + 504, S1 + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [au13_s2] back from want_def (a0 = s): beqz a0 -> +0x2484 (li s4,2 ; j +0x35e4) | mv s3,a0 ; jal deflateReset *)
  Lemma au13_s2 : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2 ^ 64 ->
    (pv = 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz 2) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            FR (wz AU_ACCT) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    (pv <> 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz AU13_RET_RESET) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateReset) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU13_RET_WD)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros PVR K0 K1. unfold AU13_RET_WD, AU13_RET_RESET, AU_ACCT in *.
    rewrite (ret_pc_even (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1a54))) by (cbn; lia).
    (* beqz a0 *)
    zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_t G0. try clear G0.
      (* +0x2484: li s4,2 ; j +0x35e4 *)
      zstep. zstep. exact (K0 eq_refl).
    - brF_f G0. try clear G0.
      (* mv s3,a0 ; jal deflateReset *)
      zstep. zstep. exact (K1 P1).
  Qed.

  (** [au13_r] back from deflateReset (a0 = rc as a u64; s3 = s): mv s2,a0 ; bnez a0 -> N |
      ld a0,504(s1) ; and a4,a0,-257 ; li a1,3 ; mv a0,s10 ; mv a2,s3 ; mv a3,s3 ; jal dsl_hset (ra N) *)
  Lemma au13_r : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv rcv hn : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2 ^ 47 -> 0 <= rcv < 2 ^ 64 -> 0 <= hn < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz hn)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 504) 8 ->
    (rcv <> 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz rcv) x11 x12 x13 x14 x15 x16 x17
                                 (wz rcv) (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            FR (wz AU13_N) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    (rcv = 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz AU13_N) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 3) (wz pv) (wz pv)
                                 (wz (Z.land hn (-257))) x15 x16 x17 (wz rcv) (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hset) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz rcv) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU13_RET_RESET)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH RR HR C504 RF K1 K0. unfold AU13_RET_RESET, AU13_N in *.
    rewrite (ret_pc_even (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1a60))) by (cbn; lia).
    (* mv s2,a0 ; bnez a0 *)
    zstep. zstep. destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. brF_f G0. try clear G0.
      (* ld a0,504(s1) ; and a4,a0,-257 ; li a1,3 ; mv a0,s10 ; mv a2,s3 ; mv a3,s3 ; jal dsl_hset *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (land_m257A hn HR). apply K0. reflexivity.
    - brF_t G0. try clear G0. apply K1. exact R1.
  Qed.

  (** [au13_n] N +0x1a84 (s3 = s, s2 = rc): and a0,s3,7 ; beqz a0 (UBSan alignment; else j trap) ; add a0,s3,96 ; srl a1,a0,3 ;
      ld a2,392(s1) (the shadow offset) ; add a1,a1,a2 ; lbu a1,0(a1) ; beqz a1 (ASan; else j report) ; ld a3,0(a0) ;
      snez s4,s2 ; auipc a0 ; add a1,a0,48 (.str.55) ; mv a0,s10 ; mv a2,s2 ; jal dsl_note *)
  Lemma au13_n : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (pv rcv ad : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2 ^ 47 -> 0 < pv -> pv + 104 <= 2 ^ 47 -> pv mod 8 = 0 -> 0 <= rcv < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 392) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz SHB)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 392) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ad)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (pv + 96) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m (Z.shiftr (pv + 96) 3 + SHB) [Z_to_bv 8 0] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr (pv + 96) 3 + SHB) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz AU13_RET_NOTE) (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz AU_FMT_def_reset)
                              (wz rcv) (wz ad) x14 x15 x16 x17 (wz rcv) (wz pv) (wz (if rcv =? 0 then 0 else 1)) x21 x22 x23 x24 x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_note) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz rcv) (wz pv) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (wz AU13_N) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH PV0 PVH PV8 RR C392 R392 CAD RAD SHZ RSH K.
    unfold AU13_N, AU13_RET_NOTE, AU_FMT_def_reset in *.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA (pv + 96) ltac:(lia)) as Q1.
    sh1 SHZ.
    (* and a0,s3,7 ; beqz a0 (UBSan: s 8-aligned) *)
    zstep. zstep. rewrite (land7_mod8 pv) by lia. brF_t0 U0.
    (* add a0,s3,96 ; srl a1,a0,3 ; ld a2,392(s1) ; add a1,a1,a2 ; lbu a1,0(a1) ; beqz a1 *)
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 U1.
    (* ld a3,0(a0) ; snez s4,s2 *)
    zstep. zstep. rewrite (snez_u64A rcv ltac:(lia)).
    (* auipc a0 ; add a1,a0,48 ; mv a0,s10 ; mv a2,s2 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [au13_x] back from the note: j +0x34ec ; ld s5,368(s1) ; li s8,1 ; j +0x35e4 *)
  Lemma au13_x : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (f160 : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 536 <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (S1 + 368) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz f160)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S1 + 368) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz f160) x22 x23 (wz 1) x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (wz AU_ACCT) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz SP) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz AU13_RET_NOTE)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until x31. intros S0 SH C368 R368 K. unfold AU13_RET_NOTE, AU_ACCT in *.
    rewrite (ret_pc_even (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1ac8))) by (cbn; lia).
    (* j +0x34ec ; ld s5,368(s1) ; li s8,1 ; j +0x35e4 *)
    zstep. zstep. zstep. zstep. exact K.
  Qed.
End Seg.

(* ====== (2) the model part (my au_a13/src/AU_A13_model.v, verbatim from its import list on) ====== *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_convs.   (* x0w_pieces: qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad DslPrimD DslRunD DslZlibD ZArmsGen BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require BlkDef DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Op13_r2 Op13_r2_keep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.   (* LAST; qualified only *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** ** The r2 note line (                   l.407-470, verbatim) *)
(** the line's pieces (11-15 D17b/DP/Sp/PA_model.v:67-79 udigits_aux_length, udecZ_length, sdecZ_length; P_fr_mut2.v:52-73
    hexdigits_aux_length, hexw_length, bytes_ok_hexdigits_aux, bytes_ok_hexw) *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hexdigits_aux_length : forall fuel v acc, (length (DslZlib.hexdigits_aux fuel v acc) <= fuel + length acc)%nat.
Proof.
  induction fuel as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|].
  destruct (v =? 0); [cbn; lia|]. specialize (IH (Z.shiftr v 4) (DslBytes.hexdigit (Z.land v 15) :: acc)). cbn [length] in IH. lia.
Qed.
Lemma hexw_length : forall w v, (w <= length (DslZlib.hexw w v) <= w + 20)%nat.
Proof.
  intros w v. unfold DslZlib.hexw. pose proof (hexdigits_aux_length 20 v []) as L. cbn [length] in L.
  rewrite length_app, KitFacts.repeatN_repeat, repeat_length. lia.
Qed.
Lemma bytes_ok_hexdigits_aux : forall fuel v acc, Forall (fun c => 0 <= c < 256) acc -> Forall (fun c => 0 <= c < 256) (DslZlib.hexdigits_aux fuel v acc).
Proof.
  induction fuel as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|].
  destruct (v =? 0); [exact H|]. apply IH. constructor; [| exact H]. apply KitFacts.hexdigit_range. apply KitFacts.land15_range.
Qed.
Lemma bytes_ok_hexw : forall w v, Forall (fun c => 0 <= c < 256) (DslZlib.hexw w v).
Proof.
  intros w v. unfold DslZlib.hexw. apply Forall_app. split.
  - generalize (N.of_nat (w - length (DslZlib.hexdigits_aux 20 v []))) as k. intros k. rewrite KitFacts.repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. lia.
  - apply bytes_ok_hexdigits_aux. constructor.
Qed.

(** THE r2 NOTE: dsl.c fa6ddf48 l.1190 "def_reset rc=%d adler=%08lx\n" (the 11-15 line Printf_zfmts.ZF_def_reset_full had
    "full=%d"; the r2 format is new text, at image symbol AddrU.a_target_run_38) *)
Definition ZF_def_reset_r2 : list Z := str "def_reset rc=%d adler=%08lx"%string ++ [10] ++ [0].
Definition reset_line_r2 (rcx adler : Z) : list Z :=
  s"def_reset rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ DslZlib.nl.
Lemma zline_def_reset_r2 : forall rcx adler, -2^31 <= rcx < 2^31 -> 0 <= adler < 2^64 ->
  renders ZF_def_reset_r2 [PA_i rcx; PA_lu adler] (s"def_reset rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ [10]).
Proof.
  intros. unfold ZF_def_reset_r2. pp_zline.
  (* in this file's import cone pp_zconcat leaves the %08lx pieces unfolded (the 11-15 note at DU/Sp/A13_line.v): fold the
     right-hand side's hex8 into the same pieces (Printf_zconvs.concat_x8_pieces, Printf_convs.x0w_pieces) *)
  all: rewrite <- (concat_x8_pieces adler) by lia; unfold Printf_convs.x0w_pieces; cbv zeta; rewrite !List.concat_app; cbn [concat app];
       rewrite ?app_nil_r; reflexivity.
Qed.
Lemma reset_line_r2_len : forall rcx adler, 1 <= zlength (reset_line_r2 rcx adler) <= 239.
Proof.
  intros. unfold reset_line_r2, zlength, DslZlib.nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length rcx) as L2. pose proof (hexw_length 8 adler) as L3.
  cbv delta [DslBytes.byte] in L2, L3.
  generalize dependent (sdecZ rcx). generalize dependent (DslZlib.hexw 8 adler). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma reset_line_r2_bytes : forall rcx adler, Forall (fun ch => 0 <= ch < 256) (reset_line_r2 rcx adler).
Proof.
  intros. unfold reset_line_r2, DslZlib.nl, DslZlib.hex8.
  repeat first [apply bytes_ok_hexw| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the exit's result from the u64 rc (     11-15 Both D17b/Both/DUA/Sp/A13_resetA.v l.110, U's A11.rc_okZ_mod) *)
Lemma rc_okZ_modA : forall r, -2^31 <= r < 2^31 -> (if r mod 2^64 =? 0 then 0 else 1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ r.
Proof.
  intros r Hr. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. destruct (Z.eqb_spec r 0) as [->|NE]; [reflexivity|].
  destruct (Z.eqb_spec (r mod 2^64) 0) as [E|]; [exfalso| reflexivity]. clear -Hr NE E. Z.div_mod_to_equations. lia.
Qed.

(** ** The budget of the AU arm 13 (the AU twins of Op13_r2_keep.bud_keep_13_r2 / blk_keep_13_r2) *)
Section Keep13A.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Hypothesis Z13 : zstepD 13%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op13_r2.op_def_reset_r2 (amallocD RESV) afreeD psa_so set_so_psa.

  Theorem bud_keep_13A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 13%N.
  Proof.
    intros d s B HB _ _ BD.
    change (dtD_step (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 13%N d s)
      with (zstepD 13%N d s).
    rewrite Z13.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op13_r2_keep.kb_op13_r2 (amallocD RESV) afreeD psa_so set_so_psa
             B ltac:(unfold BUD_F in HB; lia) d s BD).
  Qed.

  Theorem blk_keep_13A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 13%N.
  Proof.
    intros d s B _ _ _ _ KD.
    change (dtD_step (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 13%N d s)
      with (zstepD 13%N d s).
    rewrite Z13.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op13_r2_keep.kk_op13_r2 (amallocD RESV) afreeD psa_so set_so_psa d s KD).
  Qed.
End Keep13A.

(* ====== (3) the arm top, under its own import list (the walk and the model above keep theirs) ====== *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS A_hnslotA LibRepAP AKitDefs LibRepDefA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZArmsD DslRunD DslZlibDA DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A13.   (* the row statement, RA-1 ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2 deflateReset_siteO_r2
  note_siteA_r2 acct_post_r2 acct_tailK_r2 hset_siteA_r2 deflate_push_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA StackA ShadowWrA ASpFrame LayoutA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA A_zallocA AFpZoneA ArmKit25A ArmKitM1A ArmKitM2A
  A_ksiteA A_tr_T1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Op13_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

(* ===================================================================== *)
(** ** image-free helpers (    copies of          's AU_A16_proof 8fb7c448 l.350-401, and new ones) *)
(* ===================================================================== *)
(** the entry: op-table word 13 *)
Lemma AU13_ENTRY_arm : AU13_ENTRY = A_ARM_ENTRY 13.
Proof. vm_compute. reflexivity. Qed.

(** want_def's free traces (deflateInit2_'s failure tail, AKitDefs.D2W_FREE_RAS) are listed traces of the run's layout *)
Lemma d2w_free_inA {rc : runConstT} : forall L, atraces_okA L ->
  Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L))
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS.
Proof.
  intros L H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS.
  repeat apply Forall_cons; try apply Forall_nil; cbv beta; apply (atraces_inA L _ H); unfold ATRACES_A;
    repeat (first [left; reflexivity| right]).
Qed.

(** a site's stack room from the arm's (MemInvAo's ARM_STACK_A window): zero and writable shadow below sp (AU_A16 l.354) *)
Lemma stk_room_subA {rc : runConstT} : forall (m : word -> option byte) sp STK STK', 0 < STK' <= STK -> STK <= sp -> sp <= 2^60 ->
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

(** V lies in the arm's fake frame, below ATOP (the stack lies above ATOP + 4096) (AU_A16 l.384) *)
Lemma Vtop_A {rc : runConstT} : forall F, actx_okA F -> V_A F + A_V_SIZE <= ATOP.
Proof.
  intros F AOK. pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & (cf & INF & VSZ) & _).
  pose proof (FKA _ INF) as BK.
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
  pose proof (@ATOP_lo rc) as AL. unfold V_A in *. lia.
Qed.

(** the sites' meter (A_ksiteS.mfA) is ArmKit25A's mf, field by field (AU_A16 l.395) *)
Lemma mf_of_mfA : forall k (d d' : DS),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf k d d'.
Proof. intros k d d' []. constructor; assumption. Qed.

(** bytes and writability that the memory keeps pointwise *)
Lemma bytes_at_keepA : forall (m m' : word -> option byte) A bs,
  (forall i, (i < length bs)%nat -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' A bs.
Proof.
  intros m m' A bs K (H0 & H1 & H). split; [exact H0|]. split; [exact H1|]. intros i Hi.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd in *. rewrite (K i Hi). exact (H i Hi).
Qed.
Lemma wr_at_keepA : forall (m m' : word -> option byte) A n,
  (forall i, 0 <= i < n -> wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + i)) <> None ->
                           wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + i)) <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m A n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m' A n.
Proof.
  intros m m' A n K (H0 & H1 & H). split; [exact H0|]. split; [exact H1|]. intros i Hi. apply K; [exact Hi| exact (H i Hi)].
Qed.

(** the stepper's a0 after a call returning an int: the u64 of rc (11-15 A8A.wz_mod64A) *)
Lemma wz_mod64A : forall z, Z_to_bv 64 z = Z_to_bv 64 (z mod 2^64).
Proof. intros z. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite Zmod_mod. reflexivity. Qed.

(** (11-15 P_infO_lib.v:101, as AU_A16's mod64_mod32SD) *)
Lemma mod64_mod32SD : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** ZArmsD's return code of a library call (AU_A16's rc_okZ_casesSD) *)
Lemma rc_okZ_casesSD : forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ r = if r =? 0 then 0 else 1.
Proof. intros r. reflexivity. Qed.

(** handle-table helpers (         's r2 DU row          l.362-365) *)
Lemma set_nth_twiceA : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
Proof. intros A l. induction l as [|x l IH]; intros [|i] a b; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma set_nthN_twiceA : forall {A} i (l : list A) a b, set_nthN i (set_nthN i l a) b = set_nthN i l b.
Proof. intros. rewrite !set_nthN_set_nth. apply set_nth_twiceA. Qed.

(** presFA of a step that writes nothing *)
Lemma presFA_reflA {rc : runConstT} : forall AI F (W : Z -> Prop) (m : word -> option byte), presFA AI F W m m.
Proof. intros AI F W m a _ _. split; [reflexivity| auto]. Qed.

(** the z_stream's adler word's shadow byte: its 112 bytes have zero shadow (AU_A16's shz0_at48A at +96) *)
Lemma shz0_at96A : forall (m : word -> option byte) pv, pv mod 8 = 0 -> 0 <= pv ->
  shz0 psegs m pv 112 -> Arr.u8ro psegs m (shadow_of (pv + 96)) [Z_to_bv 8 0].
Proof.
  intros m pv P8 P0 Z. unfold shz0 in Z.
  assert (N14 : nshz pv 112 = 14%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((pv + 112 - 1) / 8 - pv / 8 + 1) with 14 by (clear - P8 P0; Z.div_mod_to_equations; lia). reflexivity. }
  rewrite N14 in Z. change (repeat (Z_to_bv 8 0) 14) with (repeat (Z_to_bv 8 0) 12 ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 1)
    in Z.
  pose proof (proj2 (proj1 (Mem.bytes_at_app _ _ _ _ _) Z)) as ZR.
  pose proof (proj1 (proj1 (Mem.bytes_at_app _ _ _ _ _) ZR)) as ZM.
  rewrite repeat_length in ZM. cbn [Z.of_nat Pos.of_succ_nat] in ZM.
  replace (shadow_of (pv + 96)) with (shadow_of pv + 12); [exact ZM|].
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. clear - P8 P0. Z.div_mod_to_equations. lia.
Qed.

(** the slots s1 + 368 (F + 160, s5's reload) and s1 + 392 (the shadow offset): slot run 4's first and fourth words *)
Lemma f160_slotA {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 368) [C8 (wz (ac_fr F + 160))].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_dlen223 s = ac_fr F + 160)
    by (unfold slots_ctxA in SC; cbv zeta in SC; tauto).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R4.
  cbn [map] in R4.
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4) as [R368 _].
  rewrite E in R368. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R368. exact R368.
Qed.
Lemma shoff_slotA {rc : runConstT} : forall F (m : word -> option byte), pslotsA F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + 392) [C8 (wz SHB)].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4).
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_shoff s = SHB)
    by (unfold slots_ctxA in SC; cbv zeta in SC; tauto).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells in R4.
  cbn [map] in R4.
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_; _; _] _) R4) as [_ R4b].
  pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) R4b) as [R392 _].
  rewrite E in R392. cbn [cells_size csize Nat.add] in R392.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R392.
  replace (ac_s1 F + 368 + Z.of_nat 24) with (ac_s1 F + 392) in R392 by lia. exact R392.
Qed.

(** the scratch run SCR4 (32 bytes at s1 + 504, s1 32-aligned) has four shadow bytes; its first word one *)
Lemma nshz_scr4A : forall s1, s1 mod 32 = 0 -> 0 <= s1 -> nshz (s1 + 504) 32 = 4%nat /\ nshz (s1 + 504) 8 = 1%nat.
Proof.
  intros s1 S32 S0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((s1 + 504 + 32 - 1) / 8 - (s1 + 504) / 8 + 1) with 4 by (clear - S32 S0; Z.div_mod_to_equations; lia).
  replace ((s1 + 504 + 8 - 1) / 8 - (s1 + 504) / 8 + 1) with 1 by (clear - S32 S0; Z.div_mod_to_equations; lia).
  split; reflexivity.
Qed.

(* ===================================================================== *)
(** ** the hn word's frame facts at the arm (want_def's hn = s1 + A_SCR4, the first word of the scratch run SCR4) *)
(* ===================================================================== *)
Section FrameHn.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  #[local] Ltac slot_lia :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *; lia.

  (** the slots ride through a window that misses [s1, s1 + 480) (AU_A21_libF.pslotsA_presFA with the slot runs' own span) *)
  Lemma pslotsA_presFA_hn : forall F (W : Z -> Prop) m m', ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 480 -> ~ W a) ->
    presFA AI F W m m' -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F W m m' S1 TOP NW P (s & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    exists s. split; [exact SC|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    split; [|split; [|split]].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA; [exact P| |exact R1]. intros a Ha. rewrite Z1 in Ha.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA; [exact P| |exact R2]. intros a Ha. rewrite Z2 in Ha.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA; [exact P| |exact R3]. intros a Ha. rewrite Z3 in Ha.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk; [slot_lia| apply NW; slot_lia].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA; [exact P| |exact R4]. intros a Ha. rewrite Z4 in Ha.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk; [slot_lia| apply NW; slot_lia].
  Qed.

  #[local] Ltac scr_lia :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS, A_V_OFF, A_V_SIZE in *; lia.

  (** the scratch (pscratchA r4) through a window that misses the real frame but the hn word [s1 + 504, s1 + 512), and the
      locals band: SCR1 .. SCR3, the band, its shadow and SCR4's last 24 bytes by presFA (AU_A21_libF.pscratchA_presFA);
      SCR4's first word by its cell at m' and its shadow byte kept *)
  Lemma pscratchA_presFA_hn : forall F (W : Z -> Prop) m m', actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 504 -> ~ W a) -> (forall a, ac_s1 F + 512 <= a < ac_s1 F + 536 -> ~ W a) ->
    (forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ W a) ->
    presFA AI F W m m' -> pscratchA F m ->
    (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) [C8 w]) ->
    m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)))
      = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4))) ->
    (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4))) <> None ->
     wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4))) <> None) ->
    pscratchA F m'.
  Proof.
    intros F W m m' AOK S1 TOP NWs NWs2 NWf P (P1 & P2 & P3 & P4 & P5 & P6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4) (w & HC) HSH HSW.
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP' & FKR & FKA & VLOC0 & _).
    destruct VLOC0 as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL0. unfold ARM_STACK_A in ALS.
    destruct (nshz_scr4A (ac_s1 F) ltac:(rewrite S1; exact A32) ltac:(lia)) as (N32 & _).
    (* SCR4's last 24 bytes at m', joined to the hn word's cell *)
    destruct P4 as (j & P4).
    assert (P4s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)
                    ([CB 8 (firstn 8 j)] ++ [CB 24 (skipn 8 j)])).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells_cb_split psegs m _ [CB 32 j] _ 0 8); [exact P4| reflexivity| reflexivity]. }
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [CB 8 (firstn 8 j)] [CB 24 (skipn 8 j)]) P4s)
      as [_ P4b].
    assert (P4b' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m'
                     (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + Z.of_nat (cells_size [CB 8 (firstn 8 j)])) [CB 24 (skipn 8 j)]).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA; [exact P| |exact P4b]. intros a Ha.
      cbn [cells_size csize Nat.add] in Ha |- *. change (Z.of_nat 8) with 8 in Ha. change (Z.of_nat 24) with 24 in Ha.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk; [scr_lia| apply NWs2; scr_lia]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_tr_T1.rw_cells_app_join m' _ _ [C8 w] [CB 24 (skipn 8 j)] HC P4b' eq_refl) as J4.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_forget psegs m' _ _ J4) as (junk & J4').
    (* SCR4's four shadow bytes: the first kept by the premises, the other three by presFA *)
    assert (S4 : forall i, 0 <= i < 4 ->
              m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) + i))
                = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) + i))
              /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) + i)) <> None ->
                  wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) + i)) <> None)).
    { intros i Hi. destruct (Z.eq_dec i 0) as [->|NZ]; [rewrite Z.add_0_r; split; [exact HSH| exact HSW]|].
      apply P.
      - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in *. clear - TOP S1 ALO ALS AL0 Hi.
        Z.div_mod_to_equations. lia.
      - apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W
                 (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + 8) 24);
          [scr_lia| scr_lia| rewrite S1; clear - A32; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; Z.div_mod_to_equations; lia
          | scr_lia| lia| intros x Hx; apply NWs2; scr_lia|].
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by scr_lia.
        rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in *. rewrite S1 in *.
        clear - A32 Hi NZ ALO ALS. Z.div_mod_to_equations. lia. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
    split; [destruct P1 as (j1 & P1); exists j1; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA; [exact P| |exact P1]; intros a Ha;
            change (Z.of_nat _) with 64 in Ha; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P2 as (j2 & P2); exists j2; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA; [exact P| |exact P2]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P3 as (j3 & P3); exists j3; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA; [exact P| |exact P3]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [exists junk; exact J4'|].
    split.
    { destruct P5 as (j5 & P5); exists j5; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA; [exact P| |exact P5]; intros a Ha.
      change (Z.of_nat _) with 448 in Ha. right; right; left. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      split; [scr_lia| apply NWf; scr_lia]. }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA; [exact P| |exact P6]; intros a Ha.
      change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 56 in Ha.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_fk AI F W _ (ac_fr F + 32) 448 a INF);
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size];
        try scr_lia.
      - intros x Hx. apply NWf. lia.
      - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
        rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. lia. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.bytes_at_presFA; [exact P| |exact Z1]; intros a Ha; rewrite repeat_length in Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.wr_at_presFA; [exact P| |exact W1]; intros a Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.bytes_at_presFA; [exact P| |exact Z2]; intros a Ha; rewrite repeat_length in Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.wr_at_presFA; [exact P| |exact W2]; intros a Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.bytes_at_presFA; [exact P| |exact Z3]; intros a Ha; rewrite repeat_length in Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.wr_at_presFA; [exact P| |exact W3]; intros a Ha;
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro.
    change (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) with (ac_s1 F + 504) in Z4, W4, S4 |- *.
    rewrite N32 in Z4, W4 |- *.
    split.
    - eapply bytes_at_keepA; [| exact Z4]. intros i Hi. rewrite repeat_length in Hi.
      exact (proj1 (S4 (Z.of_nat i) ltac:(lia))).
    - eapply wr_at_keepA; [| exact W4]. intros i Hi. cbn [Z.of_nat Pos.of_succ_nat] in Hi. exact (proj2 (S4 i ltac:(lia))).
  Qed.

  (** the hn word's shadow byte through a stretch that keeps presFA over V's window (A_hnslotA.hn_sh_keepA's argument) *)
  Lemma hn_sh_eqA : forall F (m m' : word -> option byte) hn, actx_okA F -> presFA AI F (winVA F) m m' -> ac_sp F <= hn -> hn + 8 <= 2^47 ->
    m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of hn)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of hn))
    /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of hn)) <> None ->
        wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of hn)) <> None).
  Proof.
    intros F m m' hn AOK PR H1 H2.
    pose proof (Vtop_A F AOK) as VB. pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof AOK as (A32 & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    apply PR; [rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold SHB; clear - H1 H2 ALO ALS AL; Z.div_mod_to_equations; lia|].
    right; right; right; right. exists hn. split; [left; lia|]. split; [unfold winVA; lia| reflexivity].
  Qed.
End FrameHn.

(* ===================================================================== *)
(** ** ARM 13, the fragment (srep_* / hp free, LIB := librepA over them, as          's Arm16A) *)
(* ===================================================================== *)
Section Arm13A.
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
  (** the arm family's equation (RULING R4: the r2 op 13) *)
  Hypothesis Z13 : zstepD 13%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op13_r2.op_def_reset_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** the laws the accounting tail takes (acct_post_r2) *)
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIB.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIB.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACI_FILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACI_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  (** the sites (AU, at LIB / hp) *)
  Hypothesis WSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3 RESV LIB hp AI glob_shzA.
  Hypothesis DRESET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.deflateReset_siteO_r2_stmt LIB hp AI glob_shzA.
  Hypothesis NSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hp AI glob_shzA.
  Hypothesis ACCT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt LIB hp AI glob_shzA.
  Hypothesis HSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_siteA_r2_stmt LIB hp AI glob_shzA.
  (** the instance's deflate streams (as          's SREP_IA) and hp of a payload (as A_hputLA's LR_HP_SOME) *)
  Hypothesis SREP_DA : forall m L HA pv z ds,
    srep_defA m L HA pv z ds <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds.
  Hypothesis LR_HP_SOME : forall (o : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) (pv : Z), 0 < pv < 2 ^ 64 -> hp (Some o) pv.
  (** the representations' laws (as          's REPL), for          's LibRepDefA.minvc_hn_clearA (     required) *)
  Hypothesis REPL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA.

  (** FIRST for a K_DEF slot (hset_siteA_r2): an earlier K_DEF slot holds a payload, so another word (librepAx's
      slot_words_apartA and slot_repA's kind) *)
  Lemma first_defA : forall m (d : DS) ps LA LBL (slot : N),
    LIB m d ps LA LBL -> (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) <> None ->
    forall j, (j < slot)%N -> h_kind (nthN j (d_h d) h_empty) = K_DEF -> nthN j ps 0 <> nthN slot ps 0.
  Proof.
    intros m d ps LA LBL slot [HA LX] SLT HPS j Hj Kj.
    pose proof LX as (_ & (_ & SLR) & _ & _ & _ & _ & _ & _ & SWA & _ & _).
    rewrite !nthN_nth in *.
    apply (SWA (N.to_nat j) (N.to_nat slot)); [lia| lia| lia| | exact HPS].
    pose proof (SLR (N.to_nat j) ltac:(lia)) as (KJ & _).
    intros E. rewrite E in KJ. cbn in KJ. rewrite Kj in KJ. unfold K_DEF in KJ. discriminate KJ.
  Qed.

  (** an exit through the accounting tail target_run+0x35e4 (the rc clamp: s4 = rcz any u64, s6 = 13): the arm's post, by ACCT *)
  Lemma acct_exitA13 : forall F RNG RNG4 (d d4 : DS) m m4 s4 c4 rcz rcv
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) FR fc,
    0 <= rcz < 2^64 -> rcv = Z.min rcz 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA LIB hp AI glob_shzA F RNG4 13%N d d4 m m4 s4 c4 rcv fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG4
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 13) rcv d4) s4
                    (fun r s' RNG' ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                       /\ arm_postA LIB hp AI glob_shzA F 13%N d m (wz (ac_gp F)) (wz RATP_A) s0 r s' RNG' ms'') ms')
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcz) (wz (Z.of_N 13)) s9 t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP) fc None m4 (seg_rom psegs)).
  Proof.
    intros until fc. intros RCZ -> FPK PRE.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono;
      [exact (ACCT LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG4 13%N d d4 m m4 s4 c4 rcz
                ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc RCZ PRE)|].
    intros ms' G. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_goalA in G.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run RNG4 _
             (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 13) (Z.min rcz 2) d0)));
      [intros s0'; reflexivity|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. split; [exact FPK| exact G].
  Qed.

  Theorem dreset_A_r2 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 13%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK ES1 S1T FP [c MC] PSL PSC DI ROOM ARS NOK NLE NSK NB0 -> -> -> -> FRM.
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
    pose proof (Vtop_A F AOK) as VT.
    assert (S1T47 : ac_s1 F + 536 <= 2^47) by lia.
    destruct (nshz_scr4A (ac_s1 F) ltac:(rewrite ES1; exact A32) ltac:(lia)) as (N32 & N8).
    (* the scratch run SCR4 at m: its first word, the hn word, as a cell of its own *)
    pose proof PSC as (_ & _ & _ & (j4 & P4) & _ & _ & _ & _ & _ & _ & _ & _ & Z4 & W4).
    assert (P4s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)
                    ([CB 8 (firstn 8 j4)] ++ [CB 24 (skipn 8 j4)])).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells_cb_split psegs m _ [CB 32 j4] _ 0 8); [exact P4| reflexivity| reflexivity]. }
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [CB 8 (firstn 8 j4)] [CB 24 (skipn 8 j4)]) P4s)
      as [C504 _].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 13%N d)
      with (zstepD 13%N d).
    rewrite Z13. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op13_r2.op_def_reset_r2.
    change (ZArmsGen.want_def (amallocD RESV) afreeD psa_so set_so_psa)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_defA RESV).
    unfold arm_regsA. rewrite <- AU13_ENTRY_arm.
    (* ==== target_run+0x1a44: hn := 0 ; want_def(V, &hn) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (au13_s1 FR fc (ac_sp F) (ac_s1 F) (V_A F) _ RNG m (firstn 8 j4));
      [ lia | lia | exact MI | exact C504
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in *; lia]
      | ].
    intros m1 MU1 WM1 MI1 C504'.
    replace (ac_s1 F + 512) with (ac_s1 F + 504 + 8) in MU1 by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ---- the invariant and the frame across the store (         's A_hnslotA) ---- *)
    assert (MO1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo LIB hp AI glob_shzA F RNG d s m1 c LA LBL errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvo_hnA;
        first [exact LR_FRAMEc | exact GS_FRAME | exact AOKs | exact MO | exact MU1 | exact WM1 | exact MI1 | lia]. }
    assert (PR01 : presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504)) m m1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA;
        first [exact AOKs | exact HP | exact MU1 | exact WM1 | lia]. }
    pose proof MO1 as (V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & SPC1 & MI1'
                       & STK1 & AUX1 & RT1 & SZS1 & SW1 & SZV1 & GS1 & VH1 & PEN1).
    destruct (stk_room_subA m1 (ac_sp F) ARM_STACK_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.WD_STACK_A
                ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.WD_STACK_A, KILL_STACK_A in *; lia)
                ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) SZS1 SW1) as (SZWD & SWWD).
    (* the hn word's shadow at m1: SCR4's first shadow byte, which the store kept *)
    assert (SH1 : m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + 504)))
                  = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (shadow_of (ac_s1 F + 504)))).
    { apply MU1. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned
        by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold SHB; clear - S1T47 ALO LOS AL ES1; Z.div_mod_to_equations; lia).
      cbn [outside]. split; [| exact I].
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold SHB; clear - S1T47 ALO LOS AL ES1; Z.div_mod_to_equations; lia. }
    assert (SHZ1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m1 (ac_s1 F + 504) 8).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in Z4. rewrite N32 in Z4. rewrite N8.
      change (repeat (Z_to_bv 8 0) 4) with ([Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 3) in Z4.
      pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app _ _ _ _ _) Z4)) as Z40.
      eapply bytes_at_keepA; [| exact Z40]. intros i Hi. cbn [length repeat] in Hi. assert (I0 : i = 0%nat) by lia. subst i.
      change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact SH1. }
    (* ==== want_def(V, &hn) (ED.3) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (WSITE F RNG d s m1 c LA LBL errv (ac_s1 F + 504));
        first [ exact AOKs | exact FP | exact MO1 | exact DI | exact SMF0 | exact SMF3x | exact PRG | exact ROOM0 | exact ARS
              | exact ES1 | exact SZWD | exact SWWD | exact FRM
              | (apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity])
              | exact (d2w_free_inA _ ATR)
              | (right; split; [reflexivity| split; [eexists; exact C504'| split; [exact SHZ1| split; lia]]])
              | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
    cbv beta. intros [w d2] st2 RNG2 ms2 (FPLE2 & PO2).
    cbv beta iota in PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2
                     & PR2 & DI2 & MF2 & WVW & HNC & HNSH & WRES).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    (* ---- the frame from m to m2 (V and the hn word written) ---- *)
    assert (PR02 : presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504)) m m2)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR01| exact PR2]).
    assert (NW480 : forall a, ac_s1 F <= a < ac_s1 F + 480 ->
                      ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504) a)
      by (intros a Ha [HV|[_ HH]]; [unfold winVA in HV; lia| lia]).
    assert (NW504 : forall a, ac_s1 F <= a < ac_s1 F + 504 ->
                      ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504) a)
      by (intros a Ha [HV|[_ HH]]; [unfold winVA in HV; lia| lia]).
    assert (NW536 : forall a, ac_s1 F + 512 <= a < ac_s1 F + 536 ->
                      ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504) a)
      by (intros a Ha [HV|[_ HH]]; [unfold winVA in HV; lia| lia]).
    assert (NWf : forall a, ac_fr F + 32 <= a < ac_fr F + 480 ->
                    ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504) a).
    { intros a Ha [HV|[_ HH]]; [unfold winVA, V_A, A_V_OFF in HV; lia|].
      pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA' & (cf & INF & VSZ) & _).
      pose proof (FKA' _ INF) as BK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      unfold A_V_OFF, A_V_SIZE in VSZ. lia. }
    assert (PRA2 : presFA AI F (winArmA F) m m2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR02].
      intros x [X|[_ X]]; [left; exact X| right; right; right; right; left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia]. }
    assert (HN0 : ac_s1 F + 504 <> 0) by lia.
    destruct (HNC HN0) as (hw2 & HC2 & HW2).
    destruct (HNSH HN0) as (SH12 & SW12).
    assert (PSL2 : pslotsA F m2)
      by exact (pslotsA_presFA_hn AI F _ m m2 ES1 S1T47 NW480 PR02 PSL).
    assert (PSC2 : pscratchA F m2).
    { eapply (pscratchA_presFA_hn AI F _ m m2 AOK ES1 S1T47 NW504 NW536 NWf PR02 PSC); [exists hw2; exact HC2| |].
      - change (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) with (ac_s1 F + 504). rewrite SH12. exact SH1.
      - change (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) with (ac_s1 F + 504). intros X. apply SW12. apply WM1. exact X. }
    assert (FP2 : fpA F RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG2 RNG _ _ m AOKs HP FPLE2 FP).
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & FFK2 & FV2 & FVS2 & FFR2 & FFRS2).
    assert (AF2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d2).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact (mf_of_mfA _ _ _ MF2)|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
    (* ==== target_run+0x1a54: s == NULL -> +0x2484 (s4 = 2 ; the tail) | deflateReset(s) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (au13_s2 FR2 fc2 (ac_sp F) (ac_s1 F) (V_A F) _ RNG2 m2 pv); [exact PVR| |].
    - (* ===== want_def gave NULL: the accounting tail with rc 2 ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      change DSL_SKIP with 2.
      change (wz AU_ACCT) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP).
      eapply (acct_exitA13 F RNG RNG2 d d2 m m2 st2 c2 2 2); [lia| reflexivity| exact FPLE2|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
      refine (conj AOK (conj ES1 (conj S1T (conj FP2 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC2 (conj PSL2 (conj PSC2
                (conj PRA2 (conj DI2 (conj AF2 FRM2))))))))))))))); lia.
    - (* ===== the stream at pv: deflateReset, dsl_hset on Z_OK, the note ===== *)
      intros PNZ.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2). cbv beta iota in HW2. subst hw2.
      subst pv. set (pv := nthN slot (pws c2) 0) in *.
      cbv beta iota.
      (* ---- the invariant at m2, opened; the room for deflateReset ---- *)
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG2 d2 st2 m2 c2) MC2)
        as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & SPC2 & MI2
                         & STK2 & AUX2 & RT2 & SZS2 & SW2 & SZV2 & GS2 & VH2 & PEN2).
      destruct (stk_room_subA m2 (ac_sp F) ARM_STACK_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.RESET_STACK_A
                  ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.RESET_STACK_A; lia)
                  ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia) SZS2 SW2) as (SZRS & _).
      (* ==== target_run+0x1a5c: deflateReset(s) (         's AU site: the slot re-filed at the OLD n) ==== *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
      { eapply (DRESET F RNG2 d2 st2 m2 c2 slot z ds hnv);
          first [ exact AOKs | exact FP2 | exact MC2 | exact DI2 | exact SLT | exact NTH2 | exact SZRS | exact FRM2
                | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
      cbv beta. intros ms3 PO3.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.dreset_postA_r2 in PO3.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER.
      cbv beta iota zeta in PO3.
      destruct PO3 as (u0 & u1 & u2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & u3 & u4 & u5 & u6 & fc3 & m3 & -> & FRM3 & RCR & MC3 & DI3 & PR23).
      set (e3 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}) in *.
      set (d3 := sd_h d2 (set_nthN slot (d_h d2) e3)) in *.
      assert (NTH3 : nthN slot (d_h d3) h_empty = e3).
      { subst d3. cbn [d_h sd_h]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.nthN_set_nthN_sameA.
        rewrite (vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI2)). lia. }
      (* the hn word at m3 (deflateReset keeps everything outside V) *)
      assert (C3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 (ac_s1 F + 504) [C8 (wz hnv)]).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_cell_keepA;
          first [exact LR_FRAMEc | exact GS_FRAME | exact AOKs | exact PR23 | exact HC2 | lia]. }
      match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ ?QQ _ => set (Q3 := QQ) end.
      (* ==== the join at N (target_run+0x1a84): the model's hstore, the note, s5 / s8 reloaded, the clamped tail ==== *)
      assert (TAIL : forall n4 (c4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (m4 : mem) (FR4 : bvmap 5 word) (fc4 : bv 32)
                            (y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
                n4 = (if zr_rc zr =? Z_OK then Z.land hnv (Z.lnot DEF_USED) else hnv) ->
                MemInvAc LIB hp AI glob_shzA F RNG2
                  (sd_h d2 (set_nthN slot (d_h d2) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := n4 |})) st2 m4 c4 ->
                pws c4 = pws c2 -> presFA AI F (winVA F) m3 m4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc4 ->
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG2 Q3
                  (MS (mkR y1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
                           (wz (zr_rc zr mod 2^64)) (wz pv) (wz (V_A F + 192)) (wz (ac_fr F + 160)) (wz (Z.of_N 13))
                           (wz (shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576)) x28 x29 x30 x31)
                      FR4 (wz AU13_N) fc4 None m4 (seg_rom psegs))).
      { intros n4 c4 m4 FR4 fc4 y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 EN4 MC4 PWS4 PR34 FRM4.
        set (d4 := sd_h d2 (set_nthN slot (d_h d2) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := n4 |})) in *.
        assert (N4R' : 0 <= n4 < 2^64).
        { rewrite EN4. destruct (zr_rc zr =? Z_OK); [| exact HNR].
          change (Z.lnot DEF_USED) with (-257).
          assert (E : Z.land hnv (-257) = Z.land hnv (-257) mod 2^64).
          { rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc.
            rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
          rewrite E. apply Z.mod_pos_bound. lia. }
        assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := n4 |}).
        { subst d4. cbn [d_h sd_h]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.nthN_set_nthN_sameA.
          rewrite (vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI2)). lia. }
        (* ---- the invariant at m4, opened ---- *)
        destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG2 d4 st2 m4 c4) MC4)
          as (LA4 & LBL4 & errv4 & MO4).
        pose proof MO4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4 & SPC4 & MI4
                           & STK4 & AUX4 & RT4 & SZS4 & SW4 & SZV4 & GS4 & VH4 & PEN4).
        (* ---- the frame from m to m4 ---- *)
        assert (PR24 : presFA AI F (winVA F) m2 m4)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR23| exact PR34]).
        assert (PR04 : presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504)) m m4).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR02|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR24]. intros x X. left. exact X. }
        pose proof (pslotsA_presFA_hn AI F _ m m4 ES1 S1T47 NW480 PR04 PSL) as PSL4.
        pose proof (shoff_slotA F m4 PSL4) as C392.
        (* ---- the slot's stream at m4: its word in a payload block, its adler word and that word's shadow ---- *)
        destruct LR4 as (HA4 & LX4). pose proof LX4 as (_ & (_ & SLR4) & _).
        pose proof (SLR4 (N.to_nat slot) ltac:(lia)) as SL4.
        rewrite <- !nthN_nth, PWS4, NTH4 in SL4. change (nthN slot (pws c2) 0) with pv in SL4.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA in SL4. cbn [h_kind h_p h_n] in SL4.
        destruct SL4 as (_ & _ & ILA4 & SREP4).
        destruct ILA4 as ([[ps4 As4] ns4] & INsblk4 & EPV4 & SBSZ4).
        unfold ab3_addr, ab3_size in EPV4, SBSZ4. cbn [fst snd] in EPV4, SBSZ4.
        assert (INs4 : In (ps4, As4, ns4) (ac_lb F ++ LA4 ++ LBL4)).
        { apply in_or_app; right; apply in_or_app; left.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_lib_arenaA.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.pay_arenaA_sub. exact INsblk4. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA4 LBL4 m4 _ HP4 INs4) as (_ & _ & SB4).
        unfold ab3_addr, ab3_size in SB4. cbn [fst snd] in SB4.
        assert (IN4B : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap ps4) As4 ns4)
                          (map to_ablock (ac_lb F ++ LA4 ++ LBL4) ++ ac_fk F)).
        { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap ps4) As4 ns4) with (to_ablock (ps4, As4, ns4)).
          apply in_or_app; left; apply in_map; exact INs4. }
        apply SREP_DA in SREP4.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA0_hz in SREP4.
        destruct SREP4 as (dsq & _ & (Sq & pq & ghq & AT4) & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz in AT4.
        destruct AT4 as (ZS4 & EPS4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SHS4 & _)).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA in ZS4.
        destruct ZS4 as (_ & _ & _ & _ & _ & _ & _ & CAD & _ & _ & _ & _ & ADR & _ & PV0 & PV8 & PVH).
        rewrite EPS4 in SHS4.
        pose proof (shz0_at96A m4 pv PV8 ltac:(lia) SHS4) as SH96.
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ _ ps4 As4 ns4 (pv + 96) 8 HP4 IN4B
                    ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RQ96 & RQS96).
        assert (RS96 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG2 (shadow_of (pv + 96)) 1).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RQS96.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RQS96| |];
            unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV0 PV8;
            Z.div_mod_to_equations; lia. }
        (* ==== target_run+0x1a84: s & 7 (UBSan), shadow(s + 96) (ASan), s4 := (rc != 0), dsl_note(V, fmt, rc, adler) ==== *)
        eapply (au13_n FR4 fc4 (ac_sp F) (ac_s1 F) (V_A F) _ RNG2 m4 pv (zr_rc zr mod 2^64) (zs_adler (zr_strm zr)));
          [ lia | lia | lia | lia | exact PV8 | apply Z.mod_pos_bound; lia | exact C392
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia]
          | exact CAD | exact RQ96 | exact SH96 | exact RS96 | ].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. unfold Q3. cbn [fst snd]. rewrite ER. cbv beta iota zeta.
        (* ---- the model's hstore: the slot re-filed at n4 (the state the sites closed the invariant at) ---- *)
        unfold ZArmsGen.hstore. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_modify_bind. cbv beta.
        rewrite <- EN4. fold d4.
        assert (MF04 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 6 d d4).
        { replace 6 with (6 + 0) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
            [exact (mf_of_mfA _ _ _ MF2)| subst d4; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_mf0;
                                          exact (mf_of_mfA _ _ _ MF2)| lia| lia]. }
        assert (DI4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d4).
        { subst d4. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.hstore_dinv;
            [exact DI2| reflexivity| unfold K_DEF; lia| exact N4R']. }
        assert (PC4 : d_pc d4 <= d_fe d4) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF04).
        assert (OB4 : d_out_bytes d4 + 239 < 2^63).
        { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF04).
          pose proof ROOM0 as (RM1 & RM2 & RM3).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3.
          lia. }
        (* ==== the note (         's AU note site): "def_reset rc=%d adler=%08lx\n" ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (NSITE F RNG2 d4 st2 m4 c4 ZF_def_reset_r2 (reset_line_r2 (zr_rc zr) (zs_adler (zr_strm zr)))
                    [PA_i (zr_rc zr); PA_lu (zs_adler (zr_strm zr))] AU_FMT_def_reset (ac_sp F) []);
            [ exact AOKs | exact FP2 | exact MC4
            | first [exact SMF0 | exact SMF3x | exact SMF32] | first [exact SMF3x | exact SMF0 | exact SMF32]
            | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A; lia
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
            | clear - A32; Z.div_mod_to_equations; lia
            | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil; lia
            | vm_compute; reflexivity
            | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA app];
              rewrite !Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64);
              split; [split; [exact RCR| rewrite Zmod_mod; apply mod64_mod32SD]|];
              split; [split; [exact ADR| apply Z.mod_small; exact ADR]| exact I]
            | unfold reset_line_r2, DslZlib.nl; apply zline_def_reset_r2; [exact RCR| exact ADR]
            | vm_compute; reflexivity
            | apply reset_line_r2_len | apply reset_line_r2_bytes | exact OB4 | exact FRM4 ]. }
        cbv beta. intros [[] d5n] st5 RNG5 ms5 (FPLE5 & PO5).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO5.
        destruct PO5 as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & FR5 & fc5 & m5 & -> & FRM5
                         & Ed5 & MC5 & PR45 & MU5 & WM5 & KP5).
        cbn [snd] in Ed5. subst d5n. cbn [fst snd]. cbv beta.
        set (l1 := reset_line_r2 (zr_rc zr) (zs_adler (zr_strm zr))) in *.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l1 d4)
          with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d4) in *.
        match type of MC5 with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc _ _ _ _ _ _ _ _ _ ?c =>
          set (c5 := c) in * end.
        assert (LL1 : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l1 <= 239) by (subst l1; apply reset_line_r2_len).
        assert (DI5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d4))
          by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv; [lia| lia| exact DI4]).
        assert (MF05 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 7 d
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d4)).
        { replace 7 with (6 + 1) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
            [exact MF04| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf; [lia| exact PC4]| lia| lia]. }
        assert (AF5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d4)).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame; [exact MF05|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia. }
        assert (FP5 : fpA F RNG5)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG2 RNG5 RNG5 _ st5 m5 _
                      AOKs MC5 FPLE5 FP2).
        pose proof FP5 as (FSTK5 & _).
        assert (FPK5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG5)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE2| exact FPLE5]).
        (* ---- the window from m to m5; the slots, the scratch (the hn word's cell and shadow byte kept) ---- *)
        assert (PR05 : presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.hnWinA F (ac_s1 F + 504)) m m5).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR04|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR45]. intros x X. left. exact X. }
        pose proof (pslotsA_presFA_hn AI F _ m m5 ES1 S1T47 NW480 PR05 PSL) as PSL5.
        assert (PRA5 : presFA AI F (winArmA F) m m5).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen; [| exact PR05].
          intros x [X|[_ X]]; [left; exact X| right; right; right; right; left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; lia]. }
        assert (PR25 : presFA AI F (winVA F) m2 m5)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans; [exact PR24| exact PR45]).
        assert (C5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m5 (ac_s1 F + 504) [C8 (wz hnv)]).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_cell_keepA;
            first [exact LR_FRAMEc | exact GS_FRAME | exact AOKs | exact PR25 | exact HC2 | lia]. }
        destruct (hn_sh_eqA AI F m2 m5 (ac_s1 F + 504) AOK PR25 ltac:(lia) ltac:(lia)) as (SH25 & SW25).
        assert (PSC5 : pscratchA F m5).
        { eapply (pscratchA_presFA_hn AI F _ m m5 AOK ES1 S1T47 NW504 NW536 NWf PR05 PSC); [exists (wz hnv); exact C5| |].
          - change (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) with (ac_s1 F + 504).
            rewrite SH25, SH12. exact SH1.
          - change (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) with (ac_s1 F + 504).
            intros X. apply SW25, SW12, WM1. exact X. }
        (* ==== ret (rc_okZ rc); target_run+0x1ac8: s5 / s8 reloaded ; j +0x35e4 (the clamped tail, acct_post_r2) ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
        pose proof (f160_slotA F m5 PSL5) as C368.
        eapply (au13_x FR5 fc5 (ac_sp F) (ac_s1 F) (V_A F) _ RNG5 m5 (ac_fr F + 160));
          [lia| lia| exact C368| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK5| lia| lia]|].
        change (wz AU_ACCT) with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP).
        eapply (acct_exitA13 F RNG RNG5 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l1 d4) m m5 st5 c5
                  (if zr_rc zr mod 2^64 =? 0 then 0 else 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ (zr_rc zr)));
          [ destruct (zr_rc zr mod 2^64 =? 0); lia
          | rewrite (rc_okZ_modA (zr_rc zr) RCR), rc_okZ_casesSD; destruct (zr_rc zr =? 0); reflexivity
          | exact FPK5 | ].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
        refine (conj AOK (conj ES1 (conj S1T (conj FP5 (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC5 (conj PSL5 (conj PSC5
                  (conj PRA5 (conj DI5 (conj AF5 FRM5)))))))))))))));
          [rewrite rc_okZ_casesSD; destruct (zr_rc zr =? 0); lia| lia]. }
      (* ==== target_run+0x1a60: s2 := rc ; rc != 0 -> N | dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED) ==== *)
      rewrite (wz_mod64A (zr_rc zr)).
      assert (RCR6 : 0 <= zr_rc zr mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
      eapply (au13_r FR2 fc3 (ac_sp F) (ac_s1 F) (V_A F) _ RNG2 m3 pv (zr_rc zr mod 2^64) hnv);
        [ lia | lia | exact RCR6 | exact HNR | exact C3
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| lia| lia] | | ].
      + (* ===== rc != 0: the model files the reset stream at the old n ===== *)
        intros RC1.
        assert (RCN : (zr_rc zr =? Z_OK) = false).
        { apply Z.eqb_neq. unfold Z_OK. intros E0. rewrite E0 in RC1. cbn in RC1. lia. }
        eapply (TAIL hnv c2 m3 FR2 fc3); [rewrite RCN; reflexivity| exact MC3| reflexivity| apply presFA_reflA| exact FRM3].
      + (* ===== rc == 0: dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED) (         's AU site), the n cleared first (         ) ===== *)
        intros RC0.
        assert (RCZ : zr_rc zr = 0) by (clear - RC0 RCR; Z.div_mod_to_equations; lia).
        assert (RCB : (zr_rc zr =? Z_OK) = true) by (rewrite RCZ; reflexivity).
        assert (STS : ds_status ds' = INIT_STATE \/ ds_status ds' = GZIP_STATE).
        { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_deffU.reset_m_init ds (mkZCall [] 0 z)) as RS. rewrite ER in RS.
          cbn in RS. apply RS. exact RCZ. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepDefA.minvc_hn_clearA srep_defA srep_infA trepA tfpA REPL
                      hp AI glob_shzA F RNG2 d3 st2 m3 c2 slot (zr_strm zr) ds' hnv MC3 SLT NTH3 HNR STS) as MR3.
        destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG2 d3 st2 m3 c2) MC3)
          as (LA3 & LBL3 & errv3 & MO3).
        pose proof MO3 as (_ & _ & _ & _ & _ & _ & LR3 & _).
        assert (N4R : 0 <= Z.land hnv (Z.lnot DEF_USED) < 2^64).
        { change (Z.lnot DEF_USED) with (-257).
          assert (E : Z.land hnv (-257) = Z.land hnv (-257) mod 2^64).
          { rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc.
            rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
          rewrite E. apply Z.mod_pos_bound. lia. }
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
        { eapply (HSITE F RNG2 d3 st2 m3 c2 slot
                    {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.land hnv (Z.lnot DEF_USED) |} pv);
            first [ exact AOKs | exact FP2 | exact MR3 | exact SLT | reflexivity | exact FRM3
                  | (rewrite NTH3; reflexivity)
                  | (intros j Hj Kj; apply (first_defA m3 d3 (pws c2) LA3 LBL3 slot LR3 SLT); [rewrite NTH3; discriminate| exact Hj| exact Kj])
                  | (apply LR_HP_SOME; exact PVP) | lia
                  | (cbn [h_kind h_n]; first [exact N4R | unfold K_DEF; lia])
                  | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
        cbv beta. intros ms4 PO4.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_postA_r2 in PO4. cbv zeta in PO4.
        destruct PO4 as (y1 & y5 & y6 & y7 & y10 & y11 & y15 & y16 & y17 & y28 & y29 & m4 & -> & MC4 & PWS4 & PR34).
        assert (ED4 : sd_h d3 (set_nthN slot (d_h d3)
                         {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.land hnv (Z.lnot DEF_USED) |})
                      = sd_h d2 (set_nthN slot (d_h d2)
                         {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.land hnv (Z.lnot DEF_USED) |})).
        { subst d3. cbn [d_h sd_h]. rewrite set_nthN_twiceA. reflexivity. }
        rewrite ED4 in MC4.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even AU13_N) by (unfold AU13_N; first [lia | reflexivity]).
        eapply (TAIL (Z.land hnv (Z.lnot DEF_USED)) _ m4 FR2 fc3);
          [rewrite RCB; reflexivity| exact MC4| exact PWS4| exact PR34| exact FRM3].
  Qed.
End Arm13A.

(* ===================================================================== *)
(** ** THE ROW (RA-1 edition 2): AU_A13_stmt at the instance LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA
       ZtRepA.tfpA / LibRepA.hpA. dreset_A_r2 above stays at the free srep_* / hp; here the sites and laws are the same texts at
       the instance, SREP_DA is iff_refl, LR_HP_SOME is hpA's definition, REPL is          's LibRepFullA.rep_lawsA_full, and the
       B form comes by ArmBudA.arm_stmtAxB_of0 with my bud_keep_13A / blk_keep_13A (from Z13; as          's AU_A16_proof) *)
(* ===================================================================== *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section Arm13AI.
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
  Hypothesis Z13 : zstepD 13%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op13_r2.op_def_reset_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis LR_VM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACI_FILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACI_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  Hypothesis WSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  Hypothesis DRESET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.deflateReset_siteO_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis ACCT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt LIBA HPA AI glob_shzA.
  Hypothesis HSITE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_siteA_r2_stmt LIBA HPA AI glob_shzA.

  Theorem AU_A13_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A13.AU_A13_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
                           AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A13.AU_A13_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0;
      [ exact (bud_keep_13A RESV zstepD zkill_def zkill_inf zser_def zser_inf Z13)
      | exact (blk_keep_13A RESV zstepD zkill_def zkill_inf zser_def zser_inf Z13) |].
    eapply dreset_A_r2;
      first [ eassumption | exact (fun _ _ _ _ _ _ => iff_refl _) | (intros o pv H; exact H)
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full ].
  Qed.
End Arm13AI.
