(*                      (api r2          ASAN+UBSAN, pin                     , lps         ): THE MACHINE WALK of arm 0 (OP_INFO)
   inlined in the r2 AU target_run, for row AU_A00 (             ; statement                 , ArmStmtA.arm_stmtAxB 0). The r2 AU
   arm runs the r2 UBSan arm's code order (         's U_A00_walk: u0_h / u0_s6 / u0_s8) with the AU register file
   (ArmStmtA.arm_regsA: s1 = the slot base, s10 = V, s4 = rc, s6 = op) in the AU walk form (LibA/ExecF.evtF over the footprint
   RNG, the 11-15 AU arms' form:       Both/DUA/Sp/A_tr_IAW.v). Callee walks are Section hypotheses (RULING R3 /     , AU sites
                    *_r2.v). r2 AU listing (symbol + offset;           dis/target_run.au.dis):
     target_run+0x6d4 jal zlibVersion ; mv s2,a0 ; jal zlibCompileFlags ; mv s3,a0 ; mv a0,s10 ; jal dsl_u32            (au0_h)
     target_run+0x6ec ld a1,224(s1) (slot ASpFrame.ta_kfffff =        ) ; and a0,a0,a1 ; jal compressBound ; mv a3,a0 ;
                      a1 := the info format (AddrAU.p_target_run__6fc) ; mv a0,s10 ; mv a2,s3 ; jal dsl_note             (au0_h)
     target_run+0x710 bnez s2 (taken: zlibVersion's string) ; mv a0,s2 ; jal __interceptor_trampoline_strlen ; mv a4,a0 ;
                      a1 := "  version" (AddrAU.p_target_run__724) ; mv a0,s10 ; li a2,0 ; mv a3,s2 ; jal dsl_report     (au0_s6)
     target_run+0x73c j +0x282c ; li s4,0 ; j +0x35f0 (the AU accounting tail, sites/au/acct_tailK_r2 tail_generic_r2)    (au0_s8)
   RAW MACHINE LEVEL: no model; the core (AU_A00_lib / AU_A00_proof) composes these with the note / report sites. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc Deflate.
Import -(notations) ZIface ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2 dsl_u32_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint walk kit (re-exports LibA/StepF) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module SZV := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibVersion_seg_r2.
Module SZF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zlibCompileFlags_seg_r2.
Module SCB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.compressBound_seg_r2.
Module SU32 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u32_specA_r2.

Definition AU0_ENTRY : Z := (addr! (AddrAU.f_target_run + 0x6d4)).      (** = ArmStmtA.A_ARM_ENTRY 0 *)
Definition AU0_RET_U32 : Z := (addr! (AddrAU.f_target_run + 0x6ec)).    (** ra of the jal dsl_u32 *)
Definition AU0_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0x710)).   (** ra of the jal dsl_note *)
Definition AU0_RET_REP : Z := (addr! (AddrAU.f_target_run + 0x73c)).    (** ra of the jal dsl_report *)
Definition AU0_RET_STRLEN : Z := (addr! (AddrAU.f_target_run + 0x720)). (** ra of the jal __interceptor_trampoline_strlen *)
Definition AU0_TAIL_GENERIC : Z := (addr! (AddrAU.f_target_run + 0x35f0)). (** = sites/au acct_tailK_r2.A_TAIL_GENERIC *)
Definition AU0_NOTE : Z := AddrAU.f_dsl_note.
Definition AU0_REPORT : Z := AddrAU.f_dsl_report.
Definition AU0_FMT : Z := AddrAU.d___str__37.          (** "info flags=%08lx cbound=%lu\n" (auipc at +0x6fc, add -376) *)
Definition AU0_STR_VERSION : Z := AddrAU.d___str__38.  (** "  version" (auipc at +0x724, add -352) *)

Ltac ret_evenA :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?a)] => rewrite (ret_pc_even a) by (cbn; lia) end.

(** a       for a first build: what the stepper left (the tag is a number) *)
Ltac au0_probe tag :=
  idtac "AU0-PROBE"; idtac tag;
  lazymatch goal with |- evtF _ _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end; fail 1.

(** the 20-bit length the arm passes to compressBound *)
Lemma land20_rangeA : forall x, 0 <= Z.land x 1048575 < 2^20.
Proof.
  intros x. change 1048575 with (Z.ones 20). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound x (2^20) ltac:(lia)). lia.
Qed.

Section Arm0WalkA.
  Context {rc : runConstT}.
  Hypothesis zlibVersion_seg_r2 : SZV.zlibVersion_seg_r2_stmt.
  Hypothesis zlibCompileFlags_seg_r2 : SZF.zlibCompileFlags_seg_r2_stmt.
  Hypothesis compressBound_seg_r2 : SCB.compressBound_seg_r2_stmt.
  Hypothesis dsl_u32_specA_r2 : SU32.dsl_u32_specA_r2_stmt.

  (* ===================================================================== *)
  (** ** target_run+0x6d4 .. the note's call                               *)
  (* ===================================================================== *)
  Lemma au0_h : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (SP S1 vA : Z) (v : vmc) (P : list byte) (lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (* the dsl_u32 site's premises at the call's sp = SP *)
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre vA v P ->
    stk psegs m lo SP -> lo + 48 <= SP -> ATOP <= lo ->
    (SP <= vA \/ vA + VSIZE <= SP - 48) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAU.img_hi <= vA ->
    LibA.ExecF.rng RNG lo (SP - lo) -> LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    LibA.ExecF.rng RNG vA VSIZE -> LibA.ExecF.rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    LibA.ExecF.rng RNG (mv_prog v) (mv_prog_len v) ->
    LibA.ExecF.rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (* the band slot s1 + 224 =        , kept by dsl_u32 (above its window), and in the footprint *)
    SP <= S1 -> rw_cells psegs m (S1 + 224) [C8 (Z_to_bv 64 0xfffff)] -> LibA.ExecF.rng RNG (S1 + 224) 8 ->
    S1 + 232 <= 2^64 -> vA + VSIZE <= SP ->   (* V in a fake frame below the floor (actx_okA) *)
    (forall (m' : word -> option byte) (y14 y15 y16 y17 : word),
       VAT psegs m' vA (set_pc v (u32_pc v P)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> stk psegs m' lo SP ->
       shbase_ok psegs m' -> shz0 psegs m' vA VSIZE -> shz psegs m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24); (SP - 48, SP)] m m' -> wmono psegs m m' ->
       LibA.ExecF.evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 AU0_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1)
                  (Z_to_bv 64 vA) (Z_to_bv 64 AU0_FMT) (Z_to_bv 64 zlibCompileFlags_m)
                  (Z_to_bv 64 (compressBound_m (Z.land (u32_val v P) 1048575)))
                  y14 y15 y16 y17 (Z_to_bv 64 SZV.A_ZVERSION) (Z_to_bv 64 zlibCompileFlags_m)
                  x20 x21 x22 x23 x24 x25 (Z_to_bv 64 vA) x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AU0_NOTE) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 vA) x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AU0_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros V PB MI PRE ST LO LOA SEPV PLO PLEN SHB SZV0 SZP AMV AMP VIM RSTK RIMG RV RVS RP RPS S1H C224 R224 S1B VBL K.
    unfold AU0_ENTRY, AU0_RET_NOTE, AU0_NOTE, AU0_FMT in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    (* jal zlibVersion *)
    zstep. eapply zlibVersion_seg_r2. ret_evenA.
    (* mv s2,a0 ; jal zlibCompileFlags *)
    zstep. zstep. eapply zlibCompileFlags_seg_r2. ret_evenA.
    (* mv s3,a0 ; mv a0,s10 ; jal dsl_u32 *)
    zstep. zstep. zstep.
    first [ eapply LibA.ExecF.evtF_cut;
            [ eapply (dsl_u32_specA_r2 RNG SP vA v P lo m F fc);
              [exact V| exact PB| exact MI| exact PRE| exact ST| exact LO| exact LOA| exact SEPV| exact PLO| exact PLEN
              | exact SHB| exact SZV0| exact SZP| exact AMV| exact AMP| exact VIM| exact RSTK| exact RIMG| exact RV| exact RVS
              | exact RP| exact RPS]
            | ]
          | au0_probe 1 ].
    cbv beta. intros ms' PO. unfold SU32.dsl_u32_postA in PO.
    destruct PO as (z1 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1 & SHB1 & SZV1 & SZP1).
    ret_evenA.
    assert (C224' : rw_cells psegs m1 (S1 + 224) [C8 (Z_to_bv 64 0xfffff)])
      by (eapply rw_cells_transport; [exact C224| exact MU1| exact WM1| cbn; unfold VSIZE in VBL; lia]).
    pose proof (u32_bounds (mv_frame_end v) P (mv_pc v) PCFE) as (UR & _).
    fold (u32_val v P) in UR.
    (* ld a1,224(s1) ; and a0,a0,a1 ; jal compressBound *)
    zstep. zstep. zstep.
    first [ eapply (compressBound_seg_r2 _ _ (Z.land (u32_val v P) 1048575)); [apply land20_rangeA|]
          | au0_probe 2 ].
    intros y11 y12 y13. ret_evenA.
    (* mv a3,a0 ; auipc a0 ; add a1,a0,lo ; mv a0,s10 ; mv a2,s3 ; jal dsl_note *)
    do 6 zstep.
    first [ exact (K m1 z14 z15 z16 z17 V1 PB1 MI1 ST1 SHB1 SZV1 SZP1 MU1 WM1) | au0_probe 3 ].
  Qed.

  (* ===================================================================== *)
  (** ** target_run+0x710: bnez s2 (taken) ; strlen(the version string) ; the report's arguments ; jal dsl_report *)
  (* ===================================================================== *)
  (** the strlen run is taken as given at its entry (the core gets it from CalleeF6a.strlen_run6aF); its post is
      CalleeF6a.strlenF_post (a0 = the length; the frame registers kept; memory as agree_out / mem_inv) *)
  Lemma au0_s6 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (SP S1 vA len : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= len < 2^64 -> 0 <= SP < 2^64 ->
    LibA.ExecF.evtF psegs RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.strlenF_post (Z_to_bv 64 AU0_RET_STRLEN) (Z_to_bv 64 SP) x3 x4
         x8 (Z_to_bv 64 S1) (Z_to_bv 64 SZV.A_ZVERSION) x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 vA) x27 F fc m len)
      (MS (mkR (Z_to_bv 64 AU0_RET_STRLEN) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 SZV.A_ZVERSION)
               x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 SZV.A_ZVERSION) x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 vA) x27
               x28 x29 x30 x31)
          F (Z_to_bv 64 AddrAU.f___interceptor_trampoline_strlen) fc None m (seg_rom psegs)) ->
    (forall (m' : word -> option byte) (z5 z6 z7 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (stk_out SP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) m m' ->
       stk_shz0 psegs m' SP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK -> (forall x, m x <> None -> m' x <> None) ->
       mem_inv psegs m' ->
       LibA.ExecF.evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 AU0_RET_REP) (Z_to_bv 64 SP) x3 x4 z5 z6 z7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 vA)
                  (Z_to_bv 64 AU0_STR_VERSION) (Z_to_bv 64 0) (Z_to_bv 64 SZV.A_ZVERSION) (Z_to_bv 64 len) z15 z16 z17
                  (Z_to_bv 64 SZV.A_ZVERSION) x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 vA) x27 z28 z29 z30 z31)
             F (Z_to_bv 64 AU0_REPORT) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 SZV.A_ZVERSION) x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 vA) x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AU0_RET_NOTE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LR SPR SL K.
    unfold AU0_RET_NOTE, AU0_RET_STRLEN, AU0_RET_REP, AU0_REPORT, AU0_STR_VERSION in *.
    assert (AR : 0 < SZV.A_ZVERSION < 2^64) by (unfold SZV.A_ZVERSION; lia).
    (* bnez s2 (taken) *)
    zstep. try first [br_t G; try clear G| if_true].
    (* mv a0,s2 ; jal __interceptor_trampoline_strlen *)
    zstep. zstep.
    first [ eapply LibA.ExecF.evtF_cut; [exact SL| ] | au0_probe 4 ].
    cbv beta. intros ms' PO. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.strlenF_post in PO.
    destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & AO2 & SZ2 & MP2 & MI2).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with psegs.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in SZ2, MI2.
    rewrite unsigned_lit in AO2, SZ2 by lia.
    ret_evenA.
    (* mv a4,a0 ; auipc a0 ; add a1,a0,lo ; mv a0,s10 ; li a2,0 ; mv a3,s2 ; jal dsl_report *)
    do 7 zstep.
    first [ eapply K; eassumption | au0_probe 5 ].
  Qed.

  (* ===================================================================== *)
  (** ** target_run+0x73c: j +0x282c ; li s4,0 ; j +0x35f0 (the AU accounting tail's fold, rc 0) *)
  (* ===================================================================== *)
  Lemma au0_s8 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    LibA.ExecF.evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27
               x28 x29 x30 x31)
          F (Z_to_bv 64 AU0_TAIL_GENERIC) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
               x28 x29 x30 x31)
          F (Z_to_bv 64 AU0_RET_REP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K.
    unfold AU0_RET_REP, AU0_TAIL_GENERIC in *.
    (* j +0x282c ; li s4,0 ; j +0x35f0 *)
    zstep. zstep. zstep.
    first [ exact K | au0_probe 6 ].
  Qed.
End Arm0WalkA.
