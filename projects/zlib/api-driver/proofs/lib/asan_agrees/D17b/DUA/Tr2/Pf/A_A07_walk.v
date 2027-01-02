(*                      (api r2         , ASan pin          =                            , lps         ): row A_A07 =
   ASan ARM 7 (def_getdict), the MACHINE WALK (      walk first; the proof waits on the ASan proof library). Ported from
   the 11-15         D17b/DUA/Sp/A7_segA.v (replay-free; its eight pieces gdA_s1 .. gdA_t68, footprint form evtF over
   RNG) to the r2 ASan listing (target_run, symbol + offset;                         ):
     +0x10d0 mv a0,s10 ; li a1,0 ; jal want_def                                              (gdA_s1, ra +0x10dc)
     +0x10dc li a1,4 ; sb a1,20(s7) ; sw zero,0(s8) ; li s8,2 ; beqz a0 -> +0x1170          (gdA_s2a)
     +0x10f0 ld a1,464(s1) ; ld a1,52(a1) ; beqz a1 -> +0x1170 ; ld s3,520(s1) ; mv a2,s3 ;
             jal deflateGetDictionary                                                        (gdA_s2b, ra +0x1108)
     +0x1108 lw a3,0(s3) ; mv s2,a0 ; auipc+add a1 = fmt ; mv a0,s10 ; mv a2,s2 ; jal dsl_note (gdA_s3, ra +0x1124)
     +0x1124 bnez s2 -> +0x116c ; lw a4,0(s3) ; lui a0,0x8 ; bltu a0,a4 -> +0x116c ; mv s5,s4 ; ld s4,464(s1) ;
             ld a3,52(s4) ; auipc+add a1 = "  dict" ; mv a0,s10 ; li a2,0 ; jal dsl_report      (gdA_s5, ra +0x1154)
     +0x1154 ld a2,52(s4) ; mv s4,s5 ; lwu a3,0(s3) ; li a1,1 ; mv a0,s10 ; jal keep          (gdA_s6, ra +0x116c)
     +0x116c snez s8,s2                                                                      (gdA_t6c)
     +0x1170 li a0,-8 ; sb a0,20(s7) ; j +0x5660 (the accounting tail)                       (gdA_t70)
   r2 changes from 11-15 (ArmStmtA.arm_regsA): V in s10 (11-15 s11); &dlen = FB + 160 in s8 at the entry (11-15: loaded
   from slot 96(s1)) and reloaded from slot 520(s1) (aflo_cells: FB + 160) into s3; rc in s8 (11-15 s6); sc_dict =
   [[s1 + 464] + 52] (slot 464 = ASpFrame.A_SCD_BASE, A_SCD_BASE + 52 = AddrA.d_sc_dict; 11-15 [[s1 + 440] - 1972]); the
   report keeps the op index s4 in s5 (mv s5,s4 / mv s4,s5); the exit +0x5660 (11-15 the clamp entry +0x58e8). The same
   shadow byte 20 of the fake frame's shadow, unpoisoned (4) and poisoned again (-8). *)
(*                             (     reclaim of A_A07,                     ;           released it        with this text,
           , written and never compiled): THE       EDITION. Changes, nothing else: (1) the local restatements of FpKitA's
   brF_t / brF_f, ShadowKitA's le1_Z and ASegKitA's frameA_facts / snez_int_nzA are dropped, those three kits are imported
   from       (one copy each,    ; FpKitA Exports LibA/StepF); (2) the sc_dict cell is rw_cells, as r2's
   ArmStmtA.scratch_okA states it (11-15 took ro_cells;          's A_A17_walk did the same for arm 17); (3) the listing
   re-checked against the pin (                          +                43 instructions + 0x10d0 .. + 0x1178, then the
   shared tail + 0x5660, no __asan_report site reachable) and the two strings by value (                              at
   + 0x1110 / + 0x1140: AddrA.d___str__47, d___str__48). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.   (* le1_Z ; frameA_facts, snez_int_nzA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (StepF, brF_t / brF_f) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_GD_ENTRY : Z := (addr! (AddrA.f_target_run + 0x10d0)).      (** = op-table word 7 *)
Definition A_GD_RET_WD : Z := (addr! (AddrA.f_target_run + 0x10dc)).     (** ra of [jal want_def] *)
Definition A_GD_CHK : Z := (addr! (AddrA.f_target_run + 0x10f0)).        (** s != NULL: the sc_dict test *)
Definition A_GD_RET_GET : Z := (addr! (AddrA.f_target_run + 0x1108)).    (** ra of [jal deflateGetDictionary] *)
Definition A_GD_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x1124)).   (** ra of [jal dsl_note] *)
Definition A_GD_RET_REPORT : Z := (addr! (AddrA.f_target_run + 0x1154)). (** ra of [jal dsl_report] *)
Definition A_GD_RET_KEEP : Z := (addr! (AddrA.f_target_run + 0x116c)).   (** ra of [jal keep] = the snez *)
Definition A_GD_X70 : Z := (addr! (AddrA.f_target_run + 0x1170)).        (** poison dlen, then the exit *)
Definition A_GD_EXIT : Z := (addr! (AddrA.f_target_run + 0x5660)).       (** the accounting tail *)
(* r2 string names (                         073e37a8: 11-15 __str__48 -> r2 __str__47, __str__49 -> __str__48) *)
Definition A_FMT_def_getdictA : Z := AddrA.d___str__47.                  (** "def_getdict rc=%d n=%u\n" (64-byte global; checked by the walk) *)
Definition A_W_dictA : Z := AddrA.d___str__48.                           (** "  dict" (32-byte global; checked by the walk) *)

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB : Z).                 (* target_run's frame base, V, the fake frame's base *)
  Let SB : Z := Z.shiftr FB 3 + SHB.        (* = shadow_of FB: s7 *)
  Let DL : Z := FB + 160.                   (* &dlen: s8 at the entry, slot 520(s1) *)

  (* the register file (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6): sp = s1 = S1, s7 = SB,
     s10 = V; s6, s9, s11 are not touched by this arm and stay variables *)

  (** [gdA_s1]: a0 = V ; a1 = NULL ; jal want_def *)
  Lemma gdA_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A_GD_RET_WD) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_want_def) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_GD_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_GD_ENTRY, A_GD_RET_WD in *.
    (* mv a0,s10 ; li a1,0 ; jal want_def *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [gdA_s2a]: back from want_def (a0 = s): unpoison dlen (sb 4) ; dlen = 0 (through s8 = &dlen) ; s8 = 2 ;
      s == NULL -> + 0x1170 *)
  Lemma gdA_s2a : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (b20 : byte) (j4 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> amem_rng FB 512 ->
    mem_inv psegs m -> rw_cells psegs m (SB + 20) [C1 b20] -> rw_cells psegs m DL [CB 4 j4] ->
    rng RNG (SB + 20) 1 -> rng RNG DL 4 ->
    (forall m', pv = 0 -> munch [(SB + 20, SB + 21); (FB + 160, FB + 164)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 20) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' DL [C4 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz 4) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_GD_X70) fc None m' (seg_rom psegs))) ->
    (forall m', pv <> 0 -> munch [(SB + 20, SB + 21); (FB + 160, FB + 164)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 20) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' DL [C4 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz 4) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_GD_CHK) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) (wz DL) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_GD_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR AMB MI C20 CD R20 RD KS KC.
    unfold A_GD_RET_WD, A_GD_X70, A_GD_CHK in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB DL.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x10dc))) by (cbn; lia).
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 20, Z.shiftr FB 3 + SHB + 21); (FB + 160, FB + 164)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a1,4 ; sb a1,20(s7) ; sw zero,0(s8) ; li s8,2 ; beqz a0 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_t B2. try clear B2.
      eapply KS; [reflexivity| eassumption| eassumption| eassumption| eassumption| eassumption].
    - brF_f B2. try clear B2.
      eapply KC; [exact P1| eassumption| eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** [gdA_s2b]: s != NULL. a1 = [[S1 + 464] + 52] = sc_dict (nonzero: the scratch layer) ; s3 = [S1 + 520] = &dlen ;
      deflateGetDictionary(s, sc_dict, &dlen) *)
  Lemma gdA_s2b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv D : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < D < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 464) [C8 (wz A_SCD_BASE)] -> rw_cells psegs m (S1 + 520) [C8 (wz DL)] ->
    rw_cells psegs m AddrA.d_sc_dict [C8 (wz D)] ->
    rng RNG (S1 + 464) 8 -> rng RNG (S1 + 520) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A_GD_RET_GET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz D) (wz DL) x13 x14 x15
                              x16 x17 x18 (wz DL) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_deflateGetDictionary) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_GD_CHK) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DR S0 S1H CP CL CD RP RL RIMG K.
    unfold A_GD_CHK, A_GD_RET_GET, A_SCD_BASE in *. subst DL.
    (* ld a1,464(s1) ; ld a1,52(a1) ; beqz a1 ; ld s3,520(s1) ; mv a2,s3 ; jal deflateGetDictionary *)
    zstep. zstep. zstep. brF_f B0. try clear B0.
    zstep. zstep. zstep. exact K.
  Qed.

  (** [gdA_s3]: back from deflateGetDictionary (a0 = rc; s3 = &dlen): a3 = dlen ; s2 = rc ;
      dsl_note(V, "def_getdict rc=%d n=%u\n", rc, n) *)
  Lemma gdA_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (n : Z) (rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= n < 2^31 -> amem_rng FB 512 -> rw_cells psegs m DL [C4 (wz n)] -> rng RNG DL 4 ->
    evtF psegs RNG Q (MS (mkR (wz A_GD_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_def_getdictA) rcw
                              (wz n) x14 x15 x16 x17 rcw (wz DL) x20 x21 x22 (wz SB) x24 x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 (wz DL) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_GD_RET_GET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros NR AMB FR RD K. unfold A_GD_RET_GET, A_GD_RET_NOTE, A_FMT_def_getdictA in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1108))) by (cbn; lia).
    (* lw a3,0(s3) ; mv s2,a0 ; auipc a0 ; add a1 ; mv a0,s10 ; mv a2,s2 ; jal dsl_note *)
    zstep. rewrite (sx32_small n) by lia. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [gdA_s5]: back from the note: rc != 0 -> + 0x116c | (rc = 0, n <= 32768) s5 = s4 ; s4 = [S1 + 464] ;
      dsl_report(V, "  dict", 0, sc_dict, n) *)
  Lemma gdA_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv n D : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcv < 2^31 -> 0 <= n <= 32768 -> 0 < D < 2^64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m DL [C4 (wz n)] -> rw_cells psegs m (S1 + 464) [C8 (wz A_SCD_BASE)] ->
    rw_cells psegs m AddrA.d_sc_dict [C8 (wz D)] ->
    rng RNG DL 4 -> rng RNG (S1 + 464) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (rcv <> 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 (wz rcv) (wz DL) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_GD_RET_KEEP) fc None m (seg_rom psegs))) ->
    (rcv = 0 ->
       evtF psegs RNG Q (MS (mkR (wz A_GD_RET_REPORT) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_W_dictA) (wz 0)
                                 (wz D) (wz n) x15 x16 x17 (wz 0) (wz DL) (wz A_SCD_BASE) x20 x22 (wz SB) x24 x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz rcv) (wz DL) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_GD_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR NR DR AMB S0 S1H FR CP CD RD RP RIMG KE KR.
    unfold A_GD_RET_NOTE, A_GD_RET_REPORT, A_GD_RET_KEEP, A_SCD_BASE, A_W_dictA in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1124))) by (cbn; lia).
    (* bnez s2 *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|R1].
    - subst rcv. brF_f G0. try clear G0.
      (* lw a4,0(s3) ; lui a0,8 ; bltu a0,a4 *)
      zstep. rewrite (sx32_small n) by lia. zstep. zstep. brF_f G1. try clear G1.
      (* mv s5,s4 ; ld s4,464(s1) ; ld a3,52(s4) ; auipc ; add a1 ; mv a0,s10 ; li a2,0 ; jal dsl_report *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      exact (KR eq_refl).
    - brF_t G0. try clear G0. exact (KE R1).
  Qed.

  (** [gdA_s6]: back from the report: a2 = sc_dict (through s4) ; s4 = s5 (the op index back) ; a3 = (u32) dlen ;
      a1 = K_RAW ; a0 = V ; jal keep *)
  Lemma gdA_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (n D : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^31 -> 0 < D < 2^64 -> amem_rng FB 512 ->
    rw_cells psegs m DL [C4 (wz n)] -> rw_cells psegs m AddrA.d_sc_dict [C8 (wz D)] ->
    rng RNG DL 4 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A_GD_RET_KEEP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 1) (wz D) (wz n)
                              x14 x15 x16 x17 x18 (wz DL) x21 x21 x22 (wz SB) x24 x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AddrA.f_keep) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz DL) (wz A_SCD_BASE) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_GD_RET_REPORT)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros NR DR AMB FR CD RD RIMG K. unfold A_GD_RET_REPORT, A_GD_RET_KEEP, A_SCD_BASE in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1154))) by (cbn; lia).
    (* ld a2,52(s4) ; mv s4,s5 ; lwu a3,0(s3) ; li a1,1 ; mv a0,s10 ; jal keep *)
    zstep. zstep. zstep.
    replace (zx32 (wz n)) with (wz n) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
    zstep. zstep. zstep. exact K.
  Qed.

  (** [gdA_t70]: + 0x1170: poison dlen again (sb -8) ; j the accounting tail *)
  Lemma gdA_t70 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b20 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> mem_inv psegs m -> rw_cells psegs m (SB + 20) [C1 b20] -> rng RNG (SB + 20) 1 ->
    (forall m', munch [(SB + 20, SB + 21)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 20) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_GD_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_GD_X70) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB MI C20 R20 K. unfold A_GD_X70, A_GD_EXIT in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 20, Z.shiftr FB 3 + SHB + 21)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,20(s7) ; j *)
    zstep. zstep. rewrite le1_Z. mem_after_store. zstep.
    eapply K; eassumption.
  Qed.

  (** [gdA_t6c]: + 0x116c (the rc != 0 branch, and keep's return): s8 = (rc != 0), rc in s2 ; then [gdA_t70] *)
  Lemma gdA_t6c : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z) (b20 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> amem_rng FB 512 -> mem_inv psegs m -> rw_cells psegs m (SB + 20) [C1 b20] ->
    rng RNG (SB + 20) 1 ->
    (forall m', munch [(SB + 20, SB + 21)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 20) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 (wz r) x19 x20 x21 x22 (wz SB) (wz (if r =? 0 then 0 else 1)) x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A_GD_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz r) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_GD_RET_KEEP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR AMB MI C20 R20 K. unfold A_GD_RET_KEEP in *.
    (* snez s8,s2 *)
    zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K.
      eapply (gdA_t70 Q RNG m b20); [exact AMB| exact MI| exact C20| exact R20|].
      intros m' MU WM MI' C20'. exact (K m' MU WM MI' C20').
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      eapply (gdA_t70 Q RNG m b20); [exact AMB| exact MI| exact C20| exact R20|].
      intros m' MU WM MI' C20'. exact (K m' MU WM MI' C20').
  Qed.
End Seg.
