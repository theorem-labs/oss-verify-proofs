(*                      (row A_A22,             ,           's offer       ; api r2         , ASan pin          =
                              , lps         ): D17b/DUA/Tr2/Pf/A_A22_walk.v = THE MACHINE SEGMENTS OF ARM 22
   (dsl.c OP_INF_SYNC), inlined in target_run on the r2 ASan pin, in the footprint form (evtF over RNG). Symbol plus offset
   only. WALK FIRST (   ): these lemmas name no contract and no callee statement; the arm top waits for the ASan library.
   ROUTE: the 11-15 D17b/DUA/Sp/A22_segA.v (       , replay-free;           's relabel e11 base) at the r2 instructions
   (                       asan target_run 0x1704 0x1814), in the form of Pf/A_A16_walk (659d442c):
     a22A_s1  + 0x1704: a0 = V ; a1 = NULL ; jal want_inf                                          (ra + 0x1710)
     a22A_s2  + 0x1710: s == NULL -> + 0x2ba0 (the skip) ; s2 = s ; a1 = [[S1 + 488] + 4] = sc_in (nonzero; zero also goes
                        to + 0x2ba0) ; stage_bytes(V, sc_in, 8192, K_ZBUF = 2)                          (ra + 0x173c)
     a22A_s3  + 0x173c: the shadow check of s ; s5 = n ; [S1 + 424] := s4 (the op index, parked) ; next_in := sc_in and
                        avail_in := n behind the shadow check of s + 8 ; s3 = s + 8 ; s6 / s8 = the shadow addresses of
                        s / s + 8 ; inflateSync(s)                                                       (ra + 0x178c)
     a22A_s4  + 0x178c: s4 = rc ; the shadow checks of s + 8 and s + 16 ; dsl_note(V, "inf_sync in=%lu rc=%d left=%lu
                        tin=%lu\n", n, rc, avail_in, total_in)                                         (ra + 0x17d8)
     a22A_s5  + 0x17d8: note_msg(V, s)                                                                  (ra + 0x17e4)
     a22A_s6  + 0x17e4: next_in := NULL and avail_in := 0 behind their shadow checks ; s6 = [S1 + 456] (the shadow base) ;
                        s8 = (rc != 0) ; s4 = [S1 + 424] (the op index back) ; j the shared tail + 0x566c (A_tr_tailA)
   The SKIP path (+ 0x2ba0) is the shared tail Pf/A_A16_walk.sdA_skip proves (generic in the op index): not restated (   ).
   WHAT DIFFERS FROM THE 11-15 ARM: r2's arm calls no inflateSyncPoint (11-15 had a segment for it: a22A_s4 there), so the
   note has no sync-point argument (r2's format AddrA.d___str__65, read in the pin: "inf_sync in=%lu rc=%d left=%lu
   tin=%lu\n"; the auipc at + 0x17c0 is AddrA.p_target_run__17c0, - 1768 lands on it); V in s10 (11-15: s11); the op index
   in s4, parked in slot 424 (11-15: s5 in slot 496); the result in s8 (11-15: s6); sc_in = [[S1 + 488] + 4] (ArmStmtA's
   aflo_cells: slot 488 holds AddrA.p_target_run__514, + 4 = AddrA.d_sc_in; 11-15: [[S1 + 464] - 2020]); the shadow base in
   slot 456 (11-15: 512); the skip is r2's + 0x2ba0 (11-15: + 0x2fa8); the call path ends at + 0x566c (11-15: + 0x58f4). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A22_ENTRY     : Z := (addr! (AddrA.f_target_run + 0x1704)).   (** = ArmStmtA.A_ARM_ENTRY 22 *)
Definition A22_RET_WI    : Z := (addr! (AddrA.f_target_run + 0x1710)).   (** ra of [jal want_inf] *)
Definition A22_RET_STAGE : Z := (addr! (AddrA.f_target_run + 0x173c)).   (** ra of [jal stage_bytes] *)
Definition A22_RET_SYNC  : Z := (addr! (AddrA.f_target_run + 0x178c)).   (** ra of [jal inflateSync] *)
Definition A22_RET_NOTE  : Z := (addr! (AddrA.f_target_run + 0x17d8)).   (** ra of [jal dsl_note] *)
Definition A22_RET_NM    : Z := (addr! (AddrA.f_target_run + 0x17e4)).   (** ra of [jal note_msg] *)
Definition A22_SKIP      : Z := (addr! (AddrA.f_target_run + 0x2ba0)).   (** the skip tail (want_inf NULL / no sc_in) *)
Definition A22_OUT       : Z := (addr! (AddrA.f_target_run + 0x566c)).   (** the shared tail (A_tr_tailA.A_T_TAIL) *)
Definition A22_P514      : Z := AddrA.p_target_run__514.                 (** the frame's slot 488: sc_in = [it + 4] *)
Definition A_FMT65       : Z := AddrA.d___str__65.                       (** "inf_sync in=%lu rc=%d left=%lu tin=%lu\n" *)

Section Seg22.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1) and V (s10) *)
  Let sh (x : Z) : Z := Z.shiftr x 3 + SHB.

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6; sp = s1 = S1, s10 = V *)

  (** [a22A_s1]: + 0x1704: a0 = V ; a1 = NULL ; jal want_inf *)
  Lemma a22A_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A22_RET_WI) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_want_inf) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A22_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A22_ENTRY, A22_RET_WI in *.
    (* mv a0,s10 ; li a1,0 ; jal want_inf *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a22A_s2]: + 0x1710, back from want_inf (a0 = s): s == NULL -> + 0x2ba0 ; s2 = s ; a1 = [[S1 + 488] + 4] = sc_in
      (nonzero) ; stage_bytes(V, sc_in, 8192, 2) *)
  Lemma a22A_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv DI : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 < DI < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 488) [C8 (wz A22_P514)] -> rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] ->
    rng RNG (S1 + 488) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A22_SKIP) fc None m (seg_rom psegs))) ->
    (pv <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A22_RET_STAGE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz DI) (wz 8192) (wz 2)
                                 x14 x15 x16 x17 (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_stage_bytes) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A22_RET_WI)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR DIR S0 SH CP CI RP RIMG KS KC.
    unfold A22_RET_WI, A22_SKIP, A22_RET_STAGE, A22_P514 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1710))) by (cbn; lia).
    (* bnez a0 *)
    zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_f B0. try clear B0.
      (* j + 0x2ba0 *)
      zstep. exact (KS eq_refl).
    - brF_t B0. try clear B0.
      (* mv s2,a0 ; ld a0,488(s1) ; ld a1,4(a0) ; bnez a1 *)
      zstep. zstep. zstep. zstep. brF_t B1. try clear B1.
      (* lui a2,0x2 ; li a3,2 ; mv a0,s10 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. exact (KC P1).
  Qed.

  (** [a22A_s3]: + 0x173c, back from stage_bytes (a0 = nw): the shadow check of s ; s5 = n ; [S1 + 424] := s4 ;
      next_in := sc_in and avail_in := n behind the shadow check of s + 8 ; s3 = s + 8 ; s6 / s8 = the shadow addresses
      of s / s + 8 ; inflateSync(s) *)
  Lemma a22A_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv DI : Z) (nw w0 w8 w424 : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 < DI < 2^64 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] -> rw_cells psegs m (S1 + 488) [C8 (wz A22_P514)] ->
    rw_cells psegs m (S1 + 424) [C8 w424] ->
    rw_cells psegs m AddrA.d_sc_in [C8 (wz DI)] ->
    rw_cells psegs m pv [C8 w0; C4 w8] ->
    u8ro psegs m (sh pv) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 8)) [Z_to_bv 8 0] ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG pv 12 -> rng RNG (sh pv) 14 ->
    rng RNG (S1 + 456) 8 -> rng RNG (S1 + 488) 8 -> rng RNG (S1 + 424) 8 ->
    (forall m', munch [(pv, pv + 12); (S1 + 424, S1 + 432)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz DI); C4 nw] -> rw_cells psegs m' (S1 + 424) [C8 x20] ->
       forall (y11 : word),
       evtF psegs RNG Q (MS (mkR (wz A22_RET_SYNC) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) y11 (wz SHB) x13 x14 x15
                                 x16 x17 (wz pv) (wz (pv + 8)) x20 nw (wz (sh pv)) x23 (wz (sh (pv + 8))) x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrA.f_inflateSync) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) nw x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A22_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH DIR MI C456 C488 C424 CI C0 SH0 SH8 RIMG R0 RS0 R456 R488 R424 K.
    unfold A22_RET_STAGE, A22_RET_SYNC, A22_P514, sh, zsblkS in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x173c))) by (cbn; lia).
    pose proof (munch_refl [(pv, pv + 12); (S1 + 424, S1 + 432)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    sh1 SH0.
    (* srl s6,s2,3 ; ld a2,456(s1) the shadow base ; add s6,s6,a2 ; lbu a1 shadow(s) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. brF_t0 G0.
    (* mv s5,a0 ; sd s4,424(s1) ; ld a0,488(s1) ; ld a0,4(a0) sc_in ; add s3,s2,8 ; srl s8,s3,3 ; sd a0,0(s2) ;
       add s8,s8,a2 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    sh1 SH8.
    (* lb a0 shadow(s + 8) ; beqz ; sw s5,8(s2) ; mv a0,s2 ; jal inflateSync *)
    zstep. zstep. brF_t0 G1. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [a22A_s4]: + 0x178c, back from inflateSync (a0 = rc1w): s4 = it ; the shadow checks of s + 8 (through s8) and
      s + 16 ; dsl_note(V, .str.65, n (s5), rc (s4), avail_in, total_in) *)
  Lemma a22A_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv ai : Z) (nw rc1w w16 : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= ai < 2 ^ 32 ->
    rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (pv + 8) [C4 (wz ai)] -> ro_cells psegs m (pv + 16) [C8 w16] ->
    u8ro psegs m (sh (pv + 8)) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 16)) [Z_to_bv 8 0] ->
    rng RNG pv 24 -> rng RNG (sh pv) 14 -> rng RNG (S1 + 456) 8 ->
    evtF psegs RNG Q (MS (mkR (wz A22_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT65) nw rc1w (wz ai)
                              w16 x16 x17 (wz pv) x19 rc1w nw x22 x23 (wz (sh (pv + 8))) x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rc1w x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 nw x22 x23 (wz (sh (pv + 8))) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A22_RET_SYNC)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH AIR C456 C8' C16 SH8 SH16 R0 RS0 R456 K.
    unfold A22_RET_SYNC, A22_RET_NOTE, A_FMT65, sh, zsblkS in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rngA pv 16 ltac:(lia) ltac:(lia)) as G16.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x178c))) by (cbn; lia).
    sh1 SH8. sh1 SH16.
    (* lb a1 shadow(s + 8) ; mv s4,a0 ; beqz *)
    zstep. zstep. zstep. brF_t0 G0.
    (* add a0,s2,16 ; srl a1,a0,3 ; ld a2,456(s1) ; add a1,a1,a2 ; lbu a1 shadow(s + 16) ; beqz *)
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 G1.
    (* lwu a4,8(s2) avail_in *)
    zstep.
    replace (zx32 (wz ai)) with (wz ai) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
    (* ld a5,16(s2) total_in ; auipc ; add a1 (.str.65) ; mv a0,s10 ; mv a2,s5 ; mv a3,s4 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  (** [a22A_s5]: + 0x17d8, back from the note: note_msg(V, s) *)
  Lemma a22A_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A22_RET_NM) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_note_msg) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A22_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A22_RET_NOTE, A22_RET_NM in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x17d8))) by (cbn; lia).
    (* mv a0,s10 ; mv a1,s2 ; jal note_msg *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [a22A_s6]: + 0x17e4, back from note_msg (rc in s4 ; s6 / s8 = the shadow addresses of s / s + 8 ; s3 = s + 8):
      next_in := 0 and avail_in := 0, each behind its shadow check ; s6 := [S1 + 456] ; s8 = (rc != 0) ;
      s4 := [S1 + 424] (the op index back) ; j the shared tail + 0x566c *)
  Lemma a22A_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv r : Z) (w0 w8 shw k4 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x25 x27 x28 x29 x30 x31 : word),
    zsblkS S1 pv -> 2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> -2^31 <= r < 2^31 ->
    mem_inv psegs m ->
    rw_cells psegs m (S1 + 456) [C8 shw] -> rw_cells psegs m (S1 + 424) [C8 k4] ->
    rw_cells psegs m pv [C8 w0; C4 w8] ->
    u8ro psegs m (sh pv) [Z_to_bv 8 0] -> u8ro psegs m (sh (pv + 8)) [Z_to_bv 8 0] ->
    rng RNG pv 12 -> rng RNG (sh pv) 14 -> rng RNG (S1 + 456) 8 -> rng RNG (S1 + 424) 8 ->
    (forall m', munch [(pv, pv + 12)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz 0); C4 (wz 0)] ->
       forall (y10 : word),
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                 (wz pv) (wz (pv + 8)) k4 x21 shw x23 (wz (if r =? 0 then 0 else 1)) x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A22_OUT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) (wz (pv + 8)) (wz r) x21 (wz (sh pv)) x23 (wz (sh (pv + 8))) x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (ret_pc (wz A22_RET_NM)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros ZB S0 SH RR MI C456 C424 C0 SH0 SH8 R0 RS0 R456 R424 K.
    unfold A22_RET_NM, A22_OUT, sh, zsblkS in *.
    destruct ZB as (PR & PS & PF & PFS).
    assert (P0 : 0 <= pv) by lia. assert (PH : pv + 112 <= 2 ^ 47) by lia.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x17e4))) by (cbn; lia).
    pose proof (munch_refl [(pv, pv + 12)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    sh1 SH0.
    (* lbu a0 shadow(s) through s6 ; beqz ; sd zero,0(s2) *)
    zstep. zstep. brF_t0 G0. zstep.
    sh1 SH8.
    (* lb a0 shadow(s + 8) through s8 ; ld s6,456(s1) ; beqz ; sw zero,0(s3) ; snez s8,s4 *)
    zstep. zstep. zstep. brF_t0 G1. zstep. zstep.
    destruct (Z.eq_dec r 0) as [R0'|R1].
    - subst r. cbn [Z.eqb] in K.
      (* ld s4,424(s1) ; j + 0x566c *)
      zstep. zstep. eapply K; eassumption.
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      zstep. zstep. eapply K; eassumption.
  Qed.
End Seg22.
