(*                      (          , row A_A17,             ; api r2         , ASan pin          =                            ,
   lps         ): D17b/DUA/Tr2/Pf/A_A17_walk.v = THE MACHINE SEGMENTS OF ARM 17 (dsl.c OP_INF_GETDICT), inlined in target_run
   on the r2 ASan pin, in the footprint form (evtF over RNG). Symbol plus offset only. WALK FIRST (   ): these lemmas name
   no contract and no callee statement; the arm top (A_A17_proof.v) waits for the ASan proof library.
   ROUTE: the 11-15 D17b/DUA/Sp/A17_segA.v r3 (       , replay-free by grep -c): its eight lemmas giA_s1 .. giA_t94, one
   for one under their 11-15 names, at the r2 instructions (                       asan target_run 0x1204 0x12c0;
   42 instructions, + 0x1204 .. + 0x12b0, then the shared tail D17b/DUA/Tr2/Sp/A_tr_tailA (A_tr_clamp at + 0x5660, A_tr_tail
   at + 0x566c, both to the join + 0x56cc;         's d9bf38a2 in       l0s)). Kits as in 11-15: DUA/Sp/FpKitA (brF_t /
   brF_f, StepF) and D17b/DUA/Tr2/Sp/ShadowKitA (le1_Z) from      ; ASegKitA's snez_int_nzA and frameA_facts restated
   below (   ) until                lands:
     giA_s1   + 0x1204: a0 = V ; a1 = NULL ; jal want_inf                                   (ra + 0x1210)
     giA_s2a  + 0x1210: unpoison dlen (sb 4 at SB + 30) ; a1 = [S1 + 216] ; dlen = 0 ; s8 = 2 ;
                        s == NULL -> + 0x12a8
     giA_s2b  + 0x1228: a1 = [[S1 + 464] + 52] = sc_dict (nonzero: the scratch layer; zero would go to + 0x12a8) ;
                        s3 = [S1 + 216] ; a2 = s3 ; jal inflateGetDictionary                 (ra + 0x1240)
     giA_s3   + 0x1240: a3 = dlen ; s2 = rc ; dsl_note(V, "inf_getdict rc=%d n=%u\n", rc, n) (ra + 0x125c)
     giA_s5   + 0x125c: rc != 0 -> + 0x12a4 | n > 32768 -> + 0x12a4 | s5 = s4 ; s4 = [S1 + 464] ;
                        dsl_report(V, "  dict", 0, sc_dict, n)                               (ra + 0x128c)
     giA_s6   + 0x128c: a2 = [s4 + 52] = sc_dict ; s4 = s5 ; keep(V, K_RAW, sc_dict, n)       (ra + 0x12a4)
     giA_t94  + 0x12a4 (also keep's return): s8 = (rc != 0) ; then giA_t98
     giA_t98  + 0x12a8: poison dlen (sb -8 at SB + 30) ; j the shared tail + 0x5660 (A_tr_tailA.A_tr_clamp)
   WHAT DIFFERS FROM THE 11-15 ARM: V in s10 (11-15: s11); the result in s8 (11-15: s6; the tail reloads s8 from 520(s1));
   &dlen = FB + 240 in the frame slot 216 (11-15: 200); sc_dict = [[S1 + 464] + 52] (ArmStmtA.aflo_cells: the slot 464
   holds AddrA.p_target_run__524, ASpFrame.sc_bases: + 52 = AddrA.d_sc_dict; 11-15: [[S1 + 440] - 1972]); on the report
   path the arm keeps s4 (the op index the tail folds into the digest) in s5 and puts it back after the report; the
   format "inf_getdict rc=%d n=%u\n" = AddrA.d___str__58 (the auipc pair at + 0x1248 / + 0x124c) and "  dict" =
   AddrA.d___str__48 (+ 0x1278 / + 0x127c), named by                              ; the sc_dict cell is taken as
   rw_cells (MemInvAc's scratch_okA has it so) where 11-15 took ro_cells. 0 __asan_report call sites (       row A_A17). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** two small image-free lemmas of the 11-15 kit D17b/DUA/Sp/ASegKitA (snez_int_nzA, frameA_facts), restated under their
    11-15 names (   ) until                (         ) places their r2 home *)
Lemma snez_int_nzA : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.b2z (0 <? r mod 18446744073709551616) = 1.
Proof.
  intros r Hr NZ. change 18446744073709551616 with (2 ^ 64).
  assert (POS : 0 < r mod 2 ^ 64).
  { destruct (Z.lt_ge_cases r 0).
    - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) POS). reflexivity.
Qed.

Lemma frameA_facts : forall B, amem_rng B 512 ->
  0 <= B /\ B + 512 <= 2 ^ 47 /\ 0 <= Z.shiftr B 3 /\ 8 * Z.shiftr B 3 <= B
  /\ (Z.shiftr B 3 + SHB + 64 <= B \/ B + 512 <= Z.shiftr B 3 + SHB).
Proof.
  intros B H. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  change (2 ^ 47) with 140737488355328 in *. destruct H as [H|H]; Z.div_mod_to_equations; lia.
Qed.

Definition A_GI_ENTRY : Z := (addr! (AddrA.f_target_run + 0x1204)).      (** = ArmStmtA.A_ARM_ENTRY 17 *)
Definition A_GI_RET_WI : Z := (addr! (AddrA.f_target_run + 0x1210)).     (** ra of [jal want_inf] *)
Definition A_GI_CHK : Z := (addr! (AddrA.f_target_run + 0x1228)).        (** s != NULL: the sc_dict test *)
Definition A_GI_RET_GET : Z := (addr! (AddrA.f_target_run + 0x1240)).    (** ra of [jal inflateGetDictionary] *)
Definition A_GI_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0x125c)).   (** ra of [jal dsl_note] *)
Definition A_GI_RET_REPORT : Z := (addr! (AddrA.f_target_run + 0x128c)). (** ra of [jal dsl_report] *)
Definition A_GI_RET_KEEP : Z := (addr! (AddrA.f_target_run + 0x12a4)).   (** ra of [jal keep] = the snez *)
Definition A_GI_X98 : Z := (addr! (AddrA.f_target_run + 0x12a8)).        (** poison dlen, then the tail *)
Definition A_GI_EXIT : Z := (addr! (AddrA.f_target_run + 0x5660)).       (** the shared tail's clamp, A_tr_tailA.A_T_CLAMP *)
Definition A_GI_P524 : Z := AddrA.p_target_run__524.                     (** the frame's slot 464: sc_dict = [it + 52] *)
Definition A_FMT_inf_getdictA : Z := AddrA.d___str__58.                  (** "inf_getdict rc=%d n=%u\n" *)
Definition A_W_dictIA : Z := AddrA.d___str__48.                          (** "  dict" *)

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA FB : Z).                 (* target_run's frame base, V, the fake frame's base *)
  Let SB : Z := Z.shiftr FB 3 + SHB.        (* = shadow_of FB: s7 *)
  Let DL : Z := FB + 240.                   (* &dlen: the frame's slot 216 holds it *)

  (* the register file between the arm's segments (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11
     t3 .. t6): sp = s1 = S1, s7 = SB, s10 = V; s6, s9 and s11 are not touched by this arm and stay variables *)

  (** [giA_s1]: + 0x1204: a0 = V ; a1 = NULL ; jal want_inf *)
  Lemma giA_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A_GI_RET_WI) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_want_inf) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_GI_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A_GI_ENTRY, A_GI_RET_WI in *.
    (* mv a0,s10 ; li a1,0 ; jal want_inf *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [giA_s2a]: + 0x1210, back from want_inf (a0 = s): unpoison dlen (sb 4) ; a1 = [S1 + 216] = &dlen ; dlen = 0 ;
      s8 = 2 ; s == NULL -> + 0x12a8 *)
  Lemma giA_s2a : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (b30 : byte) (j4 : list byte)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    mem_inv psegs m -> rw_cells psegs m (SB + 30) [C1 b30] -> rw_cells psegs m DL [CB 4 j4] ->
    rw_cells psegs m (S1 + 216) [C8 (wz DL)] -> (SB + 31 <= S1 + 216 \/ S1 + 224 <= SB + 30) ->
    rng RNG (SB + 30) 1 -> rng RNG DL 4 -> rng RNG (S1 + 216) 8 ->
    (forall m', pv = 0 -> munch [(SB + 30, SB + 31); (FB + 240, FB + 244)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 30) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' DL [C4 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz DL) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_GI_X98) fc None m' (seg_rom psegs))) ->
    (forall m', pv <> 0 -> munch [(SB + 30, SB + 31); (FB + 240, FB + 244)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 30) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' DL [C4 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz DL) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) (wz 2) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_GI_CHK) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_GI_RET_WI)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR AMB S0 S1H MI C30 CD CS SEPS R30 RD RS KS KC.
    unfold A_GI_RET_WI, A_GI_X98, A_GI_CHK in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB DL.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1210))) by (cbn; lia).
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 30, Z.shiftr FB 3 + SHB + 31); (FB + 240, FB + 244)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a1,4 ; sb a1,30(s7) ; ld a1,216(s1) ; sw zero,0(a1) ; li s8,2 ; beqz a0 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_t B2. try clear B2.
      eapply KS; [reflexivity| eassumption| eassumption| eassumption| eassumption| eassumption].
    - brF_f B2. try clear B2.
      eapply KC; [exact P1| eassumption| eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** [giA_s2b]: + 0x1228, s != NULL. a1 = [[S1 + 464] + 52] = sc_dict (nonzero: the scratch layer) ; s3 = [S1 + 216] ;
      a2 = s3 ; inflateGetDictionary(s, sc_dict, &dlen) *)
  Lemma giA_s2b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv D : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < D < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 464) [C8 (wz A_GI_P524)] -> rw_cells psegs m (S1 + 216) [C8 (wz DL)] ->
    rw_cells psegs m AddrA.d_sc_dict [C8 (wz D)] ->
    rng RNG (S1 + 464) 8 -> rng RNG (S1 + 216) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A_GI_RET_GET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz D) (wz DL) x13 x14 x15
                              x16 x17 x18 (wz DL) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_inflateGetDictionary) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_GI_CHK) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros DR S0 S1H CP CS CD RP RS RIMG K.
    unfold A_GI_CHK, A_GI_RET_GET, A_GI_P524 in *. subst DL.
    (* ld a1,464(s1) ; ld a1,52(a1) ; beqz a1 ; ld s3,216(s1) ; mv a2,s3 ; jal inflateGetDictionary *)
    zstep. zstep. zstep. brF_f B0. try clear B0.
    zstep. zstep. zstep. exact K.
  Qed.

  (** [giA_s3]: + 0x1240, back from inflateGetDictionary (a0 = rc): a3 = dlen ; s2 = rc ;
      dsl_note(V, "inf_getdict rc=%d n=%u\n", rc, n) *)
  Lemma giA_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (n : Z) (rcw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= n < 2^31 -> amem_rng FB 512 -> rw_cells psegs m DL [C4 (wz n)] -> rng RNG DL 4 ->
    evtF psegs RNG Q (MS (mkR (wz A_GI_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_inf_getdictA) rcw
                              (wz n) x14 x15 x16 x17 rcw (wz DL) x20 x21 x22 (wz SB) x24 x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 (wz DL) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_GI_RET_GET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros NR AMB FR RD K. unfold A_GI_RET_GET, A_GI_RET_NOTE, A_FMT_inf_getdictA in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x1240))) by (cbn; lia).
    (* lw a3,0(s3) ; mv s2,a0 ; auipc a0 ; add a1 ; mv a0,s10 ; mv a2,s2 ; jal dsl_note *)
    zstep. rewrite (sx32_small n) by lia. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [giA_s5]: + 0x125c, back from the note: rc != 0 -> + 0x12a4 | (rc = 0, n <= 32768) s5 = s4 ; s4 = [S1 + 464] ;
      dsl_report(V, "  dict", 0, sc_dict, n) *)
  Lemma giA_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv n D : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcv < 2^31 -> 0 <= n <= 32768 -> 0 < D < 2^64 -> amem_rng FB 512 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m DL [C4 (wz n)] -> rw_cells psegs m (S1 + 464) [C8 (wz A_GI_P524)] ->
    rw_cells psegs m AddrA.d_sc_dict [C8 (wz D)] ->
    rng RNG DL 4 -> rng RNG (S1 + 464) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (rcv <> 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 (wz rcv) (wz DL) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_GI_RET_KEEP) fc None m (seg_rom psegs))) ->
    (rcv = 0 ->
       evtF psegs RNG Q (MS (mkR (wz A_GI_RET_REPORT) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_W_dictIA) (wz 0)
                                 (wz D) (wz n) x15 x16 x17 (wz 0) (wz DL) (wz A_GI_P524) x20 x22 (wz SB) x24 x25
                                 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_dsl_report) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz rcv) (wz DL) x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_GI_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR NR DR AMB S0 S1H FR CP CD RD RP RIMG KE KR.
    unfold A_GI_RET_NOTE, A_GI_RET_REPORT, A_GI_RET_KEEP, A_GI_P524, A_W_dictIA in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x125c))) by (cbn; lia).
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

  (** [giA_s6]: + 0x128c, back from the report: a2 = sc_dict (through s4) ; s4 = s5 ; a3 = (u32) dlen ; a1 = K_RAW ;
      a0 = V ; jal keep *)
  Lemma giA_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (n D : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^31 -> 0 < D < 2^64 -> amem_rng FB 512 ->
    rw_cells psegs m DL [C4 (wz n)] -> rw_cells psegs m AddrA.d_sc_dict [C8 (wz D)] ->
    rng RNG DL 4 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A_GI_RET_KEEP) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 1) (wz D) (wz n)
                              x14 x15 x16 x17 x18 (wz DL) x21 x21 x22 (wz SB) x24 x25 (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AddrA.f_keep) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz DL) (wz A_GI_P524) x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A_GI_RET_REPORT)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros NR DR AMB FR CD RD RIMG K. unfold A_GI_RET_REPORT, A_GI_RET_KEEP, A_GI_P524 in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & _). subst DL.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x128c))) by (cbn; lia).
    (* ld a2,52(s4) ; mv s4,s5 ; lwu a3,0(s3) ; li a1,1 ; mv a0,s10 ; jal keep *)
    zstep. zstep. zstep.
    replace (zx32 (wz n)) with (wz n) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
    zstep. zstep. zstep. exact K.
  Qed.

  (** [giA_t98]: + 0x12a8: poison dlen again (sb -8: the between-arms f8) ; j the shared tail + 0x5660 *)
  Lemma giA_t98 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b30 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng FB 512 -> mem_inv psegs m -> rw_cells psegs m (SB + 30) [C1 b30] -> rng RNG (SB + 30) 1 ->
    (forall m', munch [(SB + 30, SB + 31)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 30) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A_GI_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_GI_X98) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AMB MI C30 R30 K. unfold A_GI_X98, A_GI_EXIT in *.
    pose proof (frameA_facts FB AMB) as (B0 & B1 & SB0 & SB1 & SEP).
    pose proof (eq_refl : SHB = 2147450880) as ESHB. subst SB.
    pose proof (munch_refl [(Z.shiftr FB 3 + SHB + 30, Z.shiftr FB 3 + SHB + 31)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,30(s7) ; j *)
    zstep. zstep. rewrite le1_Z. mem_after_store. zstep.
    eapply K; eassumption.
  Qed.

  (** [giA_t94]: + 0x12a4 (the rc != 0 branch, and keep's return): s8 = (rc != 0), rc in s2 ; then [giA_t98] *)
  Lemma giA_t94 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z) (b30 : byte)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> amem_rng FB 512 -> mem_inv psegs m -> rw_cells psegs m (SB + 30) [C1 b30] ->
    rng RNG (SB + 30) 1 ->
    (forall m', munch [(SB + 30, SB + 31)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SB + 30) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (-8)) x11 x12 x13 x14 x15 x16 x17
                                 (wz r) x19 x20 x21 x22 (wz SB) (wz (if r =? 0 then 0 else 1)) x25 (wz vA)
                                 x27 x28 x29 x30 x31)
                            F (wz A_GI_EXIT) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz r) x19 x20 x21 x22 (wz SB) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_GI_RET_KEEP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR AMB MI C30 R30 K. unfold A_GI_RET_KEEP in *.
    (* snez s8,s2 *)
    zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K.
      eapply (giA_t98 Q RNG m b30); [exact AMB| exact MI| exact C30| exact R30|].
      intros m' MU WM MI' C30'. exact (K m' MU WM MI' C30').
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      eapply (giA_t98 Q RNG m b30); [exact AMB| exact MI| exact C30| exact R30|].
      intros m' MU WM MI' C30'. exact (K m' MU WM MI' C30').
  Qed.
End Seg.
