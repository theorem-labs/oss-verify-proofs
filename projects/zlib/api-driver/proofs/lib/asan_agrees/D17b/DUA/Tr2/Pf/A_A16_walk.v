(*                      (          , row A_A16,             ; api r2         , ASan pin          =                            ,
   lps         ): D17b/DUA/Tr2/Pf/A_A16_walk.v = THE MACHINE SEGMENTS OF ARM 16 (dsl.c OP_INF_SETDICT), inlined in target_run
   on the r2 ASan pin, in the footprint form (evtF over RNG). Symbol plus offset only. WALK FIRST (   ): these lemmas name
   no contract and no callee statement; the arm top (A_A16_proof.v) waits for the ASan proof library.
   ROUTE: the 11-15 D17b/DUA/Sp/A16_segA.v (       , replay-free by grep -c; relabel e6r could map only the entry, the r2 arm
   is re-laid), its lemmas sdA_s1 .. sdA_s6 under their 11-15 names, at the r2 instructions (                       asan
   target_run 0xb24 0xba8 =                , + 0x2764                  , + 0x2ba0                  , + 0x5660                 ),
   in the form of          's A_A17_walk.v (        ), and the shared tail D17b/DUA/Tr2/Sp/A_tr_tailA (A_tr_tail at
   + 0x566c;         's          in      ) for the call path:
     sdA_s1   + 0xb24: a0 = V ; a1 = NULL ; jal want_inf                                        (ra + 0xb30)
     sdA_s2   + 0xb30: s == NULL -> + 0x2ba0 (the skip) ; s2 = s ; a1 = [[S1 + 464] + 52] = sc_dict (nonzero: the scratch
                       layer; zero would also go to + 0x2ba0) ; stage_bytes(V, sc_dict, 32768, 1)   (ra + 0xb5c)
     sdA_s3   + 0xb5c: a1 = sc_dict again ; s3 = n ; a2 = (int) n ; inflateSetDictionary(s, sc_dict, n)  (ra + 0xb74)
     sdA_s4   + 0xb74: s5 = s4 (the op index, kept) ; s4 = rc ; dsl_note(V, "inf_setdict n=%lu rc=%d\n", n, rc)
                                                                                               (ra + 0xb94)
     sdA_s5   + 0xb94: note_msg(V, s)                                                          (ra + 0xba0)
     sdA_s6   + 0xba0: j + 0x2764 ; s8 = (rc != 0) ; s4 = s5 (the op index back) ; s6 = [S1 + 456] (the shadow base) ;
                       j the shared tail + 0x566c (A_tr_tailA.A_T_TAIL)
     sdA_skip + 0x2ba0: the SKIP tail (r2 code shared by the want_inf arms, not in A_tr_tailA): the digest step with rc = 2,
                       last_rc = 2, s6 = [S1 + 456] ; j + 0x56a0: n_skip += 1 ; s8 = [S1 + 520] ; the join + 0x56cc
                       (the same V record as A_tr_tail at rc = 2: A_tr_tailA.acct_vmcA v op 2)
   WHAT DIFFERS FROM THE 11-15 ARM: V in s10 (11-15: s11); the op index in s4, kept in s5 across the note (11-15: s5, parked
   in the frame slot 496); the result in s8 (11-15: s6); sc_dict = [[S1 + 464] + 52] (ArmStmtA.aflo_cells: the slot 464
   holds AddrA.p_target_run__524, + 52 = AddrA.d_sc_dict; 11-15: [[S1 + 440] - 1972]); the note format
   "inf_setdict n=%lu rc=%d\n" = AddrA.d___str__57 (the auipc at + 0xb7c is AddrA.p_target_run__b7c, + 828 lands on it;
   the pin's bytes read at that symbol); the NULL / no-scratch path is r2's + 0x2ba0 tail (11-15: + 0x2fa8); the call path
   ends through + 0x2764 into + 0x566c (11-15: + 0x2840, + 0x2f9c, + 0x58f4); the sc_dict cell is taken as rw_cells
   (MemInvAc's scratch_okA has it so;          's choice). 0 __asan_report call sites (       row A_A16).
   ASegKitA's sext_smallA and snez_int_nzA are restated below (   ) until                lands. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_tr_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** two small image-free lemmas of the 11-15 kit D17b/DUA/Sp/ASegKitA (l.65 snez_int_nzA, l.251 sext_smallA), restated under
    their 11-15 names (   ) until                (         ) places their r2 home *)
Lemma snez_int_nzA : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.b2z (0 <? r mod 18446744073709551616) = 1.
Proof.
  intros r Hr NZ. change 18446744073709551616 with (2 ^ 64).
  assert (POS : 0 < r mod 2 ^ 64).
  { destruct (Z.lt_ge_cases r 0).
    - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) POS). reflexivity.
Qed.

Lemma sext_smallA : forall x, 0 <= x < 2^31 -> bv_swrap 32 (x + 0) = x.
Proof.
  intros x Hx. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31).
  change (bv_modulus 32) with (2^32). rewrite Z.mod_small by lia. lia.
Qed.

Definition A16_ENTRY : Z := (addr! (AddrA.f_target_run + 0xb24)).       (** = ArmStmtA.A_ARM_ENTRY 16 *)
Definition A16_RET_WI : Z := (addr! (AddrA.f_target_run + 0xb30)).      (** ra of [jal want_inf] *)
Definition A16_RET_STAGE : Z := (addr! (AddrA.f_target_run + 0xb5c)).   (** ra of [jal stage_bytes] *)
Definition A16_RET_SET : Z := (addr! (AddrA.f_target_run + 0xb74)).     (** ra of [jal inflateSetDictionary] *)
Definition A16_RET_NOTE : Z := (addr! (AddrA.f_target_run + 0xb94)).    (** ra of [jal dsl_note] *)
Definition A16_RET_NM : Z := (addr! (AddrA.f_target_run + 0xba0)).      (** ra of [jal note_msg] *)
Definition A16_SKIP : Z := (addr! (AddrA.f_target_run + 0x2ba0)).       (** the skip tail (want_inf NULL / no sc_dict) *)
Definition A16_P524 : Z := AddrA.p_target_run__524.                     (** the frame's slot 464: sc_dict = [it + 52] *)
Definition A_FMT_inf_setdictA : Z := AddrA.d___str__57.                 (** "inf_setdict n=%lu rc=%d\n" *)

Section Seg16.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base (sp = s1) and V (s10) *)

  (* the register file between the arm's segments (mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11
     t3 .. t6): sp = s1 = S1, s10 = V; every other register is a variable of the lemma *)

  (** [sdA_s1]: + 0xb24: a0 = V ; a1 = NULL ; jal want_inf *)
  Lemma sdA_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A16_RET_WI) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_want_inf) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A16_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A16_ENTRY, A16_RET_WI in *.
    (* mv a0,s10 ; li a1,0 ; jal want_inf *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [sdA_s2]: + 0xb30, back from want_inf (a0 = s): s == NULL -> + 0x2ba0 ; s2 = s ; a1 = [[S1 + 464] + 52] = sc_dict
      (nonzero) ; stage_bytes(V, sc_dict, 32768, 1) *)
  Lemma sdA_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv D : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 < D < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 464) [C8 (wz A16_P524)] -> rw_cells psegs m AddrA.d_sc_dict [C8 (wz D)] ->
    rng RNG (S1 + 464) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (pv = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A16_SKIP) fc None m (seg_rom psegs))) ->
    (pv <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A16_RET_STAGE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz D) (wz 32768) (wz 1)
                                 x14 x15 x16 x17 (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_stage_bytes) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A16_RET_WI)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PVR DR S0 S1H CP CD RP RIMG KS KC.
    unfold A16_RET_WI, A16_SKIP, A16_RET_STAGE, A16_P524 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xb30))) by (cbn; lia).
    (* bnez a0 *)
    zstep.
    destruct (Z.eq_dec pv 0) as [P0|P1].
    - subst pv. brF_f B0. try clear B0.
      (* j + 0x2ba0 *)
      zstep. exact (KS eq_refl).
    - brF_t B0. try clear B0.
      (* mv s2,a0 ; ld a0,464(s1) ; ld a1,52(a0) ; bnez a1 *)
      zstep. zstep. zstep. zstep. brF_t B1. try clear B1.
      (* lui a2,0x8 ; li a3,1 ; mv a0,s10 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. exact (KC P1).
  Qed.

  (** [sdA_s3]: + 0xb5c, back from stage_bytes (a0 = n): a1 = sc_dict ; s3 = n ; a2 = (int) n ;
      inflateSetDictionary(s, sc_dict, n) *)
  Lemma sdA_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv n D : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^31 -> 0 < D < 2^64 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 464) [C8 (wz A16_P524)] -> rw_cells psegs m AddrA.d_sc_dict [C8 (wz D)] ->
    rng RNG (S1 + 464) 8 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    evtF psegs RNG Q (MS (mkR (wz A16_RET_SET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz D) (wz n) x13 x14 x15
                              x16 x17 (wz pv) (wz n) x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_inflateSetDictionary) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz n) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A16_RET_STAGE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros NR DR S0 S1H CP CD RP RIMG K.
    unfold A16_RET_STAGE, A16_RET_SET, A16_P524 in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xb5c))) by (cbn; lia).
    (* ld a1,464(s1) ; ld a1,52(a1) ; mv s3,a0 ; sext.w a2,a0 ; mv a0,s2 ; jal inflateSetDictionary *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (sext_smallA n) by lia. exact K.
  Qed.

  (** [sdA_s4]: + 0xb74, back from inflateSetDictionary (a0 = rc): s5 = s4 (the op index) ; s4 = rc ;
      dsl_note(V, "inf_setdict n=%lu rc=%d\n", n, rc) *)
  Lemma sdA_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcw nw opw : word)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A16_RET_NOTE) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz A_FMT_inf_setdictA) nw rcw
                              x14 x15 x16 x17 x18 nw rcw opw x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 nw opw x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A16_RET_SET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A16_RET_SET, A16_RET_NOTE, A_FMT_inf_setdictA in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xb74))) by (cbn; lia).
    (* mv s5,s4 ; mv s4,a0 ; auipc a0 ; add a1 ; mv a0,s10 ; mv a2,s3 ; mv a3,s4 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [sdA_s5]: + 0xb94, back from the note: note_msg(V, s) *)
  Lemma sdA_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MS (mkR (wz A16_RET_NM) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrA.f_note_msg) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A16_RET_NOTE)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K. unfold A16_RET_NOTE, A16_RET_NM in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xb94))) by (cbn; lia).
    (* mv a0,s10 ; mv a1,s2 ; jal note_msg *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [sdA_s6]: + 0xba0, back from note_msg (rc in s4, the op index in s5): j + 0x2764 ; s8 = (rc != 0) ; s4 = s5 ;
      s6 = [S1 + 456] ; j the shared tail + 0x566c *)
  Lemma sdA_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (r : Z) (shw opw : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> 0 <= S1 -> S1 + 704 <= 2 ^ 47 ->
    rw_cells psegs m (S1 + 456) [C8 shw] -> rng RNG (S1 + 456) 8 ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 opw opw shw x23 (wz (if r =? 0 then 0 else 1)) x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A_T_TAIL) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz r) opw x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A16_RET_NM)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros RR S0 S1H C456 R456 K. unfold A16_RET_NM, A_T_TAIL in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0xba0))) by (cbn; lia).
    (* j + 0x2764 ; snez s8,s4 *)
    zstep. zstep.
    destruct (Z.eq_dec r 0) as [R0|R1].
    - subst r. cbn [Z.eqb] in K.
      (* mv s4,s5 ; ld s6,456(s1) ; j + 0x566c *)
      zstep. zstep. zstep. exact K.
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      zstep. zstep. zstep. exact K.
  Qed.

  (** [sdA_skip]: + 0x2ba0, the SKIP tail of the want_inf arms (s4 = op): the digest step with rc = 2, last_rc = 2,
      s6 = [S1 + 456] ; j + 0x56a0: n_skip += 1 ; s8 = [S1 + 520] ; the join. The V record after it is A_tr_tail's at
      rc = 2 (A_tr_tailA.acct_vmcA v op 2). Writes a0, a1, a2, s6 and s8. *)
  Lemma sdA_skip : forall (RNG : footprint) (Q : machine_state -> Prop) (op B160 : Z) (shw : word) (v : vmc) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    AddrA.img_hi <= vA -> vA + VSIZE <= 2^64 -> VAT psegs m vA v -> vmc_wf v -> rng RNG vA VSIZE -> mem_inv psegs m ->
    0 <= S1 -> (vA + VSIZE <= S1 \/ S1 + 704 <= vA) -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
    rw_cells psegs m (S1 + 416) [C8 (Z_to_bv 64 (vA + 104))] ->
    rw_cells psegs m (S1 + 456) [C8 shw] ->
    rw_cells psegs m (S1 + 520) [C8 (Z_to_bv 64 B160)] ->
    rw_cells psegs m (S1 + 528) [C8 (Z_to_bv 64 A_FNV_PRIME)] ->
    0 <= op < 256 -> mv_n_skip v + 1 < 2^64 ->
    (forall (m' : mem) (y10 y11 y12 : word),
       VAT psegs m' vA (acct_vmcA v op 2) -> munch [(vA + 88, vA + 120); (vA + 160, vA + 168)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       evtF psegs RNG Q
         (MS (tregs S1 vA x1 x3 x4 x5 x6 x7 x8 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 op) x21 shw x23
                    (Z_to_bv 64 B160) x25 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 A_T_JOIN) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (tregs S1 vA x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 op) x21 x22 x23
                                x24 x25 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 A16_SKIP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V0 WF RV MI S10 VS1 S1B RS SL416 SL456 SL520 SL528 OB B3 K.
    unfold tregs in *. unfold VSIZE in *.
    pose proof (munch_refl [(vA + 88, vA + 120); (vA + 160, vA + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_digest v WF) as R1. pose proof (wf_n_skip v WF) as R4. unfold zu64 in R1, R4.
    unfold A16_SKIP, A_T_JOIN. vat_open V0. unfold A_FNV_PRIME in *.
    (* ld digest ; xor op ; li a1,2 ; ld prime ; mul ; xori 2 ; mul ; sw last_rc ; sd digest *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* ld s6,456(s1) ; j + 0x56a0 *)
    zstep. zstep.
    (* + 0x56a0: ld a1,416(s1) ; ld a0,0(a1) ; add ; sd ; j ; ld s8,520(s1) *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [| | exact WM| exact MI].
    - unfold acct_vmcA, acct_digestA, A_FNV_PRIME. cbn [Z.eqb orb]. vat_close.
      rewrite Z_to_bv_mod64'. exact V0.
    - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
  Qed.
End Seg16.
