(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                  , after build a3d: NPw unfolded, whatever w's name (a3d) (1) *)
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 1 theorem(s) renamed _N with the lead's statements given back: arm_HCRC_simA *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (1) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHcrcA4.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the HCRC arm,           ): HCRC's tail with no header record, at the relation
   level: from +0x2cf4 (next in s5, INITBITS done or not needed) to TYPE's arm. InflGzHcrcA2.ihc_tail0 (next to frame
   496, `jal crc32` with a1 = 0), AUB21/Ck6aNullF's crc32(0, NULL, 0) in crc32's frame below CSP, ihc_after (state->check
   := 0, strm->adler := 0, mode := TYPE), then InflHead6a.ia_head_entryN. Helpers: mfa0_stk (a callee's stack writes are
   MFRAMEA0's), lmemA_ckad (LMEMA across the check / adler stores, InflA_LvR2a.lv_T3A's argument).
   r2 (       , COMMENT): hcrc_coreA takes LMEMAN (frame 496 stale) and runs on LMEMA at irset_next r n0.
   zlib 1.4 (mmap-port           ): the tail reads &head's shadow from frame 504, so hcrc_coreA / hcrc_tailR take
   ENTRYA's frame-504 cell where 1.3.1 had x22; next stays in s10 across crc32(0, NULL, 0) and goes to frame 496
   after it (InflGzHcrcA2.ihc_after), so hcrc_crcR starts from the stale-next LMEMA and chains check, next, adler
   and mode (lmemA_adl, the adler half of lmemA_ckad). lmemA_ckad states its memory written out (lv_memK
   unfolded; its users unfold lv_memK anyway). hcA_land_mod32 / mfa0_stk / cell_lo moved to InflGzLibA; the
   imports are cut to what this text uses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aNullF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6 InflGzHcrc3.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section HT.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation CSP := (ca_CSP v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Local Ltac cwo := apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                             | rewrite length_Z_to_le_bytes'; cbn; lia].

  (** the adler store keeps LMEMA (the second half of InflA_LvR2a.lv_T3A's argument) *)
  Lemma lmemA_adl : forall (s : inflate_state) (c : icall) (r : iregs) (MK : word -> option byte) (A : Z),
    LMEMA v (mkW s c r) MK -> 0 <= ir_put r <= NO -> 0 <= A < 2 ^ 64 ->
    LMEMA v (mkW s (icset_adler c A) r) (wbytes MK (zw (ZP + 96)) (Z_to_le_bytes 8 A)).
  Proof using C.
    intros s c r MK A K1 Hput HA.
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (icset_adler_fieldsA c A) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    pose proof (la_zs _ _ _ K1) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
    cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
    assert (HZ : izsA v (wbytes MK (zw (ZP + 96)) (Z_to_le_bytes 8 A)) (icset_adler c A)).
    { unfold izsA. rewrite E1, E2, E3, E4, E7, E8, E10, E11.
      split; [cwo; exact Y0|]. split; [cwo; exact Y8|]. split; [cwo; exact Y16|]. split; [cwo; exact Y24|].
      split; [cwo; exact Y32|]. split; [cwo; exact Y40|]. split; [exists ma; split; [cwo; exact Ym | exact Yok]|].
      split; [cwo; exact Y56|]. split; [cwo; exact Y64|]. split; [cwo; exact Y72|]. split; [cwo; exact Y80|].
      split; [apply cell_write_same; [lia | cbn; lia] | cwo; exact Y88]. }
    assert (HO : forall x : word, ~ (ZP <= bv_unsigned x < ZP + 112) ->
                 wbytes MK (zw (ZP + 96)) (Z_to_le_bytes 8 A) x = MK x).
    { intros x Hx. rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia). reflexivity. }
    pose proof (lmemA_zw v (mkW s c r) (icset_adler c A) MK (wbytes MK (zw (ZP + 96)) (Z_to_le_bytes 8 A)) C K1 HO
                  ltac:(intros x Hx; apply wbytes_grows; exact Hx)
                  ltac:(cbn [w_r]; exact Hput) ltac:(cbn [w_c]; exact E5) ltac:(cbn [w_c]; exact E6) HZ) as K2.
    cbn [wset_c w_s w_r] in K2. exact K2.
  Qed.

  (** the check and adler stores keep LMEMA (InflA_LvR2a.lv_T3A's argument; the memory is InflA_Lv3a's lv_memK
      written out) *)
  Lemma lmemA_ckad : forall (s : inflate_state) (c : icall) (r : iregs) (M : word -> option byte) (A : Z),
    LMEMA v (mkW s c r) M -> 0 <= ir_put r <= NO -> 0 <= A < 2 ^ 64 ->
    LMEMA v (mkW (iset_check s A) (icset_adler c A) r)
      (wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 A)) (zw (ZP + 96)) (Z_to_le_bytes 8 A)).
  Proof using C.
    intros s c r M A HM Hput HA.
    pose proof (lmemA_upd_check v (mkW s c r) M A C HM ltac:(cbn [w_r]; exact Hput)) as K1.
    cbn [wset_s w_s w_c w_r] in K1.
    exact (lmemA_adl (iset_check s A) c r _ A K1 Hput HA).
  Qed.

  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.

  (** from `jal crc32` (a1 = 0, ra = +0x2ca8, s6 = left, next in s10, frame 496 stale) to TYPE's arm:
      crc32(0, NULL, 0) in its frame below CSP, check := 0, next to frame 496, adler := 0, mode := TYPE, the
      dispatch head (shared by the tails with and without a record) *)
  Lemma hcrc_crcR : forall (s : inflate_state) (c : icall) (r0 r : iregs) (R R2 : bvmap 5 word) (M : word -> option byte),
    LMEMA v (mkW s c r0) M -> LXA v (mkW s c r0) -> RGA v (mkW s c r) -> is_mode s = HCRC ->
    ir_put r = ir_put r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_in r = ir_in r0 ->
    LFIXA v R -> LVARSA v (mkW s c r) R -> getr R 23 = zw (ZP + 96) ->
    (forall q, reg_in q [1; 10; 11; 12; 13; 22]%bv = false -> getr R2 q = getr R q) ->
    getr R2 1 = zw ihc_RC -> getr R2 11 = zw 0 -> getr R2 22 = zw (ir_left r) ->
    0 <= ir_put r <= NO -> 0 <= ir_next r <= NI ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R2 (zw AddrA.f_crc32) M s6a_rom) (mkst R' (zw (pca_arm TYPE)) M' s6a_rom)
      /\ ENTRYA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r) R' M'
      /\ MFRAMEA v (ir_put r) (ir_put r) M M'.
  Proof using C FP.
    intros s c r0 r R R2 M HM HX RG Hm Ep Eo Er Ei HF HV H27 Fr2 B1 B11 B21 Hput Hnx.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_FK v C) as CFK. pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn' & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    (* ---- crc32(0, NULL, 0) in its frame below CSP ---- *)
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk2).
    destruct (crc32_null_run6aF_ok RNG M R2 CSP (zw ihc_RC)
                ltac:(unfold CRC_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                ltac:(intros x Hx; apply (la_map_cs _ _ _ HM); unfold CRC_FR6A, IA_CSTK in *; lia)
                (la_inv _ _ _ HM)
                ltac:(unfold CRC_FR6A; exact (proj2 (stkk_split M CSP 18 Hm8 H16 ltac:(lia) Stk2)))
                ltac:(apply ret_ok_even; reflexivity) B1
                ltac:(change (reg_get R2 2) with (getr R2 2); rewrite (Fr2 2%bv eq_refl); exact F2) B11
                ltac:(eapply rng_sub; [exact Rcs | unfold CRC_FR6A, IA_CSTK in *; lia | unfold CRC_FR6A, IA_CSTK in *; lia]))
      as (R3 & M3 & MS3 & A10 & A2 & Fr3 & AG3 & GR3 & INV3 & STK3).
    pose proof (lmemA_stk v (mkW s c r0) M M3 18 C HM ltac:(lia) AG3 GR3 INV3 STK3 ltac:(cbn [w_r]; lia)) as HM3.
    (* ---- back from crc32: check := 0, next to frame 496, adler := 0, mode := TYPE, the dispatch head ---- *)
    pose proof (la_sh _ _ _ HM3) as (Zs3 & Zz3 & _).
    pose proof (ia_fs v _ M3 392 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C392.
    pose proof (ia_fs v _ M3 416 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C416.
    pose proof (ia_fs v _ M3 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C408.
    pose proof (ia_fs v _ M3 456 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C456.
    pose proof (ia_fs v _ M3 464 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C464.
    pose proof (ia_fs v _ M3 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ M3 472 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    assert (C448 : cell s6a_segs M3 (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880)).
    { pose proof (ia_fs v _ M3 448 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as K.
      rewrite ShadowSym.shadow_of_div in K. exact K. }
    assert (WF3 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M3 y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM3); lia).
    assert (WS83 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M3 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM3); lia).
    assert (WS403 : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M3 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM3); lia).
    assert (WZ963 : forall y : word, ZP + 96 <= bv_unsigned y < ZP + 104 -> M3 y <> None)
      by (intros y Hy; apply (la_map_Z _ _ _ HM3); lia).
    try (change (reg_get R3 10) with (getr R3 10) in A10).
    pose proof (ihc_after M3 R3 FA S ZP) as W. iaA_feed W.
    specialize (W 0 (I0 + ir_next r) (ir_left r) FK). iaA_feed W.
    destruct W as (R4 & MS4 & D1 & D10 & D31 & D28 & D29 & D7 & D30 & Fr4).
    (* ---- LMEMA, LXA, LFIXA at the dispatch head, for the new state ---- *)
    pose proof (lmemA_upd_check v (mkW s c r0) M3 0 C HM3 ltac:(cbn [w_r]; lia)) as HMa.
    cbn [wset_s w_s w_c w_r] in HMa.
    pose proof (lmemA_next v (mkW (iset_check s 0) c r0) r _ C HMa Ep Eo Er ltac:(cbn [w_r]; lia)) as HMb.
    cbn [wset_r w_r] in HMb.
    pose proof (lmemA_adl (iset_check s 0) c r _ 0 HMb Hput ltac:(lia)) as HMc.
    pose proof (lmemA_upd_mode v _ _ TYPE C HMc ltac:(cbn [w_r]; exact Hput)) as HM4.
    cbn [wset_s w_s w_c w_r] in HM4. change 0 with icrc32_init in HM4.
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (HX4 : LXA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r)).
    { apply (LXA_chg v s c r0 _ _ _ HX); try reflexivity; try (rewrite ?Er, ?Ei; lia).
      - rewrite Hm. unfold HCRC, HEAD. lia.
      - rewrite Hm. unfold HCRC, BAD. lia.
      - cbn [is_mode iset_mode iset_check]. unfold live_modeA, TYPE, SYNC. lia.
      - cbn [is_mode iset_mode iset_check]. unfold bk_okA, TYPE, LENEXT, DIST. split; intros Y; discriminate Y.
      - cbn [is_mode iset_mode iset_check]. unfold TYPE, FLAGS. lia.
      - pose proof (icset_adler_fieldsA c icrc32_init) as (_ & _ & _ & _ & _ & _ & _ & _ & E9 & _). rewrite E9. lia. }
    assert (HF4 : LFIXA v R4).
    { unfold LFIXA. iaA_keepr. repeat split;
        first [assumption | rewrite A2; reflexivity | rewrite D30, ShadowSym.shadow_of_div; reflexivity]. }
    destruct (ia_head_entryN v C RNG (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r)
                R4 _ FP HM4 HX4 HF4
                ltac:(cbn [w_r]; iaA_keepr; exact V24) ltac:(cbn [w_r]; iaA_keepr; exact V26)
                ltac:(cbn [w_r]; iaA_keepr; exact V19) ltac:(cbn [w_r]; exact D29)
                ltac:(cbn [w_s is_mode iset_mode iset_check]; unfold HEAD, TYPE, MEM; lia)
                ltac:(cbn [w_r]; exact Hput) ltac:(cbn [w_r]; exact Hnx))
      as (R5 & M5 & MS5 & HE5 & MF5).
    exists R5, M5. split.
    { eapply mstepsF_trans; [exact MS3|]. eapply mstepsF_trans; [exact MS4|]. exact MS5. }
    split; [exact HE5|].
    (* ---- the frame: crc32's window, the check / next / adler / mode stores, then the dispatch ---- *)
    cbn [w_r] in MF5.
    eapply MFRAMEA_trans; [| exact (MFRAMEAN_of v _ _ _ _ MF5)].
    apply MFRAMEA_of0.
    assert (MF2 : MFRAMEA0 v (ir_put r) (ir_put r) M M3)
      by exact (mfa0_stk v C _ _ _ _ 18 (mfa0_refl v _ M) ltac:(lia) AG3 GR3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
    apply (mfa0_Z v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
    apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
    apply (mfa0_S v C); [exact MF2 | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
  Qed.

  (** the tail with no record, from +0x2c34 (next in s10, &adler in s7, frame 504 = (S + 56) >> 3) to TYPE's arm *)
  Lemma hcrc_tailR : forall (s : inflate_state) (c : icall) (r0 r : iregs) (R : bvmap 5 word)
                            (M : word -> option byte),
    ca_hd v = 0 -> LMEMA v (mkW s c r0) M -> LXA v (mkW s c r0) -> RGA v (mkW s c r) -> is_mode s = HCRC ->
    ir_put r = ir_put r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_in r = ir_in r0 ->
    LFIXA v R -> LVARSA v (mkW s c r) R -> cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    getr R 23 = zw (ZP + 96) ->
    0 <= ir_put r <= NO -> 0 <= ir_next r <= NI ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw ihc_T2) M s6a_rom) (mkst R' (zw (pca_arm TYPE)) M' s6a_rom)
      /\ ENTRYA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r) R' M'
      /\ MFRAMEA v (ir_put r0) (ir_put r) M M'.
  Proof using C FP.
    intros s c r0 r R M HD0 HM HX RG Hm Ep Eo Er Ei HF HV H1 H27 Hput Hnx.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    (* ---- &head's shadow (frame 504), s6 := left, head = 0, `jal crc32` ---- *)
    pose proof (isl_head _ _ _ _ _ _ _ (la_sc _ _ _ HM)) as C48. cbn [iset_head is_head w_s] in C48. rewrite HD0 in C48.
    assert (C504 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact H1).
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    assert (WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (ihc_tail0 M R FA S ZP) as W. iaA_feed W. specialize (W (ir_left r)). iaA_feed W.
    destruct W as (R2 & MS2 & B1 & B10 & B11 & B12 & B21 & Fr2).
    destruct (hcrc_crcR s c r0 r R R2 _ HM HX RG Hm Ep Eo Er Ei HF HV H27
                ltac:(intros q Hq; apply Fr2; eapply reg_in_sub; [| exact Hq]; reflexivity) B1 B11 B21 Hput Hnx)
      as (R5 & M5 & MS5 & HE5 & MF5).
    exists R5, M5. split; [eapply mstepsF_trans; [exact MS2 | exact MS5]|].
    split; [exact HE5|].
    rewrite <- Ep. exact MF5.
  Qed.

  (** wrap's low byte and check's low half, read from the state's 4- and 8-byte cells *)
  Lemma cell_lo : forall (M : word -> option byte) a n k x, cell s6a_segs M a n x -> (k <= n)%nat ->
    cell s6a_segs M a k (x mod 2 ^ (8 * Z.of_nat k)).
  Proof using.
    intros M a n k x H Hk.
    assert (H' : cell s6a_segs M a k x).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs M n (zw a) _ k H) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    apply (cell_mod s6a_segs M a k x _ H'). apply Z.mod_mod. apply Z.pow_nonzero; lia.
  Qed.

  (** the mismatch: next to frame 496, msg := "header crc mismatch", mode := BAD, BAD's arm *)
  Lemma hcrc_badR : forall (fl : Z) (s : inflate_state) (c : icall) (r r1 : iregs) (R : bvmap 5 word)
                           (M : word -> option byte),
    LMEMA v (mkW s c r) M -> LXA v (mkW s c r) -> is_mode s = HCRC -> 0 <= is_check s < 2 ^ 64 ->
    hce v fl (mkW s c r1) R ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r ->
    Z.land (is_wrap s) 4 <> 0 -> ir_hold r1 <> Z.land (is_check s) 65535 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw ihc_E2) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
      /\ ENTRYA v (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1) R' M'
      /\ MFRAMEA v (ir_put r) (ir_put r1) M M'.
  Proof using C FP.
    intros fl s c r r1 R M HM HX Hm Hck HT Ep Eo Er Ei W1 K1.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G12 & G27 & RG & Hb16).
    cbn [w_r] in G21, G24, G26, G19, G30, Hb16.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (cell_lo M (S + 16) 4 1 _ (isl_wrap _ _ _ _ _ _ _ Sc) ltac:(lia)) as CW.
    cbn [iset_head is_wrap] in CW. rewrite Z.mod_small in CW by (cbn; lia).
    pose proof (cell_lo M (S + 40) 8 2 _ (isl_check _ _ _ _ _ _ _ Sc) ltac:(lia)) as CK.
    cbn [iset_head is_check] in CK. change (8 * Z.of_nat 2) with 16 in CK.
    assert (EK : Z.land (is_check s) 65535 = is_check s mod 2 ^ 16).
    { change 65535 with (Z.ones 16). apply Z.land_ones. lia. }
    rewrite EK in K1.
    assert (Hh1 : ir_hold r1 < 2 ^ 64).
    { pose proof (Z.pow_le_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)). lia. }
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    pose proof (ia_fs v _ _ 392 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
    pose proof (ia_fs v _ _ 224 _ HM ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    (*      (             ): the call's proof arguments as their own sentences (the one sentence was 2.2 s) *)
    assert (Wf_b : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (Ws_b : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (G30b : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)) by (rewrite F22, ShadowSym.shadow_of_div; reflexivity).
    assert (Lx1 : 0 <= I0 + ir_next r1 < 2 ^ 64) by lia.
    assert (Lh1 : 0 <= ir_hold r1 < 2 ^ 64) by lia.
    assert (Lw1 : 0 <= is_wrap s < 256) by lia.
    assert (Lc1 : 0 <= is_check s mod 2 ^ 16 < 2 ^ 16) by (apply Z.mod_pos_bound; lia).
    assert (Wz_b : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None)
      by (intros y Hy; apply (la_map_Z _ _ _ HM); lia).
    destruct (ihc_chk_bad M R FA S ZP F9 F25 HFA HS HSa HZ HZa DS DZS DZF AmS AmF AmZ Zs Zz C488 Wf_b Ws_b
                RNG FpF FpS FpSs FpZ FpZs (I0 + ir_next r1) (ir_hold r1) (is_wrap s) (is_check s mod 2 ^ 16)
                G21 G26 G30b F7 Lx1 Lh1 Lw1 Lc1 C400 CW C416 CK C224 Wz_b W1 K1)
      as (R1 & MS1 & Fr1).
    (* ---- LMEMA, LXA for the BAD state ---- *)
    pose proof (lmemA_next v (mkW s c r) r1 M C HM Ep Eo Er ltac:(cbn [w_r]; lia)) as HMa.
    cbn [wset_r] in HMa.
    pose proof (lmemA_msg v (mkW s c r1) _ MSG_header_crc_mismatch AddrA.d_inflate____str__5 C HMa
                  ltac:(cbn [w_r]; lia) ltac:(right; vm_compute; left; reflexivity)) as HMb.
    cbn [wset_c w_s w_c w_r] in HMb.
    pose proof (lmemA_upd_mode v (mkW s (icset_msg c MSG_header_crc_mismatch) r1) _ BAD C HMb
                  ltac:(cbn [w_r]; lia)) as HMc.
    cbn [wset_s w_s w_c w_r] in HMc.
    assert (HXc : LXA v (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1)).
    { apply (LXA_chg v s c r _ _ _ HX); try reflexivity; try (rewrite ?Er, ?Ei; lia).
      - rewrite Hm. unfold HCRC, HEAD. lia.
      - rewrite Hm. unfold HCRC, BAD. lia.
      - cbn [is_mode iset_mode]. unfold live_modeA, BAD, SYNC. lia.
      - cbn [is_mode iset_mode]. unfold bk_okA, BAD, LENEXT, DIST. split; intros Y; discriminate Y.
      - cbn [is_mode iset_mode]. unfold BAD, FLAGS. lia.
      - cbn [ic_msg icset_msg]. unfold MSG_header_crc_mismatch. lia. }
    assert (HFc : LFIXA v R1) by (unfold LFIXA; iaA_keepr; repeat split; assumption).
    destruct (ia_head_entryN v C RNG (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1) R1 _ FP HMc HXc HFc
                ltac:(cbn [w_r]; iaA_keepr; exact G24) ltac:(cbn [w_r]; iaA_keepr; exact G26)
                ltac:(cbn [w_r]; iaA_keepr; exact G19) ltac:(cbn [w_r]; iaA_keepr; exact G30)
                ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, BAD, MEM; lia)
                ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
      as (R2 & M2 & MS2 & HE2 & MF2).
    exists R2, M2. split.
    { eapply mstepsF_trans; [exact MS1 | exact MS2]. }
    split; [exact HE2|].
    cbn [w_r] in MF2. rewrite Ep in MF2 |- *.
    eapply MFRAMEA_trans; [| exact (MFRAMEAN_of v _ _ _ _ MF2)].
    apply MFRAMEA_of0.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
    apply (mfa0_Z v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
    apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
  Qed.

  (** HCRC's code from its entry with no record (ca_hd v = 0): ENTRYA without s11 and frame 504 (COMMENT's code falls
      into +0x2c0c with the byte count in s11 and &check's shadow address in frame 504), and (r2) with frame 496 stale
      (LMEMAN: COMMENT leaves its entry's next there); (r2) the model facts it reads, RGA and the check's range, in
      place of pinvc (COMMENT's code reaches +0x2c0c mid-arm, where pinvc is not at hand) *)
  Lemma hcrc_coreA : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    ca_hd v = 0 -> is_mode s = HCRC ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    RGA v (mkW s c r) -> 0 <= is_check s < 2 ^ 64 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm HCRC)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_HCRC (mkW s c r)) R' M' pc'.
  Proof using C FP.
    intros s c r R M HD0 Hm HMN HX HF HV H1 RG Hck.
    pose proof HMN as (n0 & HM). cbn [wset_r w_r] in HM.
    set (r0 := irset_next r n0) in HM.
    assert (HX0 : LXA v (mkW s c r0)) by exact HX.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF. cbn [iset_head is_flags] in CF.
    assert (CF32 : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs M _ 4 (is_flags s)); [exact CF|].
      change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia. }
    assert (Hfl : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    pose proof (hcA_land_mod32 (is_flags s) 512 ltac:(lia)) as EF.
    pose proof (ia_fs v _ _ 344 _ HM ltac:(unfold ia_fslots; ia_inl)) as C360.
    replace (pca_arm HCRC) with ihc_A by (vm_compute; reflexivity).
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [Hf0|Hf1].
    { (* ======== FHCRC clear ======== *)
      rewrite (InflGzHcrc3.arm_HCRC_skip_run s c r Hf0).
      (* r2 (             ): the placed InflGzHcrcA1.ihc_nofl takes no `bits` / `0 <= bits < 64` (its proof uses
         neither; About in a      ), so the 11-15 call's (ir_bits r) and its bound are dropped *)
      destruct (ihc_nofl M R FA S ZP (is_flags s mod 2 ^ 32) F9 F29 F25 HFA HS HZ Hfl Zs CF32
                  C360 RNG FpF FpS FpSs ltac:(rewrite EF; exact Hf0))
        as (R1 & MS1 & B12 & B27 & Fr1).
      destruct (hcrc_tailR s c r0 r R1 M HD0 HM HX0 RG Hm eq_refl eq_refl eq_refl eq_refl
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  H1 B27 Rput ltac:(lia))
        as (R2 & M2 & MS2 & HE2 & MF2).
      exists R2, M2, (pca_arm TYPE). split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      cbn [arm_postA w_s w_r is_mode iset_mode]. split; [reflexivity|]. split; [exact HE2|].
      split; [split; [reflexivity | split; reflexivity] | exact MF2]. }
    (* ======== FHCRC set: NEEDBITS(16) ======== *)
    destruct (hcrc_nb v C RNG FP s c r R M (is_flags s mod 2 ^ 32) HMN HF HV RG CF32 Hfl ltac:(rewrite EF; exact Hf1))
      as (R1 & r1 & [(EN & MS1 & HE1) | (EN & MS1 & LR1)] & Ep & Eo & Er & Ei & El).
    2: { (* the input ran out *)
      rewrite (InflGzHcrc3.arm_HCRC_leave s c r _ Hf1 EN).
      exists R1, M, pca_leave. split; [exact MS1|].
      cbn [arm_postA]. split; [reflexivity|].
      split; [| cbn [w_r]; rewrite Ep; apply mfA_refl].
      unfold loop_postA.
      split; [apply LMEMANS_of; exists n0; exact (lmemA_rset v (mkW s c r0) (irset_next r1 n0) M HM eq_refl
                                           ltac:(cbn [ir_put irset_next]; exact Ep) ltac:(cbn [ir_out irset_next]; exact Eo)
                                           ltac:(cbn [ir_ret irset_next]; exact Er))|].
      split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
      split; [apply sbA_refl | exact LR1]. }
    pose proof HE1 as (HF1 & G21 & G24 & G26 & G19 & G30 & G12 & G27 & RG1 & Hb16).
    pose proof HF1 as (F2a & F8a & F9a & F18a & F25a & F23a & F20a & F7a & F22a & F28a & F29a & F31a & F3a & F4a & F10a).
    cbn [w_r] in G21, G24, G26, G19, G30, Hb16.
    pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & Rlf1 & Rput1 & Rin1).
    cbn [w_s w_c w_r] in Rn1, Rh1, Rnh1, Rb1, Rhold1, Rlf1, Rput1, Rin1.
    assert (Hh1 : 0 <= ir_hold r1 < 2 ^ 64).
    { pose proof (Z.pow_le_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)). lia. }
    pose proof (cell_lo M (S + 16) 4 1 _ (isl_wrap _ _ _ _ _ _ _ Sc) ltac:(lia)) as CW.
    cbn [iset_head is_wrap] in CW. rewrite Z.mod_small in CW by (cbn; lia).
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    set (r2 := irset_bits (irset_hold r1 0) 0).
    assert (RG2 : RGA v (mkW s c r2)).
    { unfold r2, RGA. cbn [w_r w_c irset_bits irset_hold ir_next ir_have ir_bits ir_hold ir_left ir_put].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Rin1))))))); cbn; lia. }
    assert (OKpost : forall R2 M2, ENTRYA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init)
                                              r2) R2 M2 ->
                     MFRAMEA v (ir_put r) (ir_put r2) M M2 ->
                     arm_postA v (mkW s c r) M
                       (ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r2))
                       R2 M2 (pca_arm TYPE)).
    { intros R2 M2 HE2 MF2. cbn [arm_postA w_s w_r is_mode iset_mode]. split; [reflexivity|]. split; [exact HE2|].
      split; [split; [reflexivity | split; reflexivity] | exact MF2]. }
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0|W1];
      [| destruct (Z.eq_dec (ir_hold r1) (Z.land (is_check s) 65535)) as [K0|K1]].
    - (* wrap & 4 clear: no compare *)
      rewrite (InflGzHcrc3.arm_HCRC_ok_run s c r r1 Hf1 EN (or_introl W0)). fold r2.
      destruct (ihc_chk_off M R1 FA S (ir_hold r1) (is_wrap s) F9a F25a G26 HFA HS Hh1
                  ltac:(lia) Zs C400 CW RNG FpF FpS FpSs W0)
        as (R2 & MS2 & B26 & B19 & Fr2).
      (*      (             ): hcrc_tailR's proof arguments as their own sentences (the one sentence was 2.4 s) *)
      assert (HF_t : LFIXA v R2) by (unfold LFIXA; iaA_keepr; repeat split; assumption).
      assert (HV_t : LVARSA v (mkW s c r2) R2)
        by (unfold LVARSA; cbn [w_r r2 irset_bits irset_hold ir_next ir_have ir_hold ir_bits ir_left];
            iaA_keepr; repeat split; assumption).
      assert (H27_t : getr R2 23 = zw (ZP + 96)) by (iaA_keepr; exact G27).
      assert (Hput_t : 0 <= ir_put r2 <= NO) by (unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia).
      assert (Hnx_t : 0 <= ir_next r2 <= NI)
        by (unfold r2; cbn [ir_put ir_next irset_bits irset_hold];
            first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ]).
      destruct (hcrc_tailR s c r0 r2 R2 M HD0 HM HX0 RG2 Hm Ep Eo Er Ei HF_t HV_t H1 H27_t Hput_t Hnx_t)
        as (R3 & M3 & MS3 & HE3 & MF3).
      exists R3, M3, (pca_arm TYPE).
      split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
      exact (OKpost R3 M3 HE3 MF3).
    - (* wrap & 4 set, hold = check & 0xffff *)
      rewrite (InflGzHcrc3.arm_HCRC_ok_run s c r r1 Hf1 EN (or_intror K0)). fold r2.
      pose proof (cell_lo M (S + 40) 8 2 _ (isl_check _ _ _ _ _ _ _ Sc) ltac:(lia)) as CK.
      cbn [iset_head is_check] in CK. change (8 * Z.of_nat 2) with 16 in CK.
      assert (EK : Z.land (is_check s) 65535 = is_check s mod 2 ^ 16).
      { change 65535 with (Z.ones 16). apply Z.land_ones. lia. }
      rewrite EK in K0.
      pose proof (ia_fs v _ _ 392 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
      destruct (ihc_chk_eq M R1 FA S (ir_hold r1) (is_wrap s) F9a F25a G26 HFA HS Hh1
                  ltac:(lia) Zs C400 CW RNG FpF FpS FpSs (is_check s mod 2 ^ 16) ltac:(apply Z.mod_pos_bound; lia)
                  C416 CK W1 K0)
        as (R2 & MS2 & B26 & B19 & Fr2).
      (*      (             ): hcrc_tailR's proof arguments as their own sentences (the one sentence was 2.4 s) *)
      assert (HF_t : LFIXA v R2) by (unfold LFIXA; iaA_keepr; repeat split; assumption).
      assert (HV_t : LVARSA v (mkW s c r2) R2)
        by (unfold LVARSA; cbn [w_r r2 irset_bits irset_hold ir_next ir_have ir_hold ir_bits ir_left];
            iaA_keepr; repeat split; assumption).
      assert (H27_t : getr R2 23 = zw (ZP + 96)) by (iaA_keepr; exact G27).
      assert (Hput_t : 0 <= ir_put r2 <= NO) by (unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia).
      assert (Hnx_t : 0 <= ir_next r2 <= NI)
        by (unfold r2; cbn [ir_put ir_next irset_bits irset_hold];
            first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ]).
      destruct (hcrc_tailR s c r0 r2 R2 M HD0 HM HX0 RG2 Hm Ep Eo Er Ei HF_t HV_t H1 H27_t Hput_t Hnx_t)
        as (R3 & M3 & MS3 & HE3 & MF3).
      exists R3, M3, (pca_arm TYPE).
      split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
      exact (OKpost R3 M3 HE3 MF3).
    - (* the mismatch: BAD *)
      rewrite (InflGzHcrc3.arm_HCRC_bad_run s c r r1 Hf1 EN W1 K1).
      destruct (hcrc_badR (is_flags s mod 2 ^ 32) s c r0 r1 R1 M HM HX0 Hm Hck HE1 Ep Eo Er Ei W1 K1)
        as (R2 & M2 & MS2 & HE2 & MF2).
      exists R2, M2, (pca_arm BAD).
      split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      cbn [arm_postA w_s w_r is_mode iset_mode]. split; [reflexivity|]. split; [exact HE2|].
      split; [split; [reflexivity | split; reflexivity] | exact MF2].
  Qed.
End HT.

(** HCRC's arm with no gz_header (InflCtx6a r10's arm_stmtA0) *)
Theorem arm_HCRC_simA_N : InflArmN6a.arm_stmtA0N HCRC.
Proof.
  intros v RNG w R M NPw HD0 C FP Hm HE HP. destruct w as [s c r]. cbn [w_s] in Hm.
  pose proof NPw as N4. unfold InflArmN6a.NPA in N4.   (* HNE-2 A7 *)
  rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (InflArmLib6.arm_for ivar_16 (ca_flush v) HCRC) with arm_HCRC.
  destruct HE as (HM & HX & (HF & HV & _ & _) & _ & H1).
  pose proof (InflA_LlLib.RGA_of_pinvc v _ HP N4) as RG. InflArmLib6.open_pinv HP.
  exact (hcrc_coreA v C RNG FP s c r R M HD0 Hm (LMEMAN_of v _ M HM) HX HF HV H1 RG (InflGzHcrc3.hc_sr_check s SR)).
Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem arm_HCRC_simA : InflCtx6a.arm_stmtA0 HCRC.
Proof. exact (InflArmN6a.arm_stmtA0_of_N HCRC arm_HCRC_simA_N). Qed.
End FXG.
