(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                  , after build a3: my world's pad-only cells4_rdn_bytes -> J6S's InflMem.cells_rdn_bytes (input cells from I0) (1) *)
(*                    driver (unpadded) world, second mechanical pass: 2 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzExtA3.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the EXTRA arm,           ): EXTRA's header crc with no record, from the join
   +0x2620 to +0x26d4, the twin of       's                (as InflGzComA4c / A4 for COMMENT):
   - exP / exU: the registers at +0x2620 (s6 = flags' shadow address) and at +0x26d4 (s6 = S + 8's again); both keep
     t0 = length's shadow address, s11 = copy and the frame registers;
   - ext_crcA: FHCRC and wrap & 4 set: iex_xcrc, Ck6aProofF.crc32_run6aF_ok in its frame below CSP, iex_xret
     (check := the result); next goes to frame 496, so the memory is LMEMA at r after it;
   - ext_join: the three ways from +0x2620 to +0x26d4, with frame 504 and crc32's tables' shadow kept.
   zlib 1.4 (mmap-port           , the join is +0x257c and the update +0x2624): exP has s6 (x22) = flags' shadow
   address, a7 (x17) = length's shadow address, s7 (x23) = copy, and ra / t5 = S + 8 / its shadow; exU the same
   without s6 (the crc path leaves &check's shadow address there). The crc kit writes frame 0 (a7), 112 (t4) and 496
   (next); ext_crcA / ext_join carry frame 488 ((S + 108) >> 3, the tail reads it), frame 504 ((S + 56) >> 3, NAME /
   COMMENT / HCRC read it) and crc32's tables' shadow to +0x2624. Imports cut (InflA_LlLib, InflGzLibA). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateLz InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aProofF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExtA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExtA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6 InflA_Check2 InflGzCom1 InflGzComM InflGzHcrc3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require InflMem.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section XJ.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation CSP := (ca_CSP v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** at +0x257c (zlib 1.4): LFIXA without t5's own conjunct, s6 = flags' shadow address, the C locals,
      a7 = length's shadow address, s7 = copy, t5 = S + 8's shadow address *)
  Definition exP (r : iregs) (cp : Z) (R : bvmap 5 word) : Prop :=
    LFIXCA v R /\ getr R 1 = zw (S + 8) /\ getr R 22 = zw ((S + 28) / 2 ^ 3 + 2147450880)
    /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r)
    /\ getr R 17 = zw ((S + 108) / 2 ^ 3 + 2147450880) /\ getr R 23 = zw cp
    /\ getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).

  (** at +0x2624 (zlib 1.4): the same without s6 *)
  Definition exU (r : iregs) (cp : Z) (R : bvmap 5 word) : Prop :=
    LFIXCA v R /\ getr R 1 = zw (S + 8) /\ getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
    /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r)
    /\ getr R 17 = zw ((S + 108) / 2 ^ 3 + 2147450880) /\ getr R 23 = zw cp.

  Local Ltac xu_close :=
    unfold exU, LFIXCA; repeat match goal with |- _ /\ _ => split end;
    first [ assumption | (iaA_keepr; assumption) | match goal with |- ?G => idtac "XU" G end ].

  (** FHCRC and wrap & 4 set: crc32(check, next, copy) and check := the result, from +0x257c to +0x2624 *)
  Lemma ext_crcA : forall (s : inflate_state) (c : icall) (r : iregs) (n0 copy fb : Z) (R : bvmap 5 word)
                          (M : word -> option byte),
    LMEMA v (mkW s c (irset_next r n0)) M -> RGA v (mkW s c r) -> ck_tabs_shz0 M -> 0 <= is_check s < 2 ^ 64 ->
    exP r copy R -> 0 < copy <= ir_have r -> cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) ->
    cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) ->
    0 <= fb < 256 -> cell s6a_segs M (S + 29) 1 fb -> Z.land fb 2 <> 0 ->
    0 <= is_wrap s < 8 -> Z.land (is_wrap s) 4 <> 0 ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw iex_P) M s6a_rom) (mkst R' (zw iex_U) M' s6a_rom)
      /\ exU r copy R'
      /\ LMEMA v (mkW (iset_check s (icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy))) c r) M'
      /\ MFRAMEA0 v (ir_put r) (ir_put r) M M'
      /\ 0 <= icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy) < 2 ^ 64
      /\ cell s6a_segs M' (FA + 488) 8 ((S + 108) / 2 ^ 3) /\ ck_tabs_shz0 M'
      /\ cell s6a_segs M' (FA + 504) 8 ((S + 56) / 2 ^ 3).
  Proof using C FP.
    intros s c r n0 copy fb R M HM RG TB Hck HA Hc C488n C504 Hfb C25 FB1 Hw W1.
    pose proof HA as (HF & G1 & G22 & G21 & G24 & G26 & G19 & G29 & G17 & G27 & G30).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & Zi & _). specialize (Zi ltac:(lia)). assert (AmI4 : LayoutA.amem_rng I0 NI) by (unfold LayoutA.amem_rng in *; lia).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (cell_lo M (S + 16) 4 1 _ (isl_wrap _ _ _ _ _ _ _ Sc) ltac:(lia)) as CW.
    cbn [iset_head is_wrap] in CW. rewrite Z.mod_small in CW by (cbn; lia).
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    pose proof (ia_fs v _ _ 392 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
    pose proof (isl_check _ _ _ _ _ _ _ Sc) as CK. cbn [iset_head is_check w_s] in CK.
    assert (W0 : forall y : word, FA <= bv_unsigned y < FA + 8 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (W240 : forall y : word, FA + 112 <= bv_unsigned y < FA + 120 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    pose proof (iex_xcrc M R FA S ZP fb) as W. iaA_feed W.
    specialize (W (ir_left r) (is_wrap s) (is_check s) (I0 + ir_next r) copy). iaA_feed W.
    destruct W as (R1 & MS1 & B1 & B10 & B11 & B12 & B26 & B22 & Fr1).
    set (M1 := wbytes (wbytes (wbytes M (zw FA) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3 + 2147450880)))
                              (zw (FA + 112)) (Z_to_le_bytes 8 (ir_left r)))
                      (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r))) in MS1.
    pose proof (lmemA_tmp v C (mkW s c (irset_next r n0)) M 0 ((S + 108) / 2 ^ 3 + 2147450880) HM ltac:(lia) ltac:(lia)
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as HM1a.
    replace (FA + 0) with FA in HM1a by lia.
    pose proof (lmemA_tmp v C (mkW s c (irset_next r n0)) _ 112 (ir_left r) HM1a ltac:(lia) ltac:(lia)
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as HM1b.
    pose proof (lmemA_next v (mkW s c (irset_next r n0)) r _ C HM1b eq_refl eq_refl eq_refl
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as HM1.
    cbn [wset_r] in HM1. fold M1 in HM1.
    assert (AG1 : agree_out [(FA, 8); (FA + 112, 8); (FA + 496, 8)] M M1).
    { unfold M1. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      - apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        + apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
          intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
        + intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
      - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (TB1 : ck_tabs_shz0 M1).
    { apply (ck_tabs_client M M1 [(FA, 8); (FA + 112, 8); (FA + 496, 8)]); [| exact AG1 | exact TB].
      intros y Hy. exists FA, 640. cbn [in_franges] in Hy. split; [exact AmF | lia]. }
    (* crc32(check, I0 + next, copy) *)
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn' & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & _).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    pose proof (la_sh _ _ _ HM1) as (_ & _ & Zi1 & _ & _ & _ & _ & _ & _ & Stk1). specialize (Zi1 ltac:(lia)).
    set (d := InflMem.cbytes (arr_get (ic_input c)) (ir_next r) (Z.to_nat copy)).
    assert (Hlen : length d = Z.to_nat copy) by (apply InflMem.cbytes_length).
    assert (HnL : Z.of_nat (length d) = copy) by (rewrite Hlen; lia).
    assert (Hrdn : rdn s6a_segs M1 (zw (I0 + ir_next r)) (length d) = Some d).
    { rewrite Hlen. apply (InflMem.cells_rdn_bytes s6a_segs M1 I0 NI _ (ir_next r) (Z.to_nat copy) (la_in _ _ _ HM1));
        lia. }
    pose proof (ia_d_sI v C) as DIC.
    assert (DPS : I0 + ir_next r + copy <= CSP - 144 \/ CSP <= I0 + ir_next r).
    { destruct (Z_le_gt_dec (I0 + ir_next r + copy) (CSP - 144)) as [L|L]; [left; exact L | right].
      destruct (Z_le_gt_dec CSP (I0 + ir_next r)) as [L'|L']; [exact L'|exfalso].
      destruct (DIC (Z.max (I0 + ir_next r) (CSP - 144)) ltac:(lia)) as (N1 & _). unfold IA_CSTK in N1. lia. }
    assert (RIs : rng RNG IMGSH6A_RLO IMGSH6A_RLEN).
    { pose proof (fa_shimg v RNG FP) as K. unfold nshz in K. rewrite Z2Nat.id in K by (compute; discriminate).
      unfold shadow_of, SHB in K. unfold IMGSH6A_RLO, IMGSH6A_RLEN. exact K. }
    assert (HNI0 : 0 < NI) by lia.
    pose proof (fa_sh v RNG FP I0 NI (or_intror (or_introl (conj eq_refl HNI0)))) as RIsh.
    destruct (Ck6aProofF.crc32_run6aF_ok RNG M1 R1 (is_check s) (I0 + ir_next r) d CSP (zw iex_RC) Hrdn Hck
                ltac:(lia) ltac:(rewrite HnL; lia)
                ltac:(unfold CRC_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                ltac:(intros y Hy; apply (la_map_cs _ _ _ HM1); unfold CRC_FR6A, IA_CSTK in *; lia)
                ltac:(rewrite HnL; exact (amem_rng_sub I0 NI (I0 + ir_next r) copy AmI ltac:(lia) ltac:(lia) ltac:(lia)))
                ltac:(rewrite HnL; unfold CRC_FR6A; exact DPS)
                (la_inv _ _ _ HM1) (proj1 (la_rt _ _ _ HM1)) TB1
                ltac:(unfold CRC_FR6A; exact (proj2 (stkk_split M1 CSP 18 Hm8 H16 ltac:(lia) Stk1)))
                ltac:(intros _; rewrite HnL; exact (IbStk6a.shz_sub M1 I0 NI (I0 + ir_next r) copy ltac:(lia) ltac:(lia)
                                                     ltac:(lia) ltac:(lia) ltac:(lia) Zi1))
                ltac:(apply ret_ok_even; reflexivity) B1
                ltac:(change (reg_get R1 2) with (getr R1 2); iaA_keepr; exact F2) B10
                ltac:(change (reg_get R1 11) with (getr R1 11); exact B11)
                ltac:(change (reg_get R1 12) with (getr R1 12); rewrite B12, HnL; reflexivity)
                Rimg RIs
                ltac:(eapply rng_sub; [exact Rcs | unfold CRC_FR6A, IA_CSTK in *; lia | unfold CRC_FR6A, IA_CSTK in *; lia])
                ltac:(rewrite HnL; eapply rng_sub; [exact (ia_fpI4 v RNG FP C ltac:(lia)) | lia | lia])
                ltac:(intros _; rewrite HnL; exact (sh_rng_sub RNG I0 NI (I0 + ir_next r) copy ltac:(lia) ltac:(lia)
                                                      ltac:(lia) ltac:(lia) RIsh)))
      as (R2 & M2 & MS2 & A10 & A2 & Fr2 & AG2 & GR2 & INV2 & STK2).
    set (A := icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy)).
    assert (EA1 : DeflateLz.crc32_upd (is_check s) (map (fun b : byte => bv_unsigned b) d)
                  = icrc32_upd (is_check s) (map (fun b : byte => bv_unsigned b) d)) by reflexivity.
    assert (EA : DeflateLz.crc32_upd (is_check s) (map (fun b : byte => bv_unsigned b) d) = A).
    { rewrite EA1. unfold A. f_equal. unfold d.
      pose proof (InflA_Check2.bZ_cbytes (ic_input c) (ir_next r) (Z.to_nat copy)) as HbZ. rewrite Z2Nat.id in HbZ by lia.
      exact (HbZ ltac:(intros i Hi; apply Rin; lia)). }
    assert (HA64 : 0 <= A < 2 ^ 64).
    { rewrite <- EA.
      assert (Hbm : Forall (fun b => 0 <= b < 256) (map (fun b : byte => bv_unsigned b) d)).
      { apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (y & <- & _).
        pose proof (bv_unsigned_in_range _ y) as Ry. unfold bv_modulus in Ry. change (2 ^ Z.of_N 8) with 256 in Ry.
        exact Ry. }
      pose proof (InflateInvRun.icrc32_upd_range (is_check s) _ Hbm) as K. rewrite EA1. exact K. }
    rewrite EA in A10.
    assert (HM2 : LMEMA v (mkW s c r) M2).
    { apply (lmemA_stk v (mkW s c r) M1 M2 18 C HM1 ltac:(lia) AG2 GR2 INV2 STK2). cbn [w_r]. lia. }
    (* crc32's return: check := A, the reloads *)
    pose proof (ia_fs v _ M2 416 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D416.
    pose proof (ia_fs v _ M2 408 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D408.
    pose proof (ia_fs v _ M2 456 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D456.
    pose proof (ia_fs v _ M2 464 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D464.
    pose proof (ia_fs v _ M2 480 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D480.
    assert (D448 : cell s6a_segs M2 (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880)).
    { pose proof (ia_fs v _ M2 448 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as K.
      rewrite ShadowSym.shadow_of_div in K. exact K. }
    pose proof (la_nextc _ _ _ HM2) as D496. cbn [w_r] in D496.
    assert (D112 : cell s6a_segs M2 (FA + 112) 8 (ir_left r)).
    { apply (cell_stkA v C M1 M2 _ _ _ AG2); [lia | cbn; lia |]. unfold M1.
      apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | ..];
        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (D0 : cell s6a_segs M2 FA 8 ((S + 108) / 2 ^ 3 + 2147450880)).
    { apply (cell_stkA v C M1 M2 _ _ _ AG2); [lia | cbn; lia |]. unfold M1.
      apply cell_write_other; [apply cell_write_other; [apply cell_write_same | ..] | ..];
        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (D488n : cell s6a_segs M2 (FA + 488) 8 ((S + 108) / 2 ^ 3)).
    { apply (cell_stkA v C M1 M2 _ _ _ AG2); [lia | cbn; lia |].
      eapply (cell_agree_out _ _ M M1); [exact AG1 | | lia | lia | exact C488n].
      intros y Hy Hin. cbn [in_franges] in Hin. lia. }
    assert (D504 : cell s6a_segs M2 (FA + 504) 8 ((S + 56) / 2 ^ 3)).
    { apply (cell_stkA v C M1 M2 _ _ _ AG2); [lia | cbn; lia |].
      eapply (cell_agree_out _ _ M M1); [exact AG1 | | lia | lia | exact C504].
      intros y Hy Hin. cbn [in_franges] in Hin. lia. }
    assert (WS32 : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M2 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM2); lia).
    pose proof (la_sh _ _ _ HM2) as (Zs2 & Zz2 & _).
    pose proof (ia_FK v C) as CFK. change (reg_get R2 10) with (getr R2 10) in A10.
    pose proof (iex_xret M2 R2 FA S ZP) as W. iaA_feed W. specialize (W A (ir_left r) (I0 + ir_next r) FK).
    iaA_feed W.
    destruct W as (R3 & MS3 & E10 & E1 & E30 & E29 & E28 & E31 & E7 & E26 & E17 & Fr3).
    exists R3, (wbytes M2 (zw (S + 40)) (Z_to_le_bytes 8 A)).
    split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
    split.
    { unfold exU, LFIXCA. repeat match goal with |- _ /\ _ => split end;
        first [ assumption | (iaA_keepr; assumption) | (iaA_keepr; rewrite A2; reflexivity)
              | match goal with |- ?G => idtac "XUC" G end ]. }
    split.
    { pose proof (lmemA_upd_check v (mkW s c r) M2 A C HM2 ltac:(cbn [w_r]; lia)) as K. exact K. }
    split.
    { apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_stk v C _ M M1 M2 18); [| lia | exact AG2 | exact GR2].
      unfold M1.
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    split; [exact HA64|].
    split; [apply cell_write_other; [exact D488n | ..]; first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]|].
    split.
    { assert (TB2 : ck_tabs_shz0 M2).
      { apply (ck_tabs_agreeA v C M1 M2 (StackA.stk_out CSP CRC_FR6A)); [| exact AG2 | exact TB1].
        intros x Hx. right; right; right; right. exact (stkk_out_sub CSP 18 x Hm8 H16 ltac:(lia) Hx). }
      apply (ck_tabs_w v C); [exact TB2 | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      intros x Hx. rewrite length_Z_to_le_bytes' in Hx. cbn in Hx. right; right; right; lia. }
    apply cell_write_other; [exact D504 | ..]; first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia].
  Qed.

  (** from +0x257c to +0x2624: the header crc over the copy bytes when FHCRC and wrap & 4 *)
  Lemma ext_join : forall (s : inflate_state) (c : icall) (r : iregs) (n0 copy : Z) (R : bvmap 5 word)
                          (M : word -> option byte),
    LMEMA v (mkW s c (irset_next r n0)) M -> LXA v (mkW s c r) -> RGA v (mkW s c r) -> ck_tabs_shz0 M ->
    0 <= is_check s < 2 ^ 64 -> exP r copy R -> 0 < copy <= ir_have r ->
    cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) -> cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw iex_P) M s6a_rom) (mkst R' (zw iex_U) M' s6a_rom)
      /\ exU r copy R' /\ LMEMAN v (mkW (InflGzComM.cm_s1 s c r copy) c r) M'
      /\ MFRAMEA0 v (ir_put r) (ir_put r) M M' /\ 0 <= is_check (InflGzComM.cm_s1 s c r copy) < 2 ^ 64
      /\ cell s6a_segs M' (FA + 488) 8 ((S + 108) / 2 ^ 3) /\ ck_tabs_shz0 M'
      /\ cell s6a_segs M' (FA + 504) 8 ((S + 56) / 2 ^ 3).
  Proof using C FP.
    intros s c r n0 copy R M HM HX RG TB Hck HA Hc C488n C504.
    pose proof HA as (HF & G1 & G22 & G21 & G24 & G26 & G19 & G29 & G17 & G27 & G30).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    clear DZS DZF.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia). clear Xwrap.
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF. cbn [iset_head is_flags] in CF.
    assert (CF32 : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs M _ 4 (is_flags s)); [exact CF|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia. }
    set (fl := is_flags s mod 2 ^ 32) in CF32.
    assert (Hfl : 0 <= fl < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    set (fb := (fl / 256) mod 256).
    assert (Hfb : 0 <= fb < 256) by (apply Z.mod_pos_bound; lia).
    assert (C25 : cell s6a_segs M (S + 29) 1 fb).
    { replace (S + 29) with (S + 28 + 1) by lia. apply (cell_mod s6a_segs M _ 1 (fl / 256)); [exact (cell_b1A _ _ _ CF32)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. unfold fb. apply Z.mod_mod. lia. }
    assert (EF2 : Z.land fb 2 = 0 <-> Z.land (is_flags s) 512 = 0).
    { rewrite <- (hcA_land_mod32 (is_flags s) 512) by lia. fold fl.
      exact (InflGzCom1.flagb1_bit fl 1 ltac:(lia)). }
    pose proof (cell_lo M (S + 16) 4 1 _ (isl_wrap _ _ _ _ _ _ _ Sc) ltac:(lia)) as CW.
    cbn [iset_head is_wrap] in CW. rewrite Z.mod_small in CW by (cbn; lia).
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    unfold InflGzComM.cm_s1.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0|F1].
    { (* FHCRC clear *)
      assert (Hon : hcrc_on s = false) by (unfold hcrc_on; rewrite F0; reflexivity). rewrite Hon.
      pose proof (proj2 EF2 F0) as FB0.
      pose proof (iex_xnoh M R FA S ZP fb) as W. iaA_feed W. destruct W as (R1 & MS1 & Fr1).
      exists R1, M. split; [exact MS1|]. split; [xu_close|]. split; [exists n0; exact HM|].
      split; [apply mfa0_refl | split; [exact Hck | split; [exact C488n | split; [exact TB | exact C504]]]]. }
    pose proof (fun E => F1 (proj1 EF2 E)) as FB1.
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0|W1].
    { (* wrap & 4 clear *)
      assert (Hon : hcrc_on s = false).
      { unfold hcrc_on. rewrite W0. cbn [Z.eqb negb]. apply andb_false_r. } rewrite Hon.
      pose proof (iex_xnow M R FA S ZP fb) as W. iaA_feed W. specialize (W (is_wrap s)). iaA_feed W.
      destruct W as (R1 & MS1 & Fr1).
      exists R1, M. split; [exact MS1|]. split; [xu_close|]. split; [exists n0; exact HM|].
      split; [apply mfa0_refl | split; [exact Hck | split; [exact C488n | split; [exact TB | exact C504]]]]. }
    (* ---- the header crc ---- *)
    assert (Hon : hcrc_on s = true).
    { unfold hcrc_on. apply andb_true_intro. split; apply Bool.negb_true_iff, Z.eqb_neq; assumption. } rewrite Hon.
    destruct (ext_crcA s c r n0 copy fb R M HM RG TB Hck HA Hc C488n C504 Hfb C25 FB1 Hw W1)
      as (R3 & M3 & MS3 & HJ3 & HM3 & MF3 & HA3 & D488 & TB3 & D504).
    exists R3, M3. split; [exact MS3|]. split; [exact HJ3|]. split; [exact (LMEMAN_of v _ M3 HM3)|].
    split; [exact MF3|]. split; [cbn [is_check iset_check]; exact HA3 | split; [exact D488 | split; [exact TB3 | exact D504]]].
  Qed.
End XJ.
End FXG.
