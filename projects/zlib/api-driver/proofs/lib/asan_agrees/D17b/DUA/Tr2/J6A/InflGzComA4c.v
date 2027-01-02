(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                  , after build a3: my world's pad-only cells4_rdn_bytes -> J6S's InflMem.cells_rdn_bytes (input cells from I0) (1) *)
(*                    driver (unpadded) world, second mechanical pass: 2 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzComA4c.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the COMMENT arm,           ): COMMENT's header crc with no record, split off
   InflGzComA4 for build time: cell_b1A, ck_tabs_client, cmJ (the registers at the join +0x2be4), cell_stkA and
   com_crcA, from the loop's exit with FHCRC and wrap & 4 set to the join: icm_xcrc, Ck6aProofF.crc32_run6aF_ok in
   its frame below CSP, icm_xret (check := the result).
   zlib 1.4 (mmap-port           ): cmJ has the byte in s6 (x22) and t5 = S + 8's shadow where 1.3.1 had x22 =
   (S + 56) >> 3; com_crcA no longer takes left at frame 112 (t4 holds it; icm_xcrc stores it there itself) and
   carries frame 504 (HCRC's code reads it) across the call. Imports cut to what this text uses: InflA_LlLib for
   InflA_ClR3a's mfa0_*, InflGzLibA for InflGzHcrcA4's cell_lo / mfa0_stk and InflA_LvR5a's amem_rng_sub /
   sh_rng_sub. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6 InflA_Check2 InflGzCom1 InflGzComM InflGzHcrc3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require InflMem.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the second byte of a 4-byte cell, on s6a_segs *)
Lemma cell_b1A : forall mem a x, cell s6a_segs mem a 4 x -> cell s6a_segs mem (a + 1) 1 (x / 256).
Proof.
  intros mem a x H. unfold cell in *.
  pose proof (rdn_skipn s6a_segs mem 4 (zw a) _ 1 H ltac:(lia)) as H1.
  rewrite skipn_Z_to_le_bytes in H1 by lia.
  pose proof (rdn_firstn s6a_segs mem _ _ _ 1 H1 ltac:(lia)) as H2.
  rewrite firstn_Z_to_le_bytes in H2 by lia.
  change (a + 1) with (a + Z.of_nat 1). rewrite zw_add_nat. exact H2.
Qed.

(** the crc tables' shadow across a change to client memory *)
Lemma ck_tabs_client : forall (M M' : word -> option byte) (F : franges),
  (forall x, in_franges F x -> exists a n, amem_rng a n /\ a <= x < a + n) ->
  agree_out F M M' -> ck_tabs_shz0 M -> ck_tabs_shz0 M'.
Proof.
  intros M M' F HF HA (T1 & T2 & T3).
  assert (D : forall P len, 0 <= P -> 0 < len -> P + len <= AddrA.img_hi ->
              disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
  { intros P len H0 H1 H2 y Hy Hin. destruct (HF y Hin) as (a & n & Ha & Hya).
    assert (AmP : amem_rng P len) by (unfold amem_rng, SHB; lia).
    exact (no_shadow_inS a n P len y Ha AmP H1 Hya Hy). }
  split; [|split].
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrA.d_crc_table 1024 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrA.d_crc_braid_table 4096 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrA.d_x2n_table 128 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section CJ.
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

  (** at the join (zlib 1.4): ra = S + 8, t4 = left, s10 = next + copy, s7 = copy, s6 = the last byte, t5 =
      S + 8's shadow *)
  Definition cmJ (r : iregs) (copy len : Z) (R : bvmap 5 word) : Prop :=
    LFIXCA v R /\ getr R 1 = zw (S + 8) /\ getr R 29 = zw (ir_left r) /\ getr R 27 = zw (ir_have r)
    /\ getr R 20 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 26 = zw (I0 + ir_next r + copy)
    /\ getr R 23 = zw copy /\ getr R 22 = zw len /\ getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).

  (** a frame cell across crc32's window below CSP *)
  Lemma cell_stkA : forall (M1 M2 : word -> option byte) a n x,
    agree_out (StackA.stk_out CSP CRC_FR6A) M1 M2 -> FA <= a -> a + Z.of_nat n <= FA + 640 ->
    cell s6a_segs M1 a n x -> cell s6a_segs M2 a n x.
  Proof using C.
    intros M1 M2 a n x AG H1 H2 Cx.
    pose proof (ia_lay v C) as (HFA & _ & HFsp & _ & _ & _ & _ & AmF & _).
    pose proof (ia_am v C) as (Am_C & _).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (ia_d_fC v C) as DFC.
    eapply (cell_agree_out _ _ M1 M2); [exact AG | | lia | lia | exact Cx].
    intros y Hy Hin. unfold StackA.stk_out in Hin. cbn [in_franges] in Hin. unfold CRC_FR6A, IA_CSTK in *.
    destruct Hin as [Hin|[Hin|[]]]; [lia|].
    assert (AmC' : amem_rng (CSP - 144) 144) by (unfold amem_rng in *; lia).
    exact (no_shadow_inS FA 640 (CSP - 144) 144 y AmF AmC' ltac:(lia) ltac:(lia) Hin).
  Qed.

  (** FHCRC and wrap & 4 set: crc32(check, next, copy) and check := the result, from the exit to the join *)
  Lemma com_crcA : forall (s : inflate_state) (c : icall) (r : iregs) (copy len fb : Z) (R : bvmap 5 word)
                          (M : word -> option byte),
    LMEMA v (mkW s c r) M -> RGA v (mkW s c r) -> ck_tabs_shz0 M -> 0 <= is_check s < 2 ^ 64 ->
    cmA v r copy R -> getr R 22 = zw len -> 0 < copy <= ir_have r ->
    cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) ->
    0 <= fb < 256 -> cell s6a_segs M (S + 29) 1 fb -> Z.land fb 2 <> 0 ->
    0 <= is_wrap s < 8 -> Z.land (is_wrap s) 4 <> 0 ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw icm_X) M s6a_rom) (mkst R' (zw icm_J) M' s6a_rom)
      /\ cmJ r copy len R'
      /\ LMEMA v (mkW (iset_check s (icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy))) c r) M'
      /\ MFRAMEA0 v (ir_put r) (ir_put r) M M'
      /\ cell s6a_segs M' (FA + 504) 8 ((S + 56) / 2 ^ 3)
      /\ 0 <= icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy) < 2 ^ 64.
  Proof using C FP.
    intros s c r copy len fb R M HM RG TB Hck HA H22 Hc C504 Hfb C25 FB1 Hw W1.
    pose proof HA as (HF & G29 & G24 & G26 & G19 & G21 & G27 & G13 & G1 & G30).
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
    pose proof (la_nextc _ _ _ HM) as C496. cbn [w_r] in C496.
    assert (G13' : getr R 13 = zw ((S + 28) / 2 ^ 3 + 2147450880)) by exact G13.
    pose proof (isl_check _ _ _ _ _ _ _ Sc) as CK. cbn [iset_head is_check w_s] in CK.
    assert (W240 : forall y : word, FA + 112 <= bv_unsigned y < FA + 120 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (W488 : forall y : word, FA + 488 <= bv_unsigned y < FA + 496 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    pose proof (icm_xcrc M R FA S ZP fb) as W. iaA_feed W.
    specialize (W (ir_left r) (is_wrap s) (is_check s) (I0 + ir_next r) copy). iaA_feed W.
    destruct W as (R1 & MS1 & B1 & B10 & B11 & B12 & Fr1).
    set (M1 := wbytes (wbytes M (zw (FA + 112)) (Z_to_le_bytes 8 (ir_left r)))
                      (zw (FA + 488)) (Z_to_le_bytes 8 ((S + 40) / 2 ^ 3 + 2147450880))) in MS1.
    pose proof (lmemA_tmp v C (mkW s c r) M 112 (ir_left r) HM ltac:(lia) ltac:(lia) ltac:(cbn [w_r]; lia)) as HM1a.
    pose proof (lmemA_tmp v C (mkW s c r) _ 488 ((S + 40) / 2 ^ 3 + 2147450880) HM1a ltac:(lia) ltac:(lia)
                  ltac:(cbn [w_r]; lia)) as HM1. fold M1 in HM1.
    assert (TB1 : ck_tabs_shz0 M1).
    { apply (ck_tabs_client M M1 [(FA + 112, 8); (FA + 488, 8)]); [| | exact TB].
      - intros y Hy. exists FA, 640. cbn [in_franges] in Hy. split; [exact AmF | lia].
      - unfold M1. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        + apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
          intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
        + intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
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
    destruct (Ck6aProofF.crc32_run6aF_ok RNG M1 R1 (is_check s) (I0 + ir_next r) d CSP (zw icm_RC) Hrdn Hck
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
    pose proof (ia_fs v _ M2 392 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D392.
    pose proof (ia_fs v _ M2 408 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D408.
    pose proof (ia_fs v _ M2 456 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D456.
    pose proof (ia_fs v _ M2 464 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D464.
    pose proof (ia_fs v _ M2 480 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D480.
    assert (D448 : cell s6a_segs M2 (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880)).
    { pose proof (ia_fs v _ M2 448 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as K.
      rewrite ShadowSym.shadow_of_div in K. exact K. }
    assert (D112 : cell s6a_segs M2 (FA + 112) 8 (ir_left r)).
    { apply (cell_stkA M1 M2 _ _ _ AG2); [lia | cbn; lia |]. unfold M1.
      apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | ..];
        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (D488 : cell s6a_segs M2 (FA + 488) 8 ((S + 40) / 2 ^ 3 + 2147450880)).
    { apply (cell_stkA M1 M2 _ _ _ AG2); [lia | cbn; lia |]. unfold M1.
      apply cell_write_same; [lia | cbn; lia]. }
    assert (D504 : cell s6a_segs M2 (FA + 504) 8 ((S + 56) / 2 ^ 3)).
    { apply (cell_stkA M1 M2 _ _ _ AG2); [lia | cbn; lia |]. unfold M1.
      apply cell_write_other; [apply cell_write_other; [exact C504 | ..] | ..];
        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (WS32 : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M2 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM2); lia).
    pose proof (la_sh _ _ _ HM2) as (Zs2 & Zz2 & _).
    pose proof (ia_FK v C) as CFK. change (reg_get R2 10) with (getr R2 10) in A10.
    pose proof (icm_xret M2 R2 FA S ZP) as W. iaA_feed W. specialize (W A (ir_left r) FK). iaA_feed W.
    destruct W as (R3 & MS3 & E10 & E1 & E29 & E28 & E31 & E7 & E30 & Fr3).
    exists R3, (wbytes M2 (zw (S + 40)) (Z_to_le_bytes 8 A)).
    split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
    split.
    { unfold cmJ, LFIXCA. repeat match goal with |- _ /\ _ => split end;
        first [ assumption | (iaA_keepr; assumption) | (iaA_keepr; rewrite A2; reflexivity)
              | match goal with |- ?G => idtac "CJC" G end ]. }
    split.
    { pose proof (lmemA_upd_check v (mkW s c r) M2 A C HM2 ltac:(cbn [w_r]; lia)) as K. exact K. }
    split.
    { apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_stk v C _ M M1 M2 18); [| lia | exact AG2 | exact GR2].
      unfold M1.
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    split; [| exact HA64].
    apply cell_write_other; [exact D504 | ..]; first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia].
  Qed.
End CJ.
End FXG.
