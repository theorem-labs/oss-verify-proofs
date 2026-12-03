(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                  , after build a3d: NPw unfolded, whatever w's name (a3d) (1) *)
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 1 theorem(s) renamed _N with the lead's statements given back: arm_COMMENT_simAT *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (1) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzComA5.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the COMMENT arm,           ): COMMENT with no header record, at the relation level:
   com_coreA from its entry (ENTRYA without s11 and frame 504, frame 496 stale (LMEMAN), crc32's tables' shadow; NAME's
   code falls in the same way) and arm_COMMENT_simAT_N : InflArmT6a.arm_stmtA0T COMMENT. The model steps are       's
   J6U/InflGzComM; HCRC's code is InflGzHcrcA4.hcrc_coreA.
   - FCOMMENT clear: icm_skip0 (mode := HCRC), hcrc_coreA;
   - FCOMMENT set, no input: icm_dry, inf_leave;
   - the scan: icm_entry, InflGzComA3.cm0_loop (scan_zero), InflGzComA4.com_join (the header crc), then on a 0 byte
     icm_fin0 (have -= copy, mode := HCRC) and hcrc_coreA, else icm_finl (have -= copy) and inf_leave.
   zlib 1.4 (mmap-port           ): com_coreA takes ENTRYA's frame-504 cell (S + 56) >> 3 where 1.3.1 had x22, and
   hands it on to hcrc_coreA (HCRC's code reads it); the 1.4 entry stores only next (frame 496), left stays in t4,
   t5 keeps S + 8's shadow, the byte is in s6 (x22). Imports cut to what this text uses (InflA_LlLib for ClR3a's
   mfa0_* and ClR11a's RGA_of_pinvc, InflGzLibA for hcA_land_mod32). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6 InflGzCom1 InflGzComM InflGzHcrc3.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section CC.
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

  (** RGA after the scan: copy bytes moved from have to next *)
  Lemma rga_cm_r1 : forall s c r copy, RGA v (mkW s c r) -> 0 <= copy <= ir_have r ->
    forall s', RGA v (mkW s' c (InflGzComM.cm_r1 r copy)).
  Proof using C.
    intros s c r copy (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin) Hc s'. cbn [w_s w_c w_r] in *.
    pose proof (ia_lay v C) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HNI & _).
    unfold RGA, InflGzComM.cm_r1. cbn [w_r w_c irset_next irset_have ir_next ir_have ir_bits ir_hold ir_left ir_put].
    rewrite wrap32_id by lia. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Rin))))))); lia.
  Qed.

  (** COMMENT's code from its entry with no record *)
  Lemma com_coreA : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    ca_hd v = 0 -> is_mode s = COMMENT -> ck_tabs_shz0 M ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    RGA v (mkW s c r) -> 0 <= is_check s < 2 ^ 64 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm COMMENT)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_COMMENT (mkW s c r)) R' M' pc'.
  Proof using C FP.
    intros s c r R M HD0 Hm TB HMN HX HF HV H1 RG Hck.
    pose proof HMN as (n0 & HM). cbn [wset_r w_r] in HM.
    set (r0 := irset_next r n0) in HM.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    clear DZS DZF.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia). clear Xwrap.
    assert (NH : is_mode s <> HEAD) by (rewrite Hm; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hm; cbv; discriminate).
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
    assert (EF16 : Z.land fb 16 = 0 <-> Z.land (is_flags s) 4096 = 0).
    { rewrite <- (hcA_land_mod32 (is_flags s) 4096) by lia. fold fl.
      exact (InflGzCom1.flagb1_bit fl 4 ltac:(lia)). }
    assert (H1' : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact H1).
    assert (F22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880))
      by (rewrite F22, ShadowSym.shadow_of_div; reflexivity).
    pose proof (isl_head _ _ _ _ _ _ _ Sc) as C48. cbn [iset_head is_head w_s] in C48. rewrite HD0 in C48.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    replace (pca_arm COMMENT) with icm_A by (vm_compute; reflexivity).
    destruct (Z.eq_dec (Z.land (is_flags s) 4096) 0) as [Fc0|Fc1].
    { (* ======== FCOMMENT clear: mode := HCRC, HCRC's code ======== *)
      rewrite (InflGzComM.arm_COMMENT_skip_run s c r Fc0).
      pose proof (proj2 EF16 Fc0) as FB0.
      pose proof (icm_skip0 M R FA S ZP fb) as W. iaA_feed W. destruct W as (R1 & MS1 & Fr1).
      set (s1 := iset_mode s HCRC).
      pose proof (lmemA_upd_mode v (mkW s c r0) M HCRC C HM
                    ltac:(change (ir_put (w_r (mkW s c r0))) with (ir_put r); lia)) as HM1.
      cbn [wset_s w_s w_c w_r] in HM1. change (Z_to_le_bytes 4 HCRC) with (Z_to_le_bytes 4 16188) in HM1.
      assert (HMN1 : LMEMAN v (mkW s1 c r) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16188))) by (exists n0; exact HM1).
      assert (HX1 : LXA v (mkW s1 c r)).
      { apply (LXA_chg v s c r _ _ _ HX NH NB);
          first [ reflexivity | lia
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, HCRC, SYNC; lia)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, HCRC, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold HCRC, FLAGS; lia) ]. }
      destruct (hcrc_coreA v C RNG FP s1 c r R1 _ HD0 eq_refl HMN1 HX1
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  ltac:(apply cell_write_other; [exact H1 | ..];
                        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]) RG Hck)
        as (R2 & M2 & pc2 & MS2 & HP2).
      exists R2, M2, pc2. split.
      { replace icm_H with (pca_arm HCRC) in MS1 by (vm_compute; reflexivity).
        eapply mstepsF_trans; [exact MS1 | exact MS2]. }
      apply (arm_postA_chain v (mkW s c r) (mkW s1 c r) M (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16188)));
        [split; [reflexivity | split; reflexivity] | | exact HP2].
      cbn [w_r]. apply MFRAMEA_of0. apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    pose proof (fun E => Fc1 (proj1 EF16 E)) as FB1.
    pose proof (la_retc _ _ _ HM) as C296. change (ir_ret (w_r (mkW s c r0))) with (ir_ret r) in C296.
    pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368.
    destruct (Z.eq_dec (ir_have r) 0) as [Hh0|Hh1].
    { (* ======== FCOMMENT set, no input: inf_leave ======== *)
      rewrite (InflGzComM.arm_COMMENT_dry_run s c r Fc1 Hh0).
      pose proof (icm_dry M R FA S ZP fb) as W. iaA_feed W. specialize (W (ir_ret r mod 2 ^ 64)).
      assert (G24 : getr R 27 = zw 0) by (rewrite V24, Hh0; reflexivity).
      iaA_feed W. destruct W as (R1 & MS1 & B27 & Fr1).
      exists R1, M, pca_leave. split; [exact MS1|].
      cbn [arm_postA]. split; [reflexivity|]. split; [| apply mfA_refl].
      split; [exact HMN|]. split; [exact HX|]. split; [apply sbA_refl|].
      cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
      split; [iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; repeat split; assumption|].
      rewrite B27. apply zw_neg_mod. }
    (* ======== the scan ======== *)
    destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len] eqn:Esz.
    rewrite (InflGzComM.arm_COMMENT_scan_run s c r copy len Fc1 Hh1 Esz).
    assert (W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    pose proof (icm_entry M R FA S ZP fb) as W. iaA_feed W. specialize (W (I0 + ir_next r) (ir_have r)).
    iaA_feed W. destruct W as (R1 & MS1 & E11 & E12 & E13 & E14 & E27 & Fr1).
    set (M1 := wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next r))) in MS1.
    pose proof (lmemA_next v (mkW s c r0) r _ C HM eq_refl eq_refl eq_refl
                  ltac:(change (ir_put (w_r (mkW s c r0))) with (ir_put r); lia)) as HM1.
    cbn [wset_r] in HM1. fold M1 in HM1.
    assert (TB1 : ck_tabs_shz0 M1).
    { apply (ck_tabs_client M M1 [(FA + 496, 8)]); [| | exact TB].
      - intros y Hy. exists FA, 640. cbn [in_franges] in Hy. split; [exact AmF | lia].
      - unfold M1. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (C504 : cell s6a_segs M1 (FA + 504) 8 ((S + 56) / 2 ^ 3)).
    { unfold M1. apply cell_write_other; [exact H1' | ..];
        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (HL1 : cmL v r 0 R1).
    { unfold cmL, cmA, LFIXCA. repeat match goal with |- _ /\ _ => split end;
        first [ assumption | (iaA_keepr; assumption) | (rewrite E11; f_equal; lia) | (iaA_keepr; rewrite V21; f_equal; lia)
              | (rewrite E12; f_equal; lia) | match goal with |- ?G => idtac "HL1" G end ]. }
    destruct (cm0_loop v C RNG FP (Z.to_nat (ir_have r)) s c r 0 0 R1 M1 HM1 C504 HD0 RG ltac:(lia) ltac:(lia) HL1)
      as (R2 & MS2 & HA2 & H22 & Hcp & Hln).
    rewrite Z.sub_0_r, <- InflGzCom1.scan_zero_sz, Esz in HA2, H22, Hcp, Hln. cbn [fst snd] in HA2, H22, Hcp, Hln.
    destruct (com_join v C RNG FP s c r copy len R2 M1 HM1 HX RG TB1 Hck HA2 H22 ltac:(lia) Hln C504)
      as (R3 & M3 & MS3 & HJ3 & HM3 & MF3 & C5 & Hck3).
    assert (C5' : cell s6a_segs M3 (FA + 504) 8 (Z.shiftr (S + 56) 3))
      by (rewrite Z.shiftr_div_pow2 by lia; exact C5).
    set (s1 := InflGzComM.cm_s1 s c r copy) in *. set (r1 := InflGzComM.cm_r1 r copy).
    assert (Es1w : is_wrap s1 = is_wrap s) by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1b : is_wbits s1 = is_wbits s) by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1f : is_flags s1 = is_flags s) by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1m : is_mode s1 = is_mode s) by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1h : is_havedict s1 = is_havedict s) by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1k : is_back s1 = is_back s) by (subst s1; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (SB1 : same_blocksA s s1)
      by (subst s1; unfold InflGzComM.cm_s1, same_blocksA; destruct (hcrc_on s); (split; [reflexivity | split; reflexivity])).
    assert (E1h : ir_have r1 = ir_have r - copy) by (unfold r1, InflGzComM.cm_r1; cbn; apply wrap32_id; lia).
    assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
    pose proof (rga_cm_r1 s c r copy RG ltac:(lia)) as RG1.
    pose proof HJ3 as (HF3 & J7 & J30 & J24 & J26 & J19 & J21 & J27 & J22 & J1).
    (* 1.4: J22 is s6 = the byte (len), J1 is t5 = S + 8's shadow *)
    pose proof HF3 as (K2 & K8 & K9 & K18 & K25 & K23 & K20 & K28 & K29 & K31 & K3 & K4 & K10).
    pose proof (la_sh _ _ _ HM3) as (Zs3 & Zz3 & _).
    pose proof (ia_fs v _ M3 472 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C488c. unfold BAD in C488c.
    pose proof (ia_fs v _ M3 360 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C368c. rewrite ShadowSym.shadow_of_div in C368c.
    pose proof (la_retc _ _ _ HM3) as C296c. cbn [w_r] in C296c.
    pose proof (cell_mod s6a_segs M3 (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296c
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296c'.
    assert (WS8c : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M3 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM3); lia).
    assert (MF13 : MFRAMEA0 v (ir_put r) (ir_put r) M M3).
    { apply (mfa0_trans v _ M M1 M3); [| exact MF3]. unfold M1.
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    assert (HMr1 : forall s' M', LMEMA v (mkW s' c r) M' -> LMEMAN v (mkW s' c r1) M').
    { intros s' M' K. exists (ir_next r). cbn [wset_r w_r].
      exact (lmemA_rset v (mkW s' c r) (irset_next r1 (ir_next r)) M' K eq_refl eq_refl eq_refl eq_refl). }
    assert (HX1 : LXA v (mkW s1 c r1)).
    { apply (LXA_chg v s c r s1 c r1 HX NH NB); first [ exact Es1w | exact Es1b | exact Es1f | exact Es1h
        | (rewrite Es1m; unfold live_modeA; rewrite Hm; cbv; discriminate)
        | (rewrite Es1m, Es1k; unfold bk_okA; rewrite Hm; split; intros Y; discriminate Y)
        | (rewrite Es1m, Hm; cbv; discriminate) | reflexivity | lia
        | (unfold r1, InflGzComM.cm_r1; cbn [ir_ret irset_next irset_have]; lia) ]. }
    destruct (Z.eq_dec len 0) as [L0|L1].
    - (* ======== the comment ends here: mode := HCRC, HCRC's code ======== *)
      subst len. cbn [Z.eqb negb].
      pose proof (icm_fin0 M3 R3 FA S ZP) as W. iaA_feed W. specialize (W (ir_have r) copy). iaA_feed W.
      destruct W as (R4 & MS4 & D24 & Fr4).
      set (s2 := iset_mode s1 HCRC).
      pose proof (lmemA_upd_mode v (mkW s1 c r) M3 HCRC C HM3 ltac:(cbn [w_r]; lia)) as HM4.
      cbn [wset_s w_s w_c w_r] in HM4. change (Z_to_le_bytes 4 HCRC) with (Z_to_le_bytes 4 16188) in HM4.
      assert (HX2 : LXA v (mkW s2 c r1)).
      { apply (LXA_chg v s1 c r1 _ _ _ HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)).
        (*                     one sentence per goal (10 goals, counted by numgoals), last goal first; each tries the
           closer of its shape first (the cheap forms of the HX1 step above) and falls back to the original list *)
        10: first [ (pose proof HX1 as Y; clear - Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto)
                  | first [ reflexivity | lia
                          | (cbn [is_mode iset_mode s2]; unfold live_modeA, HCRC, SYNC; lia)
                          | (cbn [is_mode iset_mode s2]; unfold bk_okA, HCRC, LENEXT, DIST; split; intros Y; discriminate Y)
                          | (cbn [is_mode iset_mode s2]; unfold HCRC, FLAGS; lia)
                          | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ].
        9: first [ (pose proof HX1 as Y; clear - Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto)
                 | first [ reflexivity | lia
                         | (cbn [is_mode iset_mode s2]; unfold live_modeA, HCRC, SYNC; lia)
                         | (cbn [is_mode iset_mode s2]; unfold bk_okA, HCRC, LENEXT, DIST; split; intros Y; discriminate Y)
                         | (cbn [is_mode iset_mode s2]; unfold HCRC, FLAGS; lia)
                         | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ].
        8: reflexivity.
        7: first [ (cbn [is_mode iset_mode s2]; cbv; discriminate) | (cbn [is_mode iset_mode s2]; unfold HCRC, FLAGS; lia) ].
        6: (cbn [is_mode iset_mode s2]; unfold bk_okA, HCRC, LENEXT, DIST; split; intros Y; discriminate Y).
        5: first [ (cbn [is_mode iset_mode s2]; unfold live_modeA; cbv; discriminate)
                 | (cbn [is_mode iset_mode s2]; unfold live_modeA, HCRC, SYNC; lia) ].
        4: reflexivity. 3: reflexivity. 2: reflexivity. 1: reflexivity. }
      destruct (hcrc_coreA v C RNG FP s2 c r1 R4 _ HD0 eq_refl (HMr1 s2 _ HM4) HX2
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; try assumption; rewrite J1, ShadowSym.shadow_of_div;
                        reflexivity)
                  ltac:(unfold LVARSA; cbn [w_r]; rewrite E1n, E1h; iaA_keepr;
                        repeat split; first [assumption | rewrite J21; f_equal; lia | exact D24])
                  ltac:(apply cell_write_other; [exact C5' | ..];
                        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]) (RG1 s2)
                  ltac:(cbn [is_check iset_mode s2]; exact Hck3))
        as (R5 & M5 & pc5 & MS5 & HP5).
      exists R5, M5, pc5. split.
      { replace icm_H with (pca_arm HCRC) in MS4 by (vm_compute; reflexivity).
        eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|]. eapply mstepsF_trans; [exact MS3|].
        eapply mstepsF_trans; [exact MS4 | exact MS5]. }
      apply (arm_postA_chain v (mkW s c r) (mkW s2 c r1) M (wbytes M3 (zw (S + 8)) (Z_to_le_bytes 4 16188)));
        [exact SB1 | | exact HP5].
      cbn [w_r]. apply MFRAMEA_of0. apply (mfa0_S v C); [exact MF13 | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
    - (* ======== the comment goes on: inf_leave ======== *)
      rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
      pose proof (icm_finl M3 R3 FA S ZP) as W. iaA_feed W. specialize (W (ir_have r) copy len (ir_ret r mod 2 ^ 64)).
      iaA_feed W. destruct W as (R4 & MS4 & D24 & D27 & Fr4).
      exists R4, M3, pca_leave. split.
      { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|]. eapply mstepsF_trans; [exact MS3 | exact MS4]. }
      cbn [arm_postA]. split; [reflexivity|]. split; [| cbn [w_r]; apply MFRAMEA_of0; exact MF13].
      split; [exact (HMr1 s1 M3 HM3)|]. split; [exact HX1|]. split; [exact SB1|].
      cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
      split; [iaA_keepr; repeat split; try assumption; rewrite J1, ShadowSym.shadow_of_div; reflexivity|].
      split; [rewrite E1n, E1h; iaA_keepr; repeat split; first [assumption | rewrite J21; f_equal; lia | exact D24]|].
      rewrite D27. change (ir_ret r1) with (ir_ret r). apply zw_neg_mod.
  Qed.
End CC.

(** COMMENT's arm with no gz_header, crc32's tables' shadow at its entry (InflArmT6a,           route (a)) *)
Theorem arm_COMMENT_simAT_N : InflArmN6a.arm_stmtA0TN COMMENT.
Proof.
  intros v RNG w R M NPw TB HD0 C FP Hm HE HP. destruct w as [s c r]. cbn [w_s] in Hm.
  pose proof NPw as N4. unfold InflArmN6a.NPA in N4.   (* HNE-2 A7 *)
  rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (InflArmLib6.arm_for ivar_16 (ca_flush v) COMMENT) with arm_COMMENT.
  destruct HE as (HM & HX & (HF & HV & _ & _) & _ & H1).
  pose proof (InflA_LlLib.RGA_of_pinvc v _ HP N4) as RG. InflArmLib6.open_pinv HP.
  exact (com_coreA v C RNG FP s c r R M HD0 Hm TB (LMEMAN_of v _ M HM) HX HF HV H1 RG (InflGzHcrc3.hc_sr_check s SR)).
Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem arm_COMMENT_simAT : InflArmT6a.arm_stmtA0T COMMENT.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N COMMENT arm_COMMENT_simAT_N). Qed.
End FXG.
