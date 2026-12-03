(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                                    (                    ): 2 call(s) lose a Section variable the placed r2 lemma no longer uses (its closed form drops it): (iex_upd0 M2 R2 FA S ZP fb); (iex_updl M2 R2 FA S ZP fb). Nothing else. *)
(*                  , after build a3d: NPw unfolded, whatever w's name (a3d) (1) *)
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 1 theorem(s) renamed _N with the lead's statements given back: arm_EXTRA_simAT *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (1) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzExtA4.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the EXTRA arm,           ): EXTRA with no header record, at the relation level:
   ext_coreA from its entry (LMEMAn: frame 496 stale, frame 504 kept; crc32's tables' shadow), so
   `arm_EXTRA_coreAT_ok : InflGzExlA5.arm_EXTRA_coreAT` (              's statement, which EXLEN / OS / TIME / FLAGS
   take), and arm_EXTRA_simAT_N : InflArmT6a.arm_stmtA0T EXTRA. The model steps are       's J6U/InflGzExtM; NAME's
   code, into which EXTRA falls, is InflGzNamA5.nam_coreA.
   - FEXTRA clear: iex_skip (length := 0, mode := NAME), nam_coreA;
   - FEXTRA set, copy = min(have, length) = 0: length = 0 goes to NAME (iex_zero0), else inf_leave (iex_zerol);
   - FEXTRA set, copy <> 0 (head NULL, so no buffer copy): iex_cpy, InflGzExtA3.ext_join (the header crc), then
     length -= copy: the new length 0 goes to NAME (iex_upd0), else inf_leave (iex_updl).
   zlib 1.4 (mmap-port           ): ext_coreA takes ENTRYA's frame-504 cell ((S + 56) >> 3) where 1.3.1 had x22 and
   hands it to nam_coreA through each tail's stores; t5 keeps S + 8's shadow (no frame 448 reload); the exit relation
   exU is the 1.4 one (InflGzExtA3). Imports cut (InflA_LlLib, InflGzLibA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require FillWinMem.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzNamA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExtA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExtA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExtA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a.
(* HNE-2 (pc-inflate,             's census       ): InflHdComA3 is no longer loaded; its one lemma used here,
   hc_sr_length_hA, is copied below as ext_sr_length_hA. That takes the head-record family (InflHdLoopA ..) out of
   A5's cone. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzExlA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6 InflGzCom1 InflGzComM InflGzExtM InflGzHcrc3 InflHdCom2.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Set Keyed Unification.   (* HNE-2 (                   ): the proofs were written under Spec/MallocCtrl's leaked Global Set Keyed Unification, no longer loaded here *)

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section XC.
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

  (** EXTRA's tail stores: state->length := 0 then mode := NAME, over LMEMA, the frame, frame 504, crc32's tables *)
  Lemma ext_tail_mem : forall (s : inflate_state) (c : icall) (r : iregs) (M : word -> option byte),
    LMEMA v (mkW s c r) M -> 0 <= ir_put r <= NO -> ck_tabs_shz0 M ->
    cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) ->
    LMEMA v (mkW (iset_mode (iset_length s 0) NAME) c r)
      (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))
    /\ MFRAMEA0 v (ir_put r) (ir_put r) M
         (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))
    /\ ck_tabs_shz0 (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))
    /\ cell s6a_segs (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))
         (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Proof using C.
    intros s c r M HM Hput TB C504.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & _).
    pose proof (lmemA_upd_length v (mkW s c r) M 0 C HM ltac:(cbn [w_r]; lia)) as HMa.
    cbn [wset_s w_s w_c w_r] in HMa.
    pose proof (lmemA_upd_mode v (mkW (iset_length s 0) c r) _ NAME C HMa ltac:(cbn [w_r]; lia)) as HM1.
    cbn [wset_s w_s w_c w_r] in HM1. change (Z_to_le_bytes 4 NAME) with (Z_to_le_bytes 4 16186) in HM1.
    assert (AG : agree_out [(S + 108, 4); (S + 8, 4)] M
                   (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))).
    { apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      * apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
      * intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    split; [exact HM1|]. split.
    - apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
    - split.
      + apply (ck_tabs_client M _ [(S + 108, 4); (S + 8, 4)]); [| exact AG | exact TB].
        intros y Hy. exists S, 7176. cbn [in_franges] in Hy. split; [exact AmS | lia].
      + rewrite Z.shiftr_div_pow2 by lia.
        eapply (cell_agree_out _ _ M _); [exact AG | | lia | lia | exact C504].
        intros y Hy Hin. cbn [in_franges] in Hin. lia.
  Qed.

  (** a length store written by `sw` of a sign-extended 32-bit value is the store of its wrap32 *)
  Lemma sw_wrap32 : forall x, Z_to_le_bytes 4 (szwrap 32 x) = Z_to_le_bytes 4 (wrap32 x).
  Proof using.
    intros x. apply FillWinMem.Z_to_le_bytes_eqm. change (8 * Z.of_nat 4) with 32. unfold szwrap, wrap32.
    change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. rewrite Z.mod_mod by lia.
    change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296. Z.div_mod_to_equations. lia.
  Qed.

  (** EXTRA's code from its entry with no record *)
  Lemma ext_coreA : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    ca_hd v = 0 -> is_mode s = EXTRA -> ck_tabs_shz0 M ->
    LMEMAn v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    RGA v (mkW s c r) -> 0 <= is_check s < 2 ^ 64 -> 0 <= is_length s < 2 ^ 32 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm EXTRA)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_EXTRA (mkW s c r)) R' M' pc'.
  Proof using C FP.
    intros s c r R M HD0 Hm TB (HMN & C504) HX HF HV H1 RG Hck Hlr.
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
    assert (EF4 : Z.land fb 4 = 0 <-> Z.land (is_flags s) 1024 = 0).
    { rewrite <- (hcA_land_mod32 (is_flags s) 1024) by lia. fold fl.
      exact (InflGzCom1.flagb1_bit fl 2 ltac:(lia)). }
    assert (H1' : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact H1).
    assert (F22' : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880))
      by (rewrite F22, ShadowSym.shadow_of_div; reflexivity).
    pose proof (isl_head _ _ _ _ _ _ _ Sc) as C48. cbn [iset_head is_head w_s] in C48. rewrite HD0 in C48.
    pose proof (isl_length _ _ _ _ _ _ _ Sc) as C92. cbn [iset_head is_length w_s] in C92.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C456. rewrite ShadowSym.shadow_of_div in C456.
    assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact C504).
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (WS92 : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    pose proof (la_retc _ _ _ HM) as C296. change (ir_ret (w_r (mkW s c r0))) with (ir_ret r) in C296.
    pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368.
    (* NAME's code at the tail's end, from a state s1 with no record: LMEMA at r0 there, the tail's registers *)
    assert (TONAME : forall (s1 : inflate_state) (r1 : iregs) (R1 : bvmap 5 word) (M1 : word -> option byte),
               is_mode s1 = NAME -> LMEMAN v (mkW s1 c r1) M1 -> cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
               ck_tabs_shz0 M1 -> LXA v (mkW s1 c r1) -> LFIXA v R1 -> LVARSA v (mkW s1 c r1) R1 ->
               cell s6a_segs M1 (FA + 504) 8 (Z.shiftr (S + 56) 3) -> RGA v (mkW s1 c r1) -> 0 <= is_check s1 < 2 ^ 64 ->
               exists R' M' pc', mstepsF s6a_segs RNG (mkst R1 (zw iex_N) M1 s6a_rom) (mkst R' (zw pc') M' s6a_rom)
                 /\ arm_postA v (mkW s1 c r1) M1 (arm_NAME (mkW s1 c r1)) R' M' pc').
    { intros s1 r1 R1 M1 Hm1 HMN1 C5041 TB1 HX1 HF1 HV1 H11 RG1 Hck1.
      replace iex_N with (pca_arm NAME) by (vm_compute; reflexivity).
      exact (nam_coreA v C RNG FP s1 c r1 R1 M1 HD0 Hm1 TB1 (conj HMN1 C5041) HX1 HF1 HV1 H11 RG1 Hck1). }
    replace (pca_arm EXTRA) with iex_A by (vm_compute; reflexivity).
    destruct (Z.eq_dec (Z.land (is_flags s) 1024) 0) as [Fx0|Fx1].
    { (* ======== FEXTRA clear: length := 0, mode := NAME, NAME's code ======== *)
      rewrite (InflGzExtM.arm_EXTRA_skip_run s c r Fx0).
      pose proof (proj2 EF4 Fx0) as FB0.
      pose proof (iex_skip M R FA S ZP fb) as W. iaA_feed W. destruct W as (R1 & MS1 & B22 & Fr1).
      set (s1 := iset_mode (iset_length s 0) NAME).
      destruct (ext_tail_mem s c r0 M HM ltac:(change (ir_put r0) with (ir_put r); lia) TB C504') as (HM1 & MF1 & TB1 & C5041).
      fold s1 in HM1.
      set (M1 := wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186)) in *.
      assert (HX1 : LXA v (mkW s1 c r)).
      { apply (LXA_chg v s c r _ _ _ HX NH NB);
          first [ reflexivity | lia
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, NAME, SYNC; lia)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold NAME, FLAGS; lia) ]. }
      destruct (TONAME s1 r R1 M1 eq_refl ltac:(exists n0; exact HM1) C5041 TB1 HX1
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  ltac:(unfold M1; apply cell_write_other; [apply cell_write_other; [exact H1 | ..] | ..];
                        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]) RG Hck)
        as (R2 & M2 & pc2 & MS2 & HP2).
      exists R2, M2, pc2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      apply (arm_postA_chain v (mkW s c r) (mkW s1 c r) M M1);
        [split; [reflexivity | split; reflexivity] | | exact HP2].
      cbn [w_r]. apply MFRAMEA_of0. exact MF1. }
    pose proof (fun E => Fx1 (proj1 EF4 E)) as FB1.
    set (copy := InflGzExtM.ex_copy s r).
    assert (Ecp : copy = (if ir_have r <? is_length s then ir_have r else is_length s)) by reflexivity.
    destruct (Z.eq_dec copy 0) as [Hc0|Hc1].
    { (* ======== FEXTRA set, nothing to take ======== *)
      rewrite (InflGzExtM.arm_EXTRA_zero_run s c r Fx1 Hc0).
      destruct (Z.eq_dec (is_length s) 0) as [L0|L1].
      - (* length = 0: length := 0, mode := NAME, NAME's code *)
        rewrite L0. cbn [Z.eqb negb]. rewrite L0 in C92.
        pose proof (iex_zero0 M R FA S ZP fb) as W. iaA_feed W. specialize (W (ir_have r)). iaA_feed W.
        destruct W as (R1 & MS1 & B22 & Fr1).
        set (s1 := iset_mode (iset_length s 0) NAME).
        destruct (ext_tail_mem s c r0 M HM ltac:(change (ir_put r0) with (ir_put r); lia) TB C504')
          as (HM1 & MF1 & TB1 & C5041).
        fold s1 in HM1.
        set (M1 := wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186)) in *.
        assert (HX1 : LXA v (mkW s1 c r)).
        { apply (LXA_chg v s c r _ _ _ HX NH NB);
            first [ reflexivity | lia
                  | (cbn [is_mode iset_mode s1]; unfold live_modeA, NAME, SYNC; lia)
                  | (cbn [is_mode iset_mode s1]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                  | (cbn [is_mode iset_mode s1]; unfold NAME, FLAGS; lia) ]. }
        destruct (TONAME s1 r R1 M1 eq_refl ltac:(exists n0; exact HM1) C5041 TB1 HX1
                    ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                    ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                    ltac:(unfold M1; apply cell_write_other; [apply cell_write_other; [exact H1 | ..] | ..];
                          first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]) RG Hck)
          as (R2 & M2 & pc2 & MS2 & HP2).
        exists R2, M2, pc2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
        apply (arm_postA_chain v (mkW s c r) (mkW s1 c r) M M1);
          [split; [reflexivity | split; reflexivity] | | exact HP2].
        cbn [w_r]. apply MFRAMEA_of0. exact MF1.
      - (* length <> 0, so have = 0: inf_leave *)
        rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
        assert (Hh0 : ir_have r = 0) by (rewrite Ecp in Hc0; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
        assert (G24 : getr R 27 = zw 0) by (rewrite V24, Hh0; reflexivity).
        pose proof (iex_zerol M R FA S ZP fb) as W. iaA_feed W. specialize (W (is_length s) (ir_ret r mod 2 ^ 64)).
        iaA_feed W. destruct W as (R1 & MS1 & B27 & Fr1).
        exists R1, M, pca_leave. split; [exact MS1|].
        cbn [arm_postA]. split; [reflexivity|]. split; [| apply mfA_refl].
        split; [exact HMN|]. split; [exact HX|]. split; [apply sbA_refl|].
        cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
        split; [iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; repeat split; assumption|].
        rewrite B27. apply zw_neg_mod. }
    (* ======== FEXTRA set, copy <> 0 bytes taken (head NULL) ======== *)
    rewrite (InflGzExtM.arm_EXTRA_copy_run s c r Fx1 Hc1). fold copy.
    assert (Hcp : 0 < copy <= ir_have r /\ copy <= is_length s)
      by (rewrite Ecp in Hc1 |- *; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
    pose proof (iex_cpy M R FA S ZP fb) as W. iaA_feed W. specialize (W (ir_have r) (is_length s) copy). iaA_feed W.
    destruct W as (R1 & MS1 & B17 & B27 & B22 & Fr1).
    assert (HP1 : exP v r copy R1).
    { unfold exP, LFIXCA. repeat match goal with |- _ /\ _ => split end;
        first [ assumption | (iaA_keepr; assumption) | match goal with |- ?G => idtac "XP" G end ]. }
    destruct (ext_join v C RNG FP s c r n0 copy R1 M HM HX RG TB Hck HP1 ltac:(lia) C504' H1')
      as (R2 & M2 & MS2 & HU2 & HMN2 & MF2 & Hck2 & D504 & TB2 & D504b).
    pose proof HMN2 as (n2 & HM2). cbn [wset_r w_r] in HM2.
    pose proof HU2 as (HF2 & U1 & U30 & U21 & U24 & U26 & U19 & U29 & U17 & U27).
    pose proof HF2 as (K2 & K8 & K9 & K18 & K25 & K23 & K20 & K28 & K29 & K31 & K3 & K4 & K10).
    set (sc := InflGzComM.cm_s1 s c r copy) in *. set (r1 := InflGzComM.cm_r1 r copy).
    set (s1 := InflGzExtM.ex_s1 s c r copy).
    assert (Esl : is_length sc = is_length s) by (subst sc; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1 : s1 = iset_length sc (wrap32 (is_length s - copy))) by (unfold s1, InflGzExtM.ex_s1; rewrite Esl; reflexivity).
    assert (Es1l : is_length s1 = wrap32 (is_length s - copy)) by (rewrite Es1; reflexivity).
    assert (Es1w : is_wrap s1 = is_wrap s) by (rewrite Es1; subst sc; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1b : is_wbits s1 = is_wbits s) by (rewrite Es1; subst sc; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1f : is_flags s1 = is_flags s) by (rewrite Es1; subst sc; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1m : is_mode s1 = is_mode s) by (rewrite Es1; subst sc; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1h : is_havedict s1 = is_havedict s)
      by (rewrite Es1; subst sc; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1k : is_back s1 = is_back s) by (rewrite Es1; subst sc; unfold InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1c : is_check s1 = is_check sc) by (rewrite Es1; reflexivity).
    assert (SB1 : same_blocksA s s1)
      by (rewrite Es1; subst sc; unfold InflGzComM.cm_s1, same_blocksA; destruct (hcrc_on s); (split; [reflexivity | split; reflexivity])).
    assert (E1h : ir_have r1 = ir_have r - copy) by (unfold r1, InflGzComM.cm_r1; cbn; apply wrap32_id; lia).
    assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
    pose proof (rga_cm_r1 v C s c r copy RG ltac:(lia)) as RG1.
    (* the length store, as the model's *)
    pose proof (la_sc _ _ _ HM2) as Sc2.
    pose proof (isl_length _ _ _ _ _ _ _ Sc2) as C92b. cbn [iset_head is_length w_s] in C92b. rewrite Esl in C92b.
    pose proof (la_sh _ _ _ HM2) as (Zs2 & Zz2 & _).
    pose proof (ia_fs v _ M2 472 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C488b. unfold BAD in C488b.
    pose proof (ia_fs v _ M2 360 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C368b. rewrite ShadowSym.shadow_of_div in C368b.
    pose proof (la_retc _ _ _ HM2) as C296b. cbn [w_r ir_ret irset_next] in C296b.
    pose proof (cell_mod s6a_segs M2 (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296b
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296b'.
    assert (WS8b : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M2 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM2); lia).
    assert (WS92b : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> M2 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM2); lia).
    pose proof (lmemA_upd_length v (mkW sc c (irset_next r n2)) M2 (wrap32 (is_length s - copy)) C HM2
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as HM3.
    cbn [wset_s w_s w_c w_r] in HM3. rewrite <- Es1 in HM3. rewrite <- sw_wrap32 in HM3.
    set (M3 := wbytes M2 (zw (S + 108)) (Z_to_le_bytes 4 (szwrap 32 (is_length s - copy)))) in HM3.
    assert (MF3 : MFRAMEA0 v (ir_put r) (ir_put r) M M3).
    { apply (mfa0_trans v _ M M2 M3); [exact MF2|]. unfold M3.
      apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    assert (HMr1 : forall s'' M', LMEMA v (mkW s'' c (irset_next r n2)) M' -> LMEMAN v (mkW s'' c r1) M').
    { intros s'' M' K. exists n2. cbn [wset_r w_r].
      exact (lmemA_rset v (mkW s'' c (irset_next r n2)) (irset_next r1 n2) M' K eq_refl eq_refl eq_refl eq_refl). }
    assert (HX1 : LXA v (mkW s1 c r1)).
    { apply (LXA_chg v s c r s1 c r1 HX NH NB); first [ exact Es1w | exact Es1b | exact Es1f | exact Es1h
        | (rewrite Es1m; unfold live_modeA; rewrite Hm; cbv; discriminate)
        | (rewrite Es1m, Es1k; unfold bk_okA; rewrite Hm; split; intros Y; discriminate Y)
        | (rewrite Es1m, Hm; cbv; discriminate) | reflexivity | lia
        | (unfold r1, InflGzComM.cm_r1; cbn [ir_ret irset_next irset_have]; lia) ]. }
    rewrite Es1l.
    destruct (Z.eq_dec (is_length s) copy) as [L0|L1].
    - (* ======== the new length 0: length := 0, mode := NAME, NAME's code ======== *)
      replace (wrap32 (is_length s - copy) =? 0) with true by (rewrite L0, Z.sub_diag; reflexivity). cbn [negb].
      pose proof (iex_upd0 M2 R2 FA S ZP) as W. iaA_feed W.
      specialize (W (is_length s) copy (I0 + ir_next r) (ir_have r)). iaA_feed W.
      destruct W as (R3 & MS3 & E21 & E24 & Fr3).
      fold M3 in MS3.
      set (s2 := iset_mode (iset_length s1 0) NAME).
      assert (C5043 : cell s6a_segs M3 (FA + 488) 8 ((S + 108) / 2 ^ 3)).
      { unfold M3. apply cell_write_other; [exact D504 | ..]; first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
      assert (TB3 : ck_tabs_shz0 M3).
      { apply (ck_tabs_client M2 M3 [(S + 108, 4)]); [| | exact TB2].
        - intros y Hy. exists S, 7176. cbn [in_franges] in Hy. split; [exact AmS | lia].
        - unfold M3. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
          intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
      destruct (ext_tail_mem s1 c (irset_next r n2) M3 HM3 ltac:(cbn [ir_put irset_next]; lia) TB3 C5043)
        as (HM4 & MF4 & TB4 & C5044).
      fold s2 in HM4.
      set (M4 := wbytes (wbytes M3 (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186)) in *.
      assert (HX2 : LXA v (mkW s2 c r1)).
      { apply (LXA_chg v s1 c r1 _ _ _ HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB));
          first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, NAME, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold NAME, FLAGS; lia)
                (*               speed fix (proof only),            's InflGzNamA5 change (        ): the ret-range premise is
                   taken from HX1 by position (the 6th conjunct of LXA) before the tauto branch, which stays the fallback *)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; destruct Y as (_ & _ & _ & _ & _ & Yr & _);
                   exact Yr)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ]. }
      assert (C504b4 : cell s6a_segs M4 (FA + 504) 8 (Z.shiftr (S + 56) 3)).
      { rewrite Z.shiftr_div_pow2 by lia. unfold M4, M3.
        apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact D504b | ..] | ..] | ..];
          first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
      destruct (TONAME s2 r1 R3 M4 eq_refl (HMr1 s2 M4 HM4) C5044 TB4 HX2
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; try assumption; rewrite U30, ShadowSym.shadow_of_div;
                        reflexivity)
                  ltac:(unfold LVARSA; cbn [w_r]; rewrite E1n, E1h; iaA_keepr;
                        repeat split; first [assumption | rewrite E21; f_equal; lia | exact E24])
                  C504b4 (RG1 s2)
                  ltac:(cbn [is_check iset_mode iset_length s2]; rewrite Es1c; exact Hck2))
        as (R5 & M5 & pc5 & MS5 & HP5).
      exists R5, M5, pc5. split.
      { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|]. eapply mstepsF_trans; [exact MS3 | exact MS5]. }
      apply (arm_postA_chain v (mkW s c r) (mkW s2 c r1) M M4); [exact SB1 | | exact HP5].
      cbn [w_r]. apply MFRAMEA_of0. exact (mfa0_trans v _ M M3 M4 MF3 MF4).
    - (* ======== the new length not 0: inf_leave ======== *)
      assert (Hnz : wrap32 (is_length s - copy) <> 0) by (rewrite wrap32_id by lia; lia).
      rewrite (proj2 (Z.eqb_neq _ _) Hnz). cbn [negb].
      pose proof (iex_updl M2 R2 FA S ZP) as W. iaA_feed W.
      specialize (W (is_length s) copy (I0 + ir_next r) (ir_have r) (ir_ret r mod 2 ^ 64)). iaA_feed W.
      destruct W as (R3 & MS3 & E21 & E24 & E27 & Fr3).
      fold M3 in MS3.
      exists R3, M3, pca_leave. split.
      { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2 | exact MS3]. }
      cbn [arm_postA]. split; [reflexivity|]. split; [| cbn [w_r]; apply MFRAMEA_of0; exact MF3].
      split; [exact (HMr1 s1 M3 HM3)|]. split; [exact HX1|]. split; [exact SB1|].
      cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
      split; [iaA_keepr; repeat split; try assumption; rewrite U30, ShadowSym.shadow_of_div; reflexivity|].
      split; [rewrite E1n, E1h; iaA_keepr; repeat split; first [assumption | rewrite E21; f_equal; lia | exact E24]|].
      rewrite E27. change (ir_ret r1) with (ir_ret r). apply zw_neg_mod.
  Qed.
End XC.

(** InflHdComA3.hc_sr_length_hA, word for word *)
Lemma ext_sr_length_hA : forall s, SRNGq s -> 0 <= is_length s < 2 ^ 32.
Proof. intros s H. do 14 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

(**               's EXTRA core (InflGzExlA5), which EXLEN / OS / TIME / FLAGS take as a hypothesis *)
Theorem arm_EXTRA_coreAT_ok : InflGzExlA5.arm_EXTRA_coreAT.
Proof.
  intros v RNG s c r R M TB C FP HD0 Hm HMn HX HF HV H1 HP N4.
  pose proof (InflA_LlLib.RGA_of_pinvc v _ HP N4) as RG. InflArmLib6.open_pinv HP.
  exact (ext_coreA v C RNG FP s c r R M HD0 Hm TB HMn HX HF HV H1 RG (InflGzHcrc3.hc_sr_check s SR)
           (ext_sr_length_hA s SR)).
Qed.

(** EXTRA's arm with no gz_header, crc32's tables' shadow at its entry (InflArmT6a,           route (a)) *)
Theorem arm_EXTRA_simAT_N : InflArmN6a.arm_stmtA0TN EXTRA.
Proof.
  intros v RNG w R M NPw TB HD0 C FP Hm HE HP. destruct w as [s c r]. cbn [w_s] in Hm.
  pose proof NPw as N4. unfold InflArmN6a.NPA in N4.   (* HNE-2 A7 *)
  rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (InflArmLib6.arm_for ivar_16 (ca_flush v) EXTRA) with arm_EXTRA.
  destruct HE as (HM & HX & (HF & HV & _ & _) & C504 & H1).
  exact (arm_EXTRA_coreAT_ok v RNG s c r R M TB C FP HD0 Hm (conj (LMEMAN_of v _ M HM) C504) HX HF HV H1 HP N4).
Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem arm_EXTRA_simAT : InflArmT6a.arm_stmtA0T EXTRA.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N EXTRA arm_EXTRA_simAT_N). Qed.
End FXG.
