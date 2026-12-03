(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (H3, inflate() on ASan, EXTRA with the header record,           ): hext_coreAh, EXTRA's code from its
   entry with the record H <> 0 (ext_coreA's seam), the twin of          's                            The model steps
   are J6U/InflHdExtM's; NAME's code, into which EXTRA falls, is InflHdNamA3.hnam_coreAh; the chain is
   InflHdChainA.harm_postA_chain.
   - FEXTRA clear, or nothing to take: InflGzExtA1's walks, the record untouched (harm_post_of0A / the chain);
   - bytes taken: the head branch (iexh_noc / iexh_nom with the record untouched, or InflHdExtA3.hext_mc with the copy
     into head->extra), InflGzExtA3.ext_join, then iex_upd0 (to NAME with the record J6U/InflHdExtM.ex_g) or iex_updl.
   The memcpy's source window shadow is the Section hypothesis WSHIN (       's IAFP r11 field fa_wsh_in).
   zlib 1.4 (                 , hand-off J6A-hd-cores from        ; as       's 1.4 InflGzExtA4.ext_coreA, over
          's 1.4 InflHdExtA3.hext_mc and       's 1.4 InflHdNamA3.hnam_coreAh): STATEMENT CHANGE of hext_coreAh (citer:
   InflHdExtA5): the frame-504 cell (S + 56) >> 3 where 1.3.1 had getr R 1 = (S + 48) >> 3 (LMEMAn now holds frame
   488 = (S + 108) >> 3); flags at S + 28; state->length at S + 108; frames 288 / 360 / 472; ext_join and the head
   branch carry the frame-488 and frame-504 cells. *)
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
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead
  InflatePHead ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Lv3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzNamA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdNamA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExtA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExtA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExtA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExtA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdExtA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdExtA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdExtA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzLibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzCom1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzComM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzExtM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHdExtM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHdExt3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHdS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHd2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflHdOrd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflHdCom2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* ---- ex_g keeps the name, the comment and whether there is an extra buffer ---- *)
Lemma exg_name : forall s c r copy g, gzh_name (InflHdExtM.ex_g s c r copy g) = gzh_name g.
Proof.
  intros s c r copy g. unfold InflHdExtM.ex_g. destruct (gzh_extra g) as [l|]; [| reflexivity].
  destruct (_ <? _); [destruct g; reflexivity | reflexivity].
Qed.
Lemma exg_comment : forall s c r copy g, gzh_comment (InflHdExtM.ex_g s c r copy g) = gzh_comment g.
Proof.
  intros s c r copy g. unfold InflHdExtM.ex_g. destruct (gzh_extra g) as [l|]; [| reflexivity].
  destruct (_ <? _); [destruct g; reflexivity | reflexivity].
Qed.
Lemma exg_extra_none : forall s c r copy g, gzh_extra (InflHdExtM.ex_g s c r copy g) = None -> gzh_extra g = None.
Proof.
  intros s c r copy g. unfold InflHdExtM.ex_g. destruct (gzh_extra g) as [l|] eqn:E; [| intros _; reflexivity].
  destruct (_ <? _); [destruct g; cbn; discriminate | rewrite E; discriminate].
Qed.

(** NAME keeps put and a present extra buffer (InflHdOrd's, over InflHdS.hres_w) *)
Lemma nam_put : forall x, ir_put (w_r (fst (InflHdS.hres_w (harm_NAME x)))) = ir_put (w_r (fst x)).
Proof. intros x. exact (InflHdOrd.hkp_NAME x). Qed.
Lemma nam_kx : forall x, gzh_extra (snd x) <> None -> gzh_extra (snd (InflHdS.hres_w (harm_NAME x))) <> None.
Proof. intros x. exact (InflHdOrd.hkn_x_NAME x). Qed.

Section XH.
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
  Local Abbreviation H := (ca_hd v).
  Hypothesis WSHIN : forall P n, I0 <= P -> P + n <= I0 + NI -> 0 < n -> CalleeF6a.win_shad_rng RNG P n.

  Lemma hext_coreAh : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte)
                             hb g,
    H <> 0 -> hctxA v RNG hb g -> hrepA6 M H hb g -> is_mode s = EXTRA -> ck_tabs_shz0 M ->
    LMEMAn v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    RGA v (mkW s c r) -> 0 <= is_check s < 2 ^ 64 -> is_head s = 0 -> 0 <= is_length s < 2 ^ 32 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm EXTRA)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ harm_postA v (mkW s c r) hb g M (harm_EXTRA (mkW (iset_head s H) c r, g)) R' M' pc'.
  Proof using C FP WSHIN.
    intros s c r R M hb g HH0 HC HR Hm TB (HMN & C504) HX HF HV H1 RG Hck Hhd0 Hlr.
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
    pose proof (isl_head _ _ _ _ _ _ _ Sc) as C48. cbn [iset_head is_head w_s] in C48.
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
    (* NAME's code at the tail's end, with the record g1 *)
    assert (TONAME : forall (s1 : inflate_state) (r1 : iregs) (R1 : bvmap 5 word) (M1 : word -> option byte) g1,
               hctxA v RNG hb g1 -> hrepA6 M1 H hb g1 ->
               is_mode s1 = NAME -> LMEMAN v (mkW s1 c r1) M1 -> cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
               ck_tabs_shz0 M1 -> LXA v (mkW s1 c r1) -> LFIXA v R1 -> LVARSA v (mkW s1 c r1) R1 ->
               cell s6a_segs M1 (FA + 504) 8 (Z.shiftr (S + 56) 3) -> RGA v (mkW s1 c r1) -> 0 <= is_check s1 < 2 ^ 64 ->
               is_head s1 = 0 -> 0 <= is_length s1 < 2 ^ 32 ->
               exists R' M' pc', mstepsF s6a_segs RNG (mkst R1 (zw iex_N) M1 s6a_rom) (mkst R' (zw pc') M' s6a_rom)
                 /\ harm_postA v (mkW s1 c r1) hb g1 M1 (harm_NAME (mkW (iset_head s1 H) c r1, g1)) R' M' pc').
    { intros s1 r1 R1 M1 g1 HC1 HR1 Hm1 HMN1 C5041 TB1 HX1 HF1 HV1 H11 RG1 Hck1 Hhd1 Hlr1.
      replace iex_N with (pca_arm NAME) by (vm_compute; reflexivity).
      exact (hnam_coreAh v C RNG FP s1 c r1 R1 M1 hb g1 HH0 HC1 HR1 Hm1 TB1 (conj HMN1 C5041) HX1 HF1 HV1 H11 RG1 Hck1
               Hhd1 Hlr1). }
    (* the tail's two stores keep the record *)
    assert (HRtail : forall g1 M1, hctxA v RNG hb g1 -> hrepA6 M1 H hb g1 ->
               hrepA6 (wbytes (wbytes M1 (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186)) H hb g1).
    { intros g1 M1 HC1 HR1.
      pose proof (hrepA6_S v C RNG hb g1 M1 (S + 108) (Z_to_le_bytes 4 0) HC1 HR1 ltac:(lia)
                    ltac:(rewrite length_Z_to_le_bytes'; cbn; lia)) as K.
      exact (hrepA6_S v C RNG hb g1 _ (S + 8) (Z_to_le_bytes 4 16186) HC1 K ltac:(lia)
               ltac:(rewrite length_Z_to_le_bytes'; cbn; lia)). }
    replace (pca_arm EXTRA) with iex_A by (vm_compute; reflexivity).
    destruct (Z.eq_dec (Z.land (is_flags s) 1024) 0) as [Fx0|Fx1].
    { (* ======== FEXTRA clear: length := 0, mode := NAME, NAME's code, the record untouched ======== *)
      rewrite (InflHdExtM.harm_EXTRA_skip_h s c r g H Fx0).
      pose proof (proj2 EF4 Fx0) as FB0.
      pose proof (iex_skip M R FA S ZP fb) as W. iaA_feed W. destruct W as (R1 & MS1 & B22 & Fr1).
      set (s1 := iset_mode (iset_length s 0) NAME).
      destruct (ext_tail_mem v C s c r0 M HM ltac:(change (ir_put r0) with (ir_put r); lia) TB C504')
        as (HM1 & MF1 & TB1 & C5041).
      fold s1 in HM1.
      set (M1 := wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186)) in *.
      assert (HX1 : LXA v (mkW s1 c r)).
      { apply (LXA_chg v s c r _ _ _ HX NH NB);
          first [ reflexivity | lia
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, NAME, SYNC; lia)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold NAME, FLAGS; lia) ]. }
      destruct (TONAME s1 r R1 M1 g HC (HRtail g M HC HR) eq_refl ltac:(exists n0; exact HM1) C5041 TB1 HX1
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  ltac:(unfold M1; apply cell_write_other; [apply cell_write_other; [exact H1 | ..] | ..];
                        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia])
                  RG Hck Hhd0 ltac:(cbn [is_length iset_mode iset_length s1]; lia))
        as (R2 & M2 & pc2 & MS2 & HP2).
      exists R2, M2, pc2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      apply (harm_postA_chain v C RNG (mkW s c r) (mkW s1 c r) hb g g M M1 (harm_NAME (mkW (iset_head s1 H) c r, g))
               R2 M2 pc2 HC (ZiHdKept.hrel_refl g) (HRtail g M HC HR) ltac:(cbn [w_r]; lia)
               ltac:(rewrite nam_put; cbn [fst w_r]; lia)
               ltac:(split; [reflexivity | split; reflexivity])
               (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF1))
               (CLRSA_noclr hb g g M1 (InflHdS.NOCLR_refl g)) HP2);
        intros _ _; reflexivity. }
    pose proof (fun E => Fx1 (proj1 EF4 E)) as FB1.
    set (copy := InflGzExtM.ex_copy s r).
    assert (Ecp : copy = (if ir_have r <? is_length s then ir_have r else is_length s)) by reflexivity.
    destruct (Z.eq_dec copy 0) as [Hc0|Hc1].
    { (* ======== FEXTRA set, nothing to take, the record untouched ======== *)
      rewrite (InflHdExtM.harm_EXTRA_zero_h s c r g H Fx1 Hc0).
      destruct (Z.eq_dec (is_length s) 0) as [L0|L1].
      - rewrite L0. cbn [Z.eqb negb]. rewrite L0 in C92.
        pose proof (iex_zero0 M R FA S ZP fb) as W. iaA_feed W. specialize (W (ir_have r)). iaA_feed W.
        destruct W as (R1 & MS1 & B22 & Fr1).
        set (s1 := iset_mode (iset_length s 0) NAME).
        destruct (ext_tail_mem v C s c r0 M HM ltac:(change (ir_put r0) with (ir_put r); lia) TB C504')
          as (HM1 & MF1 & TB1 & C5041).
        fold s1 in HM1.
        set (M1 := wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186)) in *.
        assert (HX1 : LXA v (mkW s1 c r)).
        { apply (LXA_chg v s c r _ _ _ HX NH NB);
            first [ reflexivity | lia
                  | (cbn [is_mode iset_mode s1]; unfold live_modeA, NAME, SYNC; lia)
                  | (cbn [is_mode iset_mode s1]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                  | (cbn [is_mode iset_mode s1]; unfold NAME, FLAGS; lia) ]. }
        destruct (TONAME s1 r R1 M1 g HC (HRtail g M HC HR) eq_refl ltac:(exists n0; exact HM1) C5041 TB1 HX1
                    ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                    ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                    ltac:(unfold M1; apply cell_write_other; [apply cell_write_other; [exact H1 | ..] | ..];
                          first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia])
                    RG Hck Hhd0 ltac:(cbn [is_length iset_mode iset_length s1]; lia))
          as (R2 & M2 & pc2 & MS2 & HP2).
        exists R2, M2, pc2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
        apply (harm_postA_chain v C RNG (mkW s c r) (mkW s1 c r) hb g g M M1 (harm_NAME (mkW (iset_head s1 H) c r, g))
                 R2 M2 pc2 HC (ZiHdKept.hrel_refl g) (HRtail g M HC HR) ltac:(cbn [w_r]; lia)
                 ltac:(rewrite nam_put; cbn [fst w_r]; lia)
                 ltac:(split; [reflexivity | split; reflexivity])
                 (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF1))
                 (CLRSA_noclr hb g g M1 (InflHdS.NOCLR_refl g)) HP2);
          intros _ _; reflexivity.
      - rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
        assert (Hh0 : ir_have r = 0) by (rewrite Ecp in Hc0; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
        assert (G24 : getr R 27 = zw 0) by (rewrite V24, Hh0; reflexivity).
        pose proof (iex_zerol M R FA S ZP fb) as W. iaA_feed W. specialize (W (is_length s) (ir_ret r mod 2 ^ 64)).
        iaA_feed W. destruct W as (R1 & MS1 & B27 & Fr1).
        exists R1, M, pca_leave. split; [exact MS1|].
        refine (harm_post_of0A v C RNG hb g (mkW s c r) (ALeave (mkW s c r)) M R1 M pca_leave HC Hhd0
                  ltac:(cbn [w_r]; lia) ltac:(cbn [InflHd2.ares_w w_r]; lia) HR _).
        cbn [arm_postA]. split; [reflexivity|]. split; [| apply mfA_refl].
        split; [exact HMN|]. split; [exact HX|]. split; [apply sbA_refl|].
        cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
        split; [iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; repeat split; assumption|].
        rewrite B27. apply zw_neg_mod. }
    (* ======== FEXTRA set, copy <> 0 bytes taken, the head branch ======== *)
    rewrite (InflHdExtM.harm_EXTRA_copy_h s c r g H HH0 Fx1 Hc1). fold copy.
    assert (Hcp : 0 < copy <= ir_have r /\ copy <= is_length s)
      by (rewrite Ecp in Hc1 |- *; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & ZH & _ & _ & _ & _ & Cext & Cxl & Cxm & _ & _ & _ & _ & _ & _
                      & _ & Rxl & Rxm & _ & _ & _ & _ & _ & _ & _ & Bx & _ & _).
    pose proof HC as (HD & _ & _ & _ & Fx & _ & _ & _ & _ & _ & RH & RHs & _).
    assert (RHs' : rng RNG (H / 2 ^ 3 + 2147450880) 10).
    { rewrite (nshz8S H 80 ltac:(lia) Hhal ltac:(lia) ltac:(reflexivity)) in RHs. rewrite ShadowSym.shadow_of_div in RHs.
      exact RHs. }
    assert (H47 : H + 80 <= 2 ^ 47) by (clear - Ham; unfold amem_rng, SHB, HIGHMEM_LO in Ham; lia).
    assert (HEADB : exists R1 M1 g1, mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom) (mkst R1 (zw iex_P) M1 s6a_rom)
               /\ exP v r copy R1 /\ LMEMA v (mkW s c r0) M1 /\ hrepA6 M1 H hb g1
               /\ g1 = InflHdExtM.ex_g s c r copy g /\ ZiHdKept.hrel g g1
               /\ MFRAMEAH v hb g (ir_put r) (ir_put r) M M1 /\ ck_tabs_shz0 M1
               /\ cell s6a_segs M1 (FA + 488) 8 ((S + 108) / 2 ^ 3) /\ cell s6a_segs M1 (FA + 504) 8 ((S + 56) / 2 ^ 3)).
    { assert (EW : wrap32 (gzh_extra_len g - is_length s) = (gzh_extra_len g - is_length s) mod 2 ^ 32)
        by (unfold wrap32; change 4294967295 with (Z.ones 32); apply Z.land_ones; lia).
      destruct (gzh_extra g) as [l|] eqn:Ex.
      - cbn [optrA] in Cext. pose proof Bx as Bx0. cbn [obufA] in Bx0. destruct Bx0 as (Bp0 & Bp1 & Bp2 & _).
        cbn [obuf_fitA] in Fx.
        destruct (Z_lt_le_dec (wrap32 (gzh_extra_len g - is_length s)) (gzh_extra_max g)) as [Lm|Gm].
        + destruct (hext_mc v C RNG FP WSHIN s c r n0 fb R M hb g l copy HH0 HC HR TB HM HF HV C504' H1' RG Hlr Hfb C25
                      eq_refl FB1 Ex Lm eq_refl Hc1)
            as (R1 & M1 & MS1 & HP1 & HM1 & HR1 & MF1 & TB1 & C4881 & C5041 & K1).
          exists R1, M1, (InflHdExtM.ex_g s c r copy g).
          split; [exact MS1|]. split; [exact HP1|]. split; [exact HM1|]. split; [exact HR1|]. split; [reflexivity|].
          split; [exact K1|]. split; [exact MF1 | split; [exact TB1 | split; [exact C4881 | exact C5041]]].
        + (* len >= extra_max: no copy, the record untouched *)
          rewrite EW in Gm.
          pose proof (iexh_nom M R FA S ZP fb) as W. iaA_feed W. specialize (W H). iaA_feed W.
          specialize (W (ir_have r) (is_length s) copy (hba_x hb) (gzh_extra_len g) (gzh_extra_max g)). iaA_feed W.
          destruct W as (R1 & MS1 & B5 & B27 & B22 & Fr1).
          exists R1, M, g. split; [exact MS1|].
          split.
          { unfold exP, LFIXCA. repeat match goal with |- _ /\ _ => split end;
              first [ assumption | (iaA_keepr; assumption) | match goal with |- ?G => idtac "XPN" G end ]. }
          split; [exact HM|]. split; [exact HR|].
          split; [symmetry; apply (InflHdExt3.exh_g_big s c r copy g l Ex); rewrite EW; exact Gm|].
          split; [apply ZiHdKept.hrel_refl|].
          split; [exact (MFRAMEAH_of v hb g _ _ _ _ (mfA_refl v _ M))|]. split; [exact TB | split; [exact C504' | exact H1']].
      - (* head->extra NULL: no copy, the record untouched *)
        cbn [optrA] in Cext.
        pose proof (iexh_noc M R FA S ZP fb) as W. iaA_feed W. specialize (W H). iaA_feed W.
        specialize (W (ir_have r) (is_length s) copy). iaA_feed W.
        destruct W as (R1 & MS1 & B5 & B27 & B22 & Fr1).
        exists R1, M, g. split; [exact MS1|].
        split.
        { unfold exP, LFIXCA. repeat match goal with |- _ /\ _ => split end;
            first [ assumption | (iaA_keepr; assumption) | match goal with |- ?G => idtac "XPC" G end ]. }
        split; [exact HM|]. split; [exact HR|].
        split; [symmetry; exact (InflHdExt3.exh_g_none s c r copy g Ex)|].
        split; [apply ZiHdKept.hrel_refl|].
        split; [exact (MFRAMEAH_of v hb g _ _ _ _ (mfA_refl v _ M))|]. split; [exact TB | split; [exact C504' | exact H1']]. }
    destruct HEADB as (R1 & M1 & g1 & MS1 & HP1 & HM1 & HR1 & Eg1 & K1 & MF1 & TB1 & C4881 & C5041).
    rewrite <- Eg1.
    pose proof (hctxA_hrel v RNG hb g g1 M1 HC K1 HR1) as HC1.
    assert (NOC : InflHdS.NOCLR g g1).
    { rewrite Eg1. split; [exact (exg_extra_none s c r copy g)|].
      split; intros E; [rewrite exg_name in E | rewrite exg_comment in E]; exact E. }
    destruct (ext_join v C RNG FP s c r n0 copy R1 M1 HM1 HX RG TB1 Hck HP1 ltac:(lia) C4881 C5041)
      as (R2 & M2 & MS2 & HU2 & HMN2 & MF2 & Hck2 & D504 & TB2 & D504b).
    pose proof HMN2 as (n2 & HM2). cbn [wset_r w_r] in HM2.
    pose proof HU2 as (HF2 & U1 & U30 & U21 & U24 & U26 & U19 & U29 & U17 & U27).
    pose proof HF2 as (K2 & K8 & K9 & K18 & K25 & K23 & K20 & K28 & K29 & K31 & K3 & K4 & K10).
    pose proof (hrepA6_mframeA v C RNG hb g1 (ir_put r) (ir_put r) M1 M2 HC1 HR1 ltac:(lia) ltac:(lia)
                  (MFRAMEA_of0 v _ _ _ _ MF2)) as HR2.
    assert (HMF2 : MFRAMEAH v hb g (ir_put r) (ir_put r) M M2)
      by exact (MFRAMEAH_trans v hb g g _ _ _ M M1 M2 MF1 (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF2))
                  (fun x Hx => Hx)).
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
    assert (Es1d : is_head s1 = 0) by (rewrite Es1; subst sc; unfold InflGzComM.cm_s1; destruct (hcrc_on s); exact Hhd0).
    assert (Es1c : is_check s1 = is_check sc) by (rewrite Es1; reflexivity).
    assert (SB1 : same_blocksA s s1)
      by (rewrite Es1; subst sc; unfold InflGzComM.cm_s1, same_blocksA; destruct (hcrc_on s); (split; [reflexivity | split; reflexivity])).
    assert (E1h : ir_have r1 = ir_have r - copy) by (unfold r1, InflGzComM.cm_r1; cbn; apply wrap32_id; lia).
    assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
    pose proof (rga_cm_r1 v C s c r copy RG ltac:(lia)) as RG1.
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
    pose proof (hrepA6_S v C RNG hb g1 M2 (S + 108) (Z_to_le_bytes 4 (szwrap 32 (is_length s - copy))) HC1 HR2 ltac:(lia)
                  ltac:(rewrite length_Z_to_le_bytes'; cbn; lia)) as HR3. fold M3 in HR3.
    assert (MF3 : MFRAMEA0 v (ir_put r) (ir_put r) M2 M3).
    { unfold M3. apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    assert (HMF3 : MFRAMEAH v hb g (ir_put r) (ir_put r) M M3)
      by exact (MFRAMEAH_trans v hb g g _ _ _ M M2 M3 HMF2 (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF3))
                  (fun x Hx => Hx)).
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
    - (* ======== the new length 0: length := 0, mode := NAME, NAME's code with the record g1 ======== *)
      replace (wrap32 (is_length s - copy) =? 0) with true by (rewrite L0, Z.sub_diag; reflexivity). cbn [negb].
      (* r2 port fix: the placed InflGzExtA2.iex_upd0 closes over {fx} M R FA S ZP (About,       k123), not fb *)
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
      destruct (ext_tail_mem v C s1 c (irset_next r n2) M3 HM3 ltac:(cbn [ir_put irset_next]; lia) TB3 C5043)
        as (HM4 & MF4 & TB4 & C5044).
      fold s2 in HM4.
      set (M4 := wbytes (wbytes M3 (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186)) in *.
      assert (HX2 : LXA v (mkW s2 c r1)).
      (* r2 speed fix (k125: this sentence 86 s u): each of LXA_chg's ten side goals (InflA_ClR8a l.204-207, in order)
         by its own closer from the old first [..] list, so no failing lia runs over the walk context *)
      { apply (LXA_chg v s1 c r1 _ _ _ HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)).
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - cbn [is_mode iset_mode s2]; unfold live_modeA, NAME, SYNC; lia.
        - cbn [is_mode iset_mode s2]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y.
        - cbn [is_mode iset_mode s2]; unfold NAME, FLAGS; lia.
        - reflexivity.
        - (* LXA's 6th conjunct (InflA_ClR8a l.211's pattern); tauto over the walk context took 80 s (k126) *)
          pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y.
          destruct Y as (_ & _ & _ & _ & _ & Yr & _); exact Yr.
        - exact Xmsg. }
      pose proof (HRtail g1 M3 HC1 HR3) as HR4. fold M4 in HR4.
      assert (HMF4 : MFRAMEAH v hb g (ir_put r) (ir_put r) M M4)
        by exact (MFRAMEAH_trans v hb g g _ _ _ M M3 M4 HMF3 (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF4))
                    (fun x Hx => Hx)).
      assert (C504b4 : cell s6a_segs M4 (FA + 504) 8 (Z.shiftr (S + 56) 3)).
      { rewrite Z.shiftr_div_pow2 by lia. unfold M4, M3.
        apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact D504b | ..] | ..] | ..];
          first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
      destruct (TONAME s2 r1 R3 M4 g1 HC1 HR4 eq_refl (HMr1 s2 M4 HM4) C5044 TB4 HX2
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; try assumption; rewrite U30, ShadowSym.shadow_of_div;
                        reflexivity)
                  ltac:(unfold LVARSA; cbn [w_r]; rewrite E1n, E1h; iaA_keepr;
                        repeat split; first [assumption | rewrite E21; f_equal; lia | exact E24])
                  C504b4 (RG1 s2)
                  ltac:(cbn [is_check iset_mode iset_length s2]; rewrite Es1c; exact Hck2)
                  ltac:(cbn [is_head iset_mode iset_length s2]; exact Es1d)
                  ltac:(cbn [is_length iset_mode iset_length s2]; lia))
        as (R5 & M5 & pc5 & MS5 & HP5).
      exists R5, M5, pc5. split.
      { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|]. eapply mstepsF_trans; [exact MS3 | exact MS5]. }
      apply (harm_postA_chain v C RNG (mkW s c r) (mkW s2 c r1) hb g g1 M M4 (harm_NAME (mkW (iset_head s2 H) c r1, g1))
               R5 M5 pc5 HC K1 HR4 ltac:(cbn [w_r]; change (ir_put r1) with (ir_put r); lia)
               ltac:(rewrite nam_put; cbn [fst w_r]; change (ir_put r1) with (ir_put r); lia)
               SB1 HMF4 (CLRSA_noclr hb g g1 M4 NOC) HP5).
      + intros N E. exfalso. exact (nam_kx (mkW (iset_head s2 H) c r1, g1) N E).
      + intros _ _. rewrite Eg1. apply exg_name.
      + intros _ _. rewrite Eg1. apply exg_comment.
    - (* ======== the new length not 0: inf_leave ======== *)
      assert (Hnz : wrap32 (is_length s - copy) <> 0) by (rewrite wrap32_id by lia; lia).
      rewrite (proj2 (Z.eqb_neq _ _) Hnz). cbn [negb].
      (* r2 port fix: the placed InflGzExtA2.iex_updl closes over {fx} M R FA S ZP (About,       k124), not fb *)
      pose proof (iex_updl M2 R2 FA S ZP) as W. iaA_feed W.
      specialize (W (is_length s) copy (I0 + ir_next r) (ir_have r) (ir_ret r mod 2 ^ 64)). iaA_feed W.
      destruct W as (R3 & MS3 & E21 & E24 & E27 & Fr3).
      fold M3 in MS3.
      exists R3, M3, pca_leave. split.
      { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2 | exact MS3]. }
      change (mkW (iset_head s1 H) c r1) with (whd (mkW s1 c r1) H).
      cbn [harm_postA]. rewrite hc_whd0 by (cbn [w_s]; exact Es1d).
      split; [reflexivity|].
      split.
      { split; [exact (HMr1 s1 M3 HM3)|]. split; [exact HX1|]. split; [exact SB1|].
        cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
        split; [iaA_keepr; repeat split; try assumption; rewrite U30, ShadowSym.shadow_of_div; reflexivity|].
        split; [rewrite E1n, E1h; iaA_keepr; repeat split; first [assumption | rewrite E21; f_equal; lia | exact E24]|].
        rewrite E27. change (ir_ret r1) with (ir_ret r). apply zw_neg_mod. }
      split; [unfold whd; cbn [w_r]; change (ir_put r1) with (ir_put r); exact HMF3|].
      split; [unfold whd; cbn [w_s]; apply is_head_set|].
      split; [exact HR3 | exact (CLRSA_noclr hb g g1 M3 NOC)].
  Qed.
End XH.
End FXG.
