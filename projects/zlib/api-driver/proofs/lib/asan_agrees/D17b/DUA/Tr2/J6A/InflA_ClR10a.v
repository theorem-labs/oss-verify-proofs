(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_ClR10a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): CODELENS over the relation, part 10: after LENS's call, on
   InflA_Cl7a's walks, against J6U's cdB_res / cdC_res.
   - bad_tail: a call not built (ret <> 0): ret to frame 296, the message, mode = BAD, the dispatch head, BAD's arm
     (lmemA_ret, lmemA_msg, lmemA_upd_mode, bad_head); cle_lensbad / cle_distsbad, after LENS / DISTS.
   - cle_dists: LENS built: distcode / distbits for DISTS and inflate_table(DISTS) through ITC, to its return icl_DR
     with lrA for J6U's cd_S2.
   At 1.4 the kept registers across the walks are s3 / s4 / s11 (bits / hold / have), s6 / s10 (next's / ndist's
   shadow addresses); next is in frame 496 (LMEMA). The 1.3.1 text was        's (          ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR9a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Tail.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Variable HPv : (word -> option byte) -> Prop.
  Hypothesis HPmf : forall put0 put1 M M', HPv M -> MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v ->
                    HPv M'.
  Hypothesis ITC : itcall_ia v HPv RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac wo :=
    repeat (apply cell_write_other; [| lia | zg | lia | rewrite ?length_Z_to_le_bytes'; zg
                                    | rewrite ?length_Z_to_le_bytes'; zg]);
    first [assumption | apply cell_write_same; [lia | zg]].
  (* lrA's parts and the context's facts *)
  Local Ltac open_lr HL :=
    destruct HL as (HM & HP & MF & HX & RG & KP & L2 & L8 & L9 & L18 & L21 & L25 & L24 & L3 & L4 & L22 & L26 & L27
                    & L20 & L19 & C112 & C504 & C488x & Hm & Hge & HD & Hret0);
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin);
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin;
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI);
    pose proof (ia_fpF v RNG FP C) as FpF; pose proof (ia_fpS v RNG FP) as FpS;
    pose proof (ia_fpSs v RNG FP C) as FpSs; pose proof (ia_fpZ v RNG FP) as FpZ; pose proof (ia_fpZs v RNG FP C) as FpZs;
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _);
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
  (* the slots the tails' walks read *)
  Local Ltac tail_slots HM Mx :=
    pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C432;
    pose proof (cell_mod s6a_segs _ (FA + 416) 8 _ (ca_FK v mod 2 ^ 64) C432
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C432';
    assert (Hfk : 0 <= ca_FK v mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia);
    pose proof (ia_fs v _ _ 408 _ HM ltac:(unfold ia_fslots; ia_inl)) as C424;
    pose proof (ia_fs v _ _ 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C440;
    pose proof (ia_fs v _ _ 464 _ HM ltac:(unfold ia_fslots; ia_inl)) as C472;
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480;
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C456;
    rewrite ShadowSym.shadow_of_div in C456;
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488; unfold BAD in C488;
    pose proof (ia_fs v _ _ 224 _ HM ltac:(unfold ia_fslots; ia_inl)) as C224;
    assert (W296 : forall y : word, FA + 288 <= bv_unsigned y < FA + 296 -> Mx y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia);
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mx y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia);
    assert (WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> Mx y <> None)
      by (intros y Hy; apply (la_map_Z _ _ _ HM); lia).

  (** a call not built: from the walk's dispatch head to BAD's arm *)
  Lemma bad_tail : forall (w0 : iw) (M0 : word -> option byte) (s sk : inflate_state) (c : icall) (r : iregs)
                          (R : bvmap 5 word) (M : word -> option byte) (pc msg str ret : Z) (R1 : bvmap 5 word),
    lrA v HPv w0 M0 s sk c r R M -> (ret = 1 \/ ret = -1) -> -1 <= msg <= 27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.MsgA.msgA_ok msg str ->   (* r8 (g-residue): the message's string *)
    is_wrap sk = is_wrap s -> is_wbits sk = is_wbits s -> is_flags sk = is_flags s -> is_havedict sk = is_havedict s ->
    same_blocksA s sk ->
    mstepsF s6a_segs RNG (mkst R (zw pc) M s6a_rom)
      (mkst R1 (zw itab_D) (wbytes (wbytes (wbytes M (zw (FA + 288)) (Z_to_le_bytes 8 (ret mod 2 ^ 64)))
                                           (zw (ZP + 48)) (Z_to_le_bytes 8 str))
                                   (zw (S + 8)) (Z_to_le_bytes 4 16209)) s6a_rom) ->
    getr R1 1 = zw (S + 8) -> getr R1 29 = zw (ir_left r) -> getr R1 28 = zw (S + 28) -> getr R1 31 = zw (S + 108) ->
    getr R1 7 = zw (S + 56) -> getr R1 30 = zw ((S + 8) / 2 ^ 3 + 2147450880) ->
    (* InflCtx6a r7: the walk's reload of frame 432 *)
    getr R1 10 = zw (ca_FK v mod 2 ^ 64) ->
    (forall q, In q [2; 3; 4; 8; 9; 18; 19; 20; 21; 24; 25; 27]%bv -> getr R1 q = getr R q) ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw pc) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
      /\ arm_postA v w0 M0 (ARun tt (mkW (iset_mode sk BAD) (icset_msg c msg) (irset_ret r ret))) R' M' (pca_arm BAD)
      /\ HPv M'.
  Proof using C FP HPmf.
    intros w0 M0 s sk c r R M pc msg str ret R1 HL Hret Hmsg Hok Ew Eb Ef Eh SB MS1 R1_1 R1_29 R1_28 R1_31 R1_7 R1_30
           R1_10 FR.
    open_lr HL.
    pose proof (lmemA_ret v C (mkW sk c r) (irset_ret r ret) M (ret mod 2 ^ 64) HM eq_refl eq_refl eq_refl Rput
                  ltac:(rewrite Z.mod_mod by lia; reflexivity)) as HM1.
    cbn [wset_r] in HM1.
    pose proof (lmemA_msg v (mkW sk c (irset_ret r ret)) _ msg str C HM1 Rput Hok) as HM2.
    cbn [wset_c w_s w_c w_r] in HM2.
    pose proof (lmemA_upd_mode v (mkW sk (icset_msg c msg) (irset_ret r ret)) _ BAD C HM2 Rput) as HM3.
    cbn [wset_s w_s w_c w_r] in HM3.
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & Xret & _).
    assert (HX3 : LXA v (mkW (iset_mode sk BAD) (icset_msg c msg) (irset_ret r ret))).
    { apply (LXA_chg v s c r _ _ _ HX).
      - rewrite Hm. unfold CODELENS, HEAD. lia.
      - rewrite Hm. unfold CODELENS, BAD. lia.
      - exact Ew.
      - exact Eb.
      - exact Ef.
      - exact Eh.
      - cbn [is_mode iset_mode]. unfold live_modeA, BAD, SYNC. lia.
      - cbn [is_mode iset_mode]. unfold bk_okA, BAD, LENEXT, DIST. split; intros X; discriminate X.
      - cbn [is_mode iset_mode]. unfold BAD, FLAGS. lia.
      - reflexivity.
      - cbn [ir_ret irset_ret]. lia.
      - cbn [ic_msg icset_msg]. exact Hmsg. }
    assert (MF3 : MFRAMEA0 v (ir_put r) (ir_put r) M
                    (wbytes (wbytes (wbytes M (zw (FA + 288)) (Z_to_le_bytes 8 (ret mod 2 ^ 64)))
                                    (zw (ZP + 48)) (Z_to_le_bytes 8 str)) (zw (S + 8)) (Z_to_le_bytes 4 16209))).
    { apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_Z v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof (HPmf _ _ _ _ HP MF3 ltac:(lia) ltac:(lia)) as HP3.
    destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
    assert (MFA : MFRAMEA v (ir_put (w_r w0)) (ir_put r) M0
                    (wbytes (wbytes (wbytes M (zw (FA + 288)) (Z_to_le_bytes 8 (ret mod 2 ^ 64)))
                                    (zw (ZP + 48)) (Z_to_le_bytes 8 str)) (zw (S + 8)) (Z_to_le_bytes 4 16209))).
    { rewrite <- K1. exact (mfA_trans v _ _ _ _ _ _ MF (MFRAMEA_of0 v _ _ _ _ MF3)). }
    assert (SB3 : same_blocksA (w_s w0) (iset_mode sk BAD)).
    { apply (sbA_trans _ s); [exact K6|]. apply (sbA_trans _ sk); [exact SB | split; [reflexivity | split; reflexivity]]. }
    assert (KR : forall q, In q [2; 3; 4; 8; 9; 18; 19; 20; 21; 24; 25; 27]%bv -> getr R1 q = getr R q) by exact FR.
    assert (HF1 : LFIXA v R1).
    { unfold LFIXA. rewrite <- ShadowSym.shadow_of_div in R1_30. rewrite zw_mod in R1_10.
      rewrite !(KR 2%bv), !(KR 8%bv), !(KR 9%bv), !(KR 18%bv), !(KR 21%bv), !(KR 25%bv), !(KR 24%bv), !(KR 3%bv),
        !(KR 4%bv) by ia_inl.
      repeat split; assumption. }
    assert (B27 : getr R1 27 = zw (ir_have r)) by (rewrite (KR 27%bv) by ia_inl; exact L27).
    assert (B20 : getr R1 20 = zw (ir_hold r)) by (rewrite (KR 20%bv) by ia_inl; exact L20).
    assert (B19 : getr R1 19 = zw (ir_bits r)) by (rewrite (KR 19%bv) by ia_inl; exact L19).
    destruct (bad_head v C RNG FP HPv HPmf w0 M0 (mkW (iset_mode sk BAD) (icset_msg c msg) (irset_ret r ret)) R1 _ HM3
                HX3 HF1 B27 B20 B19 R1_29 eq_refl Rput ltac:(cbn [w_r ir_next irset_ret]; lia) HP3 MFA SB3)
      as (R2 & M2 & MS2 & POST & HP2).
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|]. split; [exact POST | exact HP2].
  Qed.

  (** LENS not built *)
  Lemma cle_lensbad : forall (w0 : iw) (M0 : word -> option byte) (s : inflate_state) (c : icall) (r : iregs)
                             (R : bvmap 5 word) (M : word -> option byte) (r1 : Z * arr * Z * Z * arr),
    lrA v HPv w0 M0 s (cd_S1 s r1) c r R M -> getr R 10 = zw (Callee6i.it_ret r1) ->
    (Callee6i.it_ret r1 = 1 \/ Callee6i.it_ret r1 = -1) ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_LR) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
      /\ arm_postA v w0 M0 (ARun tt (mkW (iset_mode (cd_S1 s r1) BAD)
                                          (icset_msg c MSG_invalid_literal_lengths_set)
                                          (irset_ret r (Callee6i.it_ret r1)))) R' M' (pca_arm BAD)
      /\ HPv M'.
  Proof using C FP HPmf.
    intros w0 M0 s c r R M r1 HL H10 Hret.
    pose proof HL as HL0. open_lr HL. tail_slots HM M.
    assert (R10 : getr R 10 = zw (Callee6i.it_ret r1 mod 2 ^ 64)) by (rewrite zw_mod; exact H10).
    assert (Hrt : 0 <= Callee6i.it_ret r1 mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    assert (Hrt0 : Callee6i.it_ret r1 mod 2 ^ 64 <> 0).
    { destruct Hret as [E|E]; rewrite E;
        [change (1 mod 2 ^ 64) with 1 | change ((-1) mod 2 ^ 64) with 18446744073709551615]; lia. }
    pose proof (icl_lens_bad M R FA S ZP (ir_left r) (ca_FK v mod 2 ^ 64)) as W. iaA_feedq W.
    specialize (W (Callee6i.it_ret r1 mod 2 ^ 64)). iaA_feedq W.
    destruct W as (R1 & MS1 & R1_10 & R1_1 & R1_29 & R1_28 & R1_31 & R1_7 & R1_30 & FR1).
    apply (bad_tail w0 M0 s _ c r R M icl_LR _ AddrA.d_inflate____str__12 _ R1 HL0 Hret); try reflexivity.
    - unfold MSG_invalid_literal_lengths_set. lia.
    - right; vm_compute; left; reflexivity.
    - split; [reflexivity | split; reflexivity].
    - exact MS1.
    - exact R1_1.
    - exact R1_29.
    - exact R1_28.
    - exact R1_31.
    - exact R1_7.
    - exact R1_30.
    - exact R1_10.
    - intros q Hq. cbn [In] in Hq.
      repeat (destruct Hq as [<-|Hq]; [apply FR1; reflexivity|]). destruct Hq.
  Qed.

  (** LENS built: the DISTS call, to its return *)
  Lemma cle_dists : forall (w0 : iw) (M0 : word -> option byte) (s : inflate_state) (c : icall) (r : iregs)
                           (R : bvmap 5 word) (M : word -> option byte) (r1 : Z * arr * Z * Z * arr),
    lrA v HPv w0 M0 s (cd_S1 s r1) c r R M -> getr R 10 = zw 0 ->
    2 <= Callee6i.it_table r1 <= 852 ->
    arr_len (Callee6i.it_tbl r1) = 1444 -> arr_len (Callee6i.it_work r1) = 288 ->
    ARRB (is_lens s) (Callee6i.it_work r1) (Callee6i.it_tbl r1) ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_LR) M s6a_rom) (mkst R' (zw icl_DR) M' s6a_rom)
      /\ lrA v HPv w0 M0 s (cd_S2 (cd_S1 s r1) (cd_call2 (cd_S1 s r1))) c r R' M'
      /\ getr R' 10 = zw (Callee6i.it_ret (cd_call2 (cd_S1 s r1)))
      /\ (Callee6i.it_ret (cd_call2 (cd_S1 s r1)) = 0 \/ Callee6i.it_ret (cd_call2 (cd_S1 s r1)) = 1
          \/ Callee6i.it_ret (cd_call2 (cd_S1 s r1)) = -1).
  Proof using C FP HPmf ITC.
    intros w0 M0 s c r R M r1 HL H10 Ht Lt Lw ABt.
    open_lr HL.
    set (s1 := cd_S1 s r1) in *.
    assert (En : is_next s1 = Callee6i.it_table r1) by reflexivity.
    pose proof HD as (QN & QD & QL & Alens & Awork & Acodes & AB).
    pose proof (ia_fs v _ _ 192 _ HM ltac:(unfold ia_fslots; ia_inl)) as C160.
    pose proof (ia_fs v _ _ 144 _ HM ltac:(unfold ia_fslots; ia_inl)) as C120.
    pose proof (ia_fs v _ _ 136 _ HM ltac:(unfold ia_fslots; ia_inl)) as C136.
    pose proof (ia_fs v _ _ 96 _ HM ltac:(unfold ia_fslots; ia_inl)) as C88.
    pose proof (ia_fs v _ _ 400 _ HM ltac:(unfold ia_fslots; ia_inl)) as C408.
    pose proof (ia_fs v _ _ 120 _ HM ltac:(unfold ia_fslots; ia_inl)) as C184.
    pose proof (ia_fs v _ _ 88 _ HM ltac:(unfold ia_fslots; ia_inl)) as C80.
    assert (Cnx : cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * is_next s1))
      by exact (isl_next s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)).
    assert (Cnl : cell s6a_segs M (S + 148) 4 (is_nlen s))
      by exact (isl_nlen s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)).
    assert (Cnd : cell s6a_segs M (S + 152) 4 (is_ndist s))
      by exact (isl_ndist s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)).
    assert (WS : forall y : word, S + 128 <= bv_unsigned y < S + 144 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    pose proof (icl_lens_ok M R FA S (ir_left r) 0) as W. iaA_feedq W.
    specialize (W (is_nlen s) (is_ndist s) (S + 1384 + 4 * is_next s1)). iaA_feedq W.
    destruct W as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_13 & R1_14 & R1_15 & R1_1 & FR1).
    lazymatch type of MS1 with mstepsF _ _ _ (mkst _ _ ?Mx _) => set (M1 := Mx) in * end.
    (* LMEMA for the state DISTS's call takes: distcode = CDyn next, distbits = 6 *)
    pose proof (lmemA_upd_distcode v (mkW s1 c r) M (CDyn (is_next s1)) C HM Rput) as HMa.
    cbn [wset_s w_s w_c w_r codeptr_addr] in HMa.
    pose proof (lmemA_upd_distbits v _ _ 6 C HMa Rput) as HMb. cbn [wset_s w_s w_c w_r] in HMb.
    set (sP := iset_distbits (iset_distcode s1 (CDyn (is_next s1))) 6) in *.
    assert (HMP : LMEMA v (mkW sP c r) M1) by exact HMb.
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M M1).
    { unfold M1.
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof (HPmf _ _ _ _ HP MF1 ltac:(lia) ltac:(lia)) as HP1.
    pose proof icl_DR_ok as RDR.
    assert (R1_11' : getr R1 11 = zw (S + 168 + 2 * is_nlen s)) by (rewrite R1_11; f_equal; lia).
    assert (Gpb : S + 140 = S + 136 /\ is_lenbits (w_s (mkW sP c r)) = 6
                  \/ S + 140 = S + 140 /\ is_distbits (w_s (mkW sP c r)) = 6) by (right; split; reflexivity).
    assert (PJ : forall (x : inflate_state) d b,
               is_next (iset_distbits (iset_distcode x d) b) = is_next x
               /\ is_lens (iset_distbits (iset_distcode x d) b) = is_lens x
               /\ is_codes (iset_distbits (iset_distcode x d) b) = is_codes x
               /\ is_work (iset_distbits (iset_distcode x d) b) = is_work x)
      by (intros x d b; repeat split; reflexivity).
    assert (PS : forall (x : inflate_state) q, is_nlen (cd_S1 x q) = is_nlen x /\ is_ndist (cd_S1 x q) = is_ndist x)
      by (intros x q; split; reflexivity).
    assert (Gnx : is_next (w_s (mkW sP c r)) = is_next s1)
      by (change (w_s (mkW sP c r)) with sP; unfold sP; exact (proj1 (PJ s1 _ _))).
    assert (GL15 : forall i, 0 <= i < is_ndist s -> arr_get (is_lens (w_s (mkW sP c r))) (is_nlen s + i) <= 15).
    { intros i Hi. pose proof (QL (is_nlen s + i) ltac:(lia)) as Q. exact (proj2 Q). }
    assert (GtyC : DISTS = CODES -> is_ndist s <= 19 /\ 6 = 7
                   /\ (forall i, 0 <= i < is_ndist s -> arr_get (is_lens (w_s (mkW sP c r))) (is_nlen s + i) <= 7))
      by (intros X; discriminate X).
    assert (GtyD : DISTS = DISTS -> is_ndist s <= 32) by (intros _; lia).
    assert (GtyL : DISTS = LENS -> is_ndist s <= 286) by (intros X; discriminate X).                      
    assert (Groom : is_next s1 + InftreesCoverage.it_room DISTS <= 1444)
      by (cbn [InftreesCoverage.it_room]; unfold ENOUGH_DISTS; lia).
    assert (Lt' : arr_len (is_codes (w_s (mkW sP c r))) = 1444) by exact Lt.
    assert (Lw' : arr_len (is_work (w_s (mkW sP c r))) = 288) by exact Lw.
    assert (AB' : ARRB (is_lens (w_s (mkW sP c r))) (is_work (w_s (mkW sP c r))) (is_codes (w_s (mkW sP c r))))
      by exact ABt.
    assert (Al' : arr_len (is_lens (w_s (mkW sP c r))) = 320) by exact Alens.
    assert (R1_2 : getr R1 2 = zw CSP) by (iaA_keepr; exact L2).
    assert (R1_4 : getr R1 4 = getr R0 4) by (iaA_keepr; exact L4).
    (* the call's result stays a variable: a conversion that reduced inflate_table on symbolic tables would not end *)
    remember (cd_call2 s1) as r2 eqn:Er2.
    (* the premise in the form itc_at states it, reached by rewrites (not by comparing the two setter chains) *)
    pose proof (itc_at v RNG HPv ITC (mkW sP c r) M1 R1 DISTS (is_nlen s) (is_ndist s) (is_next s1) 6 (S + 140)
                  (zw icl_DR) r2) as ITC2.
    match type of ITC2 with ?P -> _ => assert (Er2' : P) end.
    { rewrite Er2. unfold cd_call2. change (w_s (mkW sP c r)) with sP. unfold sP.
      destruct (PJ s1 (CDyn (is_next s1)) 6) as (_ & PJl & PJc & PJw). rewrite PJl, PJc, PJw.
      unfold s1. destruct (PS s r1) as (PSn & PSd). rewrite PSn, PSd. reflexivity. }
    clear ITC2.
    destruct (itc_at v RNG HPv ITC (mkW sP c r) M1 R1 DISTS (is_nlen s) (is_ndist s) (is_next s1) 6 (S + 140)
                (zw icl_DR) r2 Er2' HMP HP1 Rput Al' Lt' Lw' AB' R1_2 R1_4 R1_10 R1_11' R1_12 R1_13
                R1_14 R1_15 R1_1 RDR Gpb Gnx ltac:(lia) ltac:(lia) ltac:(lia) GL15 GtyC GtyD GtyL ltac:(lia) ltac:(lia) Groom)
      as (R2 & M2 & MS2 & R2_10 & Hret & R2k & HM2 & HP2 & Hok & Lt2 & Lw2 & ABt2 & HG2 & HK2 & HE2 & HKA2).
    assert (HM2' : LMEMA v (mkW (cd_S2 s1 r2) c r) M2).
    { rewrite <- it_state_S2. replace (S + 140 =? S + 136) with false in HM2 by (symmetry; apply Z.eqb_neq; lia).
      exact HM2. }
    assert (C112a : cell s6a_segs M1 (FA + 112) 8 (ir_left r)) by (unfold M1; wo).
    assert (C504a : cell s6a_segs M1 (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880)) by (unfold M1; wo).
    assert (C488a : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (unfold M1; wo).
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    split.
    - split; [exact HM2'|]. split; [exact HP2|].
      split; [exact (mfA_trans v _ _ _ _ _ _ MF (mfA_trans v _ _ _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF1)
                       (mfA_itc v (ir_put r) M1 M2 (S + 140) HG2 (conj HE2 HKA2) ltac:(lia) ltac:(lia))))|].
      split; [exact HX|]. split; [exact RG|]. split; [exact KP|].
      split; [iaA_keepr; exact L2|]. split; [iaA_keepr; exact L8|]. split; [iaA_keepr; exact L9|].
      split; [iaA_keepr; exact L18|]. split; [iaA_keepr; exact L21|]. split; [iaA_keepr; exact L25|].
      split; [iaA_keepr; exact L24|]. split; [iaA_keepr; exact L3|]. split; [iaA_keepr; exact L4|].
      split; [iaA_keepr; exact L22|]. split; [iaA_keepr; exact L26|]. split; [iaA_keepr; exact L27|].
      split; [iaA_keepr; exact L20|]. split; [iaA_keepr; exact L19|].
      split; [exact (cell_frame v C M1 M2 (FA + 112) 8 _ HK2 ltac:(lia) ltac:(zg) C112a)|].
      split; [exact (cell_frame v C M1 M2 (FA + 504) 8 _ HK2 ltac:(lia) ltac:(zg) C504a)|].
      split; [exact (cell_frame v C M1 M2 (FA + 488) 8 _ HK2 ltac:(lia) ltac:(zg) C488a)|].
      split; [exact Hm|]. split; [exact Hge|]. split; [exact HD | exact Hret0].
    - split; [exact R2_10 | exact Hret].
  Qed.

  (** DISTS not built *)
  Lemma cle_distsbad : forall (w0 : iw) (M0 : word -> option byte) (s s2 : inflate_state) (c : icall) (r : iregs)
                              (R : bvmap 5 word) (M : word -> option byte) (ret : Z),
    lrA v HPv w0 M0 s s2 c r R M -> getr R 10 = zw ret -> (ret = 1 \/ ret = -1) ->
    is_wrap s2 = is_wrap s -> is_wbits s2 = is_wbits s -> is_flags s2 = is_flags s -> is_havedict s2 = is_havedict s ->
    same_blocksA s s2 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_DR) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
      /\ arm_postA v w0 M0 (ARun tt (mkW (iset_mode s2 BAD) (icset_msg c MSG_invalid_distances_set) (irset_ret r ret)))
                   R' M' (pca_arm BAD)
      /\ HPv M'.
  Proof using C FP HPmf.
    intros w0 M0 s s2 c r R M ret HL H10 Hret Ew Eb Ef Eh SB.
    pose proof HL as HL0. open_lr HL. tail_slots HM M.
    assert (R10 : getr R 10 = zw (ret mod 2 ^ 64)) by (rewrite zw_mod; exact H10).
    assert (Hrt : 0 <= ret mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    assert (Hrt0 : ret mod 2 ^ 64 <> 0).
    { destruct Hret as [E|E]; rewrite E;
        [change (1 mod 2 ^ 64) with 1 | change ((-1) mod 2 ^ 64) with 18446744073709551615]; lia. }
    pose proof (icl_dists_bad M R FA S ZP (ir_left r) (ca_FK v mod 2 ^ 64)) as W. iaA_feedq W.
    specialize (W (ret mod 2 ^ 64)). iaA_feedq W.
    destruct W as (R1 & MS1 & R1_10 & R1_1 & R1_29 & R1_28 & R1_31 & R1_7 & R1_30 & FR1).
    apply (bad_tail w0 M0 s s2 c r R M icl_DR _ AddrA.d_inflate____str__13 ret R1 HL0 Hret); try assumption.
    - unfold MSG_invalid_distances_set. lia.
    - right; vm_compute; left; reflexivity.
    - intros q Hq. cbn [In] in Hq.
      repeat (destruct Hq as [<-|Hq]; [apply FR1; reflexivity|]). destruct Hq.
  Qed.
End Tail.
End FXG.
