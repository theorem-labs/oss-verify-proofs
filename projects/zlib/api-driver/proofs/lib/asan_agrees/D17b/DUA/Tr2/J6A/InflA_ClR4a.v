(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, second mechanical pass: 1 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_ClR4a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): CODELENS over the relation, part 4: the repeat code 16
   (iclc_r16), on InflA_Cl3a / Cl4a / Cl5a / Cl8a's walks: NEEDBITS(here.bits + 2) with at most one byte (or nothing
   to pull: the PULL's leave, leave_postA), then at B16 (t6 = next) have = 0 is "invalid bit length repeat" (to the
   dispatch and BAD's arm, through InflA_G4Lb.ia_head_entry0: run_postA), else len = lens[have - 1], copy = 3 +
   BITS(2) at the fill's head icl_F (iclf). Against IbA_ClMa's cl_need. At 1.4 16's PULL keeps next in t4 / t6 and
   leaves frame 496 stale (LMEMAn at B16); 16's body stores t6 to frame 496 (LMEMA again at icl_F and X16).
   The 1.3.1 text was        's (          ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section R16.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** an arm's ARun end past the pc: ENTRYA, the blocks, the arm's own writes *)
  Definition run_postA (w0 : iw) (M0 : word -> option byte) (w' : iw) (R' : bvmap 5 word) (M' : word -> option byte)
    : Prop :=
    ENTRYA v w' R' M' /\ same_blocksA (w_s w0) (w_s w') /\ MFRAMEA0 v (ir_put (w_r w0)) (ir_put (w_r w')) M0 M'.

  (** the fill's head icl_F: copy in a3, len in t2; next back in frame 496 (LMEMA) *)
  Definition iclf (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte)
             (len copy : Z) : Prop :=
    let s := w_s w in let r := w_r w in
    LMEMA v w M /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ MFRAMEA0 v (ir_put r) (ir_put r) M0 M /\ LXA v w /\ RGA v w /\ clkeep w0 w /\ LFIXc v R
    /\ getr R 20 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 27 = zw (ir_have r)
    /\ cell s6a_segs M (FA + 112) 8 (ir_left r)
    /\ getr R 15 = zw (is_nlen s + is_ndist s) /\ getr R 17 = zw (is_have s) /\ getr R 16 = zw (S + 1384)
    /\ getr R 5 = zw (2 ^ is_lenbits s - 1) /\ getr R 14 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ getr R 26 = zw ((S + 152) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw (is_nlen s)
    /\ cell s6a_segs M (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880)
    /\ getr R 13 = zw copy /\ getr R 7 = zw len
    /\ is_mode s = CODELENS /\ ia_clinv s /\ is_have s < is_nlen s + is_ndist s
    /\ 3 <= copy <= 138 /\ 0 <= len <= 15.

  (** a store into the z_stream is one of MFRAMEA0's *)
  Lemma mfa0_Z : forall p M0 M a bs, MFRAMEA0 v p p M0 M -> ZP <= a -> a + Z.of_nat (length bs) <= ZP + 112 ->
    MFRAMEA0 v p p M0 (wbytes M (zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2. pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A6. lia.
  Qed.

  (** BAD keeps LXA *)
  Lemma LXA_badw : forall w, LXA v w -> LXA v (badw w).
  Proof using.
    intros w H. unfold LXA, badw in *.
    cbn [wset_s wset_c w_s w_c w_r iset_mode icset_msg is_wrap is_wbits is_mode is_flags is_havedict is_back ic_msg] in *.
    destruct H as (H1 & (H2 & H3) & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    split; [exact H1|].
    split; [split; [destruct H2 as [(X1 & _)|X]; [left; split; [exact X1 | right; reflexivity] | right; exact X]
                   | exact H3]|].
    split; [unfold live_modeA, BAD, SYNC; lia|].
    split; [destruct H5 as [X|[(X1 & _ & X3)|[X|X]]];
              [left; exact X | right; left; split; [exact X1 | split; [right; reflexivity | exact X3]]
              | right; right; left; exact X | right; right; right; exact X]|].
    split; [exact H6|]. split; [exact H7|]. split; [unfold MSG_invalid_bit_length_repeat; lia|]. split; [exact H9|].
    split; [unfold bk_okA, BAD, LENEXT, DIST; split; intros X; discriminate X | unfold BAD, FLAGS; intros X; discriminate X].
  Qed.

  (** a BAD exit's two stores (the message, mode = BAD) over LMEMA (frame 496 already holds next) *)
  Lemma lmemA_bad2 : forall (w : iw) (M : word -> option byte) (m a : Z), LMEMA v w M -> 0 <= ir_put (w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.MsgA.msgA_ok m a ->
    LMEMA v (wset_s (wset_c w (icset_msg (w_c w) m)) (iset_mode (w_s w) BAD))
      (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 a)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)).
  Proof using C.
    intros w M m a HM Hput OK.
    pose proof (lmemA_msg v w _ m a C HM Hput OK) as H2.
    exact (lmemA_upd_mode v (wset_c w (icset_msg (w_c w) m)) _ BAD C H2 Hput).
  Qed.

  (** LMEMAn for a register change that keeps put / out / ret (next free) *)
  Lemma lmemAn_rset1 : forall w r' M, LMEMA v w M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    ir_put r' = ir_put (w_r w) -> ir_out r' = ir_out (w_r w) -> ir_ret r' = ir_ret (w_r w) ->
    LMEMAn v (wset_r w r') M.
  Proof using.
    intros [s c r] r' M HM C5 Ep Eo Er. split; [| exact C5]. exists (ir_next r).
    apply (lmemA_rset v (mkW s c r) (irset_next r' (ir_next r)) M HM); destruct r'; cbn in *;
      first [assumption | reflexivity].
  Qed.

  (** the BAD exit at X16 / BF: ia_bad_rep, then the dispatch to BAD's arm *)
  Lemma cl_bad_exit : forall (fill : bool) (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word)
                             (M : word -> option byte),
    LMEMA v w M -> MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0 M -> LXA v w -> RGA v w -> clkeep w0 w ->
    getr R 2 = zw CSP -> getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 18 = zw ZP -> getr R 21 = zw SHB ->
    getr R 25 = zw NF -> getr R 24 = zw (shadow_of NF) -> getr R 3 = getr R0 3 -> getr R 4 = getr R0 4 ->
    getr R 20 = zw (ir_hold (w_r w)) -> getr R 19 = zw (ir_bits (w_r w)) ->
    getr R 27 = zw (ir_have (w_r w)) -> cell s6a_segs M (FA + 112) 8 (ir_left (w_r w)) ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw (if fill then icl_BF else icl_X16)) M s6a_rom)
                    (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
      /\ run_postA w0 M0 (badw w) R' M'.
  Proof using C FP.
    intros fill w0 M0 w R M HM MF HX RG KP F2 F8 F9 F18 F25 F23 F20 F3 F4 G20 G19 G27 C112.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (la_retc _ _ _ HM) as C296.
    pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret (w_r w) mod 2 ^ 64) C296
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
    assert (Hrt : 0 <= ir_ret (w_r w) mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fs v _ M 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    pose proof (ia_fs v _ M 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C440.
    pose proof (ia_fs v _ M 224 _ HM ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ M 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (ia_fs v _ M 408 _ HM ltac:(unfold ia_fslots; ia_inl)) as C408.
    pose proof (ia_fs v _ M 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C472.
    pose proof (ia_fs v _ M 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
    pose proof (ia_fs v _ M 464 _ HM ltac:(unfold ia_fslots; ia_inl)) as C464.
    pose proof (ia_fs v _ M 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    rewrite ShadowSym.shadow_of_div in C368, C448.
    pose proof (cell_mod s6a_segs M (FA + 416) 8 _ (ca_FK v mod 2 ^ 64) C416
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C416'.
    assert (Hfk : 0 <= ca_FK v mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    assert (Hlf : 0 <= ir_left (w_r w) < 2 ^ 64) by lia.
    assert (WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None)
      by (intros y Hy; apply (la_map_Z _ _ _ HM); lia).
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    pose proof (ia_bad_rep M R FA S ZP (ir_ret (w_r w) mod 2 ^ 64)) as W. iaA_feedq W.
    specialize (W fill (ca_FK v mod 2 ^ 64) (ir_left (w_r w))). iaA_feedq W.
    destruct W as (R1 & MS1 & R1_1 & R1_31 & R1_28 & R1_7 & R1_30 & R1_10 & R1_29 & FR1).
    assert (R1_10' : getr R1 10 = zw (ca_FK v))
      by (rewrite R1_10; f_equal; apply Z.mod_small; pose proof (ia_FK v C); lia).
    pose proof (lmemA_bad2 w M MSG_invalid_bit_length_repeat AddrA.d_inflate____str__10 HM Rput
                  ltac:(right; vm_compute; left; reflexivity)) as HM1.
    destruct (ia_head_entry0 v C RNG (badw w) R1 _ FP HM1 (LXA_badw w HX)
                ltac:(unfold LFIXA; rewrite R1_30, <- ShadowSym.shadow_of_div; iaA_keepr; repeat split; assumption)
                ltac:(iaA_keepr; exact G27) ltac:(iaA_keepr; exact G20) ltac:(iaA_keepr; exact G19)
                ltac:(exact R1_29) ltac:(cbn; unfold HEAD, BAD, MEM; lia) Rput ltac:(cbn; lia))
      as (R2 & M2 & MS2 & HE & MF2).
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
    split; [exact HE|]. split; [exact K6|].
    rewrite <- K1.
    assert (MF1 : MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0
                    (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_inflate____str__10))
                            (zw (S + 8)) (Z_to_le_bytes 4 BAD))).
    { apply mfa0_S; [exact C | | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply mfa0_Z; [exact MF | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    exact (mfa0_trans v _ _ _ _ MF1 MF2).
  Qed.

  (** at 16's body (icl_B16, t6 = next), after NEEDBITS: have <> 0 to the fill's head, have = 0 to BAD *)
  Lemma r16_tail : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte)
                          (here : Z),
    LMEMAn v w M -> MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0 M -> LXA v w -> RGA v w -> clkeep w0 w ->
    getr R 2 = zw CSP -> getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 18 = zw ZP -> getr R 21 = zw SHB ->
    getr R 25 = zw NF -> getr R 24 = zw (shadow_of NF) -> getr R 3 = getr R0 3 -> getr R 4 = getr R0 4 ->
    getr R 1 = zw (S + 8) -> getr R 10 = zw (ca_FK v) -> getr R 30 = zw (shadow_of (S + 8)) ->
    getr R 31 = zw (I0 + ir_next (w_r w)) ->
    getr R 20 = zw (ir_hold (w_r w)) -> getr R 6 = zw (ir_bits (w_r w)) ->
    getr R 27 = zw (ir_have (w_r w)) -> cell s6a_segs M (FA + 112) 8 (ir_left (w_r w)) ->
    getr R 15 = zw (is_nlen (w_s w) + is_ndist (w_s w)) -> getr R 17 = zw (is_have (w_s w)) ->
    getr R 16 = zw (S + 1384) -> getr R 5 = zw (2 ^ is_lenbits (w_s w) - 1) ->
    getr R 14 = zw ((S + 156) / 2 ^ 3 + 2147450880) -> getr R 26 = zw ((S + 152) / 2 ^ 3 + 2147450880) ->
    getr R 12 = zw (is_nlen (w_s w)) -> cell s6a_segs M (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880) ->
    getr R 13 = zw (code_bits here) ->
    is_mode (w_s w) = CODELENS -> ia_clinv (w_s w) -> is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w) ->
    1 <= code_bits here <= 10 -> code_bits here + 2 <= ir_bits (w_r w) ->
    (is_have (w_s w) <> 0 ->
     exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_B16) M s6a_rom) (mkst R' (zw icl_F) M' s6a_rom)
       /\ iclf w0 M0 (rep_w here 2 w) R' M' (arr_get (is_lens (w_s w)) (is_have (w_s w) - 1)) (3 + rep_b here 2 w))
    /\ (is_have (w_s w) = 0 ->
        exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_B16) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
          /\ run_postA w0 M0 (badw (dropw (code_bits here) w)) R' M').
  Proof using C FP.
    intros w0 M0 w R M here HMn MF HX RG KP F2 F8 F9 F18 F25 F23 F20 F3 F4 F1 F10 F30 G31 G20 G6 G27 C112 G15 G17
           G16 G5 G14 G26 G12 C504 G13 Hm CI Hlt Hcb Hk.
    destruct (lmemAn_open v w M HMn) as (r0 & HM0 & Ep0 & Eo0 & Er0).
    pose proof (lmemAn_504 v w M HMn) as C488.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM0) as (Zs & _).
    pose proof (la_lens _ _ _ HM0) as ML. cbn [wset_r w_s w_c w_r] in ML.
    pose proof (ia_fs v _ M 400 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C408.
    pose proof (ia_fs v _ M 464 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C464.
    assert (W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM0); lia).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    assert (H64 : 0 <= ir_hold (w_r w) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Rhold|]. apply Z.pow_le_mono_r; lia. }
    (* frame 496 := t6 = next: LMEMA again *)
    set (M1 := icl_m496 M FA (I0 + ir_next (w_r w))).
    assert (HM1 : LMEMA v w M1) by exact (lmemAn_next v w M C HMn Rput).
    assert (MF1 : MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0 M1) by (apply (cl_mfa0_496 v C); exact MF).
    split.
    - (* have <> 0: len = lens[have - 1], copy = 3 + BITS(2) *)
      intros H0.
      assert (Clv : 0 < is_have (w_s w) ->
                    cell s6a_segs M (S + 168 + (is_have (w_s w) - 1) * 2 ^ 1) 2
                         (arr_get (is_lens (w_s w)) (is_have (w_s w) - 1))).
      { intros _. pose proof (ML (is_have (w_s w) - 1) ltac:(lia)) as Cl.
        replace (S + 168 + 2 * (is_have (w_s w) - 1)) with (S + 168 + (is_have (w_s w) - 1) * 2 ^ 1) in Cl by lia.
        exact Cl. }
      pose proof (CL15 (is_have (w_s w) - 1) ltac:(lia)) as L15.
      pose proof (icl_r16_body M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here) (is_have (w_s w))
                    (arr_get (is_lens (w_s w)) (is_have (w_s w) - 1)) (I0 + ir_next (w_r w))) as W. iaA_feedq W.
      destruct W as (R1 & MS & R1_20 & R1_19 & R1_13 & R1_7 & R1_31 & FR1).
      exists R1, M1. split; [exact MS|].
      assert (Ec : 3 + rep_b here 2 w = (ir_hold (w_r w) / 2 ^ code_bits here) mod 4 + 3).
      { unfold rep_b, dropw. cbn [wset_r w_r irset_bits irset_hold ir_hold].
        assert (Hsh : 0 <= Z.shiftr (ir_hold (w_r w)) (code_bits here))
          by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
        rewrite InflateInvDec.BITSv_mod by lia.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4. lia. }
      pose proof (Z.mod_pos_bound (ir_hold (w_r w) / 2 ^ code_bits here) 4 ltac:(lia)) as Bm.
      pose proof (shiftr_lt (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here) ltac:(lia) Rhold) as SH1.
      pose proof (shiftr_lt (Z.shiftr (ir_hold (w_r w)) (code_bits here)) (ir_bits (w_r w) - code_bits here) 2
                    ltac:(lia) SH1) as SH2.
      unfold iclf. cbv zeta. unfold rep_w, dropw.
      cbn [wset_r w_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next ir_left ir_put].
      rewrite (wrap32_id (ir_bits (w_r w) - code_bits here)) by lia.
      rewrite (wrap32_id (ir_bits (w_r w) - code_bits here - 2)) by lia.
      split; [apply (lmemA_rset v); [apply (lmemA_rset v); [exact HM1 | reflexivity | reflexivity | reflexivity
                                                              | reflexivity]
                                     | reflexivity | reflexivity | reflexivity | reflexivity]|].
      split; [apply (cl_c496 v C); [exact C488 | lia | lia]|].
      split; [exact MF1|]. split; [exact HX|].
      split.
      { unfold RGA. cbn [wset_r w_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next ir_left ir_put].
        refine (conj Rn (conj Rh (conj Rnh (conj _ (conj SH2 (conj Rlf (conj Rput Rin))))))). lia. }
      split; [exact KP|].
      split; [unfold LFIXc, LFIXcp; iaA_keepr; repeat split; assumption|].
      split; [rewrite R1_20, !Z.shiftr_div_pow2 by lia; reflexivity|].
      split; [exact R1_19|]. split; [iaA_keepr; exact G27|].
      split; [apply (cl_c496 v C); [exact C112 | lia | lia]|].
      split; [iaA_keepr; exact G15|]. split; [iaA_keepr; exact G17|].
      split; [iaA_keepr; exact G16|]. split; [iaA_keepr; exact G5|]. split; [iaA_keepr; exact G14|].
      split; [iaA_keepr; exact G26|]. split; [iaA_keepr; exact G12|].
      split; [apply (cl_c496 v C); [exact C504 | lia | lia]|].
      split; [rewrite R1_13, Ec; reflexivity|]. split; [exact R1_7|].
      split; [exact Hm|]. split; [exact CI|]. split; [exact Hlt|]. split; [rewrite Ec; lia | lia].
    - (* have = 0: invalid bit length repeat *)
      intros H0.
      assert (Clv : 0 < is_have (w_s w) ->
                    cell s6a_segs M (S + 168 + (is_have (w_s w) - 1) * 2 ^ 1) 2 0) by (intros X; exfalso; lia).
      pose proof (icl_r16_bad M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here) (is_have (w_s w))
                    0 (I0 + ir_next (w_r w))) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_20 & R1_19 & FR1).
      destruct (cl_bad_exit false w0 M0 (dropw (code_bits here) w) R1 M1
                  (lmemA_rset v w (w_r (dropw (code_bits here) w)) M1 HM1 eq_refl eq_refl eq_refl eq_refl) MF1 HX
                  ltac:(unfold RGA, dropw; cbn [wset_r w_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next
                                                 ir_left ir_put];
                        pose proof (shiftr_lt (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here) ltac:(lia) Rhold);
                        rewrite (wrap32_id (ir_bits (w_r w) - code_bits here)) by lia;
                        refine (conj Rn (conj Rh (conj Rnh (conj _ (conj _ (conj Rlf (conj Rput Rin))))))); lia)
                  KP
                  ltac:(iaA_keepr; exact F2) ltac:(iaA_keepr; exact F8) ltac:(iaA_keepr; exact F9)
                  ltac:(iaA_keepr; exact F18) ltac:(iaA_keepr; exact F25) ltac:(iaA_keepr; exact F23)
                  ltac:(iaA_keepr; exact F20) ltac:(iaA_keepr; exact F3) ltac:(iaA_keepr; exact F4)
                  ltac:(unfold dropw; cbn [wset_r w_r irset_bits irset_hold ir_hold]; rewrite R1_20, Z.shiftr_div_pow2 by lia;
                        reflexivity)
                  ltac:(unfold dropw; cbn [wset_r w_r irset_bits irset_hold ir_bits];
                        rewrite (wrap32_id (ir_bits (w_r w) - code_bits here)) by lia; exact R1_19)
                  ltac:(iaA_keepr; exact G27) ltac:(apply (cl_c496 v C); [exact C112 | lia | lia]))
        as (R2 & M2 & MS2 & POST).
      exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST].
  Qed.

  (** the repeat code 16 from here (icl_D), against cl_need *)
  Lemma iclc_r16 : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte)
                          (here : Z),
    iclc v w0 M0 w R M here -> code_val here = 16 ->
    match cl_need here w with
    | ARun (Some (len, copy)) w2 =>
        exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_D) M s6a_rom) (mkst R' (zw icl_F) M' s6a_rom)
          /\ iclf w0 M0 w2 R' M' len copy
    | ARun None w2 =>
        exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_D) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
          /\ run_postA w0 M0 w2 R' M'
    | ALeave wl =>
        exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_D) M s6a_rom) (mkst R' (zw pca_leave) M' s6a_rom)
          /\ leave_postA v w0 M0 wl R' M'
    | ARet _ _ => False
    end.
  Proof using C FP.
    intros w0 M0 w R M here HC Hv.
    destruct HC as (HM & C488 & MF & HX & RG & KP & HF & G20 & G6 & G27 & C112 & G15 & G17 & G16 & G5 & G14 & G26
                    & G12 & C504 & Hm & CI & Hlt & (ix & G29 & Bix & Eix) & G13 & Rh & Hcb & Hcbb).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_codes _ _ _ HM) as TAB. pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (la_in _ _ _ HM) as Min.
    pose proof (la_nextc _ _ _ HM) as C496.
    pose proof (ia_fs v _ M 208 _ HM ltac:(unfold ia_fslots; ia_inl)) as C216.
    pose proof (ia_fs v _ M 400 _ HM ltac:(unfold ia_fslots; ia_inl)) as C408.
    pose proof (ia_fs v _ M 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    rewrite ShadowSym.shadow_of_div in C448.
    assert (WS : forall y : word, S + 156 <= bv_unsigned y < S + 808 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    pose proof HF as ((F2 & F8 & F9 & F18 & F25 & F23 & F20 & F3 & F4 & F1 & F31 & F10) & F30).
    pose proof RG as (Rn & Rh0 & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    assert (H64 : 0 <= ir_hold (w_r w) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Rhold|]. apply Z.pow_le_mono_r; lia. }
    assert (Hp10 : 2 ^ is_lenbits (w_s w) <= 1024) by (change 1024 with (2 ^ 10); apply Z.pow_le_mono_r; lia).
    subst here. set (here := arr_get (is_codes (w_s w)) ix) in *.
    assert (HMn : LMEMAn v w M) by exact (lmemAn_of v w M HM C488).
    destruct (Z_le_gt_dec (code_bits here + 2) (ir_bits (w_r w))) as [Hk|Hk].
    - (* enough bits *)
      assert (HN : NEEDBITS (code_bits here + 2) w = ARun tt w) by (apply needbits_k_done; lia).
      pose proof (icl_r16_go M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) ix (code_bits here) (is_have (w_s w))
                    (is_nlen (w_s w) + is_ndist (w_s w)) (ir_have (w_r w)) (I0 + ir_next (w_r w))
                    (arr_get (is_codes (w_s w)))) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_7 & FR1).
      pose proof (icl_r16_t6 M R1 FA (I0 + ir_next (w_r w))) as W. iaA_feedq W.
      destruct W as (R2 & MS2 & R2_31 & FR2).
      destruct (r16_tail w0 M0 w R2 M here HMn MF HX RG KP) as (T1 & T2); try (iaA_keepr; assumption); try lia.
      destruct (Z.eq_dec (is_have (w_s w)) 0) as [H0|H0].
      + rewrite (need16_bad here w w Hv HN H0). destruct (T2 H0) as (R3 & M3 & MS3 & P).
        exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))
                              | exact P].
      + rewrite (need16 here w w Hv HN H0). destruct (T1 H0) as (R3 & M3 & MS3 & P).
        exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))
                              | exact P].
    - (* a byte, or nothing to pull *)
      pose proof (icl_r16_pull M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) ix (code_bits here) (is_have (w_s w))
                    (is_nlen (w_s w) + is_ndist (w_s w)) (ir_have (w_r w)) (I0 + ir_next (w_r w))
                    (arr_get (is_codes (w_s w)))) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_7 & R1_11 & R1_29 & R1_28 & FR1).
      destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
      + (* nothing to pull: inf_leave *)
        assert (HN : NEEDBITS (code_bits here + (if code_val here =? 16 then 2 else if code_val here =? 17 then 3 else 7)) w
                     = ALeave w).
        { replace (if code_val here =? 16 then 2 else if code_val here =? 17 then 3 else 7) with 2
            by (rewrite Hv; reflexivity).
          exact (nb_leave 7 (code_bits here + 2) w ltac:(lia) H0). }
        rewrite (need_leave here w w ltac:(lia) HN).
        destruct (icl_p16_dry RNG M R1 ltac:(iaA_keepr; rewrite G27, H0; reflexivity)) as (R2 & MS2 & FR2).
        pose proof (la_retc _ _ _ HM) as C296.
        pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret (w_r w) mod 2 ^ 64) C296
                      ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
        assert (Hrt : 0 <= ir_ret (w_r w) mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
        pose proof (ia_fs v _ M 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
        pose proof (ia_fs v _ M 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C440.
        rewrite ShadowSym.shadow_of_div in C368.
        pose proof (ia_leave_p16 M R2 FA S ZP (ir_ret (w_r w) mod 2 ^ 64)) as W. iaA_feedq W.
        specialize (W (I0 + ir_next (w_r w)) (ir_bits (w_r w)) (ir_left (w_r w))). iaA_feedq W.
        destruct W as (R3 & MS3 & R3_26 & R3_19 & R3_23 & R3_29 & R3_28 & FR3).
        exists R3, M. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
        unfold leave_postA, loop_postA. split; [| rewrite <- K1; exact MF].
        split; [exact (LMEMANS_of v _ _ (LMEMAN_of v _ _ HM))|]. split; [exact HX|]. split; [exact K6|].
        cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA].
        split; [iaA_keepr; repeat split; assumption|].
        split; [split; [exact R3_26|]; split; [iaA_keepr; exact G27|];
                split; [iaA_keepr; exact G20|]; split; [exact R3_19 | exact R3_29]|].
        rewrite R3_23. apply zw_neg_mod.
      + (* one byte *)
        destruct (RGA_pull1 v C w RG ltac:(lia) ltac:(lia)) as (RG1 & Ph & Pb & Pv & Pn & Hby).
        pose proof (Min (ir_next (w_r w)) ltac:(lia)) as Cby. cbv beta in Cby.
        replace (I0 + 1 * ir_next (w_r w)) with (I0 + ir_next (w_r w)) in Cby by lia.
        assert (HN : NEEDBITS (code_bits here + 2) w = ARun tt (pull1 w))
          by (exact (nb_pull 7 (code_bits here + 2) w ltac:(lia) H1 ltac:(rewrite Pb; lia))).
        destruct (ia_in4 v RNG FP C _ _ HM ltac:(lia)) as (Zp4 & AmP4 & FpP4 & FpPs4).   (* A7 *)
        pose proof (icl_p16_done M R1 FA S (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here + 2) (ir_have (w_r w))
                      (I0 + ir_next (w_r w)) (arr_get (ic_input (w_c w)) (ir_next (w_r w))) I0 NI) as W.
        iaA_feedq W.
        destruct W as (R2 & MS2 & R2_20 & R2_6 & R2_28 & R2_11 & R2_27 & R2_30 & R2_29 & R2_31 & FR2).
        replace (arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w) + ir_hold (w_r w))
          with (ir_hold (w_r (pull1 w))) in R2_20 by lia.
        destruct (r16_tail w0 M0 (pull1 w) R2 M here
                    (lmemAn_rset1 w (w_r (pull1 w)) M HM C488 eq_refl eq_refl eq_refl) MF
                    (LXA_rset v w (w_r (pull1 w)) HX eq_refl eq_refl eq_refl eq_refl) RG1
                    (clkeep_rset w0 w (w_r (pull1 w)) KP eq_refl eq_refl eq_refl eq_refl))
          as (T1 & T2); try (iaA_keepr; assumption); try lia.
        { rewrite R2_30, ShadowSym.shadow_of_div. reflexivity. }
        { rewrite R2_31, Pn. f_equal. lia. }
        { rewrite R2_6, Pb. reflexivity. }
        { rewrite R2_27, Pv. reflexivity. }
        destruct (Z.eq_dec (is_have (w_s w)) 0) as [H0|H0].
        * rewrite (need16_bad here w (pull1 w) Hv HN H0). destruct (T2 H0) as (R3 & M3 & MS3 & P).
          exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact P].
        * rewrite (need16 here w (pull1 w) Hv HN H0). destruct (T1 H0) as (R3 & M3 & MS3 & P).
          exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact P].
  Qed.
End R16.
End FXG.
