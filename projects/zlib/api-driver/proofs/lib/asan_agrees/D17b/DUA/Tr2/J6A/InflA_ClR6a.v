(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_ClR6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): CODELENS over the relation, part 6: a repeat's end from the
   fill's head (icl_F), against IbA_ClMa.cl_end: too many lengths is "invalid bit length repeat"
   (InflA_Cl5a.icl_fill_bad, then InflA_ClR4a.cl_bad_exit to BAD's arm), else the fill (icl_fill_go, copy trips of
   icl_fill_trip: lens[have .. have + copy) = len, IbA_ClMa.fillL) and its end (icl_fill_end: have += copy) to the
   loop's head (iclr) or end (iclE), at rep_fillf. At 1.4 the fill keeps next in frame 496 (LMEMA throughout); len
   is in t2, the slot pointer is read from frame 400 each trip. The 1.3.1 text was        's (          ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR4a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma fillL_S : forall L h c v, fillL L h (Datatypes.S c) v = fillL (arr_set L h (wrap16 v)) (h + 1) c v.
Proof. reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Fill.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** the fill loop: c trips from slot j, the lens array L so far *)
  Lemma fill_loop : forall (c : nat) (w0 : iw) (M0 : word -> option byte) (w : iw) (L : arr) (R : bvmap 5 word)
                           (M : word -> option byte) (len j : Z),
    LMEMA v (wset_s w (iset_lens (w_s w) L)) M -> MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0 M ->
    0 <= ir_put (w_r w) <= NO ->
    getr R 9 = zw FA -> getr R 21 = zw SHB -> getr R 17 = zw j -> getr R 13 = zw (Z.of_nat (Datatypes.S c)) ->
    getr R 7 = zw len ->
    arr_len L = 320 -> 0 <= j -> j + Z.of_nat (Datatypes.S c) <= 320 -> Z.of_nat (Datatypes.S c) <= 138 ->
    0 <= len <= 15 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_FL) M s6a_rom) (mkst R' (zw icl_FE) M' s6a_rom)
      /\ LMEMA v (wset_s w (iset_lens (w_s w) (fillL L j (Datatypes.S c) len))) M'
      /\ MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0 M'
      /\ getr R' 17 = zw (j + Z.of_nat (Datatypes.S c))
      /\ (forall a n y, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> (a + Z.of_nat n <= S + 168 \/ S + 808 <= a) ->
            cell s6a_segs M a n y -> cell s6a_segs M' a n y)
      /\ (forall q, reg_in q [6; 11; 13; 17]%bv = false -> getr R' q = getr R q).
  Proof using C FP.
    induction c as [|c IH]; intros w0 M0 w L R M len j HM MF Hput G9 G25 G17 G13 G7 AL Hj Hjc Hc Hlen.
    all: pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & _).
    all: pose proof (ia_fpF v RNG FP C) as FpF; pose proof (ia_fpS v RNG FP) as FpS;
         pose proof (ia_fpSs v RNG FP C) as FpSs.
    all: pose proof (la_sh _ _ _ HM) as (Zs & _).
    all: pose proof (ia_fs v _ M 400 _ HM ltac:(unfold ia_fslots; ia_inl)) as C408.
    all: assert (WL : forall y : word, S + 168 <= bv_unsigned y < S + 808 -> M y <> None)
           by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    all: pose proof (lmemA_lens v C _ M j (wrap16 len) HM ltac:(lia) AL Hput) as HM1;
         cbn [wset_s w_s w_r is_lens iset_lens] in HM1; rewrite (wrap16_id len) in HM1 by lia.
    all: assert (MF1 : MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0 (wbytes M (zw (S + 168 + j * 2 ^ 1))
                                                                          (Z_to_le_bytes 2 len)))
           by (apply mfa0_S; [exact C | exact MF | lia | rewrite length_Z_to_le_bytes'; cbn; lia]).
    all: assert (Wo : forall a n y, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> (a + Z.of_nat n <= S + 168 \/ S + 808 <= a) ->
                        cell s6a_segs M a n y -> cell s6a_segs (wbytes M (zw (S + 168 + j * 2 ^ 1)) (Z_to_le_bytes 2 len)) a n y)
           by (intros a n y H1 H2 H3 Cy; apply cell_write_other; [exact Cy | ..]; rewrite ?length_Z_to_le_bytes'; cbn; lia).
    - (* the last trip *)
      pose proof (icl_fill_trip M R FA S j (Z.of_nat 1) len) as W. iaA_feedq W.
      specialize (W false eq_refl).
      destruct W as (R1 & MS & R1_17 & R1_13 & FR1).
      exists R1, (wbytes M (zw (S + 168 + j * 2 ^ 1)) (Z_to_le_bytes 2 len)). split; [exact MS|].
      split; [cbn [fillL]; rewrite (wrap16_id len) by lia; exact HM1|]. split; [exact MF1|].
      split; [rewrite R1_17; f_equal; lia|]. split; [exact Wo | exact FR1].
    - (* a trip, then the rest *)
      pose proof (icl_fill_trip M R FA S j (Z.of_nat (Datatypes.S (Datatypes.S c))) len) as W. iaA_feedq W.
      specialize (W true ltac:(symmetry; apply negb_true_iff; apply Z.eqb_neq; lia)).
      destruct W as (R1 & MS1 & R1_17 & R1_13 & FR1).
      destruct (IH w0 M0 w (arr_set L j len) R1 _ len (j + 1) HM1 MF1 Hput) as (R2 & M2 & MS2 & HM2 & MF2 & R2_17 & Wo2 & FR2);
        try (iaA_keepr; assumption); try (rewrite arr_len_set; exact AL); try lia.
      { rewrite R1_13. f_equal. lia. }
      exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split; [rewrite fillL_S, (wrap16_id len) by lia; exact HM2|]. split; [exact MF2|].
      split; [rewrite R2_17; f_equal; lia|].
      split; [intros a n y H1 H2 H3 Cy; exact (Wo2 a n y H1 H2 H3 (Wo a n y H1 H2 H3 Cy))|].
      intros q Hq. rewrite (FR2 q Hq). exact (FR1 q Hq).
  Qed.

  (** a repeat's end from the fill's head *)
  Lemma iclf_end : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte)
                          (len copy : Z),
    iclf v w0 M0 w R M len copy ->
    (is_have (w_s w) + copy <= is_nlen (w_s w) + is_ndist (w_s w) -> ia_clinv (rep_fillf copy len (w_s w)) ->
     exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_F) M s6a_rom)
                     (mkst R' (zw (if is_have (w_s w) + copy <? is_nlen (w_s w) + is_ndist (w_s w) then icl_H else icl_E))
                           M' s6a_rom)
       /\ (if is_have (w_s w) + copy <? is_nlen (w_s w) + is_ndist (w_s w)
           then iclr v w0 M0 (wset_s w (rep_fillf copy len (w_s w))) R' M'
           else iclE v w0 M0 (wset_s w (rep_fillf copy len (w_s w))) R' M'))
    /\ (is_nlen (w_s w) + is_ndist (w_s w) < is_have (w_s w) + copy ->
        exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_F) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
          /\ run_postA v w0 M0 (badw w) R' M').
  Proof using C FP.
    intros w0 M0 w R M len copy HF0.
    destruct HF0 as (HM & C488 & MF & HX & RG & KP & HF & G20 & G19 & G27 & C112 & G15 & G17 & G16 & G5 & G14 & G26
                     & G12 & C504 & G13 & G7 & Hm & CI & Hlt & Hcp & Hlen).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & _).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof HF as ((F2 & F8 & F9 & F18 & F25 & F23 & F20 & F3 & F4 & F1 & F31 & F10) & F30).
    pose proof RG as (Rn & Rh0 & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    split.
    - (* the fill *)
      intros Hok CI'.
      destruct (icl_fill_go RNG M R copy (is_have (w_s w)) (is_nlen (w_s w) + is_ndist (w_s w)) G13 G17 G15
                  ltac:(lia) ltac:(lia) ltac:(lia) Hok) as (R1 & MS1 & FR1).
      set (c := (Z.to_nat copy - 1)%nat).
      assert (Ec : Z.of_nat (Datatypes.S c) = copy) by (unfold c; lia).
      assert (Ew : wset_s w (iset_lens (w_s w) (is_lens (w_s w))) = w)
        by (destruct w as [s cc r]; destruct s; reflexivity).
      assert (HM' : LMEMA v (wset_s w (iset_lens (w_s w) (is_lens (w_s w)))) M) by (rewrite Ew; exact HM).
      destruct (fill_loop c w0 M0 w (is_lens (w_s w)) R1 M len (is_have (w_s w)) HM' MF Rput)
        as (R2 & M2 & MS2 & HM2 & MF2 & R2_17 & Wo2 & FR2);
        try (iaA_keepr; assumption); try (rewrite Ec; iaA_keepr; assumption); try lia.
      rewrite Ec in R2_17.
      pose proof (la_sh _ _ _ HM2) as (Zs2 & _).
      pose proof (ia_fs v _ M2 208 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C216.
      pose proof (la_nextc _ _ _ HM2) as C496. cbn [wset_s w_r] in C496.
      assert (WS2 : forall y : word, S + 156 <= bv_unsigned y < S + 160 -> M2 y <> None)
        by (intros y Hy; apply (la_map_S _ _ _ HM2); lia).
      pose proof (icl_fill_end RNG M2 R2 FA S (is_have (w_s w) + copy) (is_nlen (w_s w) + is_ndist (w_s w))
                    (ir_have (w_r w)) (I0 + ir_next (w_r w))) as W. iaA_feedq W.
      destruct W as (R3 & MS3 & R3_29 & R3_7 & R3_28 & FR3).
      pose proof (lmemA_upd_have v _ M2 (is_have (w_s w) + copy) C HM2 Rput) as HM3.
      cbn [wset_s w_s w_r] in HM3.
      assert (Erf : rep_fillf copy len (w_s w)
                    = iset_have (iset_lens (w_s w) (fillL (is_lens (w_s w)) (is_have (w_s w)) (Datatypes.S c) len))
                                (is_have (w_s w) + copy))
        by (rewrite rep_fillf_eq by lia; f_equal; f_equal; f_equal; unfold c; lia).
      exists R3, (wbytes M2 (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + copy))).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      assert (MF3 : MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0
                      (wbytes M2 (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + copy))))
        by (apply mfa0_S; [exact C | exact MF2 | lia | rewrite length_Z_to_le_bytes'; cbn; lia]).
      assert (Wo3 : forall a n y, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> (a + Z.of_nat n <= S \/ S + 7176 <= a) ->
                      cell s6a_segs M a n y ->
                      cell s6a_segs (wbytes M2 (zw (S + 156)) (Z_to_le_bytes 4 (is_have (w_s w) + copy))) a n y).
      { intros a n y H1 H2 H3 Cy. apply cell_write_other; [apply Wo2; [lia | lia | lia | exact Cy] | ..];
          rewrite ?length_Z_to_le_bytes'; cbn; lia. }
      assert (HF3 : LFIXc v R3) by (unfold LFIXc, LFIXcp; iaA_keepr; exact HF).
      destruct (Z.ltb_spec (is_have (w_s w) + copy) (is_nlen (w_s w) + is_ndist (w_s w))) as [Hl1|Hg1].
      + rewrite Erf in CI'. unfold iclr. cbv zeta. rewrite Erf.
        cbn [wset_s w_s w_r w_c is_mode is_nlen is_ndist is_have is_lenbits iset_have iset_lens].
        split; [exact HM3|]. split; [apply Wo3; [lia | cbn; lia | cbn; lia | exact C488]|].
        split; [exact MF3|]. split; [exact HX|]. split; [exact RG|].
        split; [exact KP|]. split; [exact HF3|].
        split; [iaA_keepr; exact G20|]. split; [iaA_keepr; exact G19|].
        split; [exact R3_7|]. split; [iaA_keepr; exact G27|]. split; [exact R3_28|].
        split; [apply Wo3; [lia | cbn; lia | cbn; lia | exact C112]|].
        split; [iaA_keepr; exact G15|]. split; [iaA_keepr; exact R2_17|].
        split; [iaA_keepr; exact G16|]. split; [iaA_keepr; exact G5|]. split; [iaA_keepr; exact G14|].
        split; [iaA_keepr; exact G26|]. split; [iaA_keepr; exact G12|].
        split; [apply Wo3; [lia | cbn; lia | cbn; lia | exact C504]|].
        split; [exact Hm | exact CI'].
      + rewrite Erf in CI'. unfold iclE. cbv zeta. rewrite Erf.
        cbn [wset_s w_s w_r w_c is_mode is_nlen is_ndist is_have is_lenbits iset_have iset_lens].
        split; [exact HM3|]. split; [apply Wo3; [lia | cbn; lia | cbn; lia | exact C488]|].
        split; [exact MF3|]. split; [exact HX|]. split; [exact RG|].
        split; [exact KP|]. split; [exact HF3|].
        split; [iaA_keepr; exact G20|]. split; [iaA_keepr; exact G19|]. split; [iaA_keepr; exact G27|].
        split; [apply Wo3; [lia | cbn; lia | cbn; lia | exact C112]|].
        split; [iaA_keepr; exact G26|]. split; [iaA_keepr; exact G12|].
        split; [apply Wo3; [lia | cbn; lia | cbn; lia | exact C504]|].
        split; [exact Hm|]. split; [exact CI' | lia].
    - (* too many lengths *)
      intros Hbad.
      destruct (icl_fill_bad RNG M R copy (is_have (w_s w)) (is_nlen (w_s w) + is_ndist (w_s w)) G13 G17 G15
                  ltac:(lia) ltac:(lia) ltac:(lia) Hbad) as (R1 & MS1 & FR1).
      destruct (cl_bad_exit v C RNG FP true w0 M0 w R1 M HM MF HX RG KP)
        as (R2 & M2 & MS2 & POST); try (iaA_keepr; assumption).
      exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST].
  Qed.
End Fill.
End FXG.
