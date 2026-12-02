(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, second mechanical pass: 1 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_ClR5b.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): CODELENS over the relation, part 5b: the repeat code 18
   (iclc_r18), on InflA_Cl3a / Cl4a / Cl5a / Cl8a's walks: NEEDBITS(here.bits + 7) with at most one byte (or nothing
   to pull: the PULL's leave, through 17's leave site V17), then len = 0, copy = 11 + BITS(7) at the fill's head icl_F
   (iclf). Against IbA_ClMa.need18. Generated from InflA_ClR5a by                        *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR5a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section R18.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** at 18's body (icl_B18), after NEEDBITS, t4 = next: to the fill's head *)
  Lemma r18_tail : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte)
                          (here : Z),
    LMEMA v w M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0 M -> LXA v w -> RGA v w -> clkeep w0 w -> LFIXc v R ->
    getr R 29 = zw (I0 + ir_next (w_r w)) ->
    getr R 20 = zw (ir_hold (w_r w)) -> getr R 6 = zw (ir_bits (w_r w)) ->
    getr R 27 = zw (ir_have (w_r w)) -> cell s6a_segs M (FA + 112) 8 (ir_left (w_r w)) ->
    getr R 15 = zw (is_nlen (w_s w) + is_ndist (w_s w)) -> getr R 17 = zw (is_have (w_s w)) ->
    getr R 16 = zw (S + 1384) -> getr R 5 = zw (2 ^ is_lenbits (w_s w) - 1) ->
    getr R 14 = zw ((S + 156) / 2 ^ 3 + 2147450880) -> getr R 26 = zw ((S + 152) / 2 ^ 3 + 2147450880) ->
    getr R 12 = zw (is_nlen (w_s w)) -> cell s6a_segs M (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880) ->
    getr R 13 = zw (code_bits here) ->
    is_mode (w_s w) = CODELENS -> ia_clinv (w_s w) -> is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w) ->
    1 <= code_bits here <= 10 -> code_bits here + 7 <= ir_bits (w_r w) ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_B18) M s6a_rom) (mkst R' (zw icl_F) M' s6a_rom)
      /\ iclf v w0 M0 (rep_w here 7 w) R' M' 0 (11 + rep_b here 7 w).
  Proof using C FP.
    intros w0 M0 w R M here HM C488 MF HX RG KP HF G29 G20 G6 G27 C112 G15 G17 G16 G5 G14 G26 G12 C504 G13 Hm CI Hlt
           Hcb Hk.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof HF as ((F2 & F8 & F9 & F18 & F25 & F23 & F20 & F3 & F4 & F1 & F31 & F10) & F30).
    assert (H64 : 0 <= ir_hold (w_r w) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Rhold|]. apply Z.pow_le_mono_r; lia. }
    assert (W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (HM1 : LMEMA v w (icl_m496 M FA (I0 + ir_next (w_r w))))
      by exact (lmemAn_next v w M C (lmemAn_of v w M HM C488) Rput).
    pose proof (icl_r18_body M R FA (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here) (I0 + ir_next (w_r w))) as W.
    iaA_feedq W.
    destruct W as (R1 & MS & R1_20 & R1_19 & R1_13 & R1_7 & FR1).
    exists R1, (icl_m496 M FA (I0 + ir_next (w_r w))). split; [exact MS|].
    assert (Hsh : 0 <= Z.shiftr (ir_hold (w_r w)) (code_bits here))
      by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
    assert (Ec : 11 + rep_b here 7 w = (ir_hold (w_r w) / 2 ^ code_bits here) mod 128 + 11).
    { unfold rep_b, dropw. cbn [wset_r w_r irset_bits irset_hold ir_hold].
      rewrite InflateInvDec.BITSv_mod by lia. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 7) with 128. lia. }
    pose proof (Z.mod_pos_bound (ir_hold (w_r w) / 2 ^ code_bits here) 128 ltac:(lia)) as Bm.
    pose proof (shiftr_lt (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here) ltac:(lia) Rhold) as SH1.
    pose proof (shiftr_lt (Z.shiftr (ir_hold (w_r w)) (code_bits here)) (ir_bits (w_r w) - code_bits here) 7
                  ltac:(lia) SH1) as SH2.
    unfold iclf. cbv zeta. unfold rep_w, dropw.
    cbn [wset_r w_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next ir_left ir_put].
    rewrite (wrap32_id (ir_bits (w_r w) - code_bits here)) by lia.
    rewrite (wrap32_id (ir_bits (w_r w) - code_bits here - 7)) by lia.
    split; [apply (lmemA_rset v); [apply (lmemA_rset v); [exact HM1 | reflexivity | reflexivity | reflexivity
                                                            | reflexivity]
                                   | reflexivity | reflexivity | reflexivity | reflexivity]|].
    split; [apply (cl_c496 v C); [exact C488 | lia | lia]|].
    split; [apply (cl_mfa0_496 v C); exact MF|]. split; [exact HX|].
    split.
    { unfold RGA. cbn [wset_r w_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next ir_left ir_put].
      refine (conj Rn (conj Rh (conj Rnh (conj _ (conj SH2 (conj Rlf (conj Rput Rin))))))). lia. }
    split; [exact KP|].
    split; [unfold LFIXc, LFIXcp; iaA_keepr; exact HF|].
    split; [rewrite R1_20, !Z.shiftr_div_pow2 by lia; reflexivity|].
    split; [exact R1_19|]. split; [iaA_keepr; exact G27|].
    split; [apply (cl_c496 v C); [exact C112 | lia | lia]|].
    split; [iaA_keepr; exact G15|]. split; [iaA_keepr; exact G17|].
    split; [iaA_keepr; exact G16|]. split; [iaA_keepr; exact G5|]. split; [iaA_keepr; exact G14|].
    split; [iaA_keepr; exact G26|]. split; [iaA_keepr; exact G12|].
    split; [apply (cl_c496 v C); [exact C504 | lia | lia]|].
    split; [rewrite R1_13, Ec; reflexivity|]. split; [exact R1_7|].
    split; [exact Hm|]. split; [exact CI|]. split; [exact Hlt|]. split; [rewrite Ec; lia | lia].
  Qed.

  (** the repeat code 18 from here (icl_D), against cl_need *)
  Lemma iclc_r18 : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte)
                          (here : Z),
    iclc v w0 M0 w R M here -> 18 <= code_val here ->
    match cl_need here w with
    | ARun (Some (len, copy)) w2 =>
        exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_D) M s6a_rom) (mkst R' (zw icl_F) M' s6a_rom)
          /\ iclf v w0 M0 w2 R' M' len copy
    | ARun None w2 => False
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
    assert (W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    pose proof HF as ((F2 & F8 & F9 & F18 & F25 & F23 & F20 & F3 & F4 & F1 & F31 & F10) & F30).
    pose proof RG as (Rn & Rh0 & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    assert (H64 : 0 <= ir_hold (w_r w) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Rhold|]. apply Z.pow_le_mono_r; lia. }
    assert (Hp10 : 2 ^ is_lenbits (w_s w) <= 1024) by (change 1024 with (2 ^ 10); apply Z.pow_le_mono_r; lia).
    subst here. set (here := arr_get (is_codes (w_s w)) ix) in *.
    destruct (Z_le_gt_dec (code_bits here + 7) (ir_bits (w_r w))) as [Hk|Hk].
    - (* enough bits *)
      assert (HN : NEEDBITS (code_bits here + 7) w = ARun tt w) by (apply needbits_k_done; lia).
      rewrite (need18 here w w Hv HN).
      pose proof (icl_r18_go M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) ix (code_bits here) (is_have (w_s w))
                    (is_nlen (w_s w) + is_ndist (w_s w)) (ir_have (w_r w)) (I0 + ir_next (w_r w))
                    (arr_get (is_codes (w_s w)))) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_7 & FR1).
      pose proof (icl_r18_t4 M R1 FA (I0 + ir_next (w_r w))) as W. iaA_feedq W.
      destruct W as (R2 & MS2 & R2_29 & FR2).
      destruct (r18_tail w0 M0 w R2 M here HM C488 MF HX RG KP) as (R3 & M3 & MS3 & P);
        try (iaA_keepr; assumption); try lia.
      { unfold LFIXc, LFIXcp. iaA_keepr. exact HF. }
      exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))
                            | exact P].
    - (* a byte, or nothing to pull *)
      pose proof (icl_r18_pull M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) ix (code_bits here) (is_have (w_s w))
                    (is_nlen (w_s w) + is_ndist (w_s w)) (ir_have (w_r w)) (I0 + ir_next (w_r w))
                    (arr_get (is_codes (w_s w)))) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_7 & R1_11 & R1_28 & FR1).
      destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
      + (* nothing to pull: inf_leave *)
        assert (HN : NEEDBITS (code_bits here + (if code_val here =? 16 then 2 else if code_val here =? 17 then 3 else 7)) w
                     = ALeave w).
        { replace (if code_val here =? 16 then 2 else if code_val here =? 17 then 3 else 7) with 7
            by (rewrite (proj2 (Z.eqb_neq (code_val here) 16)) by lia;
                rewrite (proj2 (Z.eqb_neq (code_val here) 17)) by lia; reflexivity).
          exact (nb_leave 7 (code_bits here + 7) w ltac:(lia) H0). }
        rewrite (need_leave here w w ltac:(lia) HN).
        destruct (icl_p18_dry RNG M R1 ltac:(iaA_keepr; rewrite G27, H0; reflexivity)) as (R2 & MS2 & FR2).
        pose proof (la_retc _ _ _ HM) as C296.
        pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret (w_r w) mod 2 ^ 64) C296
                      ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
        assert (Hrt : 0 <= ir_ret (w_r w) mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
        pose proof (ia_fs v _ M 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
        pose proof (ia_fs v _ M 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C440.
        rewrite ShadowSym.shadow_of_div in C368.
        pose proof (ia_leave_p17 M R2 FA S ZP (ir_ret (w_r w) mod 2 ^ 64)) as W. iaA_feedq W.
        specialize (W (ir_bits (w_r w)) (I0 + ir_next (w_r w)) (ir_left (w_r w))). iaA_feedq W.
        destruct W as (R3 & MS3 & R3_19 & R3_23 & R3_29 & R3_28 & R3_26 & FR3).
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
        assert (HN : NEEDBITS (code_bits here + 7) w = ARun tt (pull1 w))
          by (exact (nb_pull 7 (code_bits here + 7) w ltac:(lia) H1 ltac:(rewrite Pb; lia))).
        rewrite (need18 here w (pull1 w) Hv HN).
        destruct (ia_in4 v RNG FP C _ _ HM ltac:(lia)) as (Zp4 & AmP4 & FpP4 & FpPs4).   (* A7 *)
        pose proof (icl_p18_done M R1 FA S (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here + 7) (ir_have (w_r w))
                      (I0 + ir_next (w_r w)) (arr_get (ic_input (w_c w)) (ir_next (w_r w))) I0 NI) as W.
        iaA_feedq W.
        destruct W as (R2 & MS2 & R2_20 & R2_6 & R2_28 & R2_11 & R2_27 & R2_30 & R2_29 & FR2).
        replace (arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w) + ir_hold (w_r w))
          with (ir_hold (w_r (pull1 w))) in R2_20 by lia.
        assert (HM2 : LMEMA v (pull1 w) (icl_m496 M FA (I0 + ir_next (w_r w) + 1))).
        { pose proof (cl_lm496 v C w (w_r (pull1 w)) M HM eq_refl eq_refl eq_refl ltac:(lia)) as X.
          rewrite Pn in X. replace (I0 + (ir_next (w_r w) + 1)) with (I0 + ir_next (w_r w) + 1) in X by lia. exact X. }
        destruct (r18_tail w0 M0 (pull1 w) R2 (icl_m496 M FA (I0 + ir_next (w_r w) + 1)) here HM2
                    ltac:(apply (cl_c496 v C); [exact C488 | lia | lia])
                    ltac:(apply (cl_mfa0_496 v C); exact MF)
                    (LXA_rset v w (w_r (pull1 w)) HX eq_refl eq_refl eq_refl eq_refl) RG1
                    (clkeep_rset w0 w (w_r (pull1 w)) KP eq_refl eq_refl eq_refl eq_refl))
          as (R3 & M3 & MS3 & P); try (iaA_keepr; assumption); try lia.
        { unfold LFIXc, LFIXcp. iaA_keepr. rewrite R2_30, <- ShadowSym.shadow_of_div. split; [|reflexivity].
          repeat split; assumption. }
        { rewrite R2_29, Pn. f_equal. lia. }
        { rewrite R2_6, Pb. reflexivity. }
        { rewrite R2_27, Pv. reflexivity. }
        { apply (cl_c496 v C); [exact C112 | lia | lia]. }
        { apply (cl_c496 v C); [exact C504 | lia | lia]. }
        exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))
                              | exact P].
  Qed.
End R18.
End FXG.
