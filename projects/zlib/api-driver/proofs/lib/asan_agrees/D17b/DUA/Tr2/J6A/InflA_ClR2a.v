(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, second mechanical pass: 2 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_ClR2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): CODELENS over the relation, part 2: the decode over iclr
   (iclr_dec), against DECODE1: here at once (InflA_Cl2a.icl_dec_hit), after one byte or two (icl_dec_short, then
   icl_pull_done or icl_pull_more and icl_pull_done: ia_clinv allows a 10-bit code-length code), or, with nothing left
   to pull, inf_leave (icl_pull_dry, then InflA_Cl8a.ia_leave_dec, which rebuilds bits and next from the decode's
   entry values in s3 / t2 / t3). At 1.4 the decode stores next to frame 496 and each PULL trip stores next + 1 there,
   so LMEMA holds at every step (lmemA_next); the PULL uses t5 as its shift count (LFIXcp: LFIXc without t5).
   One PULL trip is a lemma over the PULL head's relation iclp (cl_pull_hit, cl_pull_miss), so the two-byte case
   applies it at pull1 w and no proof step compares pull1 (pull1 w) with w up to conversion (that was slow).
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Dec.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** **            1.4 kit: next's store to frame 496 *)
  Lemma cl_lm496 : forall w r' M, LMEMA v w M -> ir_put r' = ir_put (w_r w) -> ir_out r' = ir_out (w_r w) ->
    ir_ret r' = ir_ret (w_r w) -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v (wset_r w r') (icl_m496 M FA (I0 + ir_next r')).
  Proof using C. intros w r' M HM Ep Eo Er Hp. unfold icl_m496. exact (lmemA_next v w r' M C HM Ep Eo Er Hp). Qed.

  Lemma cl_c496 : forall M o x val, cell s6a_segs M (FA + o) 8 x -> 0 <= o -> o + 8 <= 496 \/ 504 <= o <= 632 ->
    cell s6a_segs (icl_m496 M FA val) (FA + o) 8 x.
  Proof using C.
    intros M o x val Hc H1 H2. pose proof (ia_lay v C) as (HFA & _). unfold icl_m496.
    apply cell_write_other; [exact Hc | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia
                            | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia
                            | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
  Qed.

  Lemma cl_mfa0_F : forall p M0 M a bs, MFRAMEA0 v p p M0 M -> FA <= a -> a + Z.of_nat (length bs) <= sp ->
    MFRAMEA0 v p p M0 (wbytes M (zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    unfold IA_SAVE in *.
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A1. lia.
  Qed.

  Lemma cl_mfa0_496 : forall p M0 M val, MFRAMEA0 v p p M0 M -> MFRAMEA0 v p p M0 (icl_m496 M FA val).
  Proof using C.
    intros p M0 M val MF. pose proof (ia_lay v C) as (HFA & _ & HFsp & _). unfold icl_m496.
    apply cl_mfa0_F; [exact MF | lia | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
  Qed.

  Lemma cl_w496 : forall w M, LMEMA v w M -> forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Proof using C.
    intros w M HM y Hy. pose proof (ia_lay v C) as (HFA & _ & HFsp & _). apply (la_map_f _ _ _ HM). lia.
  Qed.

  (** the decode's leave: from the PULL's head with have = 0, the decode's entry values in s3 / t2 / t3 *)
  Lemma cl_dec_leave : forall (w0 : iw) (M0 : word -> option byte) (we w : iw) (R : bvmap 5 word)
                              (M : word -> option byte),
    LMEMA v w M -> MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0 M -> LXA v w -> clkeep w0 w ->
    LFIXcp v R -> RGA v w -> ir_have (w_r w) = 0 ->
    getr R 20 = zw (ir_hold (w_r w)) -> cell s6a_segs M (FA + 112) 8 (ir_left (w_r w)) ->
    getr R 27 = zw 0 -> getr R 7 = zw (ir_have (w_r we)) -> getr R 28 = zw (I0 + ir_next (w_r we)) ->
    getr R 19 = zw (ir_bits (w_r we)) ->
    ir_bits (w_r w) = ir_bits (w_r we) + 8 * ir_have (w_r we) -> ir_next (w_r w) = ir_next (w_r we) + ir_have (w_r we) ->
    0 <= ir_have (w_r we) <= 1 -> 0 <= ir_bits (w_r we) < 10 -> 0 <= ir_next (w_r we) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_P) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ leave_postA v w0 M0 w R' M.
  Proof using C FP.
    intros w0 M0 we w R M HM MF HX KP HF RG H0 G20 C112 G27 G7 G28 G19 Eb En Hve Hbe Hne.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (la_retc _ _ _ HM) as C296.
    pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret (w_r w) mod 2 ^ 64) C296
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
    pose proof (ia_fs v _ M 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    pose proof (ia_fs v _ M 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C440.
    pose proof (ia_fs v _ M 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    rewrite ShadowSym.shadow_of_div in C368, C448.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F3 & F4 & F1 & F31 & F10).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    assert (Hrt : 0 <= ir_ret (w_r w) mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    destruct (icl_pull_dry RNG M R G27) as (R1 & MS1 & FR1).
    pose proof (ia_leave_dec M R1 FA S ZP (ir_ret (w_r w) mod 2 ^ 64)) as W. iaA_feedq W.
    specialize (W (ir_bits (w_r we)) (ir_have (w_r we)) (I0 + ir_next (w_r we)) (ir_left (w_r w))). iaA_feedq W.
    destruct W as (R2 & MS2 & R2_19 & R2_26 & R2_29 & R2_23 & R2_28 & R2_30 & FR2).
    exists R2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
    unfold leave_postA, loop_postA. split; [| rewrite <- K1; exact MF].
    split; [exact (LMEMANS_of v _ _ (LMEMAN_of v _ _ HM))|]. split; [exact HX|]. split; [exact K6|].
    cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA].
    split; [iaA_keepr; repeat split; first [assumption | rewrite <- ShadowSym.shadow_of_div in R2_30; exact R2_30]|].
    split; [split; [rewrite R2_26; f_equal; lia|]; split; [iaA_keepr; rewrite G27, H0; reflexivity|];
            split; [iaA_keepr; exact G20|]; split; [rewrite R2_19; f_equal; lia | exact R2_29]|].
    rewrite R2_23. apply zw_neg_mod.
  Qed.

  (** iclc from its parts *)
  Lemma iclc_mk : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte)
                         (ix : Z),
    LMEMA v w M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0 M -> LXA v w -> RGA v w -> clkeep w0 w ->
    LFIXc v R -> getr R 20 = zw (ir_hold (w_r w)) -> getr R 6 = zw (ir_bits (w_r w)) ->
    getr R 27 = zw (ir_have (w_r w)) -> cell s6a_segs M (FA + 112) 8 (ir_left (w_r w)) ->
    getr R 15 = zw (is_nlen (w_s w) + is_ndist (w_s w)) -> getr R 17 = zw (is_have (w_s w)) ->
    getr R 16 = zw (S + 1384) -> getr R 5 = zw (2 ^ is_lenbits (w_s w) - 1) ->
    getr R 14 = zw ((S + 156) / 2 ^ 3 + 2147450880) -> getr R 26 = zw ((S + 152) / 2 ^ 3 + 2147450880) ->
    getr R 12 = zw (is_nlen (w_s w)) -> cell s6a_segs M (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880) ->
    is_mode (w_s w) = CODELENS -> ia_clinv (w_s w) -> is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w) ->
    getr R 29 = zw ix -> 0 <= ix < 2 ^ is_lenbits (w_s w) ->
    getr R 13 = zw (code_bits (arr_get (is_codes (w_s w)) ix)) -> 0 <= arr_get (is_codes (w_s w)) ix < 2 ^ 32 ->
    1 <= code_bits (arr_get (is_codes (w_s w)) ix) <= is_lenbits (w_s w) ->
    code_bits (arr_get (is_codes (w_s w)) ix) <= ir_bits (w_r w) ->
    iclc v w0 M0 w R M (arr_get (is_codes (w_s w)) ix).
  Proof using.
    intros. unfold iclc. cbv zeta. repeat (split; [eassumption|]).
    split; [exists ix; split; [assumption|]; split; [assumption | reflexivity]|].
    split; [assumption|]. split; [assumption|]. split; assumption.
  Qed.

  (** the PULL's head icl_P: t1 = t5 = bits (t5 the shift count), a1 = next; next is in frame 496 (LMEMA) *)
  Definition iclp (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := w_s w in let r := w_r w in
    LMEMA v w M /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ MFRAMEA0 v (ir_put r) (ir_put r) M0 M /\ LXA v w /\ RGA v w /\ clkeep w0 w /\ LFIXcp v R
    /\ getr R 20 = zw (ir_hold r) /\ getr R 6 = zw (ir_bits r) /\ getr R 30 = zw (ir_bits r)
    /\ getr R 11 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ cell s6a_segs M (FA + 112) 8 (ir_left r)
    /\ getr R 15 = zw (is_nlen s + is_ndist s) /\ getr R 17 = zw (is_have s) /\ getr R 16 = zw (S + 1384)
    /\ getr R 5 = zw (2 ^ is_lenbits s - 1) /\ getr R 14 = zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ getr R 26 = zw ((S + 152) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw (is_nlen s)
    /\ cell s6a_segs M (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880)
    /\ is_mode s = CODELENS /\ ia_clinv s /\ is_have s < is_nlen s + is_ndist s /\ ir_bits r < 10.

  (* the closers of iclc_mk's premises after a PULL trip (one level of pull1: conversion is cheap here) *)
  Local Ltac cl_close :=
    first [ iaA_sa | (iaA_keepr; iaA_sa)
          | (apply cl_c496; [eassumption | lia | lia])
          | (apply cl_mfa0_496; eassumption)
          | (iaA_keepr; eassumption) | lia ].

  (** one PULL trip, then here decoded (icl_D) *)
  Lemma cl_pull_hit : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    iclp w0 M0 w R M -> ir_have (w_r w) <> 0 ->
    code_bits (arr_get (is_codes (w_s w)) (BITSv (ir_hold (w_r (pull1 w))) (is_lenbits (w_s w))))
      <= ir_bits (w_r (pull1 w)) ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_P) M s6a_rom) (mkst R' (zw icl_D) M' s6a_rom)
      /\ iclc v w0 M0 (pull1 w) R' M' (arr_get (is_codes (w_s w)) (BITSv (ir_hold (w_r (pull1 w))) (is_lenbits (w_s w)))).
  Proof using C FP.
    intros w0 M0 w R M HP H1 Hhit1.
    destruct HP as (HM & C488 & MF & HX & RG & KP & HF & G20 & G6 & G30 & G11 & G27 & C112 & G15 & G17 & G16 & G5
                    & G14 & G26 & G12 & C504 & Hm & CI & Hlt & Hb10).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F3 & F4 & F1 & F31 & F10).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    destruct (ctab_lenbits _ Cok) as (Elc & Hlb & Hnx).
    pose proof Cok as Cok'. unfold ctab_ok in Cok'. destruct (ctab_ok_cases _ _ _ _ Cok') as (_ & _ & TO).
    pose proof AR as (_ & _ & ARc).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    destruct (RGA_pull1 v C w RG ltac:(lia) ltac:(lia)) as (RG1 & Ph & Pb & Pv & Pn & Hby).
    pose proof (la_in _ _ _ HM) as Min.
    pose proof (Min (ir_next (w_r w)) ltac:(lia)) as Cby. cbv beta in Cby.
    replace (I0 + 1 * ir_next (w_r w)) with (I0 + ir_next (w_r w)) in Cby by lia.
    pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & _).
    pose proof (BITSv_root (ir_hold (w_r (pull1 w))) (is_lenbits (w_s w)) ltac:(lia)) as Bi1.
    destruct (tab_root_entry _ _ _ _ _ TO Bi1) as (Hcb1 & _).
    assert (Rc1 : 0 <= arr_get (is_codes (w_s w)) (BITSv (ir_hold (w_r (pull1 w))) (is_lenbits (w_s w))) < 2 ^ 32)
      by (apply ARc; lia).
    destruct (ia_in4 v RNG FP C _ _ HM ltac:(lia)) as (Zp4 & AmP4 & FpP4 & FpPs4).   (* A7 *)
    pose proof (la_codes _ _ _ HM) as TAB. pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (la_nextc _ _ _ HM) as C496.
    pose proof (ia_fs v _ M 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (ia_fs v _ M 464 _ HM ltac:(unfold ia_fslots; ia_inl)) as C464.
    rewrite ShadowSym.shadow_of_div in C448.
    pose proof (cl_w496 w M HM) as W496.
    assert (Hd : code_bits (arr_get (is_codes (w_s w))
                              (BITSv (arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w)
                                      + ir_hold (w_r w)) (is_lenbits (w_s w)))) <= ir_bits (w_r w) + 8).
    { rewrite <- Pb. replace (arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w) + ir_hold (w_r w))
        with (ir_hold (w_r (pull1 w))) by lia. exact Hhit1. }
    pose proof (icl_pull_done M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) (is_lenbits (w_s w))
                  (ir_have (w_r w)) (I0 + ir_next (w_r w))
                  (arr_get (ic_input (w_c w)) (ir_next (w_r w))) I0 NI (arr_get (is_codes (w_s w)))) as W.
    iaA_feedq W.
    destruct W as (R' & MS & R'_20 & R'_29 & R'_13 & R'_6 & R'_11 & R'_27 & R'_31 & R'_30 & FR').
    replace (arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w) + ir_hold (w_r w))
      with (ir_hold (w_r (pull1 w))) in R'_20, R'_29, R'_13 by lia.
    assert (HM' : LMEMA v (pull1 w) (icl_m496 M FA (I0 + ir_next (w_r w) + 1))).
    { pose proof (cl_lm496 w (w_r (pull1 w)) M HM eq_refl eq_refl eq_refl ltac:(lia)) as X.
      rewrite Pn in X. replace (I0 + (ir_next (w_r w) + 1)) with (I0 + ir_next (w_r w) + 1) in X by lia. exact X. }
    assert (HX' : LXA v (pull1 w)) by exact (LXA_rset v w (w_r (pull1 w)) HX eq_refl eq_refl eq_refl eq_refl).
    assert (KP' : clkeep w0 (pull1 w)) by exact (clkeep_rset w0 w (w_r (pull1 w)) KP eq_refl eq_refl eq_refl eq_refl).
    assert (HF' : LFIXc v R').
    { unfold LFIXc, LFIXcp. iaA_keepr. split; [repeat split; iaA_sa | rewrite ShadowSym.shadow_of_div; iaA_sa]. }
    assert (G6' : getr R' 6 = zw (ir_bits (w_r (pull1 w)))) by (rewrite R'_6, Pb; reflexivity).
    assert (G27' : getr R' 27 = zw (ir_have (w_r (pull1 w)))) by (rewrite R'_27, Pv; reflexivity).
    exists R', (icl_m496 M FA (I0 + ir_next (w_r w) + 1)). split; [exact MS|].
    apply (iclc_mk w0 M0 (pull1 w) R' _ (BITSv (ir_hold (w_r (pull1 w))) (is_lenbits (w_s w)))).
    all: cl_close.
  Qed.

  (** one PULL trip, still short: back to the PULL's head *)
  Lemma cl_pull_miss : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    iclp w0 M0 w R M -> ir_have (w_r w) <> 0 ->
    ir_bits (w_r (pull1 w))
      < code_bits (arr_get (is_codes (w_s w)) (BITSv (ir_hold (w_r (pull1 w))) (is_lenbits (w_s w)))) ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw icl_P) M s6a_rom) (mkst R' (zw icl_P) M' s6a_rom)
      /\ iclp w0 M0 (pull1 w) R' M'
      /\ (forall q, reg_in q [6; 11; 13; 20; 23; 27; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof using C FP.
    intros w0 M0 w R M HP H1 Hmiss1.
    destruct HP as (HM & C488 & MF & HX & RG & KP & HF & G20 & G6 & G30 & G11 & G27 & C112 & G15 & G17 & G16 & G5
                    & G14 & G26 & G12 & C504 & Hm & CI & Hlt & Hb10).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F3 & F4 & F1 & F31 & F10).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    destruct (ctab_lenbits _ Cok) as (Elc & Hlb & Hnx).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    destruct (RGA_pull1 v C w RG ltac:(lia) ltac:(lia)) as (RG1 & Ph & Pb & Pv & Pn & Hby).
    pose proof (la_in _ _ _ HM) as Min.
    pose proof (Min (ir_next (w_r w)) ltac:(lia)) as Cby. cbv beta in Cby.
    replace (I0 + 1 * ir_next (w_r w)) with (I0 + ir_next (w_r w)) in Cby by lia.
    pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & _).
    destruct (ia_in4 v RNG FP C _ _ HM ltac:(lia)) as (Zp4 & AmP4 & FpP4 & FpPs4).   (* A7 *)
    pose proof (la_codes _ _ _ HM) as TAB. pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (la_nextc _ _ _ HM) as C496.
    pose proof (ia_fs v _ M 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (ia_fs v _ M 464 _ HM ltac:(unfold ia_fslots; ia_inl)) as C464.
    rewrite ShadowSym.shadow_of_div in C448.
    pose proof (cl_w496 w M HM) as W496.
    assert (Hm0 : ir_bits (w_r w) + 8 < code_bits (arr_get (is_codes (w_s w))
                   (BITSv (arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w) + ir_hold (w_r w))
                          (is_lenbits (w_s w))))).
    { rewrite <- Pb. replace (arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w) + ir_hold (w_r w))
        with (ir_hold (w_r (pull1 w))) by lia. exact Hmiss1. }
    pose proof Cok as Cok'. unfold ctab_ok in Cok'. destruct (ctab_ok_cases _ _ _ _ Cok') as (_ & _ & TO).
    pose proof (BITSv_root (ir_hold (w_r (pull1 w))) (is_lenbits (w_s w)) ltac:(lia)) as Bi1.
    destruct (tab_root_entry _ _ _ _ _ TO Bi1) as (Hcb1' & _).
    assert (Hcb1 : 1 <= code_bits (arr_get (is_codes (w_s w)) (BITSv (ir_hold (w_r (pull1 w))) (is_lenbits (w_s w))))
                   <= is_lenbits (w_s w)) by exact Hcb1'.
    pose proof (icl_pull_more M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) (is_lenbits (w_s w))
                  (ir_have (w_r w)) (I0 + ir_next (w_r w))
                  (arr_get (ic_input (w_c w)) (ir_next (w_r w))) I0 NI (arr_get (is_codes (w_s w)))) as W.
    iaA_feedq W.
    destruct W as (R' & MS & R'_20 & R'_29 & R'_13 & R'_6 & R'_11 & R'_27 & R'_31 & R'_30 & FR').
    replace (arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w) + ir_hold (w_r w))
      with (ir_hold (w_r (pull1 w))) in R'_20 by lia.
    assert (HM' : LMEMA v (pull1 w) (icl_m496 M FA (I0 + ir_next (w_r w) + 1))).
    { pose proof (cl_lm496 w (w_r (pull1 w)) M HM eq_refl eq_refl eq_refl ltac:(lia)) as X.
      rewrite Pn in X. replace (I0 + (ir_next (w_r w) + 1)) with (I0 + ir_next (w_r w) + 1) in X by lia. exact X. }
    exists R', (icl_m496 M FA (I0 + ir_next (w_r w) + 1)). split; [exact MS|].
    split; [| exact FR'].
    unfold iclp. cbv zeta.
    split; [exact HM'|]. split; [apply cl_c496; [exact C488 | lia | lia]|].
    split; [apply cl_mfa0_496; exact MF|].
    split; [exact (LXA_rset v w (w_r (pull1 w)) HX eq_refl eq_refl eq_refl eq_refl)|]. split; [exact RG1|].
    split; [exact (clkeep_rset w0 w (w_r (pull1 w)) KP eq_refl eq_refl eq_refl eq_refl)|].
    split; [unfold LFIXcp; iaA_keepr; repeat split; iaA_sa|].
    split; [exact R'_20|]. split; [rewrite R'_6, Pb; reflexivity|]. split; [rewrite R'_30, Pb; reflexivity|].
    split; [rewrite R'_11, Pn; f_equal; lia|]. split; [rewrite R'_27, Pv; reflexivity|].
    split; [apply cl_c496; [exact C112 | lia | lia]|].
    split; [iaA_keepr; exact G15|]. split; [iaA_keepr; exact G17|]. split; [iaA_keepr; exact G16|].
    split; [iaA_keepr; exact G5|]. split; [iaA_keepr; exact G14|]. split; [iaA_keepr; exact G26|].
    split; [iaA_keepr; exact G12|]. split; [apply cl_c496; [exact C504 | lia | lia]|].
    split; [exact Hm|]. split; [exact CI|]. split; [exact Hlt|]. lia.
  Qed.

  (** the decode over iclr *)
  Lemma iclr_dec : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    iclr v w0 M0 w R M -> is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w) ->
    match DECODE1 (is_lencode (w_s w)) (is_lenbits (w_s w)) w with
    | ARun here wd => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw icl_H) M s6a_rom) (mkst R1 (zw icl_D) M1 s6a_rom)
        /\ iclc v w0 M0 wd R1 M1 here
    | ALeave wl => exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw icl_H) M s6a_rom) (mkst R1 (zw pca_leave) M1 s6a_rom)
        /\ leave_postA v w0 M0 wl R1 M1
    | ARet _ _ => False
    end.
  Proof using C FP.
    intros w0 M0 w R M HR Hlt.
    destruct HR as (HM & C488 & MF & HX & RG & KP & HF & G20 & G19 & G7 & G27 & G28 & C112 & G15 & G17 & G16 & G5
                    & G14 & G26 & G12 & C504 & Hm & CI).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof HF as ((F2 & F8 & F9 & F18 & F25 & F23 & F20 & F3 & F4 & F1 & F31 & F10) & F30).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    destruct (ctab_lenbits _ Cok) as (Elc & Hlb & Hnx).
    pose proof Cok as Cok'. unfold ctab_ok in Cok'. destruct (ctab_ok_cases _ _ _ _ Cok') as (_ & _ & TO).
    pose proof AR as (_ & _ & ARc).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    assert (ENT : forall h, 0 <= h ->
               code_at (w_s w) (is_lencode (w_s w)) (BITSv h (is_lenbits (w_s w)))
               = arr_get (is_codes (w_s w)) (BITSv h (is_lenbits (w_s w)))
               /\ 1 <= code_bits (arr_get (is_codes (w_s w)) (BITSv h (is_lenbits (w_s w)))) <= is_lenbits (w_s w)
               /\ 0 <= BITSv h (is_lenbits (w_s w)) < 2 ^ is_lenbits (w_s w)
               /\ 0 <= arr_get (is_codes (w_s w)) (BITSv h (is_lenbits (w_s w))) < 2 ^ 32).
    { intros h Hh0. pose proof (BITSv_root h (is_lenbits (w_s w)) ltac:(lia)) as Bi.
      destruct (tab_root_entry _ _ _ _ _ TO Bi) as (Hcb & _).
      rewrite Elc. split; [reflexivity|]. split; [exact Hcb|]. split; [exact Bi|]. apply ARc. lia. }
    assert (H64 : 0 <= ir_hold (w_r w) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Rhold|]. apply Z.pow_le_mono_r; lia. }
    assert (Hp10 : 2 ^ is_lenbits (w_s w) <= 1024) by (change 1024 with (2 ^ 10); apply Z.pow_le_mono_r; lia).
    pose proof (la_codes _ _ _ HM) as TAB. pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (cl_w496 w M HM) as W496.
    (* the decode's store of next to frame 496 (the same value); M1 kept opaque from here *)
    assert (HM1 : LMEMA v w (icl_m496 M FA (I0 + ir_next (w_r w)))).
    { pose proof (cl_lm496 w (w_r w) M HM eq_refl eq_refl eq_refl ltac:(lia)) as X. destruct w as [s c r]. exact X. }
    assert (MF1 : MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0 (icl_m496 M FA (I0 + ir_next (w_r w))))
      by (apply cl_mfa0_496; exact MF).
    assert (C488_1 : cell s6a_segs (icl_m496 M FA (I0 + ir_next (w_r w))) (FA + 488) 8 (Z.shiftr (S + 108) 3))
      by (apply cl_c496; [exact C488 | lia | lia]).
    assert (C112_1 : cell s6a_segs (icl_m496 M FA (I0 + ir_next (w_r w))) (FA + 112) 8 (ir_left (w_r w)))
      by (apply cl_c496; [exact C112 | lia | lia]).
    assert (C504_1 : cell s6a_segs (icl_m496 M FA (I0 + ir_next (w_r w))) (FA + 504) 8 ((S + 148) / 2 ^ 3 + 2147450880))
      by (apply cl_c496; [exact C504 | lia | lia]).
    destruct (ENT (ir_hold (w_r w)) ltac:(lia)) as (E0 & Hcb0 & Bi0 & Rc0).
    unfold DECODE1. change 8%nat with (Datatypes.S 7).
    destruct (Z_le_gt_dec (code_bits (arr_get (is_codes (w_s w)) (BITSv (ir_hold (w_r w)) (is_lenbits (w_s w)))))
                (ir_bits (w_r w))) as [Hhit|Hmiss].
    - (* here at once *)
      rewrite (dec_hit 7 (is_lencode (w_s w)) (is_lenbits (w_s w)) w ltac:(rewrite E0; exact Hhit)). rewrite E0.
      pose proof (icl_dec_hit M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) (is_lenbits (w_s w)) (ir_have (w_r w))
                    (I0 + ir_next (w_r w)) (arr_get (is_codes (w_s w)))) as W. iaA_feedq W.
      destruct W as (R1 & MS & R1_29 & R1_13 & R1_6 & R1_27 & FR1).
      exists R1, (icl_m496 M FA (I0 + ir_next (w_r w))). split; [exact MS|].
      apply (iclc_mk w0 M0 w R1 _ (BITSv (ir_hold (w_r w)) (is_lenbits (w_s w)))); try iaA_sa;
        try (iaA_keepr; iaA_sa).
      unfold LFIXc, LFIXcp. iaA_keepr. exact HF.
    - (* short: the PULL's head *)
      pose proof (icl_dec_short M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) (is_lenbits (w_s w)) (ir_have (w_r w))
                    (I0 + ir_next (w_r w)) (arr_get (is_codes (w_s w)))) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_11 & R1_6 & R1_30 & R1_27 & FR1).
      set (M1 := icl_m496 M FA (I0 + ir_next (w_r w))) in *. clearbody M1.
      assert (Hb10 : ir_bits (w_r w) < 10) by lia.
      assert (HF1 : LFIXcp v R1) by (unfold LFIXcp; iaA_keepr; exact (proj1 HF)).
      assert (HP1 : iclp w0 M0 w R1 M1).
      { unfold iclp. cbv zeta.
        split; [exact HM1|]. split; [exact C488_1|]. split; [exact MF1|]. split; [exact HX|]. split; [exact RG|].
        split; [exact KP|]. split; [exact HF1|]. split; [iaA_keepr; exact G20|]. split; [exact R1_6|].
        split; [exact R1_30|]. split; [exact R1_11|]. split; [exact R1_27|]. split; [exact C112_1|].
        split; [iaA_keepr; exact G15|]. split; [iaA_keepr; exact G17|]. split; [iaA_keepr; exact G16|].
        split; [iaA_keepr; exact G5|]. split; [iaA_keepr; exact G14|]. split; [iaA_keepr; exact G26|].
        split; [iaA_keepr; exact G12|]. split; [exact C504_1|].
        split; [exact Hm|]. split; [exact CI|]. split; [exact Hlt | exact Hb10]. }
      destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
      + (* nothing to pull: inf_leave *)
        rewrite (dec_leave 7 (is_lencode (w_s w)) (is_lenbits (w_s w)) w ltac:(rewrite E0; lia) H0).
        destruct (cl_dec_leave w0 M0 w w R1 M1 HM1 MF1 HX KP HF1 RG H0
                    ltac:(iaA_keepr; exact G20) C112_1 ltac:(rewrite R1_27, H0; reflexivity)
                    ltac:(iaA_keepr; exact G7) ltac:(iaA_keepr; exact G28) ltac:(iaA_keepr; exact G19)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
          as (R2 & MS2 & POST).
        exists R2, M1. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST].
      + (* one byte *)
        destruct (RGA_pull1 v C w RG ltac:(lia) ltac:(lia)) as (RG1 & Ph & Pb & Pv & Pn & Hby).
        pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & _).
        destruct (ENT (ir_hold (w_r (pull1 w))) ltac:(lia)) as (E1 & Hcb1 & Bi1 & Rc1).
        destruct (Z_le_gt_dec (code_bits (arr_get (is_codes (w_s w)) (BITSv (ir_hold (w_r (pull1 w))) (is_lenbits (w_s w)))))
                    (ir_bits (w_r (pull1 w)))) as [Hhit1|Hmiss1].
        * (* decoded after the byte *)
          rewrite (dec_pull 6 (is_lencode (w_s w)) (is_lenbits (w_s w)) w ltac:(rewrite E0; lia) H1
                     ltac:(rewrite E1; exact Hhit1)).
          rewrite E1.
          destruct (cl_pull_hit w0 M0 w R1 M1 HP1 H1 Hhit1) as (R2 & M2 & MS2 & HC2).
          exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact HC2].
        * (* still short after the byte: bits <= 1 *)
          destruct (cl_pull_miss w0 M0 w R1 M1 HP1 H1 ltac:(lia)) as (R2 & M2 & MS2 & HP2 & FR2).
          pose proof HP2 as (HM2 & _ & MF2 & HX1 & _ & KP1 & HF2 & G20' & G6' & _ & _ & G27' & C112_2 & _).
          destruct (Z.eq_dec (ir_have (w_r (pull1 w))) 0) as [H10|H11].
          -- (* nothing more to pull: inf_leave *)
             rewrite (dec_pull_leave 6 (is_lencode (w_s w)) (is_lenbits (w_s w)) w ltac:(rewrite E0; lia) H1
                        ltac:(rewrite E1; lia) H10).
             destruct (cl_dec_leave w0 M0 w (pull1 w) R2 M2 HM2 MF2 HX1 KP1 HF2 RG1 H10
                         G20' C112_2 ltac:(rewrite G27', H10; reflexivity)
                         ltac:(iaA_keepr; exact G7) ltac:(iaA_keepr; exact G28) ltac:(iaA_keepr; exact G19)
                         ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
               as (R3 & MS3 & POST).
             exists R3, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1
                                        (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact POST].
          -- (* a second byte, then here *)
             destruct (RGA_pull1 v C (pull1 w) RG1 ltac:(lia) ltac:(lia)) as (RG2 & Ph2 & Pb2 & Pv2 & Pn2 & Hby2).
             pose proof RG2 as (_ & _ & _ & Rb2 & Rhold2 & _).
             destruct (ENT (ir_hold (w_r (pull1 (pull1 w)))) ltac:(lia)) as (E2 & Hcb2 & Bi2 & Rc2).
             assert (Hhit2 : code_bits (arr_get (is_codes (w_s w)) (BITSv (ir_hold (w_r (pull1 (pull1 w))))
                                                                     (is_lenbits (w_s w))))
                             <= ir_bits (w_r (pull1 (pull1 w)))) by lia.
             rewrite (dec_pull2 5 (is_lencode (w_s w)) (is_lenbits (w_s w)) w ltac:(rewrite E0; lia) H1
                        ltac:(rewrite E1; lia) H11 ltac:(rewrite E2; exact Hhit2)).
             rewrite E2.
             destruct (cl_pull_hit w0 M0 (pull1 w) R2 M2 HP2 H11 Hhit2) as (R3 & M3 & MS3 & HC3).
             exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1
                                        (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact HC3].
  Qed.
End Dec.
End FXG.
