(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, second mechanical pass: 3 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHcrcA3.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the HCRC arm,           ): HCRC's NEEDBITS(16) against the model, with at most two
   bytes (InflGzHcrcA1's walks; next in s5 / a1 / a4, frame 496 left stale; flags in a2 and &adler in s11 kept for the
   tail), the twin of        's InflA_TabR1a (TABLE's NEEDBITS(14)).
   - hch: the relation at the loop's head ihc_H; hce: at the check ihc_E.
   - hcrc_trip: one byte from the head, back to the head (old bits <= 7) or on to the check.
   - hcrc_dry: have = 0 at the head: InflGzHcrcA1.ihc_leave to inf_leave, LREGA_leave.
   - hcrc_nb: from the arm (FHCRC set) with the locals in registers: NEEDBITS(16)'s run to the check, or its leave.
   r2 (       , COMMENT): hcrc_nb takes LMEMAN (frame 496 stale), since COMMENT's code falls into HCRC's with frame 496
   still holding the next of COMMENT's entry; the input bytes come from la_in.
   zlib 1.4 (mmap-port           ): hch / hce drop 1.3.1's x22 = (S + 56) >> 3 (1.4 reads frame 504 in the tail,
   and NEEDBITS keeps memory as it is), so hcrc_nb no longer takes it. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                LiaTuning cleanup pass off in this file *)

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section HC.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** at the loop's head: a1 = a4 = s5 = next, a5 = s3 = bits; a2 = flags, s11 = &adler *)
  Definition hch (fl : Z) (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r)
    /\ getr R 11 = zw (I0 + ir_next r) /\ getr R 14 = zw (I0 + ir_next r) /\ getr R 15 = zw (ir_bits r)
    /\ getr R 12 = zw fl /\ getr R 23 = zw (ZP + 96)
    /\ RGA v w /\ ir_bits r <= 15.

  (** at the check *)
  Definition hce (fl : Z) (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r)
    /\ getr R 12 = zw fl /\ getr R 23 = zw (ZP + 96) /\ RGA v w /\ 16 <= ir_bits r.

  (** one byte from the head *)
  Lemma hcrc_trip : forall (fl : Z) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                           (M : word -> option byte),
    hch fl (mkW s c r) R -> ir_have r <> 0 -> shz s6a_segs M I0 NI ->
    cell s6a_segs M (I0 + ir_next r) 1 (arr_get (ic_input c) (ir_next r)) ->
    exists R',
      (ir_bits r <= 7 /\ mstepsF s6a_segs RNG (mkst R (zw ihc_H) M s6a_rom) (mkst R' (zw ihc_H) M s6a_rom)
       /\ hch fl (pull1 (mkW s c r)) R')
      \/ (8 <= ir_bits r /\ mstepsF s6a_segs RNG (mkst R (zw ihc_H) M s6a_rom) (mkst R' (zw ihc_E) M s6a_rom)
          /\ hce fl (pull1 (mkW s c r)) R').
  Proof using C FP.
    intros fl s c r R M HT H0 Zi Cb.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G11 & G14 & G15 & G12 & G27 & RG & Hb15).
    cbn [w_r] in G21, G24, G26, G19, G30, G11, G14, G15, Hb15.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
      as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
    cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
    pose proof (ia_fpI4 v RNG FP C ltac:(lia)) as FpI. pose proof (ia_fpIs4 v RNG FP C ltac:(lia)) as FpIs.
    destruct (Z_le_gt_dec (ir_bits r) 7) as [B7|B8].
    - destruct (ihc_step_h M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G14 G15 G21 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs B7)
        as (R' & MS & R'_26 & R'_19 & R'_15 & R'_24 & R'_21 & R'_11 & R'_14 & FR).
      exists R'. left. split; [exact B7|]. split; [exact MS|].
      unfold hch. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_21, Enext; f_equal; lia|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [rewrite R'_11, Enext; f_equal; lia|].
      split; [rewrite R'_14, Enext; f_equal; lia|].
      split; [rewrite R'_15, Ebits; reflexivity|].
      split; [iaA_keepr; exact G12|].
      split; [iaA_keepr; exact G27|].
      split; [exact RG1 | rewrite Ebits; lia].
    - destruct (ihc_step_e M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G14 G15 G21 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs ltac:(lia))
        as (R' & MS & R'_26 & R'_19 & R'_15 & R'_24 & R'_21 & R'_11 & R'_14 & FR).
      exists R'. right. split; [lia|]. split; [exact MS|].
      unfold hce. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_21, Enext; f_equal; lia|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [iaA_keepr; exact G12|].
      split; [iaA_keepr; exact G27|].
      split; [exact RG1 | rewrite Ebits; lia].
  Qed.

  (** have = 0 at the head: to inf_leave *)
  Lemma hcrc_dry : forall (fl : Z) (w0 : iw) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                          (M : word -> option byte),
    hch fl (mkW s c r) R -> ir_have r = 0 -> LMEMA v w0 M -> ir_ret (w_r w0) = ir_ret r ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihc_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ LREGA_leave v (mkW s c r) R'.
  Proof using C FP.
    intros fl w0 s c r R M HT H0 HM Ert.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G11 & G14 & G15 & G12 & G27 & RG & Hb15).
    cbn [w_r] in G21, G24, G26, G19, G30, G11, G14, G15, Hb15.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (G24' : getr R 27 = zw 0) by (rewrite G24, H0; reflexivity).
    destruct (ihc_dry RNG M R G24') as (R1 & MS1 & FR1).
    pose proof (la_retc _ _ _ HM) as C296. rewrite Ert in C296.
    pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368.
    pose proof (la_sh _ _ _ HM) as (_ & Zz & _).
    destruct (ihc_leave M R1 FA ZP (ir_ret r mod 2 ^ 64) ltac:(iaA_keepr; exact F9) ltac:(iaA_keepr; exact F25)
                HFA HZ Hrt Zz C296' C368 RNG FpF FpZs (I0 + ir_next r) ltac:(iaA_keepr; exact G14) ltac:(lia))
      as (R2 & MS2 & R2_21 & R2_27 & FR2).
    exists R2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
    split; [iaA_keepr; repeat split; assumption|].
    split; [split; [exact R2_21|]; split; [iaA_keepr; exact G24|]; split; [iaA_keepr; exact G26|];
            split; [iaA_keepr; exact G19 | iaA_keepr; exact G30]|].
    rewrite R2_27. apply zw_neg_mod.
  Qed.

  (** NEEDBITS(16) from the arm, FHCRC set (fl = the flags word, lwu). r2: frame 496 may be stale (LMEMAN), as when
      COMMENT's code falls in *)
  Lemma hcrc_nb : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte)
                         (fl : Z),
    LMEMAN v (mkW s c r) M -> LFIXA v R -> LVARSA v (mkW s c r) R -> RGA v (mkW s c r) ->
    cell s6a_segs M (S + 28) 4 fl -> 0 <= fl < 2 ^ 32 -> Z.land fl 512 <> 0 ->
    exists R' r1,
      ((NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw ihc_A) M s6a_rom) (mkst R' (zw ihc_E) M s6a_rom)
        /\ hce fl (mkW s c r1) R')
       \/ (NEEDBITS 16 (mkW s c r) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw ihc_A) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v (mkW s c r1) R'))
      /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_in r1 = ir_in r
      /\ ir_left r1 = ir_left r.
  Proof using C FP.
    intros s c r R M fl (n0 & HM) HF HV RG C24 Hfl F1. cbn [wset_r w_r] in HM.
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (la_sh _ _ _ HM) as (ZS & _ & Zi & _).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fs v _ _ 344 _ HM ltac:(unfold ia_fslots; ia_inl)) as C360.
    destruct (Z_le_gt_dec 16 (ir_bits r)) as [B16|B15].
    { (* enough bits *)
      destruct (ihc_skip M R FA S ZP fl (ir_bits r) F9 F29 F25 V19 HFA HS HZ Hfl ltac:(lia) ZS C24 C360 RNG FpF FpS FpSs
                  F1 B16) as (R1 & MS1 & R1_12 & R1_27 & FR1).
      exists R1, r. split; [left|].
      - split; [exact (needbits_k_done 8 16 (mkW s c r) B16)|]. split; [exact MS1|].
        unfold hce. cbv zeta. cbn [w_r].
        split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
        split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|]. split; [exact R1_12|]. split; [exact R1_27|].
        split; [exact RG | exact B16].
      - repeat split; reflexivity. }
    destruct (ihc_head M R FA S ZP fl (ir_bits r) F9 F29 F25 V19 HFA HS HZ Hfl ltac:(lia) ZS C24 C360 RNG FpF FpS FpSs
                (I0 + ir_next r) V21 ltac:(lia) F1 ltac:(lia))
      as (R1 & MS1 & R1_12 & R1_27 & R1_11 & R1_14 & R1_15 & FR1).
    assert (HT1 : hch fl (mkW s c r) R1).
    { unfold hch. cbv zeta. cbn [w_r].
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
      split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
      split; [exact R1_11|]. split; [exact R1_14|]. split; [exact R1_15|]. split; [exact R1_12|].
      split; [exact R1_27|]. split; [exact RG | lia]. }
    destruct (Z.eq_dec (ir_have r) 0) as [H0|H0].
    { (* nothing to pull *)
      destruct (hcrc_dry fl (mkW s c (irset_next r n0)) s c r R1 M HT1 H0 HM eq_refl) as (R2 & MS2 & LR2).
      exists R2, r. split; [right|].
      - split; [exact (nb_leave 7 16 (mkW s c r) ltac:(cbn [w_r]; lia) H0)|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact LR2].
      - repeat split; reflexivity. }
    (* the input bytes from la_in (frame 496 plays no part) *)
    pose proof (la_in _ _ _ HM (ir_next r) ltac:(lia)) as Cb0. cbn [w_c] in Cb0.
    replace (I0 + 1 * ir_next r) with (I0 + ir_next r) in Cb0 by lia.
    destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
      as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
    cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
    set (r1 := w_r (pull1 (mkW s c r))) in *.
    assert (Ep : pull1 (mkW s c r) = mkW s c r1) by reflexivity.
    destruct (hcrc_trip fl s c r R1 M HT1 H0 (Zi ltac:(lia)) Cb0) as (R2 & [(B7 & MS2 & HT2) | (B8 & MS2 & HE2)]).
    2: { (* one byte, then the check *)
      exists R2, r1. split; [left|].
      - split; [rewrite <- Ep; apply (nb_pull 7 16 (mkW s c r)); cbn [w_r]; [lia | exact H0 | fold r1; lia]|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | rewrite <- Ep; exact HE2].
      - repeat split; reflexivity. }
    rewrite Ep in HT2.
    destruct (Z.eq_dec (ir_have r1) 0) as [H1|H1].
    { (* one byte, then nothing to pull *)
      destruct (hcrc_dry fl (mkW s c (irset_next r n0)) s c r1 R2 M HT2 H1 HM eq_refl) as (R3 & MS3 & LR3).
      exists R3, r1. split; [right|].
      - split; [unfold NEEDBITS; rewrite (needbits_k_pull 7 16 (mkW s c r) ltac:(cbn [w_r]; lia) H0), Ep;
                exact (nb_leave 6 16 (mkW s c r1) ltac:(cbn [w_r]; lia) H1)|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact LR3].
      - repeat split; reflexivity. }
    (* two bytes *)
    pose proof (la_in _ _ _ HM (ir_next r + 1) ltac:(lia)) as Cb1. cbn [w_c] in Cb1.
    replace (I0 + 1 * (ir_next r + 1)) with (I0 + ir_next r + 1) in Cb1 by lia.
    assert (Cb1' : cell s6a_segs M (I0 + ir_next r1) 1 (arr_get (ic_input c) (ir_next r1))).
    { rewrite Enext. replace (I0 + (ir_next r + 1)) with (I0 + ir_next r + 1) by lia. exact Cb1. }
    destruct (hcrc_trip fl s c r1 R2 M HT2 H1 (Zi ltac:(lia)) Cb1') as (R3 & [(B7' & _ & _) | (B8' & MS3 & HE3)]).
    { exfalso. rewrite Ebits in B7'. lia. }
    set (r2 := w_r (pull1 (mkW s c r1))) in *.
    assert (Ep2 : pull1 (mkW s c r1) = mkW s c r2) by reflexivity.
    exists R3, r2. split; [left|].
    - split; [unfold NEEDBITS; rewrite (needbits_k_pull 7 16 (mkW s c r) ltac:(cbn [w_r]; lia) H0), Ep, <- Ep2;
              apply (nb_pull 6 16 (mkW s c r1)); cbn [w_r]; [lia | exact H1 | unfold r2; cbn [pull1 w_r wset_r ir_bits];
              rewrite wrap32_id; lia]|].
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))
             | rewrite <- Ep2; exact HE3].
    - unfold r2, r1. cbn [pull1 w_r wset_r ir_put ir_out ir_ret ir_in ir_left]. repeat split; reflexivity.
  Qed.
End HC.
End FXG.
