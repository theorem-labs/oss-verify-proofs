(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, second mechanical pass: 3 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzOsA2.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): OS over the relation, part 2: NEEDBITS(16) against the model, the
   twin of InflGzExlA3 / InflGzExlA9.iex_loopn for OS's loop (+0x968; a1 = a3 = next, a4 = bits):
   - osh / ose: the relation at the loop's head and on past it (+0x670);
   - ios_trip, ios_dryR, ios_loopn (frame 496 may be stale: TIME enters at +0x95c);
   - ios_pre: TIME's entry +0x95c to the head; ios_nb: from the arm (+0x668), bits > 15 at once, else the loop.
   zlib 1.4 (mmap-port           ): osh / ose's conjunct `getr R 22 = zw (Z.shiftr (S + 56) 3)` (1.3.1's x22) is now
   `getr R 7 = zw (S + 56)` (LFIXA's x7, as in InflGzHdA8's hdh / hde): at 1.4 (S + 56) >> 3 is frame 504, not a
   register; ios_nb loses its x22 premise. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.

Definition ios_Q : Z := (addr! (AddrA.f_inflate + 0x940)).

(** TIME's entry (+0x95c): to the loop's head with a1 = a3 = next, a4 = bits *)
Lemma ios_pre : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (x bits : Z),
  getr R 26 = zw x -> getr R 19 = zw bits -> 0 <= x < 2 ^ 64 -> 0 <= bits < 2 ^ 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ios_Q) M s6a_rom) (mkst R' (zw ios_H) M s6a_rom)
    /\ getr R' 11 = zw x /\ getr R' 13 = zw x /\ getr R' 14 = zw bits
    /\ (forall q, reg_in q [11; 13; 14]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R x bits H21 H19 Hx Hb. unfold ios_Q, ios_H.
  symexF s6a_segs iosH_C 10%nat (@nil bool) (@nil (option expr)) [(26, EVar 32%nat); (19, EVar 33%nat)]
    [(32%nat, 2^64); (33%nat, 2^64)]
    NoRegions [x; bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x940))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OSPRE" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OSPRE" T end; fail]|].
  split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (13%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.

Section OB.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** at the loop's head *)
  Definition osh (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r)
    /\ getr R 11 = zw (I0 + ir_next r) /\ getr R 13 = zw (I0 + ir_next r) /\ getr R 14 = zw (ir_bits r)
    /\ getr R 7 = zw (S + 56) /\ RGA v w /\ ir_bits r <= 15.

  (** on past the loop (+0x670) *)
  Definition ose (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r) /\ getr R 7 = zw (S + 56) /\ RGA v w
    /\ 16 <= ir_bits r.

  (** one byte from the head *)
  Lemma ios_trip : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    osh (mkW s c r) R -> ir_have r <> 0 -> shz s6a_segs M I0 NI ->
    cell s6a_segs M (I0 + ir_next r) 1 (arr_get (ic_input c) (ir_next r)) ->
    exists R',
      (ir_bits r <= 7 /\ mstepsF s6a_segs RNG (mkst R (zw ios_H) M s6a_rom) (mkst R' (zw ios_H) M s6a_rom)
       /\ osh (pull1 (mkW s c r)) R')
      \/ (8 <= ir_bits r /\ mstepsF s6a_segs RNG (mkst R (zw ios_H) M s6a_rom) (mkst R' (zw ios_X) M s6a_rom)
          /\ ose (pull1 (mkW s c r)) R').
  Proof using C FP.
    intros s c r R M HT H0 Zi Cb.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G11 & G13 & G14 & G1 & RG & Hb15).
    cbn [w_r] in G21, G24, G26, G19, G30, G11, G13, G14, Hb15.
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
    - destruct (ios_step_h M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G13 G14 G21 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs B7)
        as (R' & MS & R'_26 & R'_19 & R'_14 & R'_24 & R'_21 & R'_11 & R'_13 & FR).
      exists R'. left. split; [exact B7|]. split; [exact MS|].
      unfold osh. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_21, Enext; f_equal; lia|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [rewrite R'_11, Enext; f_equal; lia|].
      split; [rewrite R'_13, Enext; f_equal; lia|].
      split; [rewrite R'_14, Ebits; reflexivity|].
      split; [iaA_keepr; exact G1|].
      split; [exact RG1 | rewrite Ebits; lia].
    - destruct (ios_step_e M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G13 G14 G21 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs ltac:(lia))
        as (R' & MS & R'_26 & R'_19 & R'_14 & R'_24 & R'_21 & R'_11 & R'_13 & FR).
      exists R'. right. split; [lia|]. split; [exact MS|].
      unfold ose. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_21, Enext; f_equal; lia|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [iaA_keepr; exact G1|].
      split; [exact RG1 | rewrite Ebits; lia].
  Qed.

  (** have = 0 at the head: to inf_leave *)
  Lemma ios_dryR : forall (w0 : iw) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                          (M : word -> option byte),
    osh (mkW s c r) R -> ir_have r = 0 -> LMEMA v w0 M -> ir_ret (w_r w0) = ir_ret r ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ LREGA_leave v (mkW s c r) R'.
  Proof using C FP.
    intros w0 s c r R M HT H0 HM Ert.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G11 & G13 & G14 & G1 & RG & Hb15).
    cbn [w_r] in G21, G24, G26, G19, G30, G11, G13, G14, Hb15.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (G24' : getr R 27 = zw 0) by (rewrite G24, H0; reflexivity).
    destruct (ios_dry RNG M R G24') as (R1 & MS1 & FR1).
    pose proof (la_retc _ _ _ HM) as C296. rewrite Ert in C296.
    pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368.
    pose proof (la_sh _ _ _ HM) as (_ & Zz & _).
    destruct (ios_leave M R1 FA ZP (ir_ret r mod 2 ^ 64) ltac:(rewrite FR1; exact F9) ltac:(rewrite FR1; exact F25)
                HFA HZ HZa Hrt AmZ Zz C296' C368 RNG FpF FpZs (I0 + ir_next r)
                ltac:(rewrite FR1; exact G13) ltac:(lia))
      as (R2 & MS2 & R2_21 & R2_27 & FR2).
    exists R2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
    split; [rewrite ?FR2 by reflexivity; rewrite ?FR1; repeat split; assumption|].
    split; [split; [exact R2_21|]; split; [rewrite FR2 by reflexivity; rewrite FR1; exact G24|];
            split; [rewrite FR2 by reflexivity; rewrite FR1; exact G26|];
            split; [rewrite FR2 by reflexivity; rewrite FR1; exact G19 | rewrite FR2 by reflexivity; rewrite FR1; exact G30]|].
    rewrite R2_27. apply zw_neg_mod.
  Qed.

  (** NEEDBITS(16) from the head, frame 496 maybe stale *)
  Lemma ios_loopn : forall (s : inflate_state) (c : icall) (r : iregs) (n0 : Z) (R : bvmap 5 word)
                           (M : word -> option byte),
    LMEMA v (mkW s c (irset_next r n0)) M -> osh (mkW s c r) R ->
    exists R' r1,
      ((NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw ios_H) M s6a_rom) (mkst R' (zw ios_X) M s6a_rom)
        /\ ose (mkW s c r1) R')
       \/ (NEEDBITS 16 (mkW s c r) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw ios_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v (mkW s c r1) R'))
      /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_in r1 = ir_in r
      /\ ir_left r1 = ir_left r.
  Proof using C FP.
    intros s c r n0 R M HM HT1.
    pose proof HT1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG & Hb15). cbn [w_r] in Hb15.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (la_sh _ _ _ HM) as (_ & _ & Zi & _).
    destruct (Z.eq_dec (ir_have r) 0) as [H0|H0].
    { destruct (ios_dryR (mkW s c (irset_next r n0)) s c r R M HT1 H0 HM eq_refl) as (R2 & MS2 & LR2).
      exists R2, r. split; [right|].
      - split; [exact (nb_leave 7 16 (mkW s c r) ltac:(cbn [w_r]; lia) H0)|]. split; [exact MS2 | exact LR2].
      - repeat split; reflexivity. }
    pose proof (lmemA_in_at v _ M (ir_next r) HM ltac:(lia)) as Cb0. cbn [w_c] in Cb0.
    destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
      as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
    cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
    set (r1 := w_r (pull1 (mkW s c r))) in *.
    assert (Ep : pull1 (mkW s c r) = mkW s c r1) by reflexivity.
    destruct (ios_trip s c r R M HT1 H0 (Zi ltac:(lia)) Cb0) as (R2 & [(B7 & MS2 & HT2) | (B8 & MS2 & HE2)]).
    2: {
      exists R2, r1. split; [left|].
      - split; [rewrite <- Ep; apply (nb_pull 7 16 (mkW s c r)); cbn [w_r]; [lia | exact H0 | fold r1; lia]|].
        split; [exact MS2 | rewrite <- Ep; exact HE2].
      - repeat split; reflexivity. }
    rewrite Ep in HT2.
    destruct (Z.eq_dec (ir_have r1) 0) as [H1|H1].
    { destruct (ios_dryR (mkW s c (irset_next r n0)) s c r1 R2 M HT2 H1 HM eq_refl) as (R3 & MS3 & LR3).
      exists R3, r1. split; [right|].
      - split; [unfold NEEDBITS; rewrite (needbits_k_pull 7 16 (mkW s c r) ltac:(cbn [w_r]; lia) H0), Ep;
                exact (nb_leave 6 16 (mkW s c r1) ltac:(cbn [w_r]; lia) H1)|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact LR3].
      - repeat split; reflexivity. }
    pose proof (lmemA_in_at v _ M (ir_next r + 1) HM ltac:(lia)) as Cb1. cbn [w_c] in Cb1.
    assert (Cb1' : cell s6a_segs M (I0 + ir_next r1) 1 (arr_get (ic_input c) (ir_next r1)))
      by (rewrite Enext; exact Cb1).
    destruct (ios_trip s c r1 R2 M HT2 H1 (Zi ltac:(lia)) Cb1') as (R3 & [(B7' & _ & _) | (B8' & MS3 & HE3)]).
    { exfalso. rewrite Ebits in B7'. lia. }
    set (r2 := w_r (pull1 (mkW s c r1))) in *.
    assert (Ep2 : pull1 (mkW s c r1) = mkW s c r2) by reflexivity.
    exists R3, r2. split; [left|].
    - split; [unfold NEEDBITS; rewrite (needbits_k_pull 7 16 (mkW s c r) ltac:(cbn [w_r]; lia) H0), Ep, <- Ep2;
              apply (nb_pull 6 16 (mkW s c r1)); cbn [w_r]; [lia | exact H1 | unfold r2; cbn [pull1 w_r wset_r ir_bits];
              rewrite wrap32_id; lia]|].
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | rewrite <- Ep2; exact HE3].
    - unfold r2, r1. cbn [pull1 w_r wset_r ir_put ir_out ir_ret ir_in ir_left]. repeat split; reflexivity.
  Qed.

  (** NEEDBITS(16) from OS's arm *)
  Lemma ios_nb : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    LMEMA v (mkW s c r) M -> LFIXA v R -> LVARSA v (mkW s c r) R -> RGA v (mkW s c r) ->
    exists R' r1,
      ((NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw ios_A) M s6a_rom) (mkst R' (zw ios_X) M s6a_rom)
        /\ ose (mkW s c r1) R')
       \/ (NEEDBITS 16 (mkW s c r) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw ios_A) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v (mkW s c r1) R'))
      /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_in r1 = ir_in r
      /\ ir_left r1 = ir_left r.
  Proof using C FP.
    intros s c r R M HM HF HV RG.
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    destruct (Z_le_gt_dec 16 (ir_bits r)) as [B16|B15].
    { destruct (ios_skip RNG M R (ir_bits r) V19 ltac:(lia)) as (R1 & MS1 & FR1).
      exists R1, r. split; [left|].
      - split; [exact (needbits_k_done 8 16 (mkW s c r) B16)|]. split; [exact MS1|].
        unfold ose. cbv zeta. cbn [w_r].
        split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
        split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
        split; [iaA_keepr; exact F31|]. split; [exact RG | exact B16].
      - repeat split; reflexivity. }
    destruct (ios_head RNG M R (ir_bits r) (I0 + ir_next r) V19 V21 ltac:(lia) ltac:(lia))
      as (R1 & MS1 & R1_11 & R1_13 & R1_14 & FR1).
    assert (HT1 : osh (mkW s c r) R1).
    { unfold osh. cbv zeta. cbn [w_r].
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
      split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
      split; [exact R1_11|]. split; [exact R1_13|]. split; [exact R1_14|].
      split; [iaA_keepr; exact F31|].
      split; [exact RG | lia]. }
    pose proof (lmemA_rset v (mkW s c r) (irset_next r (ir_next r)) M HM eq_refl eq_refl eq_refl eq_refl) as HM0.
    cbn [wset_r] in HM0.
    destruct (ios_loopn s c r (ir_next r) R1 M HM0 HT1)
      as (R2 & r1 & [(HN & MS2 & HE2) | (HN & MS2 & LR)] & Ep & Eo & Er & Ei & El).
    - exists R2, r1. split; [left | repeat split; assumption].
      split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact HE2].
    - exists R2, r1. split; [right | repeat split; assumption].
      split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact LR].
  Qed.
End OB.
End FXG.
