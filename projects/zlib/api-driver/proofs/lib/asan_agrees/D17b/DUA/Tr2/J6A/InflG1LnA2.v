(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                  , after build a3d: NPw unfolded, whatever w's name (a3d) (1) *)
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 1 RGA_of_pinvc applications at the lead's three arguments; 2 theorem(s) renamed _N with the lead's statements given back: arm_LENGTH_simA, arm_LENGTH_simAT *)
(*                    driver (unpadded) world, second mechanical pass: 3 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (1) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1LnA2.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): LENGTH, part 2: the arm, on r12's loop_postA (LENGTH falls into
   DONE, which leaves with ret := Z_STREAM_END and frame 296 untouched).
   - the model: len_nd (wrap = 0 or flags = 0), len_ok / len_bad (after NEEDBITS(32)), len_leave;
   - done_core: DONE's code (+0x4ad8) from any state with frame 496 possibly stale (InflG1BdA1.idn_lv);
   - lsh / lse: TIME's loop relation (InflGzTmA2) with LENGTH's registers (a1 = a4 = next, a5 = bits) and a2 = wrap;
   - iln_trip, iln_dryR, iln_loopn, iln_nb: NEEDBITS(32) from the arm, InflGzTmA2.gloop;
   - arm_LENGTH_simA_N : arm_stmtA LENGTH, and the T-form. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (*            11-15 AddrAStr not ported (                 ); d_inflate__str_18 = AddrA.d_inflate____str__18 by content (                               string and all dz bytes equal) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR11a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1TdA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1BdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1LnA1.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
(*           (writer): #[local] (                   class A: new ports #[local] from the start) *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*                      (writer,              hand-over;      speed, proof only): [dlia] = lia first WITHOUT the context's
   disjunctions, iffs and (non-negation) implications, plain lia the fallback (         's      method): every goal lia
   proved is still proved *)
Local Ltac clear_disj :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : ?A -> ?B |- _ =>
             lazymatch B with False => fail | _ => idtac end;
             lazymatch type of A with Prop => idtac | _ => fail end;
             lazymatch type of B with Prop => idtac | _ => fail end;
             clear H
         end.
Local Ltac dlia := first [ solve [ clear_disj; lia ] | lia ].

(** the model *)
Lemma len_nd : forall s c r, (is_wrap s = 0 \/ is_flags s = 0) ->
  arm_LENGTH (mkW s c r) = ALeave (mkW (iset_mode s DONE) c (irset_ret r Z_STREAM_END)).
Proof.
  intros s c r H.
  assert (E : (negb (is_wrap s =? 0) && negb (is_flags s =? 0))%bool = false)
    by (destruct H as [H|H]; rewrite H; [reflexivity | destruct (is_wrap s =? 0); reflexivity]).
  cbv beta iota zeta delta [arm_LENGTH abind gs aret]. cbn [w_s]. rewrite E. reflexivity.
Qed.

Lemma len_leave : forall s c r w1, is_wrap s <> 0 -> is_flags s <> 0 -> NEEDBITS 32 (mkW s c r) = ALeave w1 ->
  arm_LENGTH (mkW s c r) = ALeave w1.
Proof.
  intros s c r w1 Hw Hf HN.
  assert (E : (negb (is_wrap s =? 0) && negb (is_flags s =? 0))%bool = true)
    by (rewrite (proj2 (Z.eqb_neq _ _) Hw), (proj2 (Z.eqb_neq _ _) Hf); reflexivity).
  cbv beta iota zeta delta [arm_LENGTH abind gs aret]. cbn [w_s]. rewrite E. rewrite HN. reflexivity.
Qed.

Lemma len_ok : forall s c r r1, is_wrap s <> 0 -> is_flags s <> 0 ->
  NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
  (Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_total s) 4294967295) ->
  arm_LENGTH (mkW s c r)
  = ALeave (mkW (iset_mode s DONE) c (irset_ret (irset_bits (irset_hold r1 0) 0) Z_STREAM_END)).
Proof.
  intros s c r r1 Hw Hf HN Hc.
  assert (E : (negb (is_wrap s =? 0) && negb (is_flags s =? 0))%bool = true)
    by (rewrite (proj2 (Z.eqb_neq _ _) Hw), (proj2 (Z.eqb_neq _ _) Hf); reflexivity).
  assert (E2 : (negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_hold r1 =? Z.land (is_total s) 4294967295))%bool = false)
    by (destruct Hc as [H|H]; [rewrite H; reflexivity
                               | rewrite H, Z.eqb_refl; destruct (Z.land (is_wrap s) 4 =? 0); reflexivity]).
  cbv beta iota zeta delta [arm_LENGTH abind gs aret]. cbn [w_s]. rewrite E. rewrite HN.
  cbv beta iota zeta delta [HOLD gr abind gs aret]. cbn [w_s w_r]. rewrite E2. reflexivity.
Qed.

Lemma len_bad : forall s c r r1, is_wrap s <> 0 -> is_flags s <> 0 ->
  NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
  Z.land (is_wrap s) 4 <> 0 -> ir_hold r1 <> Z.land (is_total s) 4294967295 ->
  arm_LENGTH (mkW s c r) = ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_length_check) r1).
Proof.
  intros s c r r1 Hw Hf HN H4 Hne.
  assert (E : (negb (is_wrap s =? 0) && negb (is_flags s =? 0))%bool = true)
    by (rewrite (proj2 (Z.eqb_neq _ _) Hw), (proj2 (Z.eqb_neq _ _) Hf); reflexivity).
  assert (E2 : (negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_hold r1 =? Z.land (is_total s) 4294967295))%bool = true)
    by (rewrite (proj2 (Z.eqb_neq _ _) H4), (proj2 (Z.eqb_neq _ _) Hne); reflexivity).
  cbv beta iota zeta delta [arm_LENGTH abind gs aret]. cbn [w_s]. rewrite E. rewrite HN.
  cbv beta iota zeta delta [HOLD gr abind gs aret]. cbn [w_s w_r]. rewrite E2. reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma disp_LENGTH : forall flush w, is_mode (w_s w) = LENGTH -> dispatch ivar_16 flush w = arm_LENGTH w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.
Lemma iln_A_eq : pca_arm LENGTH = iln_A. Proof. reflexivity. Qed.

Local Ltac mfw :=
  first [ apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]
        | apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; left; lia]
        | apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; right; lia] ].

Section P5.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** DONE's code from any state: ret := Z_STREAM_END in s11, inf_leave *)
  Lemma done_core : forall (w0 : iw) (M0 : word -> option byte) s c r n0 R M,
    LMEMA v (mkW s c (irset_next r n0)) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    same_blocksA (w_s w0) s -> MFRAMEA v (ir_put (w_r w0)) (ir_put r) M0 M -> ir_put r = ir_put (w_r w0) ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw idn_A) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (ALeave (mkW s c (irset_ret r Z_STREAM_END))) R' M' pc'.
  Proof using C FP.
    intros w0 M0 s c r n0 R M HM HX HF HV SB0 MF0 Ep0.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368. unfold SHB in C368.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
    destruct (idn_lv M R _ _ RNG F9 F25 HFA HZ HZa AmZ Zz C368 FpF FpZs) as (R1 & MS1 & G27 & FR1).
    exists R1, M, pca_leave. split; [exact MS1|].
    cbn [arm_postA]. split; [reflexivity|].
    split; [| cbn [w_r ir_put irset_ret]; rewrite Ep0 in MF0; rewrite Ep0; exact MF0].
    unfold loop_postA.
    split; [unfold LMEMANS; exists n0, (ir_ret r); cbn [wset_r w_r]; destruct r; exact HM|].
    split; [exact (LXA_ret v s c r Z_STREAM_END HX ltac:(unfold Z_STREAM_END; lia))|].
    split; [exact SB0|].
    unfold LREGA_leave.
    split; [apply LFIXLA_of; unfold LFIXA; iaA_keepr; repeat split; assumption|].
    split; [unfold LVARSA; cbv zeta; cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_ret]; iaA_keepr;
            repeat split; assumption|].
    cbn [w_r ir_ret irset_ret]. exact G27.
  Qed.

  (** LENGTH's loop relation at its head (+0x24d0) and past it (+0x2528), with a2 = wrap *)
  Definition lsh (wrap : Z) (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r)
    /\ getr R 11 = zw (I0 + ir_next r) /\ getr R 14 = zw (I0 + ir_next r) /\ getr R 15 = zw (ir_bits r)
    /\ getr R 12 = zw wrap /\ RGA v w /\ ir_bits r <= 31.
  Definition lse (wrap : Z) (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIXA v R /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 29 = zw (ir_left r) /\ getr R 12 = zw wrap /\ RGA v w
    /\ 32 <= ir_bits r.

  Lemma iln_trip : forall (wrap : Z) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                          (M : word -> option byte),
    lsh wrap (mkW s c r) R -> ir_have r <> 0 -> shz s6a_segs M I0 NI ->
    cell s6a_segs M (I0 + ir_next r) 1 (arr_get (ic_input c) (ir_next r)) ->
    exists R',
      (ir_bits r <= 23 /\ mstepsF s6a_segs RNG (mkst R (zw iln_H) M s6a_rom) (mkst R' (zw iln_H) M s6a_rom)
       /\ lsh wrap (pull1 (mkW s c r)) R')
      \/ (24 <= ir_bits r /\ mstepsF s6a_segs RNG (mkst R (zw iln_H) M s6a_rom) (mkst R' (zw iln_X) M s6a_rom)
          /\ lse wrap (pull1 (mkW s c r)) R').
  Proof using C FP.
    intros wrap s c r R M HT H0 Zi Cb.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G11 & G14 & G15 & G12 & RG & Hb31).
    cbn [w_r] in G21, G24, G26, G19, G30, G11, G14, G15, Hb31.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
      as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
    cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
    pose proof (ia_fpI4 v RNG FP C ltac:(lia)) as FpI. pose proof (ia_fpIs4 v RNG FP C ltac:(lia)) as FpIs.
    destruct (Z_le_gt_dec (ir_bits r) 23) as [B23|B24].
    - destruct (iln_step_h M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G14 G15 G21 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs B23)
        as (R' & MS & R'_26 & R'_19 & R'_15 & R'_24 & R'_21 & R'_11 & R'_14 & FR).
      exists R'. left. split; [exact B23|]. split; [exact MS|].
      unfold lsh. cbv zeta.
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
      split; [exact RG1 | rewrite Ebits; lia].
    - destruct (iln_step_e M R (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (arr_get (ic_input c) (ir_next r))
                  I0 NI G11 G14 G15 G21 G19 G24 F25 G26 Rhold ltac:(lia) ltac:(lia) Hbyte ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia) Zi Cb RNG FpI FpIs ltac:(lia))
        as (R' & MS & R'_26 & R'_19 & R'_15 & R'_24 & R'_21 & R'_11 & R'_14 & FR).
      exists R'. right. split; [lia|]. split; [exact MS|].
      unfold lse. cbv zeta.
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [rewrite R'_21, Enext; f_equal; lia|].
      split; [rewrite R'_24, Ehave; reflexivity|].
      split; [rewrite R'_26, Ehold; reflexivity|].
      split; [rewrite R'_19, Ebits; reflexivity|].
      split; [iaA_keepr; exact G30|].
      split; [iaA_keepr; exact G12|].
      split; [exact RG1 | rewrite Ebits; lia].
  Qed.

  Lemma iln_dryR : forall (wrap : Z) (w0 : iw) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                          (M : word -> option byte),
    lsh wrap (mkW s c r) R -> ir_have r = 0 -> LMEMA v w0 M -> ir_ret (w_r w0) = ir_ret r ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iln_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ LREGA_leave v (mkW s c r) R'.
  Proof using C FP.
    intros wrap w0 s c r R M HT H0 HM Ert.
    destruct HT as (HF & G21 & G24 & G26 & G19 & G30 & G11 & G14 & G15 & G12 & RG & Hb31).
    cbn [w_r] in G21, G24, G26, G19, G30, G11, G14, G15, Hb31.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof RG as (Rn & Rh & Rnh & _). cbn [w_r] in Rn, Rh, Rnh.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (G24' : getr R 27 = zw 0) by (rewrite G24, H0; reflexivity).
    pose proof (la_retc _ _ _ HM) as C296. rewrite Ert in C296.
    pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
    rewrite ShadowSym.shadow_of_div in C368.
    pose proof (la_sh _ _ _ HM) as (_ & Zz & _).
    destruct (iln_dry RNG M R FA ZP (I0 + ir_next r) (ir_ret r mod 2 ^ 64) G24' G14 F9 F25 ltac:(lia)
                HFA HZ HZa Hrt AmZ Zz C296' C368 FpF FpZs)
      as (R2 & MS2 & R2_21 & R2_27 & FR2).
    exists R2. split; [exact MS2|].
    cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
    split; [iaA_keepr; repeat split; assumption|].
    split; [split; [exact R2_21|]; iaA_keepr; repeat split; assumption|].
    rewrite R2_27. apply zw_neg_mod.
  Qed.

  Lemma iln_loopn : forall (wrap : Z) (s : inflate_state) (c : icall) (r : iregs) (n0 : Z) (R : bvmap 5 word)
                           (M : word -> option byte),
    LMEMA v (mkW s c (irset_next r n0)) M -> lsh wrap (mkW s c r) R ->
    exists R' r1,
      ((NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw iln_H) M s6a_rom) (mkst R' (zw iln_X) M s6a_rom)
        /\ lse wrap (mkW s c r1) R')
       \/ (NEEDBITS 32 (mkW s c r) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw iln_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v (mkW s c r1) R'))
      /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_in r1 = ir_in r
      /\ ir_left r1 = ir_left r.
  Proof using C FP.
    intros wrap s c r n0 R M HM HT1.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HT1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG0 & Hb31). cbn [w_r] in Hb31.
    pose proof RG0 as (_ & _ & _ & Rb0 & _). cbn [w_r] in Rb0.
    pose proof (la_sh _ _ _ HM) as (_ & _ & Zi & _).
    set (P := fun (w : iw) (Rx : bvmap 5 word) =>
                w_s w = s /\ w_c w = c /\ ir_ret (w_r w) = ir_ret r /\ lsh wrap w Rx).
    assert (HP0 : P (mkW s c r) R) by (unfold P; cbn [w_s w_c w_r]; split; [reflexivity|]; split; [reflexivity|];
                                       split; [reflexivity | exact HT1]).
    destruct (gloop v RNG 32 iln_H iln_X M P (lse wrap)
                ltac:(intros w Rx (_ & _ & _ & HT); pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B);
                      cbv zeta in B; lia)
                ltac:(intros [s' c' r'] Rx (_ & _ & _ & HT) Hh;
                      pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG & B); cbv zeta in B; cbn [w_r] in B, Hh;
                      pose proof RG as (_ & Rh & _ & Rb & _); cbn [w_r] in Rh, Rb;
                      destruct (RGA_pull1 v C (mkW s' c' r') RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
                        as (_ & _ & Eb & _); cbn [w_r] in Eb |- *; exact Eb)
                ltac:(intros [s' c' r'] Rx (Es & Ec & Er & HT) Hh; cbn [w_s w_c w_r] in Es, Ec, Er, Hh; subst s' c';
                      pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RG & B); cbv zeta in B; cbn [w_r] in B;
                      pose proof RG as (Rn & Rh & Rnh & _); cbn [w_r] in Rn, Rh, Rnh;
                      pose proof (lmemA_in_at v _ M (ir_next r') HM ltac:(lia)) as Cb; cbn [w_c] in Cb;
                      destruct (RGA_pull1 v C (mkW s c r') RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
                        as (_ & _ & Eb & _); cbn [w_r] in Eb;
                      destruct (iln_trip wrap s c r' Rx M HT Hh (Zi ltac:(lia)) Cb) as (R' & [(B7 & MS & HT') | (B8 & MS & HE')]);
                      exists R'; [left | right]; (split; [cbn [w_r]; rewrite Eb; lia|]); (split; [exact MS|]);
                      [unfold P; cbn [pull1 w_s w_c w_r wset_r ir_ret]; split; [reflexivity|]; split; [reflexivity|];
                       split; [exact Er | exact HT'] | exact HE'])
                ltac:(intros [s' c' r'] Rx (Es & Ec & Er & HT) Hh; cbn [w_s w_c w_r] in Es, Ec, Er, Hh; subst s' c';
                      exact (iln_dryR wrap (mkW s c (irset_next r n0)) s c r' Rx M HT Hh HM
                               ltac:(cbn [w_r ir_ret irset_next]; symmetry; exact Er)))
                8%nat (mkW s c r) R HP0 ltac:(cbn [w_r]; pose proof RG0 as (_ & _ & _ & Rb & _); cbn [w_r] in Rb; lia))
      as (R' & [s1 c1 r1] & RES & Es & Ec & Ep & Eo & Er & Ei & El).
    cbn [w_s w_c w_r] in Es, Ec, Ep, Eo, Er, Ei, El. subst s1 c1.
    exists R', r1. split; [| repeat split; assumption].
    unfold NEEDBITS. exact RES.
  Qed.

  (** NEEDBITS(32) from LENGTH's arm, wrap <> 0 and flags <> 0 *)
  Lemma iln_nb : forall (s : inflate_state) (c : icall) (r : iregs) (n0 : Z) (R : bvmap 5 word)
                        (M : word -> option byte) (fu : Z),
    LMEMA v (mkW s c (irset_next r n0)) M -> LFIXA v R -> LVARSA v (mkW s c r) R -> RGA v (mkW s c r) ->
    0 <= is_wrap s < 8 -> is_wrap s <> 0 -> 0 <= fu < 2 ^ 32 -> szwrap 32 fu mod 2 ^ 64 <> 0 ->
    cell s6a_segs M (S + 28) 4 fu ->
    exists R' r1,
      ((NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw iln_A) M s6a_rom) (mkst R' (zw iln_X) M s6a_rom)
        /\ lse (is_wrap s) (mkW s c r1) R')
       \/ (NEEDBITS 32 (mkW s c r) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw iln_A) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v (mkW s c r1) R'))
      /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_in r1 = ir_in r
      /\ ir_left r1 = ir_left r.
  Proof using C FP.
    intros s c r n0 R M fu HM HF HV RG Hw8 Hw0 Hfu Hsz C24.
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as C16.
    cbn [is_wrap iset_head w_s] in C16.
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    destruct (Z_le_gt_dec 32 (ir_bits r)) as [B32|B31].
    { destruct (iln_skip M R FA S (is_wrap s) fu (I0 + ir_next r) (ir_bits r) RNG F9 F25 F29 F22' F7 V21 V19 HFA HFAa
                  HS HSa Hw8 Hfu ltac:(lia) ltac:(lia) DS AmS AmF Zs C400 C16 C24 C488
                  ltac:(intros y Hy; apply MS; lia) FpF FpS FpSs Hw0 Hsz B32) as (R1 & MS1 & R1_12 & FR1).
      exists R1, r. split; [left|].
      - split; [exact (needbits_k_done 8 32 (mkW s c r) B32)|]. split; [exact MS1|].
        unfold lse. cbv zeta. cbn [w_r].
        split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
        split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
        split; [exact R1_12|]. split; [exact RG | exact B32].
      - repeat split; reflexivity. }
    destruct (iln_head M R FA S (is_wrap s) fu (I0 + ir_next r) (ir_bits r) RNG F9 F25 F29 F22' F7 V21 V19 HFA HFAa
                HS HSa Hw8 Hfu ltac:(lia) ltac:(lia) DS AmS AmF Zs C400 C16 C24 C488
                ltac:(intros y Hy; apply MS; lia) FpF FpS FpSs Hw0 Hsz ltac:(lia))
      as (R1 & MS1 & R1_12 & R1_11 & R1_14 & R1_15 & FR1).
    assert (HT1 : lsh (is_wrap s) (mkW s c r) R1).
    { unfold lsh. cbv zeta. cbn [w_r].
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
      split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
      split; [exact R1_11|]. split; [exact R1_14|]. split; [exact R1_15|]. split; [exact R1_12|].
      split; [exact RG | lia]. }
    destruct (iln_loopn (is_wrap s) s c r n0 R1 M HM HT1)
      as (R2 & r1 & [(HN & MS2 & HE2) | (HN & MS2 & LR)] & Ep & Eo & Er & Ei & El).
    - exists R2, r1. split; [left | repeat split; assumption].
      split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact HE2].
    - exists R2, r1. split; [right | repeat split; assumption].
      split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact LR].
  Qed.
End P5.

Section P6.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.

  (** LENGTH's code from +0x2478 (CHECK falls in there): any entry (w0, M0), frame 496 possibly stale *)
  Lemma length_core : forall (w0 : iw) (M0 : word -> option byte) s c r n0 R M,
    LMEMA v (mkW s c (irset_next r n0)) M -> LXA v (mkW s c r) -> RGA v (mkW s c r) -> is_mode s = LENGTH ->
    LFIXA v R -> LVARSA v (mkW s c r) R ->
    same_blocksA (w_s w0) s -> MFRAMEA v (ir_put (w_r w0)) (ir_put r) M0 M -> ir_put r = ir_put (w_r w0) ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw iln_A) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (arm_LENGTH (mkW s c r)) R' M' pc'.
  Proof using C FP.
  intros w0 M0 s c r n0 R M HM HX RG Hm HF HV SB0 MF0 Ep0.
  pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
  cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
  pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
  pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                              & HI0 & I47 & HNI & AmI).
  pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
  pose proof F22 as F22'. rewrite ShadowSym.shadow_of_div in F22'. unfold SHB in F22'.
  pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
  pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
  pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
  pose proof HX as (Xw & _ & _ & Xf & _ & Xret & Xmsg & _). cbn [w_s w_c w_r] in Xw, Xf, Xret, Xmsg.
  assert (Hw8 : 0 <= is_wrap s < 8) by (destruct Xw as [[[A|A]|(A & _)]|[A|[A|[A|A]]]]; lia).
  assert (Hf32 : - 2 ^ 31 <= is_flags s < 2 ^ 31) by (destruct Xf as [A|[(A & _)|[(A & _)|(_ & A)]]]; lia).
  clear Xw Xf.   (* their disjunctions make every later lia split cases *)
  assert (Hput : 0 <= ir_put r <= ca_NO v) by lia.
  pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
  pose proof (la_sc _ _ _ HM) as Msc.
  pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ (ca_S v) _ _ Msc) as C16. cbn [is_wrap iset_head w_s] in C16.
  pose proof (isl_flags s6a_segs IA_LENFIX IA_DISTFIX _ (ca_S v) _ _ Msc) as C24f. cbn [is_flags iset_head w_s] in C24f.
  assert (C24 : cell s6a_segs M (ca_S v + 28) 4 (is_flags s mod 2 ^ 32))
    by (eapply cell_mod; [exact C24f | cbn; rewrite Z.mod_mod by lia; reflexivity]).
  pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
  pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
  pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
  assert (HXd : forall c' r', ir_in r' = ir_in r -> - 2 ^ 31 <= ir_ret r' < 2 ^ 31 -> -1 <= ic_msg c' <= 27 ->
                 LXA v (mkW (iset_mode s DONE) c' r')).
  { intros c' r' Ei Er Em.
    apply (LXA_chg v s c r _ c' r' HX ltac:(rewrite Hm; unfold LENGTH, HEAD; lia)
             ltac:(rewrite Hm; unfold LENGTH, BAD; lia));
      cbn [iset_mode is_wrap is_wbits is_flags is_havedict is_mode is_back]; try reflexivity; try assumption.
    - unfold live_modeA, DONE, SYNC. lia.
    - unfold bk_okA, DONE, LENEXT, DIST. split; intros E; discriminate E.
    - unfold DONE, FLAGS. discriminate. }
  destruct (Z.eq_dec (is_wrap s) 0) as [W0|W0].
  { (* wrap = 0 *)
    rewrite (len_nd s c r (or_introl W0)).
    destruct (iln_nw M R (fa_ofA (ca_sp v)) (ca_S v) (is_wrap s) (is_flags s mod 2 ^ 32) (ca_I0 v + ir_next r)
                (ir_bits r) RNG F9 F25 F29 F22' F7 V21 V19 HFA HFAa HS HSa Hw8 ltac:(apply Z.mod_pos_bound; lia)
                ltac:(lia) ltac:(lia) DS AmS AmF Zs C400 C16 C24 C488 ltac:(intros y Hy; apply MS; lia) FpF FpS FpSs W0)
      as (R1 & MS1 & FR1).
    pose proof (lmemA_upd_mode v (mkW s c (irset_next r n0)) M DONE C HM Hput) as K1. cbn [wset_s w_s] in K1.
    destruct (done_core v C RNG FP w0 M0 (iset_mode s DONE) c r n0 R1 _
                K1 (HXd c r eq_refl Xret Xmsg)
                ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                ltac:(unfold LVARSA; cbv zeta; cbn [w_r]; iaA_keepr; repeat split; assumption)
                ltac:(eapply sbA_trans; [exact SB0|]; unfold same_blocksA;
                      cbn [iset_mode is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                ltac:(eapply MFRAMEA_trans; [exact MF0|]; cbn [w_r]; mfw) Ep0)
      as (R2 & M2 & pc2 & MS2 & POST).
    exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST]. }
  destruct (Z.eq_dec (is_flags s) 0) as [F0|F0].
  { (* flags = 0 *)
    rewrite (len_nd s c r (or_intror F0)).
    destruct (iln_nf M R (fa_ofA (ca_sp v)) (ca_S v) (is_wrap s) (is_flags s mod 2 ^ 32) (ca_I0 v + ir_next r)
                (ir_bits r) RNG F9 F25 F29 F22' F7 V21 V19 HFA HFAa HS HSa Hw8 ltac:(apply Z.mod_pos_bound; lia)
                ltac:(lia) ltac:(lia) DS AmS AmF Zs C400 C16 C24 C488 ltac:(intros y Hy; apply MS; lia) FpF FpS FpSs W0
                ltac:(rewrite F0; reflexivity))
      as (R1 & MS1 & FR1).
    pose proof (lmemA_upd_mode v (mkW s c (irset_next r n0)) M DONE C HM Hput) as K1. cbn [wset_s w_s] in K1.
    destruct (done_core v C RNG FP w0 M0 (iset_mode s DONE) c r n0 R1 _
                K1 (HXd c r eq_refl Xret Xmsg)
                ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                ltac:(unfold LVARSA; cbv zeta; cbn [w_r]; iaA_keepr; repeat split; assumption)
                ltac:(eapply sbA_trans; [exact SB0|]; unfold same_blocksA;
                      cbn [iset_mode is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                ltac:(eapply MFRAMEA_trans; [exact MF0|]; cbn [w_r]; mfw) Ep0)
      as (R2 & M2 & pc2 & MS2 & POST).
    exists R2, M2, pc2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST]. }
  (* wrap <> 0, flags <> 0: NEEDBITS(32) *)
  assert (Hsz : szwrap 32 (is_flags s mod 2 ^ 32) mod 2 ^ 64 <> 0).
  { rewrite szwrap_mod by lia. rewrite szwrap32_small by lia.
    destruct (Z_lt_le_dec (is_flags s) 0) as [Fn|Fp].
    - rewrite <- (Z.mod_unique (is_flags s) (2 ^ 64) (-1) (is_flags s + 2 ^ 64)) by lia. lia.
    - rewrite Z.mod_small by lia. exact F0. }
  destruct (iln_nb v C RNG FP s c r n0 R M (is_flags s mod 2 ^ 32) HM HF HV RG Hw8 W0
              ltac:(apply Z.mod_pos_bound; lia) Hsz C24)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  2:{ (* NEEDBITS's leave *)
    rewrite (len_leave s c r (mkW s c r1) W0 F0 HN).
    exists R1, M, pca_leave.
    split; [exact MS1|].
    cbn [arm_postA]. split; [reflexivity|].
    split; [| cbn [w_r]; rewrite Ep; exact MF0].
    unfold loop_postA.
    split; [unfold LMEMANS; exists n0, (ir_ret r1);
            pose proof (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0) M HM eq_refl Ep Eo Er) as HMr;
            cbn [wset_r w_r] in HMr |- *; destruct r1; exact HMr|].
    split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
    split; [exact SB0 | exact LR]. }
  destruct HH as (HF1 & G21 & G24 & G26 & G19 & G30 & G12 & RG1 & B32).
  cbn [w_r] in G21, G24, G26, G19, G30, B32.
  pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & Rlf1 & Rput1 & Rin1).
  cbn [w_s w_c w_r] in Rn1, Rh1, Rnh1, Rb1, Rhold1, Rlf1, Rput1, Rin1.
  pose proof HF1 as (E2 & E8 & E9 & E18 & E25 & E23 & E20 & E7 & E22 & E28 & E29 & E31 & E3 & E4 & E10).
  pose proof E22 as E22'. rewrite ShadowSym.shadow_of_div in E22'. unfold SHB in E22'.
  pose proof (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0) M HM eq_refl Ep Eo Er) as HM1.
  cbn [wset_r] in HM1.
  assert (Hput1 : 0 <= ir_put r1 <= ca_NO v) by lia.
  assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
    by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
  pose proof (isl_total s6a_segs IA_LENFIX IA_DISTFIX _ (ca_S v) _ _ Msc) as CT. cbn [is_total iset_head w_s] in CT.
  assert (CT4 : cell s6a_segs M (ca_S v + 48) 4 (is_total s)).
  { unfold cell in CT |- *. rewrite (rdn_firstn s6a_segs M 8 (zw (ca_S v + 48)) _ 4 CT) by lia.
    rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
  assert (C40 : cell s6a_segs M (ca_S v + 48) 4 (is_total s mod 2 ^ 32))
    by (eapply cell_mod; [exact CT4 | cbn; rewrite Z.mod_mod by lia; reflexivity]).
  assert (Etot : Z.land (is_total s) 4294967295 = is_total s mod 2 ^ 32)
    by (change 4294967295 with (Z.ones 32); apply Z.land_ones; lia).
  pose proof (ia_fs v _ _ 296 _ HM ltac:(unfold ia_fslots; ia_inl)) as C304.
  pose proof (ia_fs v _ _ 224 _ HM ltac:(unfold ia_fslots; ia_inl)) as C224.
  pose proof (la_map_f _ _ _ HM) as MF. unfold mapped in MF.
  pose proof (la_map_Z _ _ _ HM) as MZ. unfold mapped in MZ.
  assert (Ht32 : 0 <= is_total s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
  set (r2 := irset_bits (irset_hold r1 0) 0).
  assert (DONEK : forall R2,
             mstepsF s6a_segs RNG (mkst R1 (zw iln_X) M s6a_rom)
               (mkst R2 (zw idn_A) (wbytes M (zw (ca_S v + 8)) (Z_to_le_bytes 4 16208)) s6a_rom) ->
             getr R2 20 = zw 0 -> getr R2 19 = zw 0 ->
             (forall q, reg_in q [11; 12; 19; 20]%bv = false -> getr R2 q = getr R1 q) ->
             exists R' M' pc',
               mstepsF s6a_segs RNG (mkst R (zw iln_A) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
               /\ arm_postA v w0 M0 (ALeave (mkW (iset_mode s DONE) c (irset_ret r2 Z_STREAM_END))) R' M' pc').
  { intros R2 MS2 E26 E19 FR2.
    pose proof (lmemA_upd_mode v (mkW s c (irset_next r1 n0)) M DONE C HM1 ltac:(cbn; lia)) as K1.
    cbn [wset_s w_s] in K1.
    pose proof (lmemA_rset v _ (irset_next r2 n0) _ K1 eq_refl eq_refl eq_refl eq_refl) as K2.
    cbn [wset_r] in K2.
    destruct (done_core v C RNG FP w0 M0 (iset_mode s DONE) c r2 n0 R2 _ K2
                (HXd c r2 ltac:(subst r2; cbn; exact Ei) ltac:(subst r2; cbn; rewrite Er; exact Xret) Xmsg)
                ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                ltac:(unfold LVARSA; cbv zeta; subst r2; cbn [w_r ir_next ir_have ir_hold ir_bits ir_left irset_bits
                                                                irset_hold];
                      rewrite E26, E19; iaA_keepr; repeat split; assumption)
                ltac:(eapply sbA_trans; [exact SB0|]; unfold same_blocksA;
                      cbn [iset_mode is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                ltac:(eapply MFRAMEA_trans; [exact MF0|]; subst r2; cbn [ir_put irset_bits irset_hold]; rewrite Ep;
                      mfw)
                ltac:(subst r2; cbn [ir_put irset_bits irset_hold]; rewrite Ep; exact Ep0))
      as (R3 & M3 & pc3 & MS3 & POST).
    exists R3, M3, pc3. split; [| exact POST].
    exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)). }
  destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W4|W4].
  { (* wrap & 4 = 0 *)
    rewrite (len_ok s c r r1 W0 F0 HN (or_introl W4)).
    destruct (iln_x0 M R1 (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (is_wrap s) (ir_hold r1) (is_total s mod 2 ^ 32)
                (ca_I0 v + ir_next r1) RNG E9 E25 G12 G26 G21 E22' E7 HFA HFAa HS HSa HZ HZa Hw8 Hh64 Ht32
                ltac:(lia) DS DZS DZF AmS AmZ AmF Zs Zz C304 C40 C224 C488
                ltac:(intros y Hy; apply MF; lia) ltac:(intros y Hy; apply MS; lia) ltac:(intros y Hy; apply MZ; lia)
                FpF FpS FpSs FpZ FpZs W4)
      as (R2 & MS2 & E26 & E19 & FR2).
    exact (DONEK R2 MS2 E26 E19 FR2). }
  destruct (Z.eq_dec (ir_hold r1) (Z.land (is_total s) 4294967295)) as [Ht|Ht].
  { (* the length matches *)
    rewrite (len_ok s c r r1 W0 F0 HN (or_intror Ht)).
    destruct (iln_xok M R1 (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (is_wrap s) (ir_hold r1) (is_total s mod 2 ^ 32)
                (ca_I0 v + ir_next r1) RNG E9 E25 G12 G26 G21 E22' E7 HFA HFAa HS HSa HZ HZa Hw8 Hh64 Ht32
                ltac:(dlia) DS DZS DZF AmS AmZ AmF Zs Zz C304 C40 C224 C488
                ltac:(intros y Hy; apply MF; dlia) ltac:(intros y Hy; apply MS; dlia) ltac:(intros y Hy; apply MZ; dlia)
                FpF FpS FpSs FpZ FpZs W4 ltac:(rewrite Ht; exact Etot))
      as (R2 & MS2 & E26 & E19 & FR2).
    exact (DONEK R2 MS2 E26 E19 FR2). }
  (* "incorrect length check" *)
  rewrite (len_bad s c r r1 W0 F0 HN W4 Ht).
  destruct (iln_xbad M R1 (fa_ofA (ca_sp v)) (ca_S v) (ca_ZP v) (is_wrap s) (ir_hold r1) (is_total s mod 2 ^ 32)
              (ca_I0 v + ir_next r1) RNG E9 E25 G12 G26 G21 E22' E7 HFA HFAa HS HSa HZ HZa Hw8 Hh64 Ht32
              ltac:(dlia) DS DZS DZF AmS AmZ AmF Zs Zz C304 C40 C224 C488
              ltac:(intros y Hy; apply MF; dlia) ltac:(intros y Hy; apply MS; dlia) ltac:(intros y Hy; apply MZ; dlia)
              FpF FpS FpSs FpZ FpZs W4 ltac:(rewrite <- Etot; exact Ht))
    as (R2 & MS2 & FR2).
  pose proof (lmemA_next v (mkW s c (irset_next r1 n0)) r1 M C HM1 eq_refl eq_refl eq_refl
                ltac:(cbn; lia)) as K1.
  unfold wset_r in K1. cbn [w_s w_c w_r] in K1.
  assert (OK : MsgA.msgA_ok MSG_incorrect_length_check AddrA.d_inflate____str__18)
    by (right; vm_compute; repeat (first [left; reflexivity | right])).
  pose proof (lmemA_msg v _ _ MSG_incorrect_length_check AddrA.d_inflate____str__18 C K1 ltac:(cbn; lia) OK) as K2.
  unfold wset_c in K2. cbn [w_s w_c w_r] in K2.
  pose proof (lmemA_upd_mode v _ _ BAD C K2 ltac:(cbn; lia)) as K3. unfold wset_s in K3. cbn [w_s w_c w_r] in K3.
  apply (disp_anyG v C RNG FP iln_A w0 _ M0 R M R2 _ (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) K3).
  - apply (LXA_hbad v s c r1 MSG_incorrect_length_check);
      [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) | unfold MSG_incorrect_length_check; lia].
  - unfold LFIXA; iaA_keepr; repeat split; assumption.
  - iaA_keepr; exact G24.
  - iaA_keepr; exact G26.
  - iaA_keepr; exact G19.
  - iaA_keepr; exact G30.
  - cbn [w_s is_mode iset_mode]. unfold HEAD, BAD, MEM.
    first [lia | match goal with |- ?G => idtac "GMD" G end; fail].
  - cbn [w_r]. first [lia | match goal with |- ?G => idtac "GPUT" G end; fail].
  - cbn [w_r]. first [lia | match goal with |- ?G => idtac "GNX" G end; fail].
  - eapply sbA_trans; [exact SB0|]. unfold same_blocksA. cbn [w_s iset_mode is_self_blk is_window_blk is_wbits].
    repeat split; reflexivity.
  - cbn [w_r]. rewrite Ep. exact Ep0.
  - eapply MFRAMEA_trans; [exact MF0|]. rewrite <- Ep0. do 2 (eapply MFRAMEA_trans; [| mfw]). mfw.
  Qed.
End P6.

Theorem arm_LENGTH_simA_N : InflArmN6a.arm_stmtAN LENGTH.
Proof.
  unfold InflArmN6a.arm_stmtAN. intros v RNG w R M NPw C FP Hm HE PI.
  pose proof NPw as N4. unfold InflArmN6a.NPA in N4.   (* HNE-2 A7 *)
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_LENGTH (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & H27 & H1) & C504).
  rewrite iln_A_eq.
  exact (length_core v C RNG FP (mkW s c r) M s c r (ir_next r) R M ltac:(destruct r; exact HM) HX
           (RGA_of_pinvc v _ PI) Hm HF HV (sbA_refl s) (mfA_refl v _ M) eq_refl).
Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem arm_LENGTH_simA : InflCtx6a.arm_stmtA LENGTH.
Proof. exact (InflArmN6a.arm_stmtA_of_N LENGTH arm_LENGTH_simA_N). Qed.


Theorem arm_LENGTH_simAT_N : InflArmN6a.arm_stmtATN LENGTH.   (* HNE-2 A7: the N-form *)
Proof. exact (InflArmN6a.arm_stmtATN_of_N LENGTH arm_LENGTH_simA_N). Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem arm_LENGTH_simAT : InflArmT6a.arm_stmtAT LENGTH.
Proof. exact (InflArmN6a.arm_stmtAT_of_N LENGTH arm_LENGTH_simAT_N). Qed.
End FXG.
