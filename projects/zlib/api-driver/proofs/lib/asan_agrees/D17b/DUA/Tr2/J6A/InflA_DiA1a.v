(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fifth pass: the input guard 4 < NI -> 0 < NI *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (4 next, 0 index) *)
(*                    driver (unpadded) world, third mechanical pass: 1 shadow ranges, 0 shadow_of, 1 cells4 *)
(*                    driver (unpadded) world, second mechanical pass: 4 range pairs, 0 lower bounds, 3 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_DiA1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): DIST over the walk relation, part 1, the
   twin of g-residue's InflA_LenS3a (Loop) and InflA_LenA1a for LEN: from DIST's arm (+0x3478; LENEXT's tail falls in
   here, so the memory is LMEMAN, frame 496 stale) through the distance code's first-level decode, against the
   model's DECODE1: either here's decode point idi_B with the registers of D1REG, or (the input ran out)
   inf_leave through LEN's first fix-up (InflA_LenS9a.iadry1) with loop_postA's SLeave. The loop is
   InflA_LenS3a.dec_loopA over InflA_Di1a's turns; the loop only reads memory. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateArms Inflate
  InflateInv InflateInvC InflateInvRun InflateInvTab InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflCtx6 InflArmLib6 InflNeed6 InflDec6 InflA_Dist3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflTab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflTab6b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Di1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module DF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflA_Dist3.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Abbreviation pull1 := InflNeed6.pull1.

(** ** DIST's first-level pull loop *)
Section Loop.
  Variables (M : word -> option byte) (RNG : footprint) (Rk : bvmap 5 word).
  Variables (FA S A n db I0 NI NO : Z) (s : inflate_state) (p : codeptr) (c : icall).
  Hypothesis K9 : getr Rk 9 = zw FA.
  Hypothesis K25 : getr Rk 21 = zw SHB.
  Hypothesis K6 : getr Rk 6 = zw (Z.ones db).
  Hypothesis K15 : getr Rk 15 = zw A.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hdb : 1 <= db <= 15.
  Hypothesis Hn : 2 ^ db <= n.
  Hypothesis HI0 : 0 < I0 /\ I0 + NI <= 2 ^ 47.
  Hypothesis HNI : 0 < NI < 2 ^ 31.
  Hypothesis HNO : 0 <= NO < 2 ^ 32.
  Hypothesis CI : CINV NI NO c.
  Hypothesis HNEED : forall i, 0 <= i < 2 ^ db -> code_bits (code_at s p i) <= 15.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n (code_at s p).
  (* HNE-2 A7: the input past the pad, [I0 + 4, I0 + NI); its shadow and footprint when it is not empty *)
  Hypothesis IN : cells s6a_segs M I0 1 1 NI (arr_get (ic_input c)).
  Hypothesis SHI : 0 < NI -> shz s6a_segs M I0 NI.
  (*            1.4: each turn reloads t3 := frame 456 = S + 28 (1.3.1: 472 = S + 108), and the exit to the decode
     point restores t2 := frame 480 = S + 56 (InflA_Di1a Step) *)
  Hypothesis C472 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis RI : 0 < NI -> rng RNG I0 NI.
  Hypothesis RIs : 0 < NI ->
    rng RNG (I0 / 2 ^ 3 + 2147450880) ((I0 + NI - 1) / 2 ^ 3 - I0 / 2 ^ 3 + 1).
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Definition id_frame (R : bvmap 5 word) : Prop :=
    forall q, reg_in q [5; 7; 11; 12; 13; 14; 16; 17; 20; 28]%bv = false -> getr R q = getr Rk q.
  (* the loop's head (A7: next past the pad).            1.4: the bits copy is t2 (x7), and t3 (x28) = S + 28 *)
  Definition IDJS (r : iregs) (R : bvmap 5 word) : Prop :=
    0 <= ir_next r /\ getr R 17 = zw (I0 + ir_next r) /\ getr R 12 = zw (I0 + ir_next r) /\ getr R 5 = zw (ir_have r)
    /\ getr R 7 = zw (ir_bits r) /\ getr R 14 = zw (ir_bits r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 28 = zw (S + 28) /\ id_frame R.
  (* here's decode point, out of the loop.            1.4: t2 (x7) restored to S + 56, t3 (x28) = S + 28 *)
  Definition IDJE (r : iregs) (R : bvmap 5 word) : Prop :=
    0 <= ir_next r /\ getr R 17 = zw (I0 + ir_next r) /\ getr R 12 = zw (I0 + ir_next r) /\ getr R 5 = zw (ir_have r)
    /\ getr R 7 = zw (S + 56) /\ getr R 14 = zw (ir_bits r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 11 = zw (A + 4 * BITSv (ir_hold r) db) /\ getr R 16 = zw (code_bits (code_at s p (BITSv (ir_hold r) db)))
    /\ getr R 28 = zw (S + 28) /\ id_frame R.

  Local Ltac open_ijs HJ := destruct HJ as (N4 & J17 & J12 & J5 & J7 & J14 & J26 & J28 & JF); unfold id_frame in JF.
  Local Ltac kreg JF K := rewrite JF; [exact K | reflexivity].

  (** one turn back to the head *)
  Lemma idpull_H : forall r R, IDJS r R -> RINV NI NO r -> 0 < ir_have r -> ir_bits r < 15 ->
    ir_bits r + 8 < code_bits (code_at s p (BITSv (ir_hold (pull1 c r)) db)) ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R1 (zw idi_H) M s6a_rom) /\ IDJS (pull1 c r) R1.
  Proof using K9 K25 K6 K15 HFA HS HA HAn Hdb Hn HI0 HNI HNO CI AmA ZA TAB IN SHI C472 Rf RI RIs RA RAsh.
    intros r R HJ HR Hh Hb Hgo. open_ijs HJ.
    pose proof HR as (R1' & R2' & R3' & _ & _ & _ & _ & _ & _ & R10' & R11').
    pose proof CI as (_ & _ & _ & _ & _ & _ & _ & _ & Cinb & _).
    pose proof (Cinb (ir_next r) ltac:(lia)) as Hby.
    pose proof (IN (ir_next r) ltac:(lia)) as Cp. replace (I0 + 1 * ir_next r) with (I0 + ir_next r) in Cp by lia.
    cbn [InflNeed6.pull1 ir_hold ir_next ir_have ir_bits] in Hgo.
    assert (H9 : getr R 9 = zw FA) by kreg JF K9. assert (H25 : getr R 21 = zw SHB) by kreg JF K25.
    assert (H6 : getr R 6 = zw (Z.ones db)) by kreg JF K6. assert (H15 : getr R 15 = zw A) by kreg JF K15.
    assert (Hix : BITSv (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) db < n)
      by (pose proof (BITSv_bound (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) db ltac:(lia)); lia).
    destruct (idpull_go M R FA S A n (ir_hold r) (ir_bits r) db (I0 + ir_next r) (ir_have r)
                (arr_get (ic_input c) (ir_next r)) I0 NI (code_at s p) RNG
                H9 J5 J17 J12 J7 J14 J26 H6 H15 H25 HFA HS HA HAn R11' ltac:(lia) Hdb ltac:(lia) Hby Hix
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (SHI ltac:(lia)) AmA ZA TAB Cp C472 Rf (RI ltac:(lia)) (RIs ltac:(lia)) RA RAsh Hgo)
      as (R1 & Hms & Q26 & Q17 & Q12 & Q5 & Q7 & Q14 & Q11 & Q16 & Q28 & Qf).
    exists R1. split; [exact Hms|].
    unfold IDJS; cbn [InflNeed6.pull1 ir_next ir_have ir_bits ir_hold].
    split; [lia|]. split; [rewrite Q17; f_equal; lia|]. split; [rewrite Q12; f_equal; lia|].
    split; [exact Q5|]. split; [exact Q7|]. split; [exact Q14|]. split; [exact Q26|]. split; [exact Q28|].
    intros q Hq. rewrite Qf by exact Hq. exact (JF q Hq).
  Qed.

  (** one turn out of the loop *)
  Lemma idpull_E : forall r R, IDJS r R -> RINV NI NO r -> 0 < ir_have r -> ir_bits r < 15 ->
    code_bits (code_at s p (BITSv (ir_hold (pull1 c r)) db)) <= ir_bits r + 8 ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R1 (zw idi_B) M s6a_rom) /\ IDJE (pull1 c r) R1.
  Proof using K9 K25 K6 K15 HFA HS HA HAn Hdb Hn HI0 HNI HNO CI AmA ZA TAB IN SHI C472 C480 Rf RI RIs RA RAsh.
    intros r R HJ HR Hh Hb Hout. open_ijs HJ.
    pose proof HR as (R1' & R2' & R3' & _ & _ & _ & _ & _ & _ & R10' & R11').
    pose proof CI as (_ & _ & _ & _ & _ & _ & _ & _ & Cinb & _).
    pose proof (Cinb (ir_next r) ltac:(lia)) as Hby.
    pose proof (IN (ir_next r) ltac:(lia)) as Cp. replace (I0 + 1 * ir_next r) with (I0 + ir_next r) in Cp by lia.
    cbn [InflNeed6.pull1 ir_hold ir_next ir_have ir_bits] in Hout.
    assert (H9 : getr R 9 = zw FA) by kreg JF K9. assert (H25 : getr R 21 = zw SHB) by kreg JF K25.
    assert (H6 : getr R 6 = zw (Z.ones db)) by kreg JF K6. assert (H15 : getr R 15 = zw A) by kreg JF K15.
    assert (Hix : BITSv (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) db < n)
      by (pose proof (BITSv_bound (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) db ltac:(lia)); lia).
    destruct (idpull_out M R FA S A n (ir_hold r) (ir_bits r) db (I0 + ir_next r) (ir_have r)
                (arr_get (ic_input c) (ir_next r)) I0 NI (code_at s p) RNG
                H9 J5 J17 J12 J7 J14 J26 H6 H15 H25 HFA HS HA HAn R11' ltac:(lia) Hdb ltac:(lia) Hby Hix
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (SHI ltac:(lia)) AmA ZA TAB Cp C472 C480 Rf (RI ltac:(lia))
                (RIs ltac:(lia)) RA RAsh Hout)
      as (R1 & Hms & Q26 & Q17 & Q12 & Q5 & Q7 & Q14 & Q11 & Q16 & Q28 & Qf).
    exists R1. split; [exact Hms|].
    unfold IDJE; cbn [InflNeed6.pull1 ir_next ir_have ir_bits ir_hold].
    split; [lia|]. split; [rewrite Q17; f_equal; lia|]. split; [rewrite Q12; f_equal; lia|].
    split; [exact Q5|]. split; [exact Q7|]. split; [exact Q14|]. split; [exact Q26|].
    split; [exact Q11|]. split; [exact Q16|]. split; [exact Q28|].
    intros q Hq. rewrite Qf by exact Hq. exact (JF q Hq).
  Qed.

  (** the input is dry: to LEN's first fix-up, every register kept *)
  Lemma idpull_D : forall r R, IDJS r R -> RINV NI NO r -> ir_have r = 0 ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R1 (zw idi_D1) M s6a_rom) /\ IDJS r R1.
  Proof.
    intros r R HJ _ Hz. open_ijs HJ.
    destruct (idpull_dry RNG M R ltac:(rewrite J5, Hz; reflexivity)) as (R1 & Hms & Hs).
    exists R1. split; [exact Hms|].
    split; [exact N4|]. split; [rewrite Hs; exact J17|]. split; [rewrite Hs; exact J12|]. split; [rewrite Hs; exact J5|].
    split; [rewrite Hs; exact J7|]. split; [rewrite Hs; exact J14|]. split; [rewrite Hs; exact J26|].
    split; [rewrite Hs; exact J28|].
    intros q Hq. rewrite Hs. exact (JF q Hq).
  Qed.

  (** the loop: from the head, after the entry's lookup missed *)
  Lemma id_dist1_loop : forall k r R, IDJS r R -> RINV NI NO r ->
    ir_bits r < code_bits (code_at s p (BITSv (ir_hold r) db)) -> 15 < ir_bits r + 8 * Z.of_nat k ->
    match (PULLBYTE ;; DECODE_k k p (fun h => BITSv h db) code_bits)%am (mkW s c r) with
    | ARun here w1 => exists r1 R1, w1 = mkW s c r1
        /\ mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R1 (zw idi_B) M s6a_rom)
        /\ IDJE r1 R1 /\ RINV NI NO r1 /\ same5 r r1 /\ tcons r r1
        /\ here = code_at s p (BITSv (ir_hold r1) db) /\ code_bits here <= ir_bits r1 < 15 + 8
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ mstepsF s6a_segs RNG (mkst R (zw idi_H) M s6a_rom) (mkst R1 (zw idi_D1) M s6a_rom)
        /\ IDJS r1 R1 /\ RINV NI NO r1 /\ same5 r r1 /\ tcons r r1 /\ ir_have r1 = 0
        /\ ir_bits r1 < code_bits (code_at s p (BITSv (ir_hold r1) db))
    | ARet _ _ => False
    end.
  Proof using K9 K25 K6 K15 HFA HS HA HAn Hdb Hn HI0 HNI HNO CI HNEED AmA ZA TAB IN SHI C472 C480 Rf RI RIs RA RAsh.
    exact (dec_loopA NI NO s c p (fun h => BITSv h db) code_bits 15 idi_H idi_B idi_D1
             RNG M IDJS IDJE IDJS ltac:(lia) HNO ltac:(lia)
             (fun h Hh => HNEED (BITSv h db) ltac:(pose proof (BITSv_bound h db ltac:(lia)); lia))
             CI idpull_H idpull_E idpull_D).
  Qed.
End Loop.

(*            1.4: drop a register from a frame list when it holds its old value again *)
Lemma ida_frame_restore1 : forall (R2 R : bvmap 5 word) (a : reg) (L : list reg),
  getr R2 a = getr R a -> (forall q, reg_in q (a :: L) = false -> getr R2 q = getr R q) ->
  forall q, reg_in q L = false -> getr R2 q = getr R q.
Proof.
  intros R2 R a L Ha H q Hq. destruct (bv_eqb q a) eqn:E.
  - assert (q = a) by (apply bv_eq; unfold bv_eqb in E; lia). subst q. exact Ha.
  - apply H. cbn [reg_in]. rewrite E, Hq. reflexivity.
Qed.

Section D1.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation S := (ca_S v).
  Local Abbreviation I0 := (ca_I0 v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** LMEMAN across new C locals (put / out / ret kept) *)
  Lemma lmemAN_rsetD : forall s c r r1 M, LMEMAN v (mkW s c r) M -> ir_put r1 = ir_put r -> ir_out r1 = ir_out r ->
    ir_ret r1 = ir_ret r -> LMEMAN v (mkW s c r1) M.
  Proof.
    intros s c r r1 M (n0 & H) Ep Eo Er. exists n0.
    exact (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0) M H eq_refl Ep Eo Er).
  Qed.

  (** the registers at here's decode point (both from the entry's hit and from the loop) *)
  Definition D1REG (s1 : inflate_state) (r1 : iregs) (here : Z) (R R1 : bvmap 5 word) : Prop :=
    getr R1 11 = zw (ctab6a v (is_distcode s1) + 4 * BITSv (ir_hold r1) (is_distbits s1))
    /\ getr R1 16 = zw (code_bits here)
    /\ getr R1 17 = zw (I0 + ir_next r1) /\ getr R1 5 = zw (ir_have r1) /\ getr R1 14 = zw (ir_bits r1)
    /\ getr R1 20 = zw (ir_hold r1) /\ getr R1 15 = zw (ctab6a v (is_distcode s1)) /\ getr R1 1 = zw (S + 8)
    /\ getr R1 23 = zw (S + 116) /\ getr R1 31 = zw (S + 108)
    (*            1.4: ra (x1) keeps S + 8 and t6 (x31) S + 108 throughout; the loop's t2 / t3 are restored to
       S + 56 / S + 28 before the decode point, so they are kept too *)
    /\ (forall q, reg_in q [5; 6; 11; 12; 13; 14; 15; 16; 17; 20; 23]%bv = false -> getr R1 q = getr R q).

  Local Ltac fsl FS := apply FS; unfold ia_fslots; cbn [In]; tauto.

  Lemma dist1A : forall s c r R M,
    is_mode s = DIST -> DF.dist_facts (iaU v) s c ->
    RINV NI NO r -> LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    match DECODE1 (is_distcode s) (is_distbits s) (mkW s c r) with
    | ARun here w1 => exists r1 R1, w1 = mkW s c r1
        /\ mstepsF s6a_segs RNG (mkst R (zw (pca_arm DIST)) M s6a_rom) (mkst R1 (zw idi_B) M s6a_rom)
        /\ D1REG s r1 here R R1
        /\ here = code_at s (is_distcode s) (BITSv (ir_hold r1) (is_distbits s))
        /\ code_bits here <= ir_bits r1 /\ RINV NI NO r1 /\ same5 r r1 /\ tcons r r1
        /\ 0 <= ir_next r1   (* HNE-2 A7 *)
    | ALeave w1 => exists R1,
        mstepsF s6a_segs RNG (mkst R (zw (pca_arm DIST)) M s6a_rom) (mkst R1 (zw pca_leave) M s6a_rom)
        /\ loop_postA v (mkW s c r) SLeave w1 R1 M /\ ir_put (w_r w1) = ir_put r
    | ARet _ _ => False
    end.
  Proof using C FP.
    intros s c r R M Hmode HD RI HMN HX HF HV N4.
    destruct HD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & (extD & TD & HextD) & Hdofs).
    cbn [InflCtx6.cv_NI InflCtx6.cv_NO InflCtx6.cv_WN iaU] in CI, Hwl, Hws, Hwb.
    pose proof RI as (R1' & R2' & R3' & R4' & R5' & R6' & R7' & R8' & R9' & R10' & R11').
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW s c (irset_next r n0)) M) by exact HM0. clear HM0.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    pose proof (tab_ok_root _ _ _ _ TD) as (Rt1 & Rt2 & Rt3).
    assert (Hn0 : 0 < cext (is_distcode s))
      by (pose proof (Z.pow_pos_nonneg 2 (is_distbits s) ltac:(lia) ltac:(lia)); lia).
    pose proof (ctab6a_cells v _ M (is_distcode s) HM Hdofs) as TAB. cbn [w_s] in TAB.
    pose proof (ia_tab_sh v C RNG _ M (is_distcode s) FP HM Hdofs Hn0)
      as (A0 & An & AmA & ZA & RA & RAsh & DAF & DAB).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    assert (C160 : cell s6a_segs M (FA + 192) 8 (S + 128))
      by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (C184 : cell s6a_segs M (FA + 120) 8 (S + 140))
      by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    assert (C200 : cell s6a_segs M (FA + 216) 8 (S + 116))
      by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    pose proof (isl_distcode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as C112.
    pose proof (isl_distbits s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as C124.
    cbn [is_distcode is_distbits iset_head w_s] in C112, C124.
    assert (Hix : BITSv (ir_hold r) (is_distbits s) < cext (is_distcode s))
      by (pose proof (BITSv_bound (ir_hold r) (is_distbits s) ltac:(lia)); lia).
    assert (Hh64 : 0 <= ir_hold r < 2 ^ 64)
      by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ ir_bits r)); [lia | apply Z.pow_le_mono_r; lia]).
    assert (TABc : cells s6a_segs M (ctab6a v (is_distcode s)) 4 4 (cext (is_distcode s)) (code_at s (is_distcode s)))
      by (intros i Hi; rewrite code_at_cat; exact (TAB i Hi)).
    unfold DECODE1. rewrite InflDec6.DECODE_k_S. cbv beta.
    rewrite <- idi_A_eq.
    destruct (Z.leb_spec (code_bits (code_at s (is_distcode s) (BITSv (ir_hold r) (is_distbits s)))) (ir_bits r))
      as [Hcb|Hcb].
    - (* the entry's lookup hits *)
      destruct (idi_entry_hit M R FA S (ctab6a v (is_distcode s)) (cext (is_distcode s)) (ir_hold r) (ir_bits r)
                  (is_distbits s) (I0 + ir_next r) (ir_have r) (code_at s (is_distcode s)) RNG
                  F9 V26 V19 F7 V21 V24 F25 FA0 ltac:(lia) A0 An Hh64 ltac:(lia) Rt1 Hix ltac:(lia) ltac:(lia)
                  DSF AmF AmS AmA ZS ZA C160 C184 C200 C112 C124 TABc Rf Rs Rsh RA RAsh Hcb)
        as (R1 & Ms1 & Q11 & Q16 & Q15 & Q1 & Q6 & Q17 & Q5 & Q14 & Q27 & Qf).
      exists r, R1. split; [reflexivity|]. split; [exact Ms1|].
      split.
      + unfold D1REG.
        split; [exact Q11|]. split; [exact Q16|]. split; [exact Q17|]. split; [exact Q5|]. split; [exact Q14|].
        split; [rewrite Qf by reflexivity; exact V26|]. split; [exact Q15|]. split; [exact Q1|]. split; [exact Q27|].
        split; [rewrite Qf by reflexivity; exact F28|].
        intros q Hq. apply Qf. eapply reg_in_sub; [| exact Hq]; reflexivity.
      + split; [reflexivity|]. split; [exact Hcb|]. split; [exact RI|].
        split; [apply same5_refl | split; [apply tcons_refl | exact N4]].
    - (* it misses: the loop *)
      destruct (idi_entry_miss M R FA S (ctab6a v (is_distcode s)) (cext (is_distcode s)) (ir_hold r) (ir_bits r)
                  (is_distbits s) (I0 + ir_next r) (ir_have r) (code_at s (is_distcode s)) RNG
                  F9 V26 V19 F7 V21 V24 F25 FA0 ltac:(lia) A0 An Hh64 ltac:(lia) Rt1 Hix ltac:(lia) ltac:(lia)
                  DSF AmF AmS AmA ZS ZA C160 C184 C200 C112 C124 TABc Rf Rs Rsh RA RAsh Hcb)
        as (R1 & Ms1 & Q15 & Q1 & Q6 & Q17 & Q12 & Q5 & Q14 & Q7 & Q27 & Qf).
      assert (C440 : cell s6a_segs M (FA + 456) 8 (S + 28))
      by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
      assert (C480 : cell s6a_segs M (FA + 480) 8 (S + 56))
      by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
      assert (C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (ZP + 24)))
      by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
      assert (C296 : cell s6a_segs M (FA + 288) 8 (ir_ret r mod 2 ^ 64)).
      { apply (cell_mod s6a_segs M _ 8 (ir_ret r)); [exact (la_retc _ _ _ HM) |].
        change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia. }
      pose proof (la_in _ _ _ HM) as IN. cbn [w_c] in IN.
      pose proof (la_sh _ _ _ HM) as (_ & _ & ZI & _).
      pose proof (fun H4 : 0 < NI => ia_fpI4 v RNG FP C H4) as RIn.    (* A7 *)
      pose proof (fun H4 : 0 < NI => ia_fpIs4 v RNG FP C H4) as RIs.
      assert (HNEED : forall i, 0 <= i < 2 ^ is_distbits s -> code_bits (code_at s (is_distcode s) i) <= 15).
      { intros i Hi. rewrite code_at_cat. pose proof (tab_root_entry DISTS _ _ _ i TD Hi) as (B & _). lia. }
      assert (K6 : getr R1 6 = zw (Z.ones (is_distbits s))) by (rewrite Q6; apply ia_mask_ones; lia).
      assert (IJS0 : IDJS R1 S I0 r R1).
      { unfold IDJS, id_frame. split; [exact N4|]. split; [exact Q17|]. split; [exact Q12|]. split; [exact Q5|].
        split; [exact Q7|].
        split; [exact Q14|]. split; [rewrite Qf by reflexivity; exact V26|].
        split; [rewrite Qf by reflexivity; exact F29|]. intros q _. reflexivity. }
      pose proof (id_dist1_loop M RNG R1 FA S (ctab6a v (is_distcode s)) (cext (is_distcode s)) (is_distbits s) I0 NI NO
                    s (is_distcode s) c ltac:(rewrite Qf by reflexivity; exact F9)
                    ltac:(rewrite Qf by reflexivity; exact F25) K6 Q15 ltac:(lia) ltac:(lia) A0 An Rt1 ltac:(lia)
                    ltac:(lia) ltac:(lia) ltac:(lia) CI HNEED AmA ZA TABc IN ZI C440 C480 Rf RIn RIs RA RAsh
                    7%nat r R1 IJS0 RI Hcb ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as LP.
      destruct ((PULLBYTE ;; DECODE_k 7 (is_distcode s) (fun hold => BITSv hold (is_distbits s)) code_bits)%am
                  (mkW s c r)) as [here w1 | w1 | rc w1]; [| | exact LP].
      + destruct LP as (r1 & R2 & -> & Ms2 & HJE & RI1 & S5 & T5 & Eh & Hb1).
        destruct HJE as (N41 & E17 & E12 & E5 & E7 & E14 & E26 & E11 & E16 & E28 & EF). unfold id_frame in EF.
        exists r1, R2. split; [reflexivity|].
        split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
        split.
        * unfold D1REG.
          split; [exact E11|]. split; [rewrite Eh; exact E16|]. split; [exact E17|]. split; [exact E5|].
          split; [exact E14|]. split; [exact E26|]. split; [rewrite EF by reflexivity; exact Q15|].
          split; [rewrite EF by reflexivity; exact Q1|]. split; [rewrite EF by reflexivity; exact Q27|].
          split; [rewrite EF by reflexivity; rewrite Qf by reflexivity; exact F28|].
          apply (ida_frame_restore1 R2 R (28%bv : reg)); [rewrite E28, F29; reflexivity|].
          apply (ida_frame_restore1 R2 R (7%bv : reg)); [rewrite E7, F31; reflexivity|].
          intros q Hq. rewrite EF by (eapply reg_in_sub; [| exact Hq]; reflexivity).
          apply Qf. eapply reg_in_sub; [| exact Hq]; reflexivity.
        * split; [exact Eh|]. split; [lia|]. split; [exact RI1|]. split; [exact S5 | split; [exact T5 | exact N41]].
      + destruct LP as (r1 & R2 & -> & Ms2 & HJS & RI1 & S5 & T5 & Hz & Hb1).
        destruct HJS as (_ & J17 & J12 & J5 & J7 & J14 & J26 & J28 & JF). unfold id_frame in JF.
        pose proof RI1 as (Q1'' & Q2'' & Q3'' & Q4'' & Q5'' & Q6'' & Q7'' & Q8'' & Q9'' & Q10'' & Q11'').
        destruct S5 as (S5a & S5b & S5c & S5d & S5e). unfold tcons in T5.
        assert (D24 : getr R2 27 = zw (ir_have r)) by (rewrite JF by reflexivity; rewrite Qf by reflexivity; exact V24).
        assert (D19 : getr R2 19 = zw (ir_bits r)) by (rewrite JF by reflexivity; rewrite Qf by reflexivity; exact V19).
        assert (D21 : getr R2 26 = zw (I0 + ir_next r))
          by (rewrite JF by reflexivity; rewrite Qf by reflexivity; exact V21).
        assert (D1 : getr R2 1 = zw (S + 8)) by (rewrite JF by reflexivity; exact Q1).
        assert (D9 : getr R2 9 = zw FA) by (rewrite JF by reflexivity; rewrite Qf by reflexivity; exact F9).
        destruct (iadry1 M R2 FA S ZP (ir_have r) (ir_bits r) (I0 + ir_next r) (ir_left r) (ir_ret r mod 2 ^ 64) RNG
                    D9 D1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(apply Z.mod_pos_bound; lia) AmF AmZ ZZ C296 C368 C440 Rf Rz Rzsh D24 D19 D21)
          as (R3 & Ms3 & P19 & P21 & P24 & P27 & P7 & Pf).
        exists R3.
        split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
        split; [|cbn [w_r]; exact S5a].
        unfold loop_postA. split; [|split; [|split]].
        * exact (lmemAN_rsetD s c r r1 M HMN S5a S5d S5e).
        * exact (LXA_rset v (mkW s c r) r1 HX S5c S5e S5d S5b).
        * exact (same_blocksA_refl s).
        * unfold LREGA_leave, LFIXLA, LVARSA; cbn [w_r].
          split; [|split].
          -- split; [rewrite Pf, JF, Qf by reflexivity; exact F2|].
             split; [rewrite Pf, JF, Qf by reflexivity; exact F8|].
             split; [rewrite Pf, JF, Qf by reflexivity; exact F9|].
             split; [rewrite Pf, JF, Qf by reflexivity; exact F18|].
             split; [rewrite Pf, JF, Qf by reflexivity; exact F25|].
             split; [rewrite Pf, JF, Qf by reflexivity; exact F23|].
             split; [rewrite Pf, JF, Qf by reflexivity; exact F20|].
             split; [exact P7|]. split; [rewrite Pf, JF, Qf by reflexivity; exact F22|].
             split; [rewrite Pf by reflexivity; exact J28|].
             split; [rewrite Pf, JF, Qf by reflexivity; exact F3|].
             split; [rewrite Pf, JF, Qf by reflexivity; exact F4 | rewrite Pf, JF, Qf by reflexivity; exact F10].
          -- split; [rewrite P21; f_equal; clear - Q3'' R3' Hz; lia|]. split; [rewrite P24, Hz; reflexivity|].
             split; [rewrite Pf by reflexivity; exact J26|]. split; [rewrite P19; f_equal; clear - T5 Hz; lia|].
             rewrite S5b. rewrite Pf, JF, Qf by reflexivity. exact V30.
          -- rewrite P27, S5e. apply zw_eqm. rewrite Zmod_mod. reflexivity.
  Qed.
End D1.
End FXG.
