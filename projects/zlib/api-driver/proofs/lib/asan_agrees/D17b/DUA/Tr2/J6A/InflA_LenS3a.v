(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (2 next, 1 index) *)
(*                    driver (unpadded) world, third mechanical pass: 0 shadow ranges, 1 shadow_of, 1 cells4 *)
(*                    driver (unpadded) world, second mechanical pass: 5 range pairs, 0 lower bounds, 3 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenS3a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's first-level pull loop (+0x3140) as a whole, against the model's
   (PULLBYTE ;; DECODE_k k p index need). The loop only reads memory, and next lives in t0 / a2 until the arm writes it
   back, so the loop is stated over a fixed memory M and LMEMA is not carried through it.
   - dec_loopA: J6U/InflDec6.dec_loop over mstepsF: the loop from a head invariant JS, given one turn back to the head
     (STEP_H), one turn to the exit (STEP_E) and the dry exit (DRY);
   - IJS / IJE: InflA_LenS2a's registers in the model's iregs (the registers outside the loop's ten kept as at the loop's
     entry Rk); iapull_H / iapull_E / iapull_D: one turn, the input byte's shadow byte split (0, or k with p mod 8 < k);
   - ia_len1_loop: the loop, dec_loopA for LEN's root table. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms InflateGarbBase
  InflateInv InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflNeed6 InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflCtx6a.   (* HNE-2 A7: cells4 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Abbreviation pull1 := InflNeed6.pull1.

(** the loop as a whole: J6U's dec_loop over mstepsF, with the memory fixed *)
Section DecLoopA.
  Variables (NI NO : Z) (s : inflate_state) (c : icall) (p : codeptr) (index need : Z -> Z) (NB pcH pcE pcD : Z).
  Variables (RNG : footprint) (M : word -> option byte).
  Variables (JS JE JD : iregs -> bvmap 5 word -> Prop).
  Local Abbreviation ent h := (code_at s p (index h)).

  Hypothesis HNI : 0 <= NI < 2 ^ 32.
  Hypothesis HNO : 0 <= NO < 2 ^ 32.
  Hypothesis HNB : 0 <= NB <= 48.
  Hypothesis Hneed : forall h, 0 <= h -> need (ent h) <= NB.
  Hypothesis CI : CINV NI NO c.
  Hypothesis STEP_H : forall r R, JS r R -> RINV NI NO r -> 0 < ir_have r -> ir_bits r < NB ->
    ir_bits r + 8 < need (ent (ir_hold (pull1 c r))) ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R1 (zw pcH) M s6a_rom) /\ JS (pull1 c r) R1.
  Hypothesis STEP_E : forall r R, JS r R -> RINV NI NO r -> 0 < ir_have r -> ir_bits r < NB ->
    need (ent (ir_hold (pull1 c r))) <= ir_bits r + 8 ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R1 (zw pcE) M s6a_rom) /\ JE (pull1 c r) R1.
  Hypothesis DRY : forall r R, JS r R -> RINV NI NO r -> ir_have r = 0 ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R1 (zw pcD) M s6a_rom) /\ JD r R1.

  Lemma dec_loopA : forall k r R,
    JS r R -> RINV NI NO r -> ir_bits r < need (ent (ir_hold r)) -> NB < ir_bits r + 8 * Z.of_nat k ->
    match (PULLBYTE ;; DECODE_k k p index need)%am (mkW s c r) with
    | ARun here w1 => exists r1 R1, w1 = mkW s c r1
        /\ mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R1 (zw pcE) M s6a_rom)
        /\ JE r1 R1 /\ RINV NI NO r1 /\ same5 r r1 /\ tcons r r1
        /\ here = ent (ir_hold r1) /\ need here <= ir_bits r1 < NB + 8
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ mstepsF s6a_segs RNG (mkst R (zw pcH) M s6a_rom) (mkst R1 (zw pcD) M s6a_rom)
        /\ JD r1 R1 /\ RINV NI NO r1 /\ same5 r r1 /\ tcons r r1 /\ ir_have r1 = 0
        /\ ir_bits r1 < need (ent (ir_hold r1))
    | ARet _ _ => False
    end.
  Proof using HNI HNO HNB Hneed CI STEP_H STEP_E DRY.
    induction k as [|k IH]; intros r R HJ HR Hb Hk.
    { exfalso. cbn in Hk. pose proof HR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & R10 & R11).
      pose proof (Hneed (ir_hold r) ltac:(lia)). lia. }
    rewrite InflDec6.pull_decode_eq.
    pose proof HR as (R1' & R2' & R3' & R4' & R5' & R6' & R7' & R8' & R9' & R10' & R11').
    pose proof (Hneed (ir_hold r) ltac:(lia)) as NB0.
    destruct (Z.eqb_spec (ir_have r) 0) as [Hz|Hz].
    - destruct (DRY r R HJ HR Hz) as (R1 & Hms & HL).
      exists r, R1. split; [reflexivity|]. split; [exact Hms|]. split; [exact HL|]. split; [exact HR|].
      split; [apply same5_refl|]. split; [apply tcons_refl|]. split; [exact Hz | exact Hb].
    - destruct (InflNeed6.pull1_RINV NI NO s c r HNI HNO HR CI ltac:(lia) ltac:(lia)) as [Ep HR1].
      rewrite Ep.
      assert (S5 : same5 r (pull1 c r)) by (repeat split; reflexivity).
      assert (T5 : tcons r (pull1 c r)) by (unfold tcons; cbn [InflNeed6.pull1 ir_bits ir_have]; lia).
      assert (Hh1 : 0 <= ir_hold (pull1 c r)).
      { cbn. pose proof CI as (Cil & _ & _ & _ & _ & _ & _ & _ & Cinb & _).
        pose proof (Cinb (ir_next r) ltac:(lia)). pose proof (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia)). nia. }
      pose proof (Hneed (ir_hold (pull1 c r)) Hh1) as NB1.
      rewrite InflDec6.DECODE_k_S. change (ir_bits (pull1 c r)) with (ir_bits r + 8).
      destruct (Z.leb_spec (need (ent (ir_hold (pull1 c r)))) (ir_bits r + 8)) as [LE|GT].
      + destruct (STEP_E r R HJ HR ltac:(lia) ltac:(lia) LE) as (R1 & Hms1 & HJ1).
        exists (pull1 c r), R1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HJ1|]. split; [exact HR1|].
        split; [exact S5|]. split; [exact T5|]. split; [reflexivity|].
        change (ir_bits (pull1 c r)) with (ir_bits r + 8). lia.
      + destruct (STEP_H r R HJ HR ltac:(lia) ltac:(lia) GT) as (R1 & Hms1 & HJ1).
        specialize (IH (pull1 c r) R1 HJ1 HR1 ltac:(change (ir_bits (pull1 c r)) with (ir_bits r + 8); lia)
                       ltac:(change (ir_bits (pull1 c r)) with (ir_bits r + 8); cbn [Z.of_nat] in Hk |- *; lia)).
        destruct ((PULLBYTE ;; DECODE_k k p index need)%am (mkW s c (pull1 c r))) as [here w2 | w2 | rc w2];
          [| | exact IH].
        * destruct IH as (r2 & R2 & -> & Hms2 & HJ2 & HR2 & S2 & T2 & E2 & B2). exists r2, R2.
          split; [reflexivity|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
          split; [exact HJ2|]. split; [exact HR2|].
          split; [exact (same5_trans _ _ _ S5 S2)|]. split; [exact (tcons_trans _ _ _ T5 T2)|].
          split; [exact E2 | exact B2].
        * destruct IH as (r2 & R2 & -> & Hms2 & HL2 & HR2 & S2 & T2 & Z2 & B2). exists r2, R2.
          split; [reflexivity|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
          split; [exact HL2|]. split; [exact HR2|].
          split; [exact (same5_trans _ _ _ S5 S2)|]. split; [exact (tcons_trans _ _ _ T5 T2)|].
          split; [exact Z2 | exact B2].
  Qed.
End DecLoopA.

(** a one-byte read as a cell *)
Lemma rdn1_cell : forall (M : word -> option byte) a bs k,
  rdn s6a_segs M (zw a) 1 = Some bs -> bytes_le_to_Z bs = k -> cell s6a_segs M a 1 k.
Proof.
  intros M a bs k H E. unfold cell. rewrite H. f_equal.
  pose proof (rdn_length _ _ _ _ _ H) as L.
  destruct bs as [|b [|b' bs]]; cbn in L; try discriminate.
  subst k. rewrite bytes_le_single. cbn [Z_to_le_bytes]. rewrite Z_to_bv_bv_unsigned. reflexivity.
Qed.

(** a byte's shadow byte lies in its object's shadow range *)
Lemma ia_sh1_rng : forall RNG P L x, rng RNG (shadow_of P) (Z.of_nat (nshz P L)) -> 0 <= P -> 0 < L ->
  P <= x < P + L -> rng RNG (x / 2 ^ 3 + 2147450880) 1.
Proof.
  intros RNG P L x HR HP HL Hx. unfold nshz in HR. rewrite !Z.shiftr_div_pow2 in HR by lia.
  rewrite ShadowSym.shadow_of_div in HR.
  assert (D1 : P / 2 ^ 3 <= x / 2 ^ 3) by (apply Z.div_le_mono; lia).
  assert (D2 : x / 2 ^ 3 <= (P + L - 1) / 2 ^ 3) by (apply Z.div_le_mono; lia).
  rewrite Z2Nat.id in HR by lia.
  eapply rng_sub; [exact HR | lia | lia].
Qed.

(** ** LEN's root pull loop *)
Section Loop.
  Variables (M : word -> option byte) (RNG : footprint) (Rk : bvmap 5 word).
  Variables (FA S A n lb I0 NI NO : Z) (s : inflate_state) (p : codeptr) (c : icall).
  Hypothesis K9 : getr Rk 9 = zw FA.
  Hypothesis K25 : getr Rk 21 = zw SHB.
  Hypothesis K7 : getr Rk 7 = zw (Z.ones lb).   (*            1.4: the mask is in t2 *)
  Hypothesis K16 : getr Rk 16 = zw A.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hlb : 1 <= lb <= 15.
  Hypothesis Hn : 2 ^ lb <= n.
  Hypothesis HI0 : 0 < I0 /\ I0 + NI <= 2 ^ 47.
  Hypothesis HNI : 0 < NI < 2 ^ 31.
  Hypothesis HNO : 0 <= NO < 2 ^ 32.
  Hypothesis CI : CINV NI NO c.
  Hypothesis HNEED : forall i, 0 <= i < 2 ^ lb -> code_bits (code_at s p i) <= 15.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n (code_at s p).
  (* HNE-2 A7: the input past the pad, [I0 + 4, I0 + NI); its shadow and footprint when it is not empty *)
  Hypothesis IN : cells s6a_segs M I0 1 1 NI (arr_get (ic_input c)).
  Hypothesis SHI : 0 < NI -> shz s6a_segs M I0 NI.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis RI : 0 < NI -> rng RNG I0 NI.
  Hypothesis RIsh : 0 < NI -> rng RNG (shadow_of I0) (Z.of_nat (nshz I0 NI)).
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  Definition ia_frame (R : bvmap 5 word) : Prop :=
    forall q, reg_in q [5; 6; 11; 12; 13; 15; 17; 20; 31; 28]%bv = false -> getr R q = getr Rk q.
  (* the loop's head +0x3088 at 1.4 (A7: next past the pad).            1.4: the bits copy is t3 and t6 = S + 108
     (reloaded each turn); the exit to the decode point reloads t3 := S + 28 (IJE) *)
  Definition IJS (r : iregs) (R : bvmap 5 word) : Prop :=
    0 <= ir_next r /\ getr R 5 = zw (I0 + ir_next r) /\ getr R 12 = zw (I0 + ir_next r) /\ getr R 6 = zw (ir_have r)
    /\ getr R 28 = zw (ir_bits r) /\ getr R 15 = zw (ir_bits r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 31 = zw (S + 108) /\ ia_frame R.
  (* here's decode point +0x31d4, out of the loop *)
  Definition IJE (r : iregs) (R : bvmap 5 word) : Prop :=
    0 <= ir_next r /\ getr R 5 = zw (I0 + ir_next r) /\ getr R 12 = zw (I0 + ir_next r) /\ getr R 6 = zw (ir_have r)
    /\ getr R 31 = zw (S + 108) /\ getr R 15 = zw (ir_bits r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 11 = zw (A + 4 * BITSv (ir_hold r) lb) /\ getr R 17 = zw (code_bits (code_at s p (BITSv (ir_hold r) lb)))
    /\ getr R 28 = zw (S + 28) /\ ia_frame R.

  (** the input byte at I0 + j: its cell, footprint, and shadow byte *)
  Lemma ia_in_byte : forall j, 0 <= j < NI ->
    cell s6a_segs M (I0 + j) 1 (arr_get (ic_input c) j) /\ rng RNG (I0 + j) 1
    /\ rng RNG ((I0 + j) / 2 ^ 3 + 2147450880) 1
    /\ exists k, 0 <= k < 8 /\ addr_ok (I0 + j) k /\ cell s6a_segs M (shadow_of (I0 + j)) 1 k.
  Proof using A HA HI0 HNI HNO Hlb I0 IN M NI NO RI RIsh RNG SHI c lb n.
    intros j Hj.
    split; [pose proof (IN j Hj) as X; replace (I0 + 1 * j) with (I0 + j) in X by lia; exact X|].
    split; [eapply rng_sub; [exact (RI ltac:(lia)) | lia | lia]|].
    split; [eapply (ia_sh1_rng RNG I0 NI); [exact (RIsh ltac:(lia)) | lia | lia | lia]|].
    destruct (ShadowSym.sh_byte s6a_segs M I0 NI (I0 + j) (SHI ltac:(lia)) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia))
      as (k & Hk & Ak & bs & Rd & Ek).
    exists k. split; [exact Hk|]. split; [exact Ak|].
    rewrite ShadowSym.shadow_of_div. exact (rdn1_cell M _ bs k Rd Ek).
  Qed.

  Local Ltac open_ijs HJ := destruct HJ as (N4 & J5 & J12 & J6 & J28 & J15 & J26 & J29 & JF); unfold ia_frame in JF.
  Local Ltac kreg JF K := rewrite JF; [exact K | reflexivity].
  Local Ltac turn_pre r HR :=
    pose proof HR as (R1' & R2' & R3' & _ & _ & _ & _ & _ & _ & R10' & R11');
    pose proof CI as (_ & _ & _ & _ & _ & _ & _ & _ & Cinb & _);
    pose proof (Cinb (ir_next r) ltac:(lia)) as Hby.
  Local Ltac close_ijs Hms Qf Q5 Q12 Q6 Q28 Q15 Q26 Q29 JF :=
    eexists; split; [exact Hms|];
    unfold IJS; cbn [InflNeed6.pull1 ir_next ir_have ir_bits ir_hold];
    split; [lia|]; split; [rewrite Q5; f_equal; lia|]; split; [rewrite Q12; f_equal; lia|];
    split; [exact Q6|]; split; [exact Q28|]; split; [exact Q15|]; split; [exact Q26|]; split; [exact Q29|];
    intros q Hq; rewrite Qf by exact Hq; exact (JF q Hq).

  (** one turn back to the head *)
  Lemma iapull_H : forall r R, IJS r R -> RINV NI NO r -> 0 < ir_have r -> ir_bits r < 15 ->
    ir_bits r + 8 < code_bits (code_at s p (BITSv (ir_hold (pull1 c r)) lb)) ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw ials_H) M s6a_rom) (mkst R1 (zw ials_H) M s6a_rom) /\ IJS (pull1 c r) R1.
  Proof using K9 K25 K7 K16 HFA HS HA HAn Hlb Hn HI0 HNI HNO CI AmA ZA TAB IN SHI C440 C472 Rf RI RIsh RA RAsh.
    intros r R HJ HR Hh Hb Hgo. open_ijs HJ. turn_pre r HR.
    destruct (ia_in_byte (ir_next r) ltac:(lia)) as (Cp & Rp & Rpsh & k & Hk & Ak & Shk).
    cbn [InflNeed6.pull1 ir_hold ir_next ir_have ir_bits] in Hgo.
    assert (H9 : getr R 9 = zw FA) by kreg JF K9. assert (H25 : getr R 21 = zw SHB) by kreg JF K25.
    assert (H7 : getr R 7 = zw (Z.ones lb)) by kreg JF K7. assert (H16 : getr R 16 = zw A) by kreg JF K16.
    assert (Hix : BITSv (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) lb < n)
      by (pose proof (BITSv_bound (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) lb ltac:(lia)); lia).
    destruct (Z.eq_dec k 0) as [->|Hk0].
    - destruct (iapull_go0 M R FA S A n (ir_hold r) (ir_bits r) lb (I0 + ir_next r) (ir_have r)
                  (arr_get (ic_input c) (ir_next r)) (code_at s p) RNG
                  H9 J6 J5 J12 J28 J15 J26 H7 H16 H25 HFA HS HA HAn R11' ltac:(lia) Hlb ltac:(lia) ltac:(lia) Hby Hix
                  AmA ZA TAB Shk Cp C440 Rf Rp Rpsh RA RAsh Hgo C472)
        as (R1 & Hms & Q26 & Q5 & Q12 & Q6 & Q28 & Q15 & Q11 & Q17 & Q29 & Qf).
      close_ijs Hms Qf Q5 Q12 Q6 Q28 Q15 Q26 Q29 JF.
    - pose proof (ShadowSym.addr_slow1 (I0 + ir_next r) k ltac:(lia) Ak Hk0) as (_ & Hok).
      destruct (iapull_gok M R FA S A n (ir_hold r) (ir_bits r) lb (I0 + ir_next r) (ir_have r)
                  (arr_get (ic_input c) (ir_next r)) k (code_at s p) RNG
                  H9 J6 J5 J12 J28 J15 J26 H7 H16 H25 HFA HS HA HAn R11' ltac:(lia) Hlb ltac:(lia) ltac:(lia) Hby
                  ltac:(lia) Hok Hix AmA ZA TAB Shk Cp C440 Rf Rp Rpsh RA RAsh Hgo C472)
        as (R1 & Hms & Q26 & Q5 & Q12 & Q6 & Q28 & Q15 & Q11 & Q17 & Q29 & Qf).
      close_ijs Hms Qf Q5 Q12 Q6 Q28 Q15 Q26 Q29 JF.
  Qed.

  Local Ltac close_ije Hms Qf Q5 Q12 Q6 Q28 Q15 Q26 Q11 Q17 Q29 JF :=
    eexists; split; [exact Hms|];
    unfold IJE; cbn [InflNeed6.pull1 ir_next ir_have ir_bits ir_hold];
    split; [lia|]; split; [rewrite Q5; f_equal; lia|]; split; [rewrite Q12; f_equal; lia|];
    split; [exact Q6|]; split; [exact Q28|]; split; [exact Q15|]; split; [exact Q26|];
    split; [exact Q11|]; split; [exact Q17|]; split; [exact Q29|];
    intros q Hq; rewrite Qf by exact Hq; exact (JF q Hq).

  (** one turn out of the loop *)
  Lemma iapull_E : forall r R, IJS r R -> RINV NI NO r -> 0 < ir_have r -> ir_bits r < 15 ->
    code_bits (code_at s p (BITSv (ir_hold (pull1 c r)) lb)) <= ir_bits r + 8 ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw ials_H) M s6a_rom) (mkst R1 (zw ials_B) M s6a_rom) /\ IJE (pull1 c r) R1.
  Proof using K9 K25 K7 K16 HFA HS HA HAn Hlb Hn HI0 HNI HNO CI AmA ZA TAB IN SHI C440 C472 Rf RI RIsh RA RAsh.
    intros r R HJ HR Hh Hb Hout. open_ijs HJ. turn_pre r HR.
    destruct (ia_in_byte (ir_next r) ltac:(lia)) as (Cp & Rp & Rpsh & k & Hk & Ak & Shk).
    cbn [InflNeed6.pull1 ir_hold ir_next ir_have ir_bits] in Hout.
    assert (H9 : getr R 9 = zw FA) by kreg JF K9. assert (H25 : getr R 21 = zw SHB) by kreg JF K25.
    assert (H7 : getr R 7 = zw (Z.ones lb)) by kreg JF K7. assert (H16 : getr R 16 = zw A) by kreg JF K16.
    assert (Hix : BITSv (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) lb < n)
      by (pose proof (BITSv_bound (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) lb ltac:(lia)); lia).
    destruct (Z.eq_dec k 0) as [->|Hk0].
    - destruct (iapull_out0 M R FA S A n (ir_hold r) (ir_bits r) lb (I0 + ir_next r) (ir_have r)
                  (arr_get (ic_input c) (ir_next r)) (code_at s p) RNG
                  H9 J6 J5 J12 J28 J15 J26 H7 H16 H25 HFA HS HA HAn R11' ltac:(lia) Hlb ltac:(lia) ltac:(lia) Hby Hix
                  AmA ZA TAB Shk Cp C440 Rf Rp Rpsh RA RAsh Hout C472)
        as (R1 & Hms & Q26 & Q5 & Q12 & Q6 & Q28 & Q15 & Q11 & Q17 & Q29 & Qf).
      close_ije Hms Qf Q5 Q12 Q6 Q28 Q15 Q26 Q11 Q17 Q29 JF.
    - pose proof (ShadowSym.addr_slow1 (I0 + ir_next r) k ltac:(lia) Ak Hk0) as (_ & Hok).
      destruct (iapull_outk M R FA S A n (ir_hold r) (ir_bits r) lb (I0 + ir_next r) (ir_have r)
                  (arr_get (ic_input c) (ir_next r)) k (code_at s p) RNG
                  H9 J6 J5 J12 J28 J15 J26 H7 H16 H25 HFA HS HA HAn R11' ltac:(lia) Hlb ltac:(lia) ltac:(lia) Hby
                  ltac:(lia) Hok Hix AmA ZA TAB Shk Cp C440 Rf Rp Rpsh RA RAsh Hout C472)
        as (R1 & Hms & Q26 & Q5 & Q12 & Q6 & Q28 & Q15 & Q11 & Q17 & Q29 & Qf).
      close_ije Hms Qf Q5 Q12 Q6 Q28 Q15 Q26 Q11 Q17 Q29 JF.
  Qed.

  (** the input is dry: to the leave's fix-up, every register kept *)
  Lemma iapull_D : forall r R, IJS r R -> RINV NI NO r -> ir_have r = 0 ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw ials_H) M s6a_rom)
                 (mkst R1 (zw (addr! (AddrA.f_inflate + 0x4948))) M s6a_rom) /\ IJS r R1.                       
  Proof.
    intros r R HJ _ Hz. open_ijs HJ.
    destruct (iapull_dry RNG M R ltac:(rewrite J6, Hz; reflexivity)) as (R1 & Hms & Hs).
    exists R1. split; [exact Hms|].
    split; [exact N4|]. split; [rewrite Hs; exact J5|]. split; [rewrite Hs; exact J12|]. split; [rewrite Hs; exact J6|].
    split; [rewrite Hs; exact J28|]. split; [rewrite Hs; exact J15|]. split; [rewrite Hs; exact J26|].
    split; [rewrite Hs; exact J29|].
    intros q Hq. rewrite Hs. exact (JF q Hq).
  Qed.

  (** the loop: from the head, after the entry's lookup missed *)
  Lemma ia_len1_loop : forall k r R, IJS r R -> RINV NI NO r ->
    ir_bits r < code_bits (code_at s p (BITSv (ir_hold r) lb)) -> 15 < ir_bits r + 8 * Z.of_nat k ->
    match (PULLBYTE ;; DECODE_k k p (fun h => BITSv h lb) code_bits)%am (mkW s c r) with
    | ARun here w1 => exists r1 R1, w1 = mkW s c r1
        /\ mstepsF s6a_segs RNG (mkst R (zw ials_H) M s6a_rom) (mkst R1 (zw ials_B) M s6a_rom)
        /\ IJE r1 R1 /\ RINV NI NO r1 /\ same5 r r1 /\ tcons r r1
        /\ here = code_at s p (BITSv (ir_hold r1) lb) /\ code_bits here <= ir_bits r1 < 15 + 8
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ mstepsF s6a_segs RNG (mkst R (zw ials_H) M s6a_rom)
             (mkst R1 (zw (addr! (AddrA.f_inflate + 0x4948))) M s6a_rom)   (*            1.4: LEN own fix-up *)
        /\ IJS r1 R1 /\ RINV NI NO r1 /\ same5 r r1 /\ tcons r r1 /\ ir_have r1 = 0
        /\ ir_bits r1 < code_bits (code_at s p (BITSv (ir_hold r1) lb))
    | ARet _ _ => False
    end.
  Proof using K9 K25 K7 K16 HFA HS HA HAn Hlb Hn HI0 HNI HNO CI HNEED AmA ZA TAB IN SHI C440 C472 Rf RI RIsh RA RAsh.
    exact (dec_loopA NI NO s c p (fun h => BITSv h lb) code_bits 15 ials_H ials_B (addr! (AddrA.f_inflate + 0x4948))
             RNG M IJS IJE IJS ltac:(lia) HNO ltac:(lia)
             (fun h Hh => HNEED (BITSv h lb) ltac:(pose proof (BITSv_bound h lb ltac:(lia)); lia))
             CI iapull_H iapull_E iapull_D).
  Qed.
End Loop.
End FXG.
