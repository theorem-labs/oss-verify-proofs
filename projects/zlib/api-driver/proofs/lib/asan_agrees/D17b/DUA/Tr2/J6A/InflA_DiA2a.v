(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (2 next, 0 index) *)
(*                    driver (unpadded) world, third mechanical pass: 1 shadow ranges, 0 shadow_of, 1 cells4 *)
(*                    driver (unpadded) world, second mechanical pass: 3 range pairs, 0 lower bounds, 3 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_DiA2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): DIST over the walk relation, part 2, the
   twin of g-residue's InflA_LenL2a for LEN: DIST's second-level pull loop (+0x361c) as a whole, against the model's
   (PULLBYTE ;; DECODE_k k p (ls_idx2 last) (fun here => wrap32 (code_bits last + code_bits here))), the DECODE2 of a
   link `last`: InflA_LenS3a.dec_loopA with InflA_Di2a's turns. The registers outside the turn's ten stay as at the
   loop's entry Rk: a6 = last.bits, t1 = last.val, t3 = the mask, a5 = distcode, s5 = left, and t0 / a4 / a7 = have /
   bits / the input pointer at the link (the dry fix-up rebuilds from them). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p.   (*                  , driver world: the      tree's J6BP text again (J6S/IbA_LenSym2_free is absent there) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflNeed6 InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Di2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Abbreviation pull1 := InflNeed6.pull1.

Section Loop2.
  Variables (M : word -> option byte) (RNG : footprint) (Rk : bvmap 5 word).
  Variables (FA S A n i I0 NI NO : Z) (s : inflate_state) (p : codeptr) (c : icall).
  Local Abbreviation lc := (code_at s p i).
  Hypothesis K16 : getr Rk 16 = zw (code_bits lc).
  Hypothesis K6 : getr Rk 6 = zw (code_val lc).
  Hypothesis K28 : getr Rk 28 = zw (Z.ones (code_bits lc + code_op lc)).   (*            1.4: the mask in t3 *)
  Hypothesis K15 : getr Rk 15 = zw A.
  Hypothesis K9 : getr Rk 9 = zw FA.
  Hypothesis K25 : getr Rk 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hop : 1 <= code_op lc <= 15.
  Hypothesis Hbo : code_bits lc + code_op lc <= 15.
  Hypothesis HI0 : 0 < I0 /\ I0 + NI <= 2 ^ 47.
  Hypothesis HNI : 0 < NI < 2 ^ 31.
  Hypothesis HNO : 0 <= NO < 2 ^ 32.
  Hypothesis CI : CINV NI NO c.
  Hypothesis HNEED2 : forall h, 0 <= h -> code_bits (code_at s p (ls_idx2 lc h)) <= 15.
  Hypothesis HIX2 : forall h, 0 <= h -> ls_idx2 lc h < n.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n (code_at s p).
  (* HNE-2 A7: the input past the pad, [I0 + 4, I0 + NI); its facts when it is not empty *)
  Hypothesis IN : cells s6a_segs M I0 1 1 NI (arr_get (ic_input c)).
  Hypothesis SHI : 0 < NI -> shz s6a_segs M I0 NI.
  Hypothesis C480 : cell s6a_segs M (FA + 464) 8 (S + 108).   (*            1.4: each turn reloads t6 := 464 *)
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis RI : 0 < NI -> rng RNG I0 NI.
  Hypothesis RIsh : 0 < NI ->
    rng RNG (I0 / 2 ^ 3 + 2147450880) ((I0 + NI - 1) / 2 ^ 3 - I0 / 2 ^ 3 + 1).
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  (*            1.4: InflA_Di2a.idpull2 at 1.4 (np in s10 and a2, the bits copies t2 / t4, t6 = S + 108) *)
  Definition id2_frame (R : bvmap 5 word) : Prop :=
    forall q, reg_in q [7; 11; 12; 13; 20; 26; 27; 29; 30; 31]%bv = false -> getr R q = getr Rk q.
  (* the second loop's head +0x355c at 1.4 *)
  Definition IDJS2 (r : iregs) (R : bvmap 5 word) : Prop :=
    0 <= ir_next r /\ getr R 12 = zw (I0 + ir_next r) /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 7 = zw (ir_bits r)
    /\ getr R 29 = zw (ir_bits r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r) /\ getr R 31 = zw (S + 108)
      /\ id2_frame R.
  (* the second level's end +0x360c at 1.4 *)
  Definition IDJE2 (r : iregs) (R : bvmap 5 word) : Prop :=
    0 <= ir_next r /\ getr R 11 = zw (A + 4 * ls_idx2 lc (ir_hold r)) /\ getr R 13 = zw (code_bits (code_at s p (ls_idx2 lc (ir_hold r))))
    /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 7 = zw (ir_bits r) /\ getr R 27 = zw (ir_have r)
    /\ getr R 20 = zw (ir_hold r) /\ getr R 31 = zw (S + 108) /\ id2_frame R.

  Local Ltac open_ijs2 HJ := destruct HJ as (N4 & J12 & J19 & J7 & J29 & J24 & J26 & J31 & JF); unfold id2_frame in JF.
  Local Ltac kreg JF K := rewrite JF; [exact K | reflexivity].

  Lemma id2_turn : forall r R, IDJS2 r R -> RINV NI NO r -> 0 < ir_have r -> ir_bits r < 30 ->
    forall hit : bool,
    (if hit then code_bits lc + code_bits (code_at s p (ls_idx2 lc (ir_hold (pull1 c r)))) <= ir_bits r + 8
     else ir_bits r + 8 < code_bits lc + code_bits (code_at s p (ls_idx2 lc (ir_hold (pull1 c r))))) ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw idi_H2) M s6a_rom)
                 (mkst R1 (zw (if hit then idi_C2 else idi_H2)) M s6a_rom)
      /\ (if hit then IDJE2 (pull1 c r) R1 else IDJS2 (pull1 c r) R1).
  Proof using K16 K6 K28 K15 K9 K25 HFA HS HA HAn Hop Hbo HI0 HNI HNO CI HIX2 AmF AmA ZA TAB IN SHI C480 Rf RI RIsh RA
              RAsh.
    intros r R HJ HR Hh Hb hit Ht. open_ijs2 HJ.
    pose proof HR as (R1' & R2' & R3' & _ & _ & _ & _ & _ & _ & R10' & R11').
    pose proof CI as (_ & _ & _ & _ & _ & _ & _ & _ & Cinb & _).
    pose proof (Cinb (ir_next r) ltac:(lia)) as Hby.
    pose proof (IN (ir_next r) ltac:(lia)) as Cby. replace (I0 + 1 * ir_next r) with (I0 + ir_next r) in Cby by lia.
    cbn [InflNeed6.pull1 ir_hold ir_next ir_have ir_bits] in Ht |- *.
    assert (H16 : getr R 16 = zw (code_bits lc)) by kreg JF K16. assert (H6 : getr R 6 = zw (code_val lc)) by kreg JF
      K6.
    assert (H28 : getr R 28 = zw (Z.ones (code_bits lc + code_op lc))) by kreg JF K28.
    assert (H15 : getr R 15 = zw A) by kreg JF K15. assert (H9 : getr R 9 = zw FA) by kreg JF K9.
    assert (H25 : getr R 21 = zw SHB) by kreg JF K25.
    pose proof (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia)).
    assert (Hix : ls_idx2 lc (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) < n)
      by (apply HIX2; nia).
    pose proof (code_bits_range lc) as CBR.
    destruct (idpull2 M R FA S A n i (ir_hold r) (ir_bits r) (ir_have r) (I0 + ir_next r)
                (arr_get (ic_input c) (ir_next r)) I0 NI (code_at s p) RNG
                J12 J19 J7 J29 J24 J26 H28 H16 H6 H15 H9 H25 HFA HS HA HAn ltac:(lia) ltac:(lia) R11' ltac:(lia)
                ltac:(lia) Hby Hix ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) AmF AmA ZA (SHI ltac:(lia)) Cby TAB C480 Rf RA RAsh
                (RI ltac:(lia)) (RIsh ltac:(lia)) hit Ht)
      as (R1 & Hms & Q26 & Q19 & Q12 & Q7 & Q29 & Q24 & Q11 & Q13 & Q30 & Q31 & Qf).
    exists R1. split; [exact Hms|].
    destruct hit.
    - unfold IDJE2; cbn [InflNeed6.pull1 ir_hold ir_next ir_have ir_bits].
      split; [lia|]. split; [exact Q11|]. split; [exact Q13|]. split; [rewrite Q19; f_equal; lia|]. split; [exact Q7|].
      split; [exact Q24|]. split; [exact Q26|]. split; [exact Q31|].
      intros q Hq. rewrite Qf by exact Hq. exact (JF q Hq).
    - unfold IDJS2; cbn [InflNeed6.pull1 ir_hold ir_next ir_have ir_bits].
      split; [lia|]. split; [rewrite Q12; f_equal; lia|]. split; [rewrite Q19; f_equal; lia|]. split; [exact Q7|].
      split; [exact Q29|]. split; [exact Q24|]. split; [exact Q26|]. split; [exact Q31|].
      intros q Hq. rewrite Qf by exact Hq. exact (JF q Hq).
  Qed.

  (* have = 0: the loop leaves at its head; InflA_Di2a.iddry2 walks the dry path from there *)
  Lemma id2_D : forall r R, IDJS2 r R -> RINV NI NO r -> ir_have r = 0 ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw idi_H2) M s6a_rom) (mkst R1 (zw idi_H2) M s6a_rom) /\ IDJS2 r R1.
  Proof. intros r R HJ _ _. exists R. split; [apply mstepsF_refl | exact HJ]. Qed.

  Local Abbreviation need2 := (fun here => wrap32 (code_bits lc + code_bits here)).

  Lemma id2_need : forall h, 0 <= h -> need2 (code_at s p (ls_idx2 lc h)) <= 30.
  Proof using A HA HI0 HNEED2 HNI HNO Hbo Hop I0 NI NO i n p s.
    intros h Hh. cbv beta. pose proof (HNEED2 h Hh). pose proof (code_bits_range (code_at s p (ls_idx2 lc h))).
    pose proof (code_bits_range lc). rewrite wrap32_id by lia. lia.
  Qed.

  (** the loop: from the second loop's head, after the link's entry missed *)
  Lemma id_dist2_loop : forall k r R, IDJS2 r R -> RINV NI NO r ->
    ir_bits r < need2 (code_at s p (ls_idx2 lc (ir_hold r))) -> 30 < ir_bits r + 8 * Z.of_nat k ->
    match (PULLBYTE ;; DECODE_k k p (ls_idx2 lc) need2)%am (mkW s c r) with
    | ARun here w1 => exists r1 R1, w1 = mkW s c r1
        /\ mstepsF s6a_segs RNG (mkst R (zw idi_H2) M s6a_rom) (mkst R1 (zw idi_C2) M s6a_rom)
        /\ IDJE2 r1 R1 /\ RINV NI NO r1 /\ same5 r r1 /\ tcons r r1
        /\ here = code_at s p (ls_idx2 lc (ir_hold r1)) /\ need2 here <= ir_bits r1 < 30 + 8
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ mstepsF s6a_segs RNG (mkst R (zw idi_H2) M s6a_rom) (mkst R1 (zw idi_H2) M s6a_rom)
        /\ IDJS2 r1 R1 /\ RINV NI NO r1 /\ same5 r r1 /\ tcons r r1 /\ ir_have r1 = 0
        /\ ir_bits r1 < need2 (code_at s p (ls_idx2 lc (ir_hold r1)))
    | ARet _ _ => False
    end.
  Proof using K16 K6 K28 K15 K9 K25 HFA HS HA HAn Hop Hbo HI0 HNI HNO CI HNEED2 HIX2 AmF AmA ZA TAB IN SHI C480 Rf RI
              RIsh RA RAsh.
    apply (dec_loopA NI NO s c p (ls_idx2 lc) need2 30 idi_H2 idi_C2 idi_H2 RNG M IDJS2 IDJE2 IDJS2
             ltac:(lia) HNO ltac:(lia) id2_need CI).
    - intros r R HJ HR Hh Hb Ht. cbv beta in Ht. rewrite wrap32_id in Ht
        by (pose proof (code_bits_range (code_at s p (ls_idx2 lc (ir_hold (pull1 c r))))); pose proof (code_bits_range
          lc);
            lia).
      exact (id2_turn r R HJ HR Hh Hb false Ht).
    - intros r R HJ HR Hh Hb Ht. cbv beta in Ht. rewrite wrap32_id in Ht
        by (pose proof (code_bits_range (code_at s p (ls_idx2 lc (ir_hold (pull1 c r))))); pose proof (code_bits_range
          lc);
            lia).
      exact (id2_turn r R HJ HR Hh Hb true Ht).
    - exact id2_D.
  Qed.
End Loop2.
End FXG.
