(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (2 next, 0 index) *)
(*                    driver (unpadded) world, third mechanical pass: 1 shadow ranges, 0 shadow_of, 1 cells4 *)
(*                    driver (unpadded) world, second mechanical pass: 4 range pairs, 0 lower bounds, 4 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenL2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's second-level pull loop (+0x3278) as a whole, against the
   model's (PULLBYTE ;; DECODE_k k p (ls_idx2 last) (fun here => wrap32 (code_bits last + code_bits here))), the
   DECODE2 of a link `last`: InflA_LenS3a.dec_loopA with InflA_LenS7a's turns. The registers outside the turn's eleven
   stay as at the loop's entry Rk: a7 = last.bits, t2 = last.val, t4 = the mask, a6 = lencode, s5 = left, and t0 / t1
   / a5 = the input pointer / have / bits at the link (the dry fix-up rebuilds from them). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p.   (*                  , driver world: the      tree's J6BP text again (J6S/IbA_LenSym2_free is absent there) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflNeed6 InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS7a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflCtx6a.   (* HNE-2 A7: cells4 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Abbreviation pull1 := InflNeed6.pull1.

Section Loop2.
  Variables (M : word -> option byte) (RNG : footprint) (Rk : bvmap 5 word).
  Variables (A n i sv I0 NI NO : Z) (s : inflate_state) (p : codeptr) (c : icall).
  Local Abbreviation lc := (code_at s p i).
  Hypothesis K17 : getr Rk 17 = zw (code_bits lc).
  Hypothesis K7 : getr Rk 7 = zw (code_val lc).   (*            1.4: val in t2, the mask in t4 *)
  Hypothesis K29 : getr Rk 29 = zw (Z.ones (code_bits lc + code_op lc)).
  Hypothesis K16 : getr Rk 16 = zw A.
  Hypothesis K25 : getr Rk 21 = zw SHB.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hop : 1 <= code_op lc <= 15.
  Hypothesis Hbo : code_bits lc + code_op lc <= 15.
  Hypothesis Hsv : 0 <= sv < 2 ^ 64.
  Hypothesis HI0 : 0 < I0 /\ I0 + NI <= 2 ^ 47.
  Hypothesis HNI : 0 < NI < 2 ^ 31.
  Hypothesis HNO : 0 <= NO < 2 ^ 32.
  Hypothesis CI : CINV NI NO c.
  Hypothesis HNEED2 : forall h, 0 <= h -> code_bits (code_at s p (ls_idx2 lc h)) <= 15.
  Hypothesis HIX2 : forall h, 0 <= h -> ls_idx2 lc h < n.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  (* HNE-2 A7: the input past the pad, [I0 + 4, I0 + NI); its facts when it is not empty *)
  Hypothesis AmI : 0 < NI -> LayoutA.amem_rng I0 NI.
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis TAB : cells s6a_segs M A 4 4 n (code_at s p).
  Hypothesis IN : cells s6a_segs M I0 1 1 NI (arr_get (ic_input c)).
  Hypothesis SHI : 0 < NI -> shz s6a_segs M I0 NI.
  Hypothesis RI : 0 < NI -> rng RNG I0 NI.
  Hypothesis RIsh : 0 < NI ->
    rng RNG (I0 / 2 ^ 3 + 2147450880) ((I0 + NI - 1) / 2 ^ 3 - I0 / 2 ^ 3 + 1).
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

  (*            1.4: the frame list and register homes of InflA_LenS7a.ia2_pull at 1.4 (np in s10 and a2, the bits
     copies t5 / t3, s6 = sv the saved left) *)
  Definition ia2_frame (R : bvmap 5 word) : Prop :=
    forall q, reg_in q [11; 12; 13; 19; 20; 26; 27; 28; 30; 31]%bv = false -> getr R q = getr Rk q.
  (* the second loop's head +0x31c8 at 1.4 (A7: next past the pad) *)
  Definition IJS2 (r : iregs) (R : bvmap 5 word) : Prop :=
    0 <= ir_next r /\ getr R 12 = zw (I0 + ir_next r) /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 30 = zw (ir_bits r)
    /\ getr R 28 = zw (ir_bits r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r) /\ getr R 22 = zw sv
    /\ ia2_frame R.
  (* the second level's end +0x3270 at 1.4 *)
  Definition IJE2 (r : iregs) (R : bvmap 5 word) : Prop :=
    0 <= ir_next r /\ getr R 11 = zw (A + 4 * ls_idx2 lc (ir_hold r)) /\ getr R 13 = zw (code_bits (code_at s p (ls_idx2 lc (ir_hold r))))
    /\ getr R 26 = zw (I0 + ir_next r) /\ getr R 28 = zw (ir_bits r) /\ getr R 27 = zw (ir_have r)
    /\ getr R 20 = zw (ir_hold r) /\ getr R 22 = zw sv /\ ia2_frame R.

  Local Ltac open_ijs2 HJ := destruct HJ as (N4 & J12 & J19 & J30 & J28 & J24 & J26 & J22 & JF); unfold ia2_frame in JF.
  Local Ltac kreg JF K := rewrite JF; [exact K | reflexivity].

  Lemma ia2_turn : forall r R, IJS2 r R -> RINV NI NO r -> 0 < ir_have r -> ir_bits r < 30 ->
    forall hit : bool,
    (if hit then code_bits lc + code_bits (code_at s p (ls_idx2 lc (ir_hold (pull1 c r)))) <= ir_bits r + 8
     else ir_bits r + 8 < code_bits lc + code_bits (code_at s p (ls_idx2 lc (ir_hold (pull1 c r))))) ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw ials_H2) M s6a_rom)
                 (mkst R1 (zw (if hit then ials_C2 else ials_H2)) M s6a_rom)
      /\ (if hit then IJE2 (pull1 c r) R1 else IJS2 (pull1 c r) R1).
  Proof using K17 K7 K29 K16 K25 HA HAn Hop Hbo Hsv HI0 HNI HNO CI HIX2 AmA AmI ZA TAB IN SHI RI RIsh RA RAsh.
    intros r R HJ HR Hh Hb hit Ht. open_ijs2 HJ.
    pose proof HR as (R1' & R2' & R3' & _ & _ & _ & _ & _ & _ & R10' & R11').
    pose proof CI as (_ & _ & _ & _ & _ & _ & _ & _ & Cinb & _).
    pose proof (Cinb (ir_next r) ltac:(lia)) as Hby.
    pose proof (IN (ir_next r) ltac:(lia)) as Cby. replace (I0 + 1 * ir_next r) with (I0 + ir_next r) in Cby by lia.
    cbn [InflNeed6.pull1 ir_hold ir_next ir_have ir_bits] in Ht |- *.
    assert (H17 : getr R 17 = zw (code_bits lc)) by kreg JF K17. assert (H7 : getr R 7 = zw (code_val lc)) by kreg JF K7.
    assert (H29 : getr R 29 = zw (Z.ones (code_bits lc + code_op lc))) by kreg JF K29.
    assert (H16 : getr R 16 = zw A) by kreg JF K16. assert (H25 : getr R 21 = zw SHB) by kreg JF K25.
    pose proof (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia)).
    assert (Hix : ls_idx2 lc (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) < n)
      by (apply HIX2; nia).
    destruct (ia2_pull M R A n i (ir_hold r) (ir_bits r) (ir_have r) (I0 + ir_next r)
                (arr_get (ic_input c) (ir_next r)) sv I0 NI (code_at s p) RNG
                J12 J19 J30 J28 J24 J26 H29 H17 H7 H16 J22 H25 HA HAn Hop Hbo R11' ltac:(lia) ltac:(lia) Hby Hsv Hix
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) AmA (AmI ltac:(lia)) ZA (SHI ltac:(lia)) Cby TAB RA RAsh
                (RI ltac:(lia)) (RIsh ltac:(lia)) hit Ht)
      as (R1 & Hms & Q26 & Q19 & Q12 & Q30 & Q28 & Q24 & Q11 & Q13 & Q22 & Qf).
    exists R1. split; [exact Hms|].
    destruct hit.
    - unfold IJE2; cbn [InflNeed6.pull1 ir_hold ir_next ir_have ir_bits].
      split; [lia|]. split; [exact Q11|]. split; [exact Q13|]. split; [rewrite Q19; f_equal; lia|]. split; [exact Q28|].
      split; [exact Q24|]. split; [exact Q26|]. split; [exact Q22|].
      intros q Hq. rewrite Qf by exact Hq. exact (JF q Hq).
    - unfold IJS2; cbn [InflNeed6.pull1 ir_hold ir_next ir_have ir_bits].
      split; [lia|]. split; [rewrite Q12; f_equal; lia|]. split; [rewrite Q19; f_equal; lia|]. split; [exact Q30|].
      split; [exact Q28|]. split; [exact Q24|]. split; [exact Q26|]. split; [exact Q22|].
      intros q Hq. rewrite Qf by exact Hq. exact (JF q Hq).
  Qed.

  Lemma ia2_D : forall r R, IJS2 r R -> RINV NI NO r -> ir_have r = 0 ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw ials_H2) M s6a_rom) (mkst R1 (zw ials_D2) M s6a_rom) /\ IJS2 r R1.
  Proof.
    intros r R HJ _ Hz. open_ijs2 HJ.
    destruct (ia2_dry RNG M R ltac:(rewrite J24, Hz; reflexivity)) as (R1 & Hms & Hs).
    exists R1. split; [exact Hms|].
    split; [exact N4|]. split; [rewrite Hs; exact J12|]. split; [rewrite Hs; exact J19|]. split; [rewrite Hs; exact J30|].
    split; [rewrite Hs; exact J28|]. split; [rewrite Hs; exact J24|]. split; [rewrite Hs; exact J26|].
    split; [rewrite Hs; exact J22|].
    intros q Hq. rewrite Hs. exact (JF q Hq).
  Qed.

  Local Abbreviation need2 := (fun here => wrap32 (code_bits lc + code_bits here)).

  Lemma ia2_need : forall h, 0 <= h -> need2 (code_at s p (ls_idx2 lc h)) <= 30.
  Proof using A HA HI0 HNEED2 HNI HNO Hbo Hop Hsv I0 NI NO i n p s sv.
    intros h Hh. cbv beta. pose proof (HNEED2 h Hh). pose proof (code_bits_range (code_at s p (ls_idx2 lc h))).
    pose proof (code_bits_range lc). rewrite wrap32_id by lia. lia.
  Qed.

  (** the loop: from the second loop's head, after the link's entry missed *)
  Lemma ia_len2_loop : forall k r R, IJS2 r R -> RINV NI NO r ->
    ir_bits r < need2 (code_at s p (ls_idx2 lc (ir_hold r))) -> 30 < ir_bits r + 8 * Z.of_nat k ->
    match (PULLBYTE ;; DECODE_k k p (ls_idx2 lc) need2)%am (mkW s c r) with
    | ARun here w1 => exists r1 R1, w1 = mkW s c r1
        /\ mstepsF s6a_segs RNG (mkst R (zw ials_H2) M s6a_rom) (mkst R1 (zw ials_C2) M s6a_rom)
        /\ IJE2 r1 R1 /\ RINV NI NO r1 /\ same5 r r1 /\ tcons r r1
        /\ here = code_at s p (ls_idx2 lc (ir_hold r1)) /\ need2 here <= ir_bits r1 < 30 + 8
    | ALeave w1 => exists r1 R1, w1 = mkW s c r1
        /\ mstepsF s6a_segs RNG (mkst R (zw ials_H2) M s6a_rom) (mkst R1 (zw ials_D2) M s6a_rom)
        /\ IJS2 r1 R1 /\ RINV NI NO r1 /\ same5 r r1 /\ tcons r r1 /\ ir_have r1 = 0
        /\ ir_bits r1 < need2 (code_at s p (ls_idx2 lc (ir_hold r1)))
    | ARet _ _ => False
    end.
  Proof using K17 K7 K29 K16 K25 HA HAn Hop Hbo Hsv HI0 HNI HNO CI HNEED2 HIX2 AmA AmI ZA TAB IN SHI RI RIsh RA RAsh.
    apply (dec_loopA NI NO s c p (ls_idx2 lc) need2 30 ials_H2 ials_C2 ials_D2 RNG M IJS2 IJE2 IJS2
             ltac:(lia) HNO ltac:(lia) ia2_need CI).
    - intros r R HJ HR Hh Hb Ht. cbv beta in Ht. rewrite wrap32_id in Ht
        by (pose proof (code_bits_range (code_at s p (ls_idx2 lc (ir_hold (pull1 c r))))); pose proof (code_bits_range lc); lia).
      exact (ia2_turn r R HJ HR Hh Hb false Ht).
    - intros r R HJ HR Hh Hb Ht. cbv beta in Ht. rewrite wrap32_id in Ht
        by (pose proof (code_bits_range (code_at s p (ls_idx2 lc (ir_hold (pull1 c r))))); pose proof (code_bits_range lc); lia).
      exact (ia2_turn r R HJ HR Hh Hb true Ht).
    - exact ia2_D.
  Qed.
End Loop2.
End FXG.
