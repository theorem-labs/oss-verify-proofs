(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, second mechanical pass: 3 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzNamA3.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the NAME arm,           ): NAME's byte loop with no header record against the
   model's scan_zero (J6U/InflGzCom1.sz_step), InflGzComA3's cm0_trip / cm0_loop over InflGzNamA1's walks (COMMENT's
   at -0x278). The registers at the loop's exit / head are InflGzComA3's cmA / cmL: NAME's loop keeps them the same
   way.
   - nm0_trip / nm0_loop: one trip with head NULL (inm_pre, inm_b0, inm_tail), the whole scan. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aProofF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzNamA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzNamA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflA_Check2 InflGzCom1 InflGzComM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require InflMem.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section CM.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation CSP := (ca_CSP v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** one trip with head NULL *)
  Lemma nm0_trip : forall (s : inflate_state) (c : icall) (r : iregs) (k : Z) (R : bvmap 5 word) (M : word -> option byte),
    LMEMA v (mkW s c r) M -> cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) -> ca_hd v = 0 -> RGA v (mkW s c r) -> 0 <= k < ir_have r -> cmL v r k R ->
    exists R1,
      mstepsF s6a_segs RNG (mkst R (zw inm_L) M s6a_rom)
        (mkst R1 (zw (if negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r) then inm_L else inm_X))
              M s6a_rom)
      /\ cmA v r (k + 1) R1 /\ getr R1 22 = zw (arr_get (ic_input c) (ir_next r + k))
      /\ (negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r) = true -> cmL v r (k + 1) R1).
  Proof using C FP.
    intros s c r k R M HM C504 HD0 RG Hk HL.
    destruct HL as (HA & G11 & G12 & G14).
    pose proof HA as (HF & G29 & G24 & G26 & G19 & G21 & G27 & G13 & G1 & G30).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpI4 v RNG FP C ltac:(lia)) as FpI. pose proof (ia_fpIs4 v RNG FP C ltac:(lia)) as FpIs.
    pose proof (la_sh _ _ _ HM) as (ZS & _ & Zi & _). specialize (Zi ltac:(lia)). assert (AmI4 : LayoutA.amem_rng I0 NI) by (unfold LayoutA.amem_rng in *; lia).
    pose proof (isl_head _ _ _ _ _ _ _ (la_sc _ _ _ HM)) as C48. cbn [iset_head is_head w_s] in C48. rewrite HD0 in C48.
    set (b := arr_get (ic_input c) (ir_next r + k)).
    assert (Hb : 0 <= b < 256) by (apply Rin; lia).
    pose proof (la_in _ _ _ HM (ir_next r + k) ltac:(lia)) as Cy. cbn [w_c] in Cy. fold b in Cy.
    replace (I0 + 1 * (ir_next r + k)) with (I0 + ir_next r + k) in Cy by lia.
    pose proof (inm_pre M R (I0 + ir_next r + k) (k + 1) S I0 NI FA) as W1. iaA_feed W1.
    destruct W1 as (R1 & MS1 & P15 & Fr1).
    pose proof (inm_b0 M R1 S (I0 + ir_next r + k) b I0 NI) as W2. iaA_feed W2.
    destruct W2 as (R2 & MS2 & P22 & Fr2).
    pose proof (inm_tail RNG M R2 (I0 + ir_next r + k) k (ir_have r) b) as W3. iaA_feed W3.
    destruct W3 as (R3 & MS3 & Q21 & Q27 & Q11 & Fr3).
    exists R3. split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
    assert (HA3 : cmA v r (k + 1) R3).
    { unfold cmA, LFIXCA. repeat match goal with |- _ /\ _ => split end;
        first [ (rewrite Q21; f_equal; lia) | (rewrite Q27; reflexivity) | (iaA_keepr; assumption)
              | match goal with |- ?G => idtac "CMA3" G end ]. }
    split; [exact HA3|]. split; [iaA_keepr; exact P22|].
    intros E. destruct (Q11 E) as (Q11a & Q12a). split; [exact HA3|].
    split; [rewrite Q11a; f_equal; lia|]. split; [rewrite Q12a; f_equal; lia | iaA_keepr; exact G14].
  Qed.

  (** the whole scan from k (head NULL): the exit is scan_zero's result *)
  Lemma nm0_loop : forall n (s : inflate_state) (c : icall) (r : iregs) (k x : Z) (R : bvmap 5 word)
                          (M : word -> option byte),
    LMEMA v (mkW s c r) M -> cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) -> ca_hd v = 0 -> RGA v (mkW s c r) -> 0 <= k < ir_have r ->
    (Z.to_nat (ir_have r - k) <= n)%nat -> cmL v r k R ->
    exists R1,
      mstepsF s6a_segs RNG (mkst R (zw inm_L) M s6a_rom) (mkst R1 (zw inm_X) M s6a_rom)
      /\ cmA v r (fst (loopZ (ir_have r - k) (InflGzCom1.sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x))) R1
      /\ getr R1 22 = zw (snd (loopZ (ir_have r - k) (InflGzCom1.sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)))
      /\ k < fst (loopZ (ir_have r - k) (InflGzCom1.sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)) <= ir_have r
      /\ 0 <= snd (loopZ (ir_have r - k) (InflGzCom1.sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)) < 256.
  Proof using C FP.
    induction n as [|n IH]; intros s c r k x R M HM C504 HD0 RG Hk Hn HL; [lia|].
    destruct (nm0_trip s c r k R M HM C504 HD0 RG Hk HL) as (R1 & Hms1 & HA1 & H22 & HL1).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HNI & _).
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Rin; lia).
    rewrite loopZ_step by lia.
    change (InflGzCom1.sz_step (ic_input c) (ir_next r) (ir_have r) (k, x))
      with (negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (wrap32 (k + 1) <? ir_have r),
            (wrap32 (k + 1), arr_get (ic_input c) (ir_next r + k))).
    cbv beta iota. rewrite (wrap32_id (k + 1)) by lia.
    destruct (negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r)) eqn:CT.
    - pose proof (HL1 eq_refl) as HL1'. try rewrite CT in Hms1.
      apply andb_prop in CT. destruct CT as [_ C2]. apply Z.ltb_lt in C2.
      destruct (IH s c r (k + 1) (arr_get (ic_input c) (ir_next r + k)) R1 M HM C504 HD0 RG ltac:(lia) ltac:(lia) HL1')
        as (R2 & Hms2 & HA2 & H22' & Hf2 & Hs2).
      replace (ir_have r - k - 1) with (ir_have r - (k + 1)) by lia.
      exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HA2|]. split; [exact H22'|].
      split; [lia | exact Hs2].
    - try rewrite CT in Hms1. exists R1. cbn [fst snd]. split; [exact Hms1|]. split; [exact HA1|]. split; [exact H22|].
      split; [lia | exact Hby].
  Qed.
End CM.
End FXG.
