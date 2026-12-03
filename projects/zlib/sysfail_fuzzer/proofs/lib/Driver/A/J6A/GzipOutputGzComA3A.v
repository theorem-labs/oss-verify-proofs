(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aProofF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputMemA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputStateA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputHeadA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputFactsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputRegistersA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzComA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflA_Check2 InflGzCom1 InflGzComM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require InflMem.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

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

   
  Definition LFIXCA (R : bvmap 5 word) : Prop :=
    getr R 2 = zw CSP /\ getr R 8 = zw sp /\ getr R 9 = zw FA /\ getr R 18 = zw ZP /\ getr R 21 = zw SHB
    /\ getr R 25 = zw NF /\ getr R 24 = zw (shadow_of NF)
    /\ getr R 31 = zw (S + 108) /\ getr R 28 = zw (S + 28) /\ getr R 7 = zw (S + 56)
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4 /\ getr R 10 = zw FK.

  

  Definition cmA (r : iregs) (k : Z) (R : bvmap 5 word) : Prop :=
    LFIXCA R /\ getr R 29 = zw (ir_left r) /\ getr R 27 = zw (ir_have r) /\ getr R 20 = zw (ir_hold r)
    /\ getr R 19 = zw (ir_bits r) /\ getr R 26 = zw (I0 + ir_next r + k) /\ getr R 23 = zw k
    /\ getr R 13 = zw ((S + 28) / 2 ^ 3 + 2147450880) /\ getr R 1 = zw (S + 8)
    /\ getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).

   
  Definition cmL (r : iregs) (k : Z) (R : bvmap 5 word) : Prop :=
    cmA r k R /\ getr R 11 = zw (I0 + ir_next r + k) /\ getr R 12 = zw (k + 1) /\ getr R 14 = zw (ir_have r).

  Local Ltac cm_close :=
    unfold cmA, LFIXCA; repeat match goal with |- _ /\ _ => split end;
    first [ iaA_keepr; assumption | iaA_keepr; first [ eassumption | f_equal; lia ]
          | match goal with |- ?G => idtac "CM CLOSE" G end ].

   
  Lemma cm0_trip : forall (s : inflate_state) (c : icall) (r : iregs) (k : Z) (R : bvmap 5 word) (M : word -> option byte),
    LMEMA v (mkW s c r) M -> cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) ->
    ca_hd v = 0 -> RGA v (mkW s c r) -> 0 <= k < ir_have r -> cmL r k R ->
    exists R1,
      mstepsF s6a_segs RNG (mkst R (zw icm_L) M s6a_rom)
        (mkst R1 (zw (if negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r) then icm_L else icm_X))
              M s6a_rom)
      /\ cmA r (k + 1) R1 /\ getr R1 22 = zw (arr_get (ic_input c) (ir_next r + k))
      /\ (negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r) = true -> cmL r (k + 1) R1).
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
    assert (actual_memory : LayoutA.amem_rng (I0+4) (NI-4)) by
      (pose proof (ia_am v C) as (_ & _ & _ & _ & _ & input & _); unfold LayoutA.amem_rng in *; lia).
    pose proof (la_sh _ _ _ HM) as (ZS & _ & Zi & _). specialize (Zi ltac:(lia)). assert (AmI4 : LayoutA.amem_rng (I0+4) (NI-4)) by (unfold LayoutA.amem_rng in *; lia).
    pose proof (isl_head _ _ _ _ _ _ _ (la_sc _ _ _ HM)) as C48. cbn [iset_head is_head w_s] in C48. rewrite HD0 in C48.
    set (b := arr_get (ic_input c) (ir_next r + k)).
    assert (Hb : 0 <= b < 256) by (apply Rin; lia).
    pose proof (la_in _ _ _ HM (ir_next r + k) ltac:(lia)) as Cy. cbn [w_c] in Cy. fold b in Cy.
    replace (I0 + 1 * (ir_next r + k)) with (I0 + ir_next r + k) in Cy by lia.
    pose proof (icm_pre M R (I0 + ir_next r + k) (k + 1) S (I0+4) (NI-4) FA) as W1. iaA_feed W1.
    destruct W1 as (R1 & MS1 & P15 & Fr1).
    pose proof (icm_b0 M R1 S (I0 + ir_next r + k) b (I0+4) (NI-4)) as W2. iaA_feed W2.
    destruct W2 as (R2 & MS2 & P22 & Fr2).
    pose proof (icm_tail RNG M R2 (I0 + ir_next r + k) k (ir_have r) b) as W3. iaA_feed W3.
    destruct W3 as (R3 & MS3 & Q21 & Q27 & Q11 & Fr3).
    exists R3. split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
    assert (HA3 : cmA r (k + 1) R3).
    { unfold cmA, LFIXCA. repeat match goal with |- _ /\ _ => split end;
        first [ (rewrite Q21; f_equal; lia) | (rewrite Q27; reflexivity) | (iaA_keepr; assumption)
              | match goal with |- ?G => idtac "CMA3" G end ]. }
    split; [exact HA3|]. split; [iaA_keepr; exact P22|].
    intros E. destruct (Q11 E) as (Q11a & Q12a). split; [exact HA3|].
    split; [rewrite Q11a; f_equal; lia|]. split; [rewrite Q12a; f_equal; lia | iaA_keepr; exact G14].
  Qed.

   
  Lemma cm0_loop : forall n (s : inflate_state) (c : icall) (r : iregs) (k x : Z) (R : bvmap 5 word)
                          (M : word -> option byte),
    LMEMA v (mkW s c r) M -> cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) ->
    ca_hd v = 0 -> RGA v (mkW s c r) -> 0 <= k < ir_have r ->
    (Z.to_nat (ir_have r - k) <= n)%nat -> cmL r k R ->
    exists R1,
      mstepsF s6a_segs RNG (mkst R (zw icm_L) M s6a_rom) (mkst R1 (zw icm_X) M s6a_rom)
      /\ cmA r (fst (loopZ (ir_have r - k) (InflGzCom1.sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x))) R1
      /\ getr R1 22 = zw (snd (loopZ (ir_have r - k) (InflGzCom1.sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)))
      /\ k < fst (loopZ (ir_have r - k) (InflGzCom1.sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)) <= ir_have r
      /\ 0 <= snd (loopZ (ir_have r - k) (InflGzCom1.sz_step (ic_input c) (ir_next r) (ir_have r)) (k, x)) < 256.
  Proof using C FP.
    induction n as [|n IH]; intros s c r k x R M HM C504 HD0 RG Hk Hn HL; [lia|].
    destruct (cm0_trip s c r k R M HM C504 HD0 RG Hk HL) as (R1 & Hms1 & HA1 & H22 & HL1).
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
