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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateLz InflateInvRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aProofF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require IbStk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputMemA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputStateA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputHeadA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputArmsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputFactsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputRegistersA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputTemporaryFrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputGzLibAA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzComA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputGzComA3A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputGzComA4cA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzNamA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzNamA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputGzNamA3A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputGzNamA4cA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflArmLib6 InflA_Check2 InflGzCom1 InflGzComM InflGzHcrc3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require InflMem.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section CJ.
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

  Local Ltac cj_close :=
    unfold cmJ, LFIXCA; repeat match goal with |- _ /\ _ => split end;
    first [ iaA_keepr; assumption | iaA_keepr; first [ eassumption | f_equal; lia ]
          | match goal with |- ?G => idtac "CJ CLOSE" G end ].

   
  Lemma nam_join : forall (s : inflate_state) (c : icall) (r : iregs) (copy len : Z) (R : bvmap 5 word)
                          (M : word -> option byte),
    LMEMA v (mkW s c r) M -> LXA v (mkW s c r) -> RGA v (mkW s c r) -> ck_tabs_shz0 M ->
    0 <= is_check s < 2 ^ 64 ->
    cmA v r copy R -> getr R 22 = zw len -> 0 < copy <= ir_have r -> 0 <= len < 256 ->
    cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3) -> cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3) ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw inm_X) M s6a_rom) (mkst R' (zw inm_J) M' s6a_rom)
      /\ cmJ v r copy len R' /\ LMEMA v (mkW (InflGzComM.cm_s1 s c r copy) c r) M'
      /\ MFRAMEA0 v (ir_put r) (ir_put r) M M' /\ cell s6a_segs M' (FA + 504) 8 ((S + 56) / 2 ^ 3)
      /\ 0 <= is_check (InflGzComM.cm_s1 s c r copy) < 2 ^ 64 /\ cell s6a_segs M' (FA + 488) 8 ((S + 108) / 2 ^ 3) /\ ck_tabs_shz0 M'.
  Proof using C FP.
    intros s c r copy len R M HM HX RG TB Hck HA H22 Hc Hl C504 C488n.
    pose proof HA as (HF & G29 & G24 & G26 & G19 & G21 & G27 & G13 & G1 & G30).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & Zi & _). specialize (Zi ltac:(lia)). assert (AmI4 : LayoutA.amem_rng (I0+4) (NI-4)) by (unfold LayoutA.amem_rng in *; lia).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia). clear Xwrap.
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF. cbn [iset_head is_flags] in CF.
    assert (CF32 : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs M _ 4 (is_flags s)); [exact CF|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia. }
    set (fl := is_flags s mod 2 ^ 32) in CF32.
    assert (Hfl : 0 <= fl < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    set (fb := (fl / 256) mod 256).
    assert (Hfb : 0 <= fb < 256) by (apply Z.mod_pos_bound; lia).
    assert (C25 : cell s6a_segs M (S + 29) 1 fb).
    { replace (S + 29) with (S + 28 + 1) by lia. apply (cell_mod s6a_segs M _ 1 (fl / 256)); [exact (cell_b1A _ _ _ CF32)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. unfold fb. apply Z.mod_mod. lia. }
    assert (EF2 : Z.land fb 2 = 0 <-> Z.land (is_flags s) 512 = 0).
    { rewrite <- (hcA_land_mod32 (is_flags s) 512) by lia. fold fl.
      exact (InflGzCom1.flagb1_bit fl 1 ltac:(lia)). }
    pose proof (cell_lo M (S + 16) 4 1 _ (isl_wrap _ _ _ _ _ _ _ Sc) ltac:(lia)) as CW.
    cbn [iset_head is_wrap] in CW. rewrite Z.mod_small in CW by (cbn; lia).
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    pose proof (ia_fs v _ _ 392 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
    pose proof (la_nextc _ _ _ HM) as C496. cbn [w_r] in C496.
    assert (G13' : getr R 13 = zw ((S + 28) / 2 ^ 3 + 2147450880)) by exact G13.
    unfold InflGzComM.cm_s1.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [F0|F1].
    {  
      assert (Hon : hcrc_on s = false) by (unfold hcrc_on; rewrite F0; reflexivity). rewrite Hon.
      pose proof (proj2 EF2 F0) as FB0.
      pose proof (inm_xnoh M R FA S ZP fb) as W. iaA_feed W.
      destruct W as (R1 & MS1 & Fr1).
      exists R1, M. split; [exact MS1|]. split; [cj_close|]. split; [exact HM|]. split; [apply mfa0_refl|].
      split; [exact C504|]. split; [exact Hck|]. split; [exact C488n | exact TB]. }
    pose proof (fun E => F1 (proj1 EF2 E)) as FB1.
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0|W1].
    {  
      assert (Hon : hcrc_on s = false).
      { unfold hcrc_on. rewrite W0. cbn [Z.eqb negb]. apply andb_false_r. } rewrite Hon.
      pose proof (inm_xnow M R FA S ZP fb) as W. iaA_feed W. specialize (W (is_wrap s)). iaA_feed W.
      destruct W as (R1 & MS1 & Fr1).
      exists R1, M. split; [exact MS1|]. split; [cj_close|]. split; [exact HM|]. split; [apply mfa0_refl|].
      split; [exact C504|]. split; [exact Hck|]. split; [exact C488n | exact TB]. }
     
    assert (Hon : hcrc_on s = true).
    { unfold hcrc_on. apply andb_true_intro. split; apply Bool.negb_true_iff, Z.eqb_neq; assumption. } rewrite Hon.
    destruct (nam_crcA v C RNG FP s c r copy len fb R M HM RG TB Hck HA H22 Hc C504 C488n Hfb C25 FB1 Hw W1)
      as (R3 & M3 & MS3 & HJ3 & HM3 & MF3 & C5 & HA3 & D488 & TB3).
    exists R3, M3. split; [exact MS3|]. split; [exact HJ3|]. split; [exact HM3|]. split; [exact MF3|].
    split; [exact C5|]. split; [cbn [is_check iset_check]; exact HA3 | split; [exact D488 | exact TB3]].
  Qed.
End CJ.
End FXG.
