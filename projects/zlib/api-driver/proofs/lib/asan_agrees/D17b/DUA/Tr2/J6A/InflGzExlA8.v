(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 0 theorem(s) renamed _N with the lead's statements given back: - *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzExlA8.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): EXLEN without a record, in the crc tables' T-form (         
   ruling 1), over EXTRA's core: arm_EXLEN_simAT_of : arm_EXTRA_coreAT -> InflArmT6a.arm_stmtA0T EXLEN.
   - iex_nb: from the arm (+0xa88) with FEXTRA set, NEEDBITS(16)'s run to +0x10fc (bits > 15 at once, else the loop
     iex_loop), or its leave;
   - exl_leaveP: the leave, arm_postA over ALeave;
   - the three model cases are U's InflGzExlM.arm_EXLEN_skip_run (exl_noextP), _run (exl_tail), _leave. 
   zlib 1.4 (mmap-port           ): iex_nb loses its x22 premise (1.3.1's (S + 56) >> 3; at 1.4 that is frame 504,
   ENTRYA's last conjunct, and hdh / hde's S + 56 conjunct is LFIXA's x7); InflA_LlLib in place of InflA_ClR11a. *)
(*                      (writer of this text by          's written release,                                         ;
   from its port 1cb7cc88): ONE call changed, proof only.      's placed InflGzExlA1.iex_ext_skip closes over Section Ent's
   M R S fl bits only (Check @: no x, no H21 / Hx, which its proof does not use), so the 11-15 call's `(I0 + ir_next r)`
   and the Hx `ltac:(lia)` are dropped (iex_nb's enough-bits case); iex_ext_head keeps x / H21 / Hx and its call is unchanged. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzExlM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA7.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section P10.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** NEEDBITS(16) from the arm, FEXTRA set *)
  Lemma iex_nb : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    LMEMA v (mkW s c r) M -> LFIXA v R -> LVARSA v (mkW s c r) R -> RGA v (mkW s c r) ->
    Z.land (is_flags s) 1024 <> 0 ->
    exists R' r1,
      ((NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1)
        /\ mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom) (mkst R' (zw iex_L) M s6a_rom)
        /\ hde v (is_flags s mod 2 ^ 32) (mkW s c r1) R')
       \/ (NEEDBITS 16 (mkW s c r) = ALeave (mkW s c r1)
           /\ mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
           /\ LREGA_leave v (mkW s c r1) R'))
      /\ ir_put r1 = ir_put r /\ ir_out r1 = ir_out r /\ ir_ret r1 = ir_ret r /\ ir_in r1 = ir_in r
      /\ ir_left r1 = ir_left r.
  Proof using C FP.
    intros s c r R M HM HF HV RG Hf.
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (isl_flags s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as CF.
    cbn [is_flags iset_head w_s] in CF.
    assert (Cf : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { eapply cell_mod; [exact CF | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    assert (Hf32 : Z.land (is_flags s mod 2 ^ 32) 1024 <> 0)
      by (rewrite land_mod32 by first [lia | reflexivity]; exact Hf).
    assert (Hfl : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    destruct (Z_le_gt_dec 16 (ir_bits r)) as [B16|B15].
    { (* enough bits *)
      destruct (iex_ext_skip M R S (is_flags s mod 2 ^ 32) (ir_bits r) F29 F25 V19 HS HSa AmS Zs Cf
                  Hfl RNG FpS FpSs Hf32 ltac:(lia)) as (R1 & MS1 & R1_12 & FR1).
      exists R1, r. split; [left|].
      - split; [exact (needbits_k_done 8 16 (mkW s c r) B16)|]. split; [exact MS1|].
        unfold hde. cbv zeta. cbn [w_r].
        split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
        split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|]. split; [exact R1_12|].
        split; [iaA_keepr; exact F31|]. split; [exact RG | exact B16].
      - repeat split; reflexivity. }
    destruct (iex_ext_head M R S (is_flags s mod 2 ^ 32) (ir_bits r) (I0 + ir_next r) F29 F25 V19 V21 HS HSa AmS Zs Cf
                Hfl ltac:(lia) RNG FpS FpSs Hf32 ltac:(lia)) as (R1 & MS1 & R1_11 & R1_14 & R1_15 & R1_12 & FR1).
    assert (HT1 : hdh v (is_flags s mod 2 ^ 32) (mkW s c r) R1).
    { unfold hdh. cbv zeta. cbn [w_r].
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
      split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
      split; [exact R1_11|]. split; [exact R1_14|]. split; [exact R1_15|]. split; [exact R1_12|].
      split; [iaA_keepr; exact F31|].
      split; [exact RG | lia]. }
    destruct (iex_loop v C RNG FP _ s c r R1 M HM HT1)
      as (R2 & r1 & [(HN & MS2 & HE2) | (HN & MS2 & LR)] & Ep & Eo & Er & Ei & El).
    - exists R2, r1. split; [left | repeat split; assumption].
      split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact HE2].
    - exists R2, r1. split; [right | repeat split; assumption].
      split; [exact HN|]. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact LR].
  Qed.

  (** NEEDBITS(16)'s leave *)
  Lemma exl_leaveP : forall s c r r1 R M R1,
    ENTRYA v (mkW s c r) R M ->
    mstepsF s6a_segs RNG (mkst R (zw iex_A) M s6a_rom) (mkst R1 (zw pca_leave) M s6a_rom) ->
    LREGA_leave v (mkW s c r1) R1 ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r -> ir_left r1 = ir_left r ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm EXLEN)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (ALeave (mkW s c r1)) R' M' pc'.
  Proof using C.
    intros s c r r1 R M R1 HE MS1 LR1 Ep Eo Er Ei El.
    destruct HE as (HM & HX & _ & C504 & _).
    exists R1, M, pca_leave.
    split; [rewrite iex_A_eq; exact MS1|].
    cbn [arm_postA]. split; [reflexivity|].
    split; [| cbn [w_r]; rewrite Ep; apply mfA_refl].
    unfold loop_postA.
    split; [exact (lmemAn_N v _ _ (lmemAn_rset v (mkW s c r) r1 M (lmemAn_of v _ _ HM C504) Ep Eo Er))|].
    split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
    split; [apply sbA_refl | exact LR1].
  Qed.
End P10.

Theorem arm_EXLEN_simAT_of : arm_EXTRA_coreAT -> InflArmN6a.arm_stmtA0TN EXLEN.
Proof.
  intros XC. unfold InflArmN6a.arm_stmtA0TN. intros v RNG w R M NPw T HD0 C FP Hm HE PI.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.   (* HNE-2 A7 *)
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_EXLEN (ca_flush v) (mkW s c r) Hm).
  destruct (Z.eq_dec (Z.land (is_flags s) 1024) 0) as [Hf|Hf].
  { rewrite (InflGzExlM.arm_EXLEN_skip_run s c r Hf).
    exact (exl_noextP v C RNG FP XC s c r R M T HD0 Hm HE PI Hf N4). }
  pose proof HE as (HM & HX & (HF & HV & H27 & H1) & C504 & _).
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  destruct (iex_nb v C RNG FP s c r R M HM HF HV RG Hf)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  - rewrite (InflGzExlM.arm_EXLEN_run s c r r1 Hf HN).
    exact (exl_tail v C RNG FP XC s c r r1 R M R1 T HD0 Hm HE PI Hf HN ltac:(rewrite iex_A_eq; exact MS1) HH
             Ep Eo Er Ei El).
  - rewrite (InflGzExlM.arm_EXLEN_leave s c r (mkW s c r1) Hf HN).
    exact (exl_leaveP v C RNG s c r r1 R M R1 HE MS1 LR Ep Eo Er Ei El).
Qed.
End FXG.
