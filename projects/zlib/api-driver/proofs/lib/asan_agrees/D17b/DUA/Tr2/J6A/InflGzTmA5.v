(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (1 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzTmA5.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): TIME's code entered from FLAGS (no record). FLAGS stores
   mode := TIME, hold := 0, bits := 0 and falls into TIME's loop entry +0x2218, frame 496 stale:
   - itm_pre: +0x2218 to the head +0x2224 (a1 = a3 = next, a4 = bits);
   - tm_fromQ: arm_postA over arm_TIME from there (itm_loopn, then InflGzTmA4.tm_tailG or the leave).
   zlib 1.4 (mmap-port           ): tm_fromQ takes the frame-504 cell (S + 56) >> 3 where the 1.3.1 text had x22;
   tsh's S + 56 conjunct is LFIXA's x7 (InflGzTmA2); InflA_LlLib in place of InflA_ClR11a. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflGzTmM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzFlA1.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require InflNb6a.   (* HNE-2 A7 *)
Import ListNotations.
Local Open Scope Z_scope.
(*           (writer): #[local] (                   class A: new ports #[local] from the start) *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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

(** FLAGS's entry (+0x2218): to the loop's head with a1 = a3 = next, a4 = bits *)
Lemma itm_pre : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (x bits : Z),
  getr R 26 = zw x -> getr R 19 = zw bits -> 0 <= x < 2 ^ 64 -> 0 <= bits < 2 ^ 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw itm_Q) M s6a_rom) (mkst R' (zw itm_H) M s6a_rom)
    /\ getr R' 11 = zw x /\ getr R' 13 = zw x /\ getr R' 14 = zw bits
    /\ (forall q, reg_in q [11; 13; 14]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R x bits H21 H19 Hx Hb. unfold itm_Q, itm_H.
  symexF s6a_segs itmH_C 10%nat (@nil bool) (@nil (option expr)) [(26, EVar 32%nat); (19, EVar 33%nat)]
    [(32%nat, 2^64); (33%nat, 2^64)]
    NoRegions [x; bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x217c))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMPRE" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TMPRE" T end; fail]|].
  split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (13%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.

Section P15.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Hypothesis XC : arm_EXTRA_coreAT.
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Lemma tm_fromQ : forall (w0 : iw) (M0 : word -> option byte) s c r n0 R M,
    Ck6aStmt.ck_tabs_shz0 M -> ca_hd v = 0 -> is_mode s = TIME ->
    LMEMA v (mkW s c (irset_next r n0)) M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) ->
    LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R -> cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    pinvc NI NO WN TOT0 (mkW s c r) -> ir_bits r <= 31 ->
    same_blocksA (w_s w0) s -> MFRAMEA v (ir_put (w_r w0)) (ir_put r) M0 M -> 0 <= ir_put (w_r w0) ->
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw itm_Q) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (arm_TIME (mkW s c r)) R' M' pc'.
  Proof using C FP XC.
    intros w0 M0 s c r n0 R M T HD0 Hm HM C504 HX HF HV H1 PI B31 SB0 MF0 Hp0 N4.
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof (RGA_of_pinvc v _ PI N4) as RG.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    assert (NI32 : 0 <= NI < 2 ^ 32) by lia. assert (NO32 : 0 <= NO < 2 ^ 32) by lia.
    destruct (itm_pre RNG M R (I0 + ir_next r) (ir_bits r) V21 V19 ltac:(lia) ltac:(lia))
      as (R1 & MS1 & A11 & A13 & A14 & FR1).
    assert (HT1 : tsh v (mkW s c r) R1).
    { unfold tsh. cbv zeta. cbn [w_r].
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V21|]. split; [iaA_keepr; exact V24|]. split; [iaA_keepr; exact V26|].
      split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V30|].
      split; [exact A11|]. split; [exact A13|]. split; [exact A14|].
      split; [iaA_keepr; exact F31|].
      split; [exact RG | exact B31]. }
    destruct (itm_loopn v C RNG FP s c r n0 R1 M HM HT1)
      as (R2 & r1 & [(HN & MS2 & HE2) | (HN & MS2 & LR)] & Ep & Eo & Er & Ei & El).
    - rewrite (InflGzTmM.arm_TIME_run s c r r1 HN).
      pose proof (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0) M HM eq_refl Ep Eo Er) as HM1.
      cbn [wset_r] in HM1.
      assert (Hck : 0 <= is_check s < 2 ^ 64).
      { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
        pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
        unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HC & _). exact HC. }
      destruct (tm_tailG v C RNG FP XC w0 M0 s c r1 n0 R2 M T HD0 Hm HM1 C504 H1
                  (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) HE2
                  (pinvc_tm_run _ _ _ _ NI32 NO32 s c r r1 PI Hm HN) Hck SB0
                  ltac:(rewrite Ep; exact MF0) Hp0 ltac:(InflNb6a.a7nb_in HE2))
        as (R3 & M3 & pc3 & MS3 & POST).
      exists R3, M3, pc3. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)).
    - rewrite (InflGzTmM.arm_TIME_leave s c r (mkW s c r1) HN).
      pose proof (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0) M HM eq_refl Ep Eo Er) as HM1.
      cbn [wset_r] in HM1.
      exists R2, M, pca_leave.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      cbn [arm_postA]. split; [reflexivity|].
      split; [| cbn [w_r]; rewrite Ep; exact MF0].
      unfold loop_postA.
      assert (HMn : LMEMAn v (mkW s c r1) M) by (split; [exists n0; exact HM1 | exact C504]).
      split; [exact (lmemAn_N v _ _ HMn)|].
      split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
      split; [exact SB0 | exact LR].
  Qed.
End P15.
End FXG.
