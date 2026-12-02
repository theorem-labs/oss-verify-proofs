(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver world, the hard NU chain: HNE-2 A7's NU forms out; my world's ivar_ref rewrites out (the driver's J6A arms run at ivar_16); the Section theorem is arm_LENLENS_HC (CODELENS's arm a hypothesis, my 1.4 structure) and arm_LENLENS_H keeps the lead's four arguments with LENH : arm_stmtA_L7 LEN_ (lead: arm_stmtA_L LEN_) *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (3) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LlR6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4, LENLENS over the relation, part 6 (       ,           ): LENLENS's arm.
   - ll_c: from the CODES call site (llc) to the arm's end, against J6U's ll_after: inflate_table(CODES) (ll_codes),
     then CODELENS's arm (ll_ok, InflA_ClR11a.arm_CODELENS_W) or BAD (ll_bad).
   - ll_z: from the zero fill's entry (llz): the fill (ll_fill), then ll_c.
   - arm_LENLENS_X: LENLENS's arm from LMEMAn, LXA, LFIXA, the locals and pinvc (the dispatch's ENTRYA, and TABLE's
     fall-through into ill_A), against J6U's arm_LENLENS_run / _leave.
   - arm_LENLENS_H : arm_stmtA_H LENLENS HP.
   Section hypotheses as InflA_ClR11a: HP_mf (HP across MFRAMEA0), ITC (itcall_ia), LENH (LEN_'s arm). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i InfcLlU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlR5a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import IvA.
(*                  , driver world: Require only (InflA_LlLib holds copies of its generic lemmas under the same names) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_ClR11a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma icl_A_eqL : icl_A = pca_arm CODELENS.
Proof. vm_compute. reflexivity. Qed.

Section Arm.
  Variable HP : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall (v : icvA) (RNG : footprint) (put0 put1 : Z) (M M' : word -> option byte),
    ictxA v -> HP v RNG M -> MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v -> HP v RNG M'.
  Hypothesis ITC : forall (v : icvA) (RNG : footprint), ictxA v -> IAFP v RNG -> itcall_ia v (HP v RNG) RNG.
  (* zlib 1.4 (                 ): CODELENS's arm is a hypothesis here; in the driver world arm_LENLENS_H below
     discharges it with InflA_ClR11a.arm_CODELENS_W HP HP_mf ITC LENH (the lead's arm_LENLENS_H's arguments) *)
  Hypothesis CLH : arm_stmtA_W CODELENS HP.

  (** from the CODES call site to the arm's end; t = ll_call s2 stays a variable (InflA_LlR5a's note) *)
  Lemma ll_c : forall (v : icvA) (RNG : footprint) (w0 : iw) (M0 : word -> option byte) (s2 : inflate_state)
                      (c1 : icall) (r1 : iregs) (R : bvmap 5 word) (M : word -> option byte),
    ictxA v -> IAFP v RNG -> llc v w0 M0 (mkW s2 c1 r1) R M -> HP v RNG M0 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw izf_C) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (ll_after (ca_flush v) s2 c1 r1) R' M' pc' /\ HP v RNG M'.
  Proof using HP_mf ITC CLH.
    intros v RNG w0 M0 s2 c1 r1 R M C FP HL HP0.
    pose proof (fun p0 p1 M1 M2 H MF H0 H1 => HP_mf v RNG p0 p1 M1 M2 C H MF H0 H1) as HPmf.
    pose proof (ITC v RNG C FP) as ITC'.
    unfold ll_after. cbv zeta.
    (* driver world: J6U's ll_after and J6A's POST6 both name arm_CODELENS ivar_16 (my world rewrote to ivar_ref) *)
    remember (ll_call s2) as t eqn:Et.
    destruct (ll_codes v C RNG FP (HP v RNG) HPmf ITC' w0 M0 s2 c1 r1 R M t HL HP0 Et) as (R4 & M4 & MS4 & HL4).
    pose proof HL4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & Hrt).
    destruct (Z.eq_dec (Callee6i.it_ret t) 0) as [H0|H0].
    - destruct (ll_ok v C RNG FP (HP v RNG) HPmf w0 M0 s2 c1 r1 t R4 M4 HL4 H0 Et)
        as (R5 & M5 & MS5 & HE5 & PI5 & HP5 & MF5 & SB5).
      rewrite icl_A_eqL in MS5.
      destruct (CLH v RNG
                  (mkW (iset_mode (iset_have (ll_S1 s2 t) 0) CODELENS) c1 (irset_ret r1 0)) R5 M5 C FP
                  ltac:(reflexivity) HE5 PI5 HP5)
        as (R6 & M6 & pc6 & MS6 & POST6 & HP6).
      rewrite (disp_CODELENS (ca_flush v) (mkW (iset_mode (iset_have (ll_S1 s2 t) 0) CODELENS) c1 (irset_ret r1 0))
                 ltac:(reflexivity)) in POST6.
      replace (negb (Callee6i.it_ret t =? 0)) with false by (rewrite H0; reflexivity).
      cbv iota. rewrite H0.
      exists R6, M6, pc6.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS4 (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6))|].
      split; [| exact HP6].
      exact (arm_postA_chain v w0 (mkW (iset_mode (iset_have (ll_S1 s2 t) 0) CODELENS) c1 (irset_ret r1 0)) M0 M5 _
               R6 M6 pc6 SB5 MF5 POST6).
    - assert (Hb : Callee6i.it_ret t = 1 \/ Callee6i.it_ret t = -1) by lia.
      destruct (ll_bad v C RNG FP (HP v RNG) HPmf w0 M0 s2 c1 r1 t R4 M4 HL4 Hb) as (R5 & M5 & MS5 & POST5 & HP5).
      apply Z.eqb_neq in H0.
      replace (negb (Callee6i.it_ret t =? 0)) with true by (rewrite H0; reflexivity).
      cbv iota.
      exists R5, M5, (pca_arm BAD).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5)|].
      split; [exact POST5 | exact HP5].
  Qed.

  (** from the zero fill's entry to the arm's end *)
  Lemma ll_z : forall (v : icvA) (RNG : footprint) (w0 : iw) (M0 : word -> option byte) (s1 : inflate_state)
                      (c1 : icall) (r1 : iregs) (R : bvmap 5 word) (M : word -> option byte),
    ictxA v -> IAFP v RNG -> llz v w0 M0 (mkW s1 c1 r1) R M -> HP v RNG M0 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ill_Z) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w0 M0 (ll_after (ca_flush v)
                              (iset_have (iset_lens s1 (fillo (is_lens s1) (is_have s1) (Z.to_nat (19 - is_have s1)))) 19)
                              c1 r1) R' M' pc'
      /\ HP v RNG M'.
  Proof using HP_mf ITC CLH.
    intros v RNG w0 M0 s1 c1 r1 R M C FP HL HP0.
    destruct (ll_fill v C RNG FP w0 M0 s1 c1 r1 R M HL) as (R3 & M3 & MS3 & HL3).
    destruct (ll_c v RNG w0 M0 _ c1 r1 R3 M3 C FP HL3 HP0) as (R4 & M4 & pc4 & MS4 & POST & HP4).
    exists R4, M4, pc4. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)|].
    split; [exact POST | exact HP4].
  Qed.

  (** LENLENS's arm, from the dispatch's entry or TABLE's fall-through *)
  Lemma arm_LENLENS_X : forall (v : icvA) (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs)
                               (R : bvmap 5 word) (M : word -> option byte),
    ictxA v -> IAFP v RNG -> is_mode s = LENLENS ->
    LMEMAn v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) (mkW s c r) -> HP v RNG M ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm LENLENS)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_LENLENS ivar_16 (ca_flush v) (mkW s c r)) R' M' pc' /\ HP v RNG M'.
  Proof using HP_mf ITC CLH.
    intros v RNG s c r R M C FP Hm HMn HX HF HV PI HPM.
    (*                  , driver world: next's lower bound is pinvc's (my world took it from HNE-2 A7's NU record) *)
    assert (N4 : 0 <= ir_next r).
    { pose proof PI as (_ & LRq & _). unfold LRNGq in LRq. cbv zeta in LRq.
      destruct LRq as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rnq & _). exact Rnq. }
    pose proof (fun p0 p1 M1 M2 H MF H0 H1 => HP_mf v RNG p0 p1 M1 M2 C H MF H0 H1) as HPmf.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    destruct (InfcLoop.dispatch_okc ivar_16 (ca_flush v) (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) ltac:(lia) ltac:(lia)
                (mkW s c r) PI)
      as (_ & AP).
    pose proof (res_put_of_apostc v _ _ AP) as PB.
    rewrite (disp_LENLENS (ca_flush v) (mkW s c r) Hm) in PB.
    pose proof (RGA_of_pinvc v _ PI N4) as RG. pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _).
    cbn [w_r] in Rput.
    pose proof (llA_of_pinv _ _ _ _ _ PI Hm) as (QC & QH & _). cbn [w_s] in QC, QH.
    destruct (ll_go v C RNG FP s c r R M HMn HX HF HV PI Hm N4) as (R1 & M1 & [(Hlt & MS1 & HL1) | (Hge & MS1 & HL1)]).
    - pose proof (ll_loop v C RNG FP 19 (mkW s c r) M (mkW s c r) R1 M1 HL1
                    ltac:(cbn [w_s Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as L.
      destruct (lenlens_while1 19 (mkW s c r)) as [u w1|wl|rc wl] eqn:E1; [| | destruct L].
      + destruct u. destruct L as (R2 & M2 & MS2 & HL2). destruct w1 as [s1 c1 r1].
        pose proof HL2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm1 & Hge1 & PI1).
        cbn [w_s] in Hm1, Hge1.
        pose proof (llA_of_pinv _ _ _ _ _ PI1 Hm1) as (QC1 & QH1 & _). cbn [w_s] in QC1, QH1.
        rewrite (arm_LENLENS_run (ca_flush v) (mkW s c r) (mkW s1 c1 r1) _ c1 r1 E1
                   (ll2_fill 19 s1 c1 r1 ltac:(lia) ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia))).
        destruct (ll_z v RNG (mkW s c r) M s1 c1 r1 R2 M2 C FP HL2 HPM)
          as (R3 & M3 & pc3 & MS3 & POST & HP3).
        exists R3, M3, pc3.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        split; [exact POST | exact HP3].
      + rewrite (arm_LENLENS_leave (ca_flush v) (mkW s c r) wl E1) in PB |- *.
        destruct L as (R2 & M2 & MS2 & LP & MF2).
        exists R2, M2, pca_leave.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        split; [cbn [arm_postA]; split; [reflexivity|]; split; [exact LP | exact (MFRAMEA_of0 v _ _ _ _ MF2)]|].
        cbn [res_put_le] in PB. exact (HPmf _ _ _ _ HPM MF2 ltac:(cbn [w_r]; lia) PB).
    - rewrite (arm_LENLENS_run (ca_flush v) (mkW s c r) (mkW s c r) _ c r (ll1_done 19 s c r Hge)
                 (ll2_fill 19 s c r ltac:(lia) ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia))).
      destruct (ll_z v RNG (mkW s c r) M s c r R1 M1 C FP HL1 HPM)
        as (R3 & M3 & pc3 & MS3 & POST & HP3).
      exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS3)|].
      split; [exact POST | exact HP3].
  Qed.

  Theorem arm_LENLENS_HC : arm_stmtA_H LENLENS HP.
  Proof using HP_mf ITC CLH.
    intros v RNG w R M C FP Hm HE PI HPM.
    destruct w as [s c r]. cbn [w_s] in Hm.
    destruct HE as (HM & HX & (HF & HV & _) & C504 & _).
    rewrite (disp_LENLENS (ca_flush v) (mkW s c r) Hm).
    exact (arm_LENLENS_X v RNG s c r R M C FP Hm (lmemAn_of v _ _ HM C504) HX HF HV PI HPM).
  Qed.
End Arm.

(**                  , driver world: the     's arm_LENLENS_H, with its four arguments in its order (HP, HP_mf, ITC,
    LENH); LENH is LEN_'s arm from ENTRYA_L7 (zlib 1.4: CODELENS's DISTS-built path does not reload t2). CODELENS's
    arm is discharged here, as in the lead's text, by InflA_ClR11a.arm_CODELENS_W. *)
Theorem arm_LENLENS_H (HP : icvA -> footprint -> (word -> option byte) -> Prop)
  (HP_mf : forall (v : icvA) (RNG : footprint) (put0 put1 : Z) (M M' : word -> option byte),
     ictxA v -> HP v RNG M -> MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v -> HP v RNG M')
  (ITC : forall (v : icvA) (RNG : footprint), ictxA v -> IAFP v RNG -> itcall_ia v (HP v RNG) RNG)
  (LENH : arm_stmtA_L7 LEN_) : arm_stmtA_H LENLENS HP.
Proof. exact (arm_LENLENS_HC HP HP_mf ITC (InflA_ClR11a.arm_CODELENS_W HP HP_mf ITC LENH)). Qed.
End FXG.
