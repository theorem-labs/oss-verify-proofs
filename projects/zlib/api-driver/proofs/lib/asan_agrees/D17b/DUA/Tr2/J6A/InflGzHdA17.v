(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): HEAD with the gz_header record, in the crc tables' T-form:
   harm_HEAD_simAT : InflArmT6a.harm_stmtAT HEAD. The raw path, NEEDBITS(16)'s leave and the gzip header store nothing
   in the record: their arm_postA lifts by           's InflHdLoopA.harm_post_of0A. Every path past the gzip test
   stores head->done := -1 first (hd_zpreh), then runs the zlib cores (hd_bhC, hd_mbadC, hd_wbadC / hd_wbad2C, hd_okC)
   to hd_pre_posth. The model steps are U's InflHdHdM.harm_HEAD_raw_h / _leave_h / _gz_h / _bad0_h / _run_h. *)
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
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflA_Head3a InflGzHd1 InflHdHdM InflHd2 InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA11. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA14. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA15. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA16.
(* zlib 1.4 (                  , as       's 1.4 InflGzHdA15.arm_HEAD_simAT_N): InflA_LlLib in place of
   InflA_ClR11a; next past the pad from pinvc (InflArmN6a.NPA_of_pinvc) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma is_head_gz : forall s, is_head (InflGzHd1.hd_gz s) = is_head s.
Proof. intros s. unfold InflGzHd1.hd_gz. destruct (is_wbits s =? 0); destruct s; reflexivity. Qed.

Theorem harm_HEAD_simAT : harm_stmtAT HEAD.
Proof.
  unfold harm_stmtAT. intros v RNG w R M hb g T C FP HH0 HC Hm HE PI HR.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_HEAD (ca_flush v) s c r g (ca_hd v) Hm).
  pose proof HE as (HM & HX & (HF & HV & H27 & _) & C488 & C504).
  (* zlib 1.4: the loop relation carries t2 = S + 56 (LFIXA's 12th conjunct) where 1.3.1 carried ra *)
  pose proof HF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H1 & _).
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ PI) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput0 & _). cbn [w_s w_c w_r] in Rput0.
  InflArmLib6.open_pinv PI.
  assert (Hhd0 : is_head s = 0) by (clear - SR; unfold SRNGq in SR; tauto).
  pose proof HX as (X1 & _). cbn [w_s] in X1.
  destruct (Z.eq_dec (is_wrap s) 0) as [W0|W0].
  { rewrite (InflHdHdM.harm_HEAD_raw_h s c r g (ca_hd v) W0).
    destruct (hd_rawP v C RNG FP s c r R M HE PI W0 N4) as (R' & M' & pc' & MS & HP).
    exists R', M', pc'. split; [exact MS|].
    exact (harm_post_of0A v C RNG hb g (mkW s c r) (ARun tt (mkW (iset_mode s TYPEDO) c r)) M R' M' pc' HC
             ltac:(cbn; exact Hhd0) ltac:(cbn; lia) ltac:(cbn; lia) HR HP). }
  assert (Hw : 0 < is_wrap s < 8) by lia.
  destruct (ihd_nb v C RNG FP s c r R M HM HF HV RG W0 ltac:(lia) H1)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  2: { rewrite (InflHdHdM.harm_HEAD_leave_h s c r g (ca_hd v) (mkW s c r1) Hw HN).
       destruct (hd_leaveP v C RNG s c r r1 R M R1 HE MS1 LR Ep Eo Er Ei El) as (R' & M' & pc' & MS & HP).
       exists R', M', pc'. split; [exact MS|].
       exact (harm_post_of0A v C RNG hb g (mkW s c r) (ALeave (mkW s c r1)) M R' M' pc' HC
                ltac:(cbn; exact Hhd0) ltac:(cbn; lia) ltac:(cbn; lia) HR HP). }
  pose proof HH as (_ & _ & _ & _ & _ & _ & _ & _ & RG1 & B16).
  pose proof RG1 as (_ & _ & _ & Rb & Rhold & _). cbn [w_r] in B16, Rb, Rhold.
  (* the gzip header: the record untouched *)
  assert (GZ : (Z.land (is_wrap s) 2 <> 0 /\ ir_hold r1 = 35615) \/ (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615)).
  { destruct (Z.eq_dec (Z.land (is_wrap s) 2) 0) as [W2|W2]; [right; left; exact W2|].
    destruct (Z.eq_dec (ir_hold r1) 35615) as [Hg|Hg]; [left; split; assumption | right; right; exact Hg]. }
  destruct GZ as [(W2 & Hg) | Hng].
  { rewrite (InflHdHdM.harm_HEAD_gz_h s c r g (ca_hd v) r1 Hw W2 HN Hg).
    destruct (hd_gzP v C RNG FP s c r r1 R M R1 T HE Hw W2 Hg MS1 HH Ep Eo Er Ei El) as (R' & M' & pc' & MS & HP).
    exists R', M', pc'. split; [exact MS|].
    exact (harm_post_of0A v C RNG hb g (mkW s c r)
             (ARun tt (mkW (iset_mode (InflGzHd1.hd_gz s) FLAGS) c (irset_bits (irset_hold r1 0) 0))) M R' M' pc' HC
             ltac:(cbn [InflHd2.ares_w w_s]; cbn [is_head iset_mode]; rewrite is_head_gz; exact Hhd0)
             ltac:(cbn; lia) ltac:(cbn; lia) HR HP). }
  (* past the gzip test: head->done := -1 *)
  destruct (hd_zpreh v C RNG FP s c r r1 R M R1 hb g HC HR HE Hw Hng MS1 HH Ep Eo Er) as (R3 & MS3 & FR3 & HM1).
  destruct (Z.eq_dec (Z.land (is_wrap s) 1) 0) as [W1|W1].
  { rewrite (InflHdHdM.harm_HEAD_bad0_h s c r g (ca_hd v) HH0 r1 Hw W1 Hng HN).
    destruct (hd_bhC v C RNG FP s c r r1 R M R1 R3 _ HE Hw (or_introl W1) MS3 FR3 HM1 HH Ep Eo Er Ei El)
      as (R' & M' & HP).
    refine (hd_pre_posth v C RNG FP s c r r1 _ R M R' M' hb g HC HR _ HE _ HP); [cbn; exact Hhd0 | lia]. }
  rewrite (InflHdHdM.harm_HEAD_run_h s c r g (ca_hd v) HH0 r1 (wrap_odd _ Hw W1) Hng HN ltac:(lia) Rhold).
  cbv beta zeta delta [InflA_Head3a.InflA_Head1.head_B]. cbn [w_s w_c w_r].
  destruct (Z.eqb_spec (InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31) 0) as [Hd|Hd]; cbn [negb InflHd2.hres_of].
  2: { destruct (hd_bhC v C RNG FP s c r r1 R M R1 R3 _ HE Hw (or_intror Hd) MS3 FR3 HM1 HH Ep Eo Er Ei El)
         as (R' & M' & HP).
       refine (hd_pre_posth v C RNG FP s c r r1 _ R M R' M' hb g HC HR _ HE _ HP); [cbn; exact Hhd0 | lia]. }
  destruct (Z.eqb_spec (ir_hold r1 mod 2 ^ 4) 8) as [Hm8|Hm8]; cbn [negb InflHd2.hres_of].
  2: { destruct (hd_mbadC v C RNG FP s c r r1 R M R1 R3 _ HE Hw W1 Hd Hm8 MS3 FR3 HM1 HH Ep Eo Er Ei El)
         as (R' & M' & HP).
       refine (hd_pre_posth v C RNG FP s c r r1 _ R M R' M' hb g HC HR _ HE _ HP); [cbn; exact Hhd0 | lia]. }
  destruct ((15 <? ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)
            || negb (is_wbits s =? 0) && (is_wbits s <? ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) eqn:Ewin;
    cbn [InflHd2.hres_of].
  - apply orb_true_iff in Ewin. destruct Ewin as [L|L].
    + apply Z.ltb_lt in L.
      destruct (hd_wbadC v C RNG FP s c r r1 R M R1 R3 _ HE Hw W1 Hd Hm8 L MS3 FR3 HM1 HH Ep Eo Er Ei El)
        as (R' & M' & HP).
      refine (hd_pre_posth v C RNG FP s c r r1 _ R M R' M' hb g HC HR _ HE _ HP); [cbn; exact Hhd0 | lia].
    + apply andb_true_iff in L. destruct L as (L1 & L2). apply negb_true_iff, Z.eqb_neq in L1.
      apply Z.ltb_lt in L2.
      destruct (Z.ltb_spec 15 (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) as [L3|L3].
      * destruct (hd_wbadC v C RNG FP s c r r1 R M R1 R3 _ HE Hw W1 Hd Hm8 L3 MS3 FR3 HM1 HH Ep Eo Er Ei El)
          as (R' & M' & HP).
        refine (hd_pre_posth v C RNG FP s c r r1 _ R M R' M' hb g HC HR _ HE _ HP); [cbn; exact Hhd0 | lia].
      * destruct (hd_wbad2C v C RNG FP s c r r1 R M R1 R3 _ HE Hw W1 Hd Hm8 L3 L1 L2 MS3 FR3 HM1 HH Ep Eo Er Ei El)
          as (R' & M' & HP).
        refine (hd_pre_posth v C RNG FP s c r r1 _ R M R' M' hb g HC HR _ HE _ HP); [cbn; exact Hhd0 | lia].
  - apply orb_false_iff in Ewin. destruct Ewin as (L1 & L2). apply Z.ltb_ge in L1.
    assert (Hwk : is_wbits s = 0 \/ ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= is_wbits s).
    { destruct (Z.eqb_spec (is_wbits s) 0) as [Z0|Z0]; [left; exact Z0 | right].
      cbn [negb andb] in L2. apply Z.ltb_ge in L2. exact L2. }
    destruct (hd_okC v C RNG FP s c r r1 R M R1 R3 _ HE Hw W1 Hd Hm8 L1 Hwk MS3 FR3 HM1 HH Ep Eo Er Ei El)
      as (R' & M' & HP).
    refine (hd_pre_posth v C RNG FP s c r r1 _ R M R' M' hb g HC HR _ HE _ HP);
      [unfold hd_okw; cbn [w_s]; destruct (is_wbits s =? 0); cbn; exact Hhd0 | lia].
Qed.
End FXG.
