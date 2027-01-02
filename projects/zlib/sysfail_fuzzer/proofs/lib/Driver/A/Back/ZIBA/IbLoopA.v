(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel Require Import InfBackMu InfBackX InfBackFuelInst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbCtx6a IbLib6a IbFp6a IbMem6a IbFscr6a IbDisp6a IbA_FrSa IbArmL6a IbA_Sto11a IbA_Sto12a IbA_Type7a IbA_Donea IbA_LenInva IbA_LenArmCa.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require IbIn6a IbMcF6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section LoopA.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Hypothesis WN32 : bc_WN v = 32768.
  Hypothesis AMEMCPY : IbMcF6a.asan_memcpy_run6aM.
  Hypothesis XINV : back_step_xinv_stmt.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Variable SCR : franges.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation FA := (fa_of (bc_sp v)). Local Abbreviation S := (bc_S v).
  Local Abbreviation CP := (bc_CP v).
  Hypothesis TAB : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> HP M -> IBARM v R -> IBVARS v (b_w b) R ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) -> is_mode (w_s (b_w b)) = TABLE ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    0 <= ir_have (w_r (b_w b)) < 2 ^ 31 -> 0 <= ir_left (w_r (b_w b)) < 2 ^ 63 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256) -> zlength (snd (b_i b)) < 2 ^ 31 ->
    snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in (b_i b)) = [] ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TABLE)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_postLS v SCR (back_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b) M R' M' pc' /\ HP M'.
  Definition head_inv (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    IBMEM v b I0 M /\ HP M /\ IBHEAD v (b_w b) R /\ IBVARS v (b_w b) R /\ bk_finv b /\ bk_xinv b
    /\ cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))).
  Definition arm_inv (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    IBMEM v b I0 M /\ HP M /\ IBVARS v (b_w b) R /\ cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b)))
    /\ bk_finv b /\ bk_xinv b
    /\ (IBARM v R \/ (is_mode (w_s (b_w b)) = LEN /\ IBFIX v R
                      /\ (getr R 20 = zw (Z.shiftr (S + 108) 3) /\ getr R 26 = zw AddrAS.f_ib_in))).
  Lemma back_mu_nonnegA : forall b, bk_finv b -> 0 <= back_mu b.
  Proof.
    intros b F. unfold bk_finv in F. cbv zeta in F. destruct F as (Fh0 & _ & Fb & _).
    pose proof (zlength_nonneg (snd (b_i b))) as Zn.
    assert (Hp : 0 <= back_pend b) by (unfold back_pend; destruct (fst (b_i b)); lia).
    unfold back_mu. destruct (_ || _); lia.
  Qed.
  Lemma sa_of_invA : forall b, bk_finv b -> bk_xinv b -> SA v b.
  Proof.
    intros b F X. unfold bk_finv in F. unfold bk_xinv in X. cbv zeta in F, X.
    destruct F as (Fh0 & Fhp & Fb & Fh & Fnx & Fin & Fbs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fp & Fl & Fpl & _).
    destruct X as (Xws & Xwl & Xwb & _ & Xbl & Xt & Xc & Xh & _).
    pose proof (zlength_nonneg (snd (b_i b))) as Zn.
    assert (Hp : 0 <= back_pend b) by (unfold back_pend; destruct (fst (b_i b)); lia).
    unfold SA. repeat apply conj; try lia.
    - intros j Hj. apply Xwb.
    - intros j Hj. apply Fin. lia.
    - exact Fbs.
  Qed.
  Lemma left_slot : forall (b : ibst) (I0 : Z) (M : word -> option byte) (x : Z),
    IBMEM v b I0 M -> HP M ->
    IBMEM v b I0 (wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 x)) /\ HP (wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 x))
    /\ ib_mframe v M (wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 x)).
  Proof.
    intros b I0 M x HM HPM.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
    unfold IB_SAVE in *.
    assert (MF : ib_mframe v M (wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 x))).
    { split; [intros y Hy; apply wbytes_grows, Hy|].
      intros y Y1 _ _ _ _ _ _ _. rewrite wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
    split; [| split; [exact (HP_mf M _ HPM MF) | exact MF]].
    apply (ibmem_fscr v C b I0 M 392 x HM); [lia | lia | right; lia|].
    intros o' c Hin. unfold ib_fslots in Hin. cbn [In] in Hin.
    repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- _; lia|]). contradiction.
  Qed.
  Local Ltac fs_in := unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
  Lemma disp_step : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    head_inv b I0 R M ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_disp) M s6a_rom)
                    (mkst R' (zw (pcb_arm (is_mode (w_s (b_w b))))) M' s6a_rom)
      /\ ib_mframe v M M' /\ arm_inv b I0 R' M'.
  Proof.
    intros b I0 R M (HM & HPM & HH & HV & Fb & Xb & CL).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (RO : RODA_HI <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof (bx_am v C) as (_ & _ & _ & _ & Am_S & _).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof Fb as Fb'. unfold bk_finv in Fb'. cbv zeta in Fb'.
    destruct Fb' as (_ & _ & _ & _ & _ & _ & _ & Fm & _ & _ & _ & _ & _ & _ & Ws & _ & _ & Fp & Fl & Fpl & _).
    destruct HH as (HF & H26 & H19).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F22).
    destruct (ib_disp RNG (is_mode (w_s (b_w b))) R M FA S Fm (bm_rod _ _ _ _ HM) F9
                ltac:(lia) Fa2 ltac:(lia)
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in]) (bm_mode _ _ _ _ HM)
                ltac:(apply (ib_fslot v M); [exact Hfr | fs_in]) ltac:(apply (ib_fslot v M); [exact Hfr | fs_in])
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_img _ _ FP))
      as (R' & MS & R24 & R20 & R19' & FR).
    exists R', M.
    split; [exact MS|]. split; [apply ib_mframe_refl|].
    unfold arm_inv. split; [exact HM|]. split; [exact HPM|].
    split; [unfold IBVARS in *; cbv zeta in *; rewrite !FR by reflexivity; exact HV|].
    split; [exact CL|].
    split; [exact Fb|]. split; [exact Xb|].
    left. unfold IBARM. split; [unfold IBFIX; rewrite !FR by reflexivity; repeat split; assumption|].
    split; [exact R20|]. split; [rewrite FR by reflexivity; exact H26|]. split; [exact R19' | exact R24].
  Qed.
  Lemma trip : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    arm_inv b I0 R M ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pcb_arm (is_mode (w_s (b_w b))))) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_arm_postLS v SCR (back_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b) M R' M' pc' /\ HP M'.
  Proof.
    intros b I0 R M (HM & HPM & HV & CL & Fb & Xb & HR).
    pose proof Fb as Fb'. unfold bk_finv in Fb'. cbv zeta in Fb'.
    destruct Fb' as (Fh0 & Fhp & Fbb & Fh & Fnx & Fin & Fbs & Fm & _ & _ & _ & _ & _ & _ & Ws & _ & _ & Fp & Fl & Fpl & _).
    pose proof Xb as Xb'. unfold bk_xinv in Xb'. cbv zeta in Xb'.
    destruct Xb' as (_ & _ & _ & _ & Xbl & _ & _ & _ & Xin & Xla & _).
    assert (Hp : 0 <= back_pend b) by (unfold back_pend; destruct (fst (b_i b)); pose proof (zlength_nonneg (snd (b_i b))); lia).
    assert (Hlf : 0 <= ir_left (w_r (b_w b)) < 2 ^ 63) by lia.
    assert (Hhv : 0 <= ir_have (w_r (b_w b)) < 2 ^ 31) by lia.
    assert (Hinb : forall j, 0 <= j < ir_have (w_r (b_w b)) ->
                   0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256)
      by (intros j Hj; apply Fin; lia).
    assert (NL : is_mode (w_s (b_w b)) <> LEN -> IBARM v R).
    { intros Hne. destruct HR as [HA | (HmL & _)]; [exact HA | contradiction]. }
    assert (HFL : IBFIX v R /\ (getr R 20 = zw (Z.shiftr (S + 108) 3) /\ getr R 26 = zw AddrAS.f_ib_in)).
    { destruct HR as [(HF & H20 & H26 & _) | (_ & HF & H2026)]; [split; [exact HF | split; assumption] |].
      split; assumption. }
    destruct Fm as [Hm | [Hm | [Hm | [Hm | [Hm | Hm]]]]]; rewrite Hm.
    - pose proof (NL ltac:(rewrite Hm; unfold TYPE, LEN; lia)) as HA.
      assert (Hput : 0 <= ir_put (w_r (b_w b)) <= bc_WN v).
      { pose proof (sa_of_invA b Fb Xb) as (_ & SA2 & SA3 & SA4 & SA5 & SA6 & _). lia. }
      destruct (type_arm v C RNG FP b I0 R M HM HA HV CL Hm ltac:(destruct Xla as [E|E]; rewrite E; lia) Fbb Fh Hlf Hinb Fbs Xbl
                  Hput)
        as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS|].
      split; [left; exact (ib_arm_postS_of v SCR _ M R' M' pc' P) | exact (HP_mf M M' HPM (proj1 P))].
    - pose proof (NL ltac:(rewrite Hm; unfold STORED, LEN; lia)) as HA.
      destruct (sto_arm v C RNG FP AMEMCPY b I0 R M HM HA HV CL Hm Fbb Fh (sa_of_invA b Fb Xb))
        as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS|].
      split; [left; exact (ib_arm_postS_of v SCR _ M R' M' pc' P) | exact (HP_mf M M' HPM (proj1 P))].
    - pose proof (NL ltac:(rewrite Hm; unfold TABLE, LEN; lia)) as HA.
      exact (TAB b I0 R M HM HPM HA HV CL Hm Fbb Fh Hhv Hlf Hinb Fbs Xbl
               ltac:(destruct Xin as [E | (Ht & _)]; [exact E | rewrite Hm in Ht; unfold TABLE, TYPE in Ht; lia])).
    - destruct HFL as (HF & H25).
      destruct (len_arm_closedA v C RNG FP WN32 b I0 R M HM HF H25 HV Hm CL Fb Xb) as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS|].
      split; [left; exact (ib_arm_postS_of v SCR _ M R' M' pc' P) | exact (HP_mf M M' HPM (proj1 P))].
    - pose proof (NL ltac:(rewrite Hm; unfold DONE, LEN; lia)) as HA.
      destruct (done_arm v RNG b I0 R M HM HA HV CL Hm) as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS|].
      split; [left; exact (ib_arm_postS_of v SCR _ M R' M' pc' P) | exact (HP_mf M M' HPM (proj1 P))].
    - pose proof (NL ltac:(rewrite Hm; unfold BAD, LEN; lia)) as HA.
      destruct (bad_arm v RNG b I0 R M HM HA HV CL Hm) as (R' & M' & pc' & MS & P).
      exists R', M', pc'. split; [exact MS|].
      split; [left; exact (ib_arm_postS_of v SCR _ M R' M' pc' P) | exact (HP_mf M M' HPM (proj1 P))].
  Qed.
  Lemma ib_loopA : forall (n : nat) (Fu : Z) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    arm_inv b I0 R M -> back_mu b < Z.of_nat n -> Z.of_nat n <= Fu ->
    exists R' M' bp b' I1 p',
      mstepsF s6a_segs RNG (mkst R (zw (pcb_arm (is_mode (w_s (b_w b))))) M s6a_rom) (mkst R' (zw pcb_leave) M' s6a_rom)
      /\ ib_mframeS v SCR M M' /\ HP M'
      /\ back_loop OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out Fu b = b'
      /\ bk_finv bp /\ bk_xinv bp /\ back_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out bp = BOut bool b'
      /\ IBMEM v (bput b' p') I1 M' /\ IBFIX v R' /\ IBVARSL v (b_w b') R'
      /\ cell s6a_segs M' (FA + 392) 8 (ir_left (w_r (b_w b')))
      /\ getr R' 19 = zw (ir_ret (w_r (b_w b')))
      /\ getr R' 24 = zw (if ir_ret (w_r (b_w b')) =? Z_STREAM_END then Z_BUF_ERROR else ir_ret (w_r (b_w b'))).
  Proof.
    induction n as [|n IH]; intros Fu b I0 R M HI Hmu HFu.
    { exfalso. destruct HI as (_ & _ & _ & _ & Fb & _). pose proof (back_mu_nonnegA b Fb). lia. }
    destruct (trip b I0 R M HI) as (R1 & M1 & pc1 & MS1 & P & HP1).
    pose proof HI as (HM & HPM & HV & CL & Fb & Xb & HR).
    unfold back_loop. rewrite iterZ_step by lia.
    destruct (back_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b) as [x b1 | b1] eqn:EB.
    - destruct (back_step_fuel b b1 x Fb EB) as (Fb1 & Hmu1).
      pose proof (XINV b b1 x Fb Xb EB) as Xb1.
      destruct P as [(MF1 & P) | (Hpc & MF1 & P)].
      +
        destruct P as (-> & (I1 & HM1) & HH1 & HV1 & CL1).
        destruct (disp_step b1 I1 R1 M1 (conj HM1 (conj HP1 (conj HH1 (conj HV1 (conj Fb1 (conj Xb1 CL1)))))))
          as (R2 & M2 & MSd & MF2 & HI2).
        destruct (IH (Fu - 1) b1 I1 R2 M2 HI2 ltac:(lia) ltac:(lia))
          as (R' & M' & bp & b' & I2 & p' & MS & MF & HP' & EL & Fbp & Xbp & EBp & POST).
        exists R', M', bp, b', I2, p'.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MSd MS))|].
        split; [exact (ib_mframeS_trans v SCR _ _ _ MF1 (ib_mframeS_trans_l v SCR _ _ _ MF2 MF))|].
        split; [exact HP'|]. split; [unfold back_loop in EL; exact EL|].
        split; [exact Fbp|]. split; [exact Xbp|]. split; [exact EBp | exact POST].
      +
        subst pc1. destruct P as ((I1 & HM1) & HF1 & HV1 & HmL & H2026 & CL1).
        destruct (IH (Fu - 1) b1 I1 R1 M1
                    (conj HM1 (conj HP1 (conj HV1 (conj CL1 (conj Fb1 (conj Xb1 (or_intror (conj HmL (conj HF1 H2026)))))))))
                    ltac:(lia) ltac:(lia))
          as (R' & M' & bp & b' & I2 & p' & MS & MF & HP' & EL & Fbp & Xbp & EBp & POST).
        rewrite HmL in MS.
        exists R', M', bp, b', I2, p'.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS)|].
        split; [exact (ib_mframeS_trans v SCR _ _ _ MF1 MF)|].
        split; [exact HP'|]. split; [unfold back_loop in EL; exact EL|].
        split; [exact Fbp|]. split; [exact Xbp|]. split; [exact EBp | exact POST].
    -
      destruct P as [(MF1 & P) | (_ & _ & P)]; [| destruct P].
      destruct P as (-> & (I1 & p' & HM1) & HF1 & HV1 & CL1 & G19 & G24).
      exists R1, M1, b, b1, I1, p'.
      split; [exact MS1|]. split; [exact MF1|]. split; [exact HP1|]. split; [reflexivity|].
      split; [exact Fb|]. split; [exact Xb|]. split; [exact EB|].
      split; [exact HM1|]. split; [exact HF1|]. split; [exact HV1|]. split; [exact CL1|]. split; [exact G19 | exact G24].
  Qed.
End LoopA.
End FXG.
