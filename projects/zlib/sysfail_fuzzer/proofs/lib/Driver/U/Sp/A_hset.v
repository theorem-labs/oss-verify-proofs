(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_hset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition hset_c (c : vmc) (i : N) (k p n : Z) : vmc := VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (k, p, n)).

Section HsetSite.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Lemma hset_upd_at : forall (hs : list (Z * Z * Z)) (i : nat) (k p n : Z),
    (i < length hs)%nat -> (let '(k0, p0, _) := nth i hs (0, 0, 0) in k0 = k /\ p0 = p) ->
    (forall j, (j < i)%nat -> let '(kj, pj, _) := nth j hs (0, 0, 0) in ~ (kj = k /\ pj = p)) ->
    hset_upd hs k p p n = Some (set_nth i hs (k, p, n)).
  Proof.
    induction hs as [|[[k0 p0] n0] hs IH]; intros i k p n Hi Hat Hb; cbn in Hi; [lia|].
    destruct i as [|i].
    - cbn in Hat. destruct Hat as [-> ->]. cbn [hset_upd]. rewrite !Z.eqb_refl. reflexivity.
    - cbn [hset_upd]. pose proof (Hb 0%nat ltac:(lia)) as H0. cbn in H0.
      destruct (Z.eqb_spec k0 k); destruct (Z.eqb_spec p0 p); try (exfalso; tauto); cbn [andb];
      (rewrite (IH i k p n ltac:(lia) Hat (fun j Hj => Hb (S j) ltac:(lia))); reflexivity).
  Qed.

  Lemma hs_rel_set : forall (hs : list (handle DslZlibS.zobj)) cs i e' c',
    hs_rel hp hs cs -> h_rel hp e' c' -> hs_rel hp (set_nth i hs e') (set_nth i cs c').
  Proof.
    induction hs as [|x hs IH]; intros [|y cs] [|i] e' c' R Hc; cbn in R |- *; try contradiction; try exact I.
    - destruct R as [_ R']. split; [exact Hc| exact R'].
    - destruct R as [R1 R']. split; [exact R1| apply IH; assumption].
  Qed.

  Lemma vm_rel_hset : forall PAY CFG (d : DS) c i e' k p n,
    vm_rel hp PAY CFG d c -> h_rel hp e' (k, p, n) ->
    vm_rel hp PAY CFG (sd_h d (set_nthN i (d_h d) e')) (hset_c c i k p n).
  Proof.
    intros PAY CFG d c i e' k p n R Hc. unfold hset_c. rewrite set_nthN_set_nth.
    pose proof R as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
    unfold vm_rel. destruct d; destruct c; cbn in *.
    repeat (split; [assumption|]). split; [| split; assumption].
    apply hs_rel_set; assumption.
  Qed.

  Lemma hset_c_pws : forall c i k p n, (N.to_nat i < length (mv_h c))%nat -> nthN i (pws c) 0 = p -> pws (hset_c c i k p n) = pws c.
  Proof.
    intros c i k p n Hi E. unfold hset_c, pws in *.
    replace (mv_h (VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (k, p, n)))) with (set_nth (N.to_nat i) (mv_h c) (k, p, n)) by reflexivity.
    rewrite nthN_nth in E. remember (mv_h c) as hs eqn:EHS. clear EHS. remember (N.to_nat i) as j eqn:EJ. clear EJ.
    revert j Hi E. induction hs as [|[[k0 p0] n0] hs IH]; intros j Hj E; cbn in Hj; [lia|].
    destruct j as [|j]; cbn in E |- *; [rewrite E; reflexivity| f_equal; apply IH; [lia| exact E]].
  Qed.

  Lemma pws_nth : forall c j, nth j (pws c) 0 = snd (fst (nth j (mv_h c) (0, 0, 0))).
  Proof.
    intros c j. unfold pws. change 0 with ((fun x : Z * Z * Z => snd (fst x)) (0, 0, 0)) at 1. rewrite map_nth. reflexivity.
  Qed.

   
  Lemma hset_siteA : forall PAY CFG (d : DS) (c : vmc) (i : N) (e' : handle DslZlibS.zobj) (vA p n' : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsUS m vA c -> vm_rel hp PAY CFG d c -> vm_wf d -> vmc_wf c -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 -> mem_inv psegsUS m ->
    (i < 16)%N -> nthN i (pws c) 0 = p -> h_kind (nthN i (d_h d) h_empty) = h_kind e' ->
    (forall j, (j < i)%N -> h_kind (nthN j (d_h d) h_empty) = h_kind e' -> nthN j (pws c) 0 <> p) ->
    h_n e' = n' -> hp (h_p e') p -> 0 <= p < 2^64 -> 0 <= n' < 2^64 -> 0 <= h_kind e' < 2^31 ->
    evt psegsUS (fun ms' => exists (y5 y6 y7 y10 y15 y16 y17 : word) (m' : word -> option BvBase.byte),
         ms' = MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 y10 (Z_to_bv 64 (h_kind e')) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 n') y15 y16 y17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (ret_pc x1) fc None m' (seg_rom psegsUS)
         /\ munch [(vA + 192, vA + 576)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
         /\ VAT psegsUS m' vA (hset_c c i (h_kind e') p n')
         /\ vm_rel hp PAY CFG (sd_h d (set_nthN i (d_h d) e')) (hset_c c i (h_kind e') p n')
         /\ vmc_wf (hset_c c i (h_kind e') p n') /\ pws (hset_c c i (h_kind e') p n') = pws c)
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 (h_kind e')) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 n')
               x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_DSL_HSET) fc None m (seg_rom psegsUS)).
  Proof.
    intros PAY CFG d c i e' vA p n' m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      V REL WF WFC AL VP VB MI Hi Ep Ek FIRST En Hp Pr Nr Kr.
     
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    pose proof (hs_rel_length hp _ _ HSR) as HL. rewrite (vw_h_len _ WF) in HL.
    set (k := h_kind e') in *.
    assert (UPD : hset_upd (mv_h c) k p p n' = Some (set_nth (N.to_nat i) (mv_h c) (k, p, n'))).
    { apply hset_upd_at; [lia| |].
      - pose proof (hs_rel_nth hp _ _ (N.to_nat i) h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF); lia)) as R.
        destruct (nth (N.to_nat i) (mv_h c) (0, 0, 0)) as [[ki pi] ni] eqn:EC. cbn in R. destruct R as (R1 & _ & _ & _).
        split; [rewrite R1, <- nthN_nth; exact Ek|]. rewrite nthN_nth, pws_nth, EC in Ep. exact Ep.
      - intros j Hj. pose proof (hs_rel_nth hp _ _ j h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF); lia)) as R.
        destruct (nth j (mv_h c) (0, 0, 0)) as [[kj pj] nj] eqn:EC. cbn in R. destruct R as (R1 & _ & _ & _).
        intros [Ek' Ep']. apply (FIRST (N.of_nat j) ltac:(lia)).
        + rewrite nthN_nth, Nat2N.id. rewrite <- R1. exact Ek'.
        + rewrite nthN_nth, Nat2N.id, pws_nth, EC. exact Ep'. }
    assert (EH : hset_vmc c k p p n' = hset_c c i k p n') by (unfold hset_vmc, hset_c; rewrite UPD; reflexivity).
    assert (VREL : vm_rel hp PAY CFG (sd_h d (set_nthN i (d_h d) e')) (hset_c c i k p n')).
    { apply vm_rel_hset; [exact REL| cbn; repeat split; try reflexivity; try exact Hp; lia]. }
    assert (VWF : vmc_wf (hset_c c i k p n')) by (rewrite <- EH; apply hset_wf; [exact WFC| unfold zu64; lia| unfold zu64; lia]).
    assert (PWS : pws (hset_c c i k p n') = pws c) by (apply hset_c_pws; [lia| exact Ep]).
     
    eapply evt_mono.
    { eapply (dsl_hset_spec vA c k p p n' m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact V| exact WFC| exact AL| exact VP| exact VB| exact Kr| exact Pr| unfold zu64; lia| unfold zu64; lia| exact MI]. }
    intros ms' (y5 & y6 & y7 & y10 & y15 & y16 & y17 & m' & EMS & MU & WM & MI' & V').
    exists y5, y6, y7, y10, y15, y16, y17, m'. split; [exact EMS|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|].
    split; [rewrite <- EH; exact V'|]. split; [exact VREL|]. split; [exact VWF| exact PWS].
  Qed.
End HsetSite.
