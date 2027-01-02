(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag P_u16_u64 PA_model.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_mut.                                
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition tune_lineO (g l n c rcx : Z) : list Z :=
  s"def_tune g=" ++ sdecZ g ++ s" l=" ++ sdecZ l ++ s" n=" ++ sdecZ n ++ s" c=" ++ sdecZ c ++ s" rc=" ++ sdecZ rcx ++ nl.
Lemma tune_lineO_len : forall g l n c rcx, 1 <= zlength (tune_lineO g l n c rcx) <= 239.
Proof.
  intros g l n c rcx. unfold tune_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length g) as L1. pose proof (sdecZ_length l) as L2. pose proof (sdecZ_length n) as L3.
  pose proof (sdecZ_length c) as L4. pose proof (sdecZ_length rcx) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ g). generalize dependent (sdecZ l). generalize dependent (sdecZ n). generalize dependent (sdecZ c).
  generalize dependent (sdecZ rcx). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma tune_lineO_bytes : forall g l n c rcx, Forall (fun ch => 0 <= ch < 256) (tune_lineO g l n c rcx).
Proof.
  intros g l n c rcx. unfold tune_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Definition a5o_c1 (c : vmc) (P : list byte) : vmc := set_pc c (PA_mut.u16_pc c P).
Definition a5o_c2 (c : vmc) (P : list byte) : vmc := set_pc (a5o_c1 c P) (PA_mut.u16_pc (a5o_c1 c P) P).
Definition a5o_c3 (c : vmc) (P : list byte) : vmc := set_pc (a5o_c2 c P) (PA_mut.u16_pc (a5o_c2 c P) P).
Definition a5o_c4 (c : vmc) (P : list byte) : vmc := set_pc (a5o_c3 c P) (u8_pc (a5o_c3 c P)).
Definition a5o_dr (d : DS) : DS :=
  snd (A26D.choiceD 128 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 d))))))).

Lemma tune_reads_simO : forall hp (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d ->
  let P := to_bytes (d_prog d) in
  vm_rel hp PAY CFG (a5o_dr d) (a5o_c4 c P) /\ vm_wf (a5o_dr d) /\ dkeep d (a5o_dr d) /\ prstep d (a5o_dr d)
  /\ Z.of_N (fst (A26D.boundedD 258 d)) = PA_mut.u16_val c P mod 259
  /\ Z.of_N (fst (A26D.boundedD 258 (snd (A26D.boundedD 258 d)))) = PA_mut.u16_val (a5o_c1 c P) P mod 259
  /\ Z.of_N (fst (A26D.boundedD 258 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 d)))))) = PA_mut.u16_val (a5o_c2 c P) P mod 259
  /\ 1 + Z.of_N (fst (A26D.choiceD 128 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 (snd (A26D.boundedD 258 d))))))))
       = 1 + u8_val (a5o_c3 c P) P mod 128.
Proof.
  intros hp PAY CFG d c REL WF P.
  assert (BSTEP : forall (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d ->
            Z.of_N (fst (A26D.boundedD 258 dd)) = PA_mut.u16_val cc P mod 259
            /\ vm_rel hp PAY CFG (snd (A26D.boundedD 258 dd)) (set_pc cc (PA_mut.u16_pc cc P))
            /\ vm_wf (snd (A26D.boundedD 258 dd)) /\ dkeep dd (snd (A26D.boundedD 258 dd)) /\ prstep dd (snd (A26D.boundedD 258 dd))
            /\ d_prog (snd (A26D.boundedD 258 dd)) = d_prog d).
  { intros dd cc R W EP. pose proof (PA_mut.u16_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (PA_mut.u16D_prstep dd) as PS.
    unfold A26D.boundedD. destruct (A26D.u16D dd) as [x d1]. cbn [fst snd] in A, R1, W1, K1, PS |- *.
    change (DslState.DSL_BUF_MAX Lz) with 65536%N. cbn [N.ltb N.compare Pos.compare Pos.compare_cont].
    subst P. rewrite EP in A, R1. rewrite <- A.
    assert (XR : 0 <= x).
    { rewrite A. unfold PA_mut.u16_val. pose proof (u16_bounds (mv_frame_end cc) (to_bytes (d_prog d)) (mv_pc cc)) as B.
      destruct (Z_le_gt_dec (mv_pc cc) (mv_frame_end cc)) as [LE|GT].
      - destruct (B LE) as [B1 _]. lia.
      - unfold u16_fun, obyte. replace (mv_pc cc <? mv_frame_end cc) with false by (symmetry; apply Z.ltb_ge; lia).
        cbn [fst]. replace (mv_pc cc <? mv_frame_end cc) with false by (symmetry; apply Z.ltb_ge; lia). cbn. lia. }
    split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|].
    split; [exact PS|]. destruct K1 as [X _]. congruence. }
  assert (CSTEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d -> (n =? 0)%N = false ->
            fst (A26D.choiceD n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ vm_rel hp PAY CFG (snd (A26D.choiceD n dd)) (set_pc cc (u8_pc cc))
            /\ vm_wf (snd (A26D.choiceD n dd)) /\ dkeep dd (snd (A26D.choiceD n dd)) /\ prstep dd (snd (A26D.choiceD n dd))).
  { intros n dd cc R W EP Hn. pose proof (u8_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (u8D_prstep dd) as PS.
    unfold A26D.choiceD. destruct (A26D.u8D dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
    split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1| exact PS]. }
  destruct (BSTEP d c REL WF eq_refl) as (F1 & R1 & W1 & K1 & S1 & E1).
  destruct (BSTEP _ _ R1 W1 E1) as (F2 & R2 & W2 & K2 & S2 & E2).
  destruct (BSTEP _ _ R2 W2 E2) as (F3 & R3 & W3 & K3 & S3 & E3).
  destruct (CSTEP 128%N _ _ R3 W3 E3 eq_refl) as (F4 & R4 & W4 & K4 & S4).
  change (set_pc c (PA_mut.u16_pc c P)) with (a5o_c1 c P) in *.
  change (set_pc (a5o_c1 c P) (PA_mut.u16_pc (a5o_c1 c P) P)) with (a5o_c2 c P) in *.
  change (set_pc (a5o_c2 c P) (PA_mut.u16_pc (a5o_c2 c P) P)) with (a5o_c3 c P) in *.
  change (set_pc (a5o_c3 c P) (u8_pc (a5o_c3 c P))) with (a5o_c4 c P) in *.
  pose proof (u8_val_range (a5o_c3 c P) P) as B7.
  unfold a5o_dr. rewrite F1, F2, F3, F4.
  split; [exact R4|]. split; [exact W4|].
  split; [eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| eapply dkeep_trans; [exact K3| exact K4]]]|].
  split; [eapply PA_mut.prstep_trans; [exact S1| eapply PA_mut.prstep_trans; [exact S2| eapply PA_mut.prstep_trans; [exact S3| exact S4]]]|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
Qed.

 
Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
