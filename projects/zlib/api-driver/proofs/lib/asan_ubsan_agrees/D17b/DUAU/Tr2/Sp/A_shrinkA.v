(*                        (                         import chain,                   ; AU r2 pin         ):
                                =            's               (                        ) of the placed ASan r2
   D17b/DUA/Tr2/Sp/A_shrinkA.v (                    ; 0 replay lines; relabel_au: 3 path rewrites, 0 REVIEW lines),
   unchanged otherwise: no image literal. Same names and statements.
   ASan r2 history (           ):           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Sp/A_shrinkA.v. *)
(*         (ASan LU_SHRINK_A,           ;                   "cite LU_SHRINK_A as a NAMED law in U's shape over
   librepAx ... its proof goes beside the other LU_*_A"): THE FEWER-BLOCKS LAW of the ASan library representation
   (LibRepA.librepAx), the twin of        's                         , for an in-place call that frees some of its
   stream's blocks (inflateReset2's window: A_refileIS (F)): slot i's entry is replaced by one naming the old ids minus
   [F] (up to permutation), the table and the library's block list lose the [F] entries, the memory changed only inside
   slot i's footprint. LibRepAP.lu_replaceA and lu_killA in one, from their pieces. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).

Section ShrinkA.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.

  (** the law, in LU_REPLACE_A / LU_KILL_A's form *)
  Definition LU_SHRINK_A : Prop := rep_lawsA srep_defA srep_infA trepA tfpA ->
    forall m m' d ps LA LBL HA i e' pv' (F : list N),
      librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA -> (i < 16)%nat -> List.NoDup (map fst (d_blocks d)) ->
      Permutation (obj_blksA (h_p (nth i (d_h d) h_empty))) (F ++ obj_blksA (h_p e')) ->
      keepsA m m' (fun a => statics_rngA a \/ tfpA (d_t d) LA HA a
                            \/ (exists j, (j < 16)%nat /\ j <> i
                                          /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)) ->
      slot_repA srep_defA srep_infA m' (bmapA (bremsA F (d_blocks d)) (lremsA F (d_blocks d) LBL)) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strmA pv' a -> tfpA (d_t d) LA HA a -> False) ->
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->
      zt_slot_okA (d_t d) e' ->
      bytes_tfp_newA (tfpA (d_t d) LA HA) pv' e' ->
      librepAx srep_defA srep_infA trepA tfpA m' (sd_blocks (sd_h d (set_nth i (d_h d) e')) (bremsA F (d_blocks d)))
               (set_nth i ps pv') LA (lremsA F (d_blocks d) LBL) HA.

  Theorem lu_shrinkA : LU_SHRINK_A.
  Proof.
    intros RL m m' d ps LA LBL HA i e' pv' F (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT)
           Hi ND HF AG SR' APn NW ZOK BTn.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
    pose proof (LibRepAP.ztinvA_set d i e' ZI ZOK) as ZI'.
    assert (NDs : List.NoDup (slots_blksA (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact ND]).
    assert (OWN : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blksA (h_p (nth j (d_h d) h_empty))) -> ~ In b F).
    { intros j b Hj NE Hb HbF. apply (LibRepAP.slots_disjointA (d_h d) j i b NDs NE ltac:(lia) ltac:(lia) Hb).
      eapply Permutation_in; [symmetry; exact HF| apply in_or_app; left; exact HbF]. }
    unfold librepAx. cbn [d_t d_blocks d_h sd_h sd_blocks]. rewrite !length_set_nth.
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|]]]]]]]];
      [| | | | | intros j a Hj HLj Hs; destruct (Nat.eq_dec j i) as [->|NE];
                 [rewrite nth_set_nth_same in HLj by lia; rewrite nth_set_nth_same in Hs by lia; exact (APn HLj a Hs)
                 | rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE; exact (AP j a Hj HLj Hs)]
                | split; [apply LibRepAP.words_apartA_set; [exact DW| exact H16| exact P16| exact NW]| split; [exact ZI'|]]].
    - assert (K : forall X cs, rw_cells psegs m X cs -> (forall a, X <= a < X + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                    rw_cells psegs m' X cs).
      { intros X cs RW IN. eapply LibRepAP.rw_cells_keepA; [exact RW|]. intros a Ha0 Ha1. apply (AG a Ha0). left. apply IN. exact Ha1. }
      destruct ST as [((armed & Har & RA) & (w1 & R1) & (w2 & R2) & (w3 & R3) & (w4 & R4)) FA].
      split; [split; [exists armed; split; [exact Har|]| split; [exists w1| split; [exists w2| split; [exists w3| exists w4]]]]|];
        (apply K; [assumption|]); intros a Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
        unfold statics_rngA; lia.
    - eapply TRF; [exact TR|]. intros a Ha0 Ha. apply (AG a Ha0). right; left. exact Ha.
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. exact SR'.
      + rewrite !nth_set_nth_other by exact NE. eapply (LibRepAP.slot_repA_map srep_defA srep_infA SDM SIM).
        * eapply (LibRepAP.slot_repA_frame srep_defA srep_infA SDF SIF); [apply SL; exact Hj|].
          intros a Ha0 Ha. apply (AG a Ha0). right; right. exists j. auto.
        * intros b Hb. apply LibRepAP.bmapA_rems; [exact ND| exact (OWN j b Hj NE Hb)| exact LB].
    - apply LibRepAP.lbl_relA_rems. exact LB.
    - apply (LibRepAP.bremsA_frees_perm F).
      pose proof (LibRepAP.slots_blksA_set_nth (d_h d) i e' ltac:(lia)) as P.
      set (OB := obj_blksA (h_p (nth i (d_h d) h_empty))) in *.
      set (S' := slots_blksA (set_nth i (d_h d) e')) in *.
      assert (Q : Permutation ((F ++ S') ++ obj_blksA (h_p e')) (slots_blksA (d_h d) ++ obj_blksA (h_p e'))).
      { etransitivity; [rewrite <- app_assoc; apply Permutation_app_swap_app|].
        etransitivity; [apply Permutation_app_head; symmetry; exact HF|]. exact P. }
      apply Permutation_app_inv_r in Q.
      etransitivity; [exact PM|]. symmetry. exact Q.
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. rewrite nth_set_nth_same in Hs by lia. unfold bytes_tfp_newA in BTn.
        destruct HBj as [E|E]; rewrite E in BTn; exact (BTn a Hs).
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
  Qed.
End ShrinkA.
