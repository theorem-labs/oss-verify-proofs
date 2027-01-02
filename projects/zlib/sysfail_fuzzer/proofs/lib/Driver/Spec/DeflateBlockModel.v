(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkLiftA ZArmsModelSA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudKeepC BlkKeepPs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA DslZlibDS DriverLoopModel DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkKeepD BudKeepA Keep13S KeepGzMiscS KeepGzWrS
    KeepGzS ZArmsD ZArmsGen SpinePureSA GzRunsKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS ArmsGzqS GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BlkKeepOps.
Local Open Scope Z_scope.

Local Lemma nth_empty n i : nthN i (repeat (@h_empty DslZlibS.zobj) n) h_empty = h_empty.
Proof.
  revert i. induction n as [|n IH]; intro i; cbn; [reflexivity|].
  destruct (i=?0)%N; [reflexivity|apply IH].
Qed.

Lemma fresh {S P} (target : DslTargetD S P DslZlibS.zt DslZlibS.zobj)
  config payload repeats terse step_max out sched alloc calls blocks t :
  dblk (fresh_dstate target config payload repeats terse step_max out sched alloc calls blocks t).
Proof.
  apply dblk_nil_like. intros i z ds.
  cbn [fresh_dstate d_h]. rewrite repeatN_repeat.
  rewrite nth_empty. discriminate.
Qed.

Lemma initial {S P} (target : DslTargetD S P DslZlibS.zt DslZlibS.zobj) bitmap config payload :
  dblk (init_dstate target bitmap config payload).
Proof. apply fresh. Qed.

Theorem params {rc : runConstT} resv sc :
  blk_keepSA resv (ZSTEPSA resv sc) (ZKDA resv) (ZKIA resv) (ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS BudKeepC.PSd 4%N.
Proof.
  intros d s B bound inv streams budget block.
  exact (BlkKeepPs.kk_op4 (amallocD resv) afreeD psa_so set_so_psa B bound d s
    (conj (conj budget (conj streams (conj (ArmSpecSA.di_bytes _ inv) (VmRepA.vw_prog _ (ArmSpecSA.di_wf _ inv))))) block)).
Qed.


Local Notation DS := (dstate aptr DslZlibS.zt DslZlibS.zobj).
Local Notation ready d := ((BudKeepC.PSd d /\ BudKeepC.SB d) /\ dblk d).

Definition blocks (hs:list (handle DslZlibS.zobj)) : Prop :=
  forall i z ds, h_p (nthN i hs h_empty)=Some (DslZlibS.ZO_def z ds) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.

Definition slots hs := DriverGzipFrames.slots hs /\ blocks hs.

Lemma empty_slots (d:DS) : SpinePureSA.slots_empty d -> slots (d_h d).
Proof.
  intro empty. split; [exact (DriverGzipFrames.empty d empty)|].
  unfold SpinePureSA.slots_empty in empty. rewrite empty,repeatN_repeat.
  intros i z ds live;rewrite nth_empty in live;discriminate.
Qed.

 
Lemma budget (d:DS) : exists B, BUD_F<=B /\ dbud B d.
Proof.
  set (span:=fun e => match h_p e with
    | Some (DslZlibS.ZO_def _ ds) => ds_strstart ds-ds_block_start ds+ds_lookahead ds
    | _ => 0 end).
  assert (bound:forall es, exists B, BUD_F<=B /\ forall e, In e es -> span e<=B).
  { induction es as [|e es IH]; [exists BUD_F; split; [lia|intros x []]|].
    destruct IH as (B & floor & old). exists (Z.max B (span e)). split; [lia|].
    intros x [->|inside]; [lia|specialize (old x inside);lia]. }
  destruct (bound (d_h d)) as (B & floor & covered). exists B. split; [exact floor|].
  intros i z ds live. rewrite nthN_nth in live.
  destruct (lt_dec (N.to_nat i) (length (d_h d))) as [in_table|outside].
  - specialize (covered _ (nth_In (d_h d) h_empty in_table)). unfold span in covered. now rewrite live in covered.
  - rewrite nth_overflow in live by lia. discriminate.
Qed.

Section Frames.
Context {rc:runConstT} (resv:list (Z*Z)) (sc:Z).
Local Notation step := (ZSTEPSA resv sc).
Local Notation target := (DslZlibDSA.zlib_targetSA resv step (ZKDA resv) (ZKIA resv) (ZKGA resv)
  ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS).
Local Notation dm := (amallocD resv).

Local Lemma low k : (k<=26)%N -> dT (fun d=>ready d) (step k) (fun _=>dblk).
Proof.
  intros limit d s [[streams bytes] block]. destruct (budget d) as (B & floor & fits).
  destruct k as [|p];[|do 5 (try (destruct p as [p|p|]); try (exfalso;lia))].
  all: lazymatch goal with |- tall _ (step ?k ?d ?s) =>
    let theorem := lazymatch k with
    | 0%N => constr:(BudKeepA.KR_op0 dm afreeD psa_so set_so_psa)
    | 1%N => constr:(BudKeepA.KR_op1 dm afreeD psa_so set_so_psa)
    | 2%N => constr:(BudKeepA.KR_op2 dm afreeD psa_so set_so_psa)
    | 3%N => constr:(BlkKeepOps.kk_op3 dm afreeD psa_so set_so_psa)
    | 4%N => constr:(BlkKeepPs.kk_op4 dm afreeD psa_so set_so_psa)
    | 5%N => constr:(BlkKeepOps.kk_op5 dm afreeD psa_so set_so_psa)
    | 6%N => constr:(BlkKeepPs.kk_op6 dm afreeD psa_so set_so_psa)
    | 7%N => constr:(BlkKeepOps.kk_op7 dm afreeD psa_so set_so_psa)
    | 8%N => constr:(BlkKeepOps.kk_op8 dm afreeD psa_so set_so_psa)
    | 9%N => constr:(BlkKeepOps.kk_op9 dm afreeD psa_so set_so_psa)
    | 10%N => constr:(BlkKeepPs.kk_op10 dm afreeD psa_so set_so_psa)
    | 11%N => constr:(BlkKeepOps.kk_op11 dm afreeD psa_so set_so_psa)
    | 12%N => constr:(BlkKeepOps.kk_op12 dm afreeD psa_so set_so_psa)
    | 13%N => constr:(Keep13S.kk_op13_r2S dm afreeD psa_so set_so_psa)
    | 14%N => constr:(BudKeepA.KR_op14 dm afreeD psa_so set_so_psa)
    | 15%N => constr:(BudKeepA.KR_op15 dm afreeD psa_so set_so_psa)
    | 16%N => constr:(BudKeepA.KR_op16 dm afreeD psa_so set_so_psa)
    | 17%N => constr:(BudKeepA.KR_op17 dm afreeD psa_so set_so_psa)
    | 18%N => constr:(BudKeepA.KR_op18 dm afreeD psa_so set_so_psa)
    | 19%N => constr:(BudKeepA.KR_op19 dm afreeD psa_so set_so_psa)
    | 20%N => constr:(BudKeepA.KR_op20 dm afreeD psa_so set_so_psa)
    | 21%N => constr:(BudKeepA.KR_op21 dm afreeD psa_so set_so_psa)
    | 22%N => constr:(BudKeepA.KR_op22 dm afreeD psa_so set_so_psa)
    | 23%N => constr:(BudKeepA.KR_op23 dm afreeD psa_so set_so_psa)
    | 24%N => constr:(BudKeepA.KR_op24 dm afreeD psa_so set_so_psa)
    | 25%N => constr:(BudKeepA.KR_op25 dm afreeD psa_so set_so_psa)
    | 26%N => constr:(BudKeepA.KR_op26 dm afreeD psa_so set_so_psa)
    end in first [exact (theorem B floor d s (conj (conj fits (conj streams bytes)) block))
                 |exact (theorem d s block)
                 |exact (BlkKeepD.KR_dblk _ theorem d s block)]
  end.
Qed.

Local Lemma upper k : (28<=k<59)%N -> KR (step k).
Proof.
  intros limit. destruct k as [|p]; [lia|].
  do 6 (try (destruct p as [p|p|]); try (exfalso;lia)).
  all: cbv beta iota delta [ZSTEPSA z_stepSA_all N.leb N.compare Pos.compare Pos.compare_cont].
  all: lazymatch goal with |- KR ?program =>
    let rec head f := lazymatch f with ?g ?x => head g | _ => unfold f end in head program end.
  all: try unfold GzPutArmsS.gz_of, GzPutArmsS.gz_hstore.
  all: try unfold ArmsGzqS.gzq_handle.
  all: try unfold GzCloseArmS.gzc_call.
  all: first [solve [KeepGzMiscS.kr_gzp] | solve [KeepGzWrS.kr_gzw] | solve [KeepGzS.kr_gzx]].
Qed.

Lemma call k : (k<59)%N -> dT (fun d=>ready d) (dtD_step target k) (fun _=>dblk).
Proof.
  intros limit. destruct (N.eq_dec k 27) as [->|other].
  - intros d s [_ block]. apply BlkKeepD.KR_dblk; [|exact block].
    cbn [dtD_step DslZlibDSA.zlib_targetSA DslZlibDS.zlib_targetS DslZlibDS.zlib_targetS_e].
    unfold DslZlibDS.z_stepS. replace (27=?27)%N with true by reflexivity.
    cbv beta iota. unfold DslZlibDS.op_mutateS. KeepGzS.kr_gzx.
  - cbn [dtD_step DslZlibDSA.zlib_targetSA DslZlibDS.zlib_targetS DslZlibDS.zlib_targetS_e].
    unfold DslZlibDS.z_stepS. apply N.eqb_neq in other. rewrite other.
    destruct (28<=?k)%N eqn:hi.
    + apply N.leb_le in hi. intros d s [_ block]. apply BlkKeepD.KR_dblk; [|exact block].
      pose proof (upper k ltac:(lia)) as preserves. repeat first [exact preserves | KeepGzS2.kr_gz_step].
    + apply N.leb_gt in hi. apply low. apply N.eqb_neq in other. lia.
Qed.

Lemma frame : dT (fun d=>ready d) (frame_iterD psa_so set_so_psa target) (fun _=>dblk).
Proof.
  unfold frame_iterD. eapply dT_bind with (R:=fun _ d=>ready d).
  - apply dT_pure. intros d H. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc] fe];exact H.
  - intros raw. eapply dT_bind with (R:=fun _ d=>ready d); [apply dT_modify; intros d H;exact H|].
    intros []. eapply dT_bind with (R:=fun _ d=>dblk d); [|intros []; apply dT_modify;intros d H;exact H].
    destruct (raw=?DSL_OP_VM).
    + intros d s [_ block]. eapply tall_mono.
      * exact (DriverLoopModel.dsl_vopD_vfT resv step (ZKDA resv) (ZKIA resv) (ZKGA resv)
          ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS d d s eq_refl).
      * intros [[u dx] sx] facts. cbn [fst snd]. eapply dblk_eqh; [exact block|exact (SpinePureSA.vf_h _ _ _ _ _ facts)].
    + eapply dT_bind with (R:=fun _ d=>ready d); [apply dT_modify;intros d H;exact H|].
      intros []. eapply dT_bind with (R:=fun _ d=>dblk d); [apply call,N.mod_lt;discriminate|].
      intros r. apply dT_modify. intros d H. cbv beta zeta.
      destruct (norm_rc r=?DSL_OK), (norm_rc r=?DSL_LIBERR);exact H.
Qed.

Theorem at_head d : dinv d -> BudKeepC.PSd d -> dblk d ->
  DriverLoopModel.dspecT (DriverLoopModel.atT d) (frame_iterD psa_so set_so_psa target)
    (DriverLoopModel.stT dblk).
Proof.
  intros inv streams block dx s ->.
  exact (frame d s (conj (conj streams (conj (di_bytes d inv) (VmRepA.vw_prog d (di_wf d inv)))) block)).
Qed.
Theorem reached_slots d : dinv d -> BudKeepC.PSd d -> slots (d_h d) ->
  DriverLoopModel.dspecT (DriverLoopModel.atT d) (frame_iterD psa_so set_so_psa target)
    (DriverLoopModel.stT (fun dx=>slots (d_h dx))).
Proof.
  intros inv streams [gzip blocks] dx s ->. apply GzRunsKeepD.tall_andr.
  - exact (DriverGzipFrames.at_head resv sc d gzip d s eq_refl).
  - exact (at_head d inv streams blocks d s eq_refl).
Qed.
End Frames.
