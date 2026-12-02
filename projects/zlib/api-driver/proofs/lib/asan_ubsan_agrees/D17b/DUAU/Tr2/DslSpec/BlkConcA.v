(* RETARGET r1 (                      ,                      , for            ;                   port_r4 +            ): D17b/DUAU/Tr2/DslSpec/BlkConcA.v = the 11-15 ASan+UBSan text D17b/Both/DslSpec/BlkConcA.v (unreplayed       copy, md5         ), image-free. Module paths D17b.Both -> D17b.DUAU.Tr2, and            's one re-point (      ): D17b.Both.DslSpec.ArmBudA2 -> D17b.DUAU.Tr2.ArmBudA (name-compatible: bud_keepA / blk_keepA, the same Section variables and bodies). No statement or proof changed. *)
(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                3 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(*        (seat of             )             THE BOTH TWIN of                             (made by hand: the two
   Require lines of the Both layer's texts, nothing else): it stands over Both/DslSpec/ArmBudA2 and BudConcA. *)
(*        (seat of             )           , A LABELLED TRIAL in F/trial/tc2 (the dsk_blk carrier, step 2, the ASan
   slice): BlkConc on the ASan instance: ArmBudA2.blk_keepA at z_stepD_all / zkillD_def / zkillD_inf over the ASan
   allocator (amallocD RESV, afreeD, psa_so, set_so_psa): the MIRROR of BudConcA. The model lemmas (BudKeepA.KR_op,
   BlkKeepOps.kk_op, BlkKeepPs.kk_op) are generic in the allocator, so this text is BlkConc with the instance
   substituted; each arm's lemma is picked by the arm number (a lazymatch on the literal), as BudConcA does.
   - [blk_keep_ndA]: the arms that file no def stream (BudConcA.bud_ndA);
   - [blk_keep_mutA]: arm 27 alone;
   - [blk_dfA], [blk_keep_dfA]: 3, 5, 7, 8, 9, 11, 12 (no stream fact);
   - [blk_keep_13A], [blk_keep_pushA], [blk_keep_paramsA], [blk_keep_setdictA]: with the stream facts PSd.
   A NEW standalone text; no existing text is touched. No open proof and no assumed statement. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudKeepD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudKeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudKeepB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BudKeepC.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BlkKeepPs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DslSpec Require BudConcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
(* keep the ASan allocator rigid, so that cbn in arm 27 does not unfold it (as BudConcA) *)
Local Opaque amallocD afreeD psa_so set_so_psa.

Section BlkConcA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation BKKA := (ArmBudA.blk_keepA RESV ZSA ZKDA ZKIA).

  (** a KR program keeps dblk *)
  Lemma tall_of_KR_blkA : forall (m : MD PStateA aptrA zt zobj Z) d s, KR m -> dblk d ->
    tall (fun p : (Z * DS) * PStateA => dblk (snd (fst p))) (m d s).
  Proof. intros m d s H KD. exact (KR_dblk m H d s KD). Qed.

  (** the arms that file no def stream *)
  Theorem blk_keep_ndA : forall zsd zsi k, BudConcA.bud_ndA k = true -> BKKA zsd zsi (fun _ => True) k.
  Proof.
    intros zsd zsi k Hk d s B _ _ _ _ KD. apply tall_of_KR_blkA; [| exact KD].
    cbn [dtD_step zlib_targetDA zlib_targetD]. unfold z_stepD.
    destruct (N.eqb_spec k 27) as [->|N27].
    - cbn -[op_mutateD].
      rewrite <- (op_mutate_hand (amallocD RESV) afreeD psa_so set_so_psa).
      exact (KR_op27 (amallocD RESV) afreeD psa_so set_so_psa).
    - destruct k as [|p]; [|repeat (destruct p as [p|p|]; try discriminate Hk)]; cbv beta iota;
        lazymatch goal with
        | |- context [z_stepD_all _ _ _ _ ?k] =>
            lazymatch k with
            | 0%N => exact (KR_op0 (amallocD RESV) afreeD psa_so set_so_psa)
            | 1%N => exact (KR_op1 (amallocD RESV) afreeD psa_so set_so_psa)
            | 2%N => exact (KR_op2 (amallocD RESV) afreeD psa_so set_so_psa)
            | 14%N => exact (KR_op14 (amallocD RESV) afreeD psa_so set_so_psa)
            | 15%N => exact (KR_op15 (amallocD RESV) afreeD psa_so set_so_psa)
            | 16%N => exact (KR_op16 (amallocD RESV) afreeD psa_so set_so_psa)
            | 17%N => exact (KR_op17 (amallocD RESV) afreeD psa_so set_so_psa)
            | 18%N => exact (KR_op18 (amallocD RESV) afreeD psa_so set_so_psa)
            | 19%N => exact (KR_op19 (amallocD RESV) afreeD psa_so set_so_psa)
            | 20%N => exact (KR_op20 (amallocD RESV) afreeD psa_so set_so_psa)
            | 21%N => exact (KR_op21 (amallocD RESV) afreeD psa_so set_so_psa)
            | 22%N => exact (KR_op22 (amallocD RESV) afreeD psa_so set_so_psa)
            | 23%N => exact (KR_op23 (amallocD RESV) afreeD psa_so set_so_psa)
            | 24%N => exact (KR_op24 (amallocD RESV) afreeD psa_so set_so_psa)
            | 25%N => exact (KR_op25 (amallocD RESV) afreeD psa_so set_so_psa)
            | 26%N => exact (KR_op26 (amallocD RESV) afreeD psa_so set_so_psa)
            | 27%N => exfalso; apply N27; reflexivity
            | ?k' => fail 99 "BlkConcA: no lemma for arm" k'
            end
        | |- ?g => fail 99 "BlkConcA: not an arm step" g
        end.
  Qed.

  (** arm 27 alone (the spine's mutate lift) *)
  Theorem blk_keep_mutA : forall zsd zsi, BKKA zsd zsi (fun _ => True) 27%N.
  Proof. intros zsd zsi. apply blk_keep_ndA. reflexivity. Qed.

  (** the deflate arms that need no stream fact for dblk (BlkKeepOps). Set-dictionary (6) is NOT one of them (its
      row needs dsk_rdi): blk_keep_setdictA below *)
  Definition blk_dfA (k : N) : bool :=
    match k with
    | 3%N | 5%N | 7%N | 8%N | 9%N | 11%N | 12%N => true
    | _ => false
    end.

  Theorem blk_keep_dfA : forall zsd zsi k, blk_dfA k = true -> BKKA zsd zsi (fun _ => True) k.
  Proof.
    intros zsd zsi k Hk d s B _ _ _ _ KD.
    cbn [dtD_step zlib_targetDA zlib_targetD]. unfold z_stepD.
    destruct (N.eqb_spec k 27) as [->|N27]; [discriminate Hk|].
    destruct k as [|p]; [discriminate Hk|].
    repeat (destruct p as [p|p|]; try discriminate Hk); cbv beta iota;
      lazymatch goal with
      | |- context [z_stepD_all _ _ _ _ ?k] =>
          lazymatch k with
          | 3%N => exact (kk_op3 (amallocD RESV) afreeD psa_so set_so_psa d s KD)
          | 5%N => exact (kk_op5 (amallocD RESV) afreeD psa_so set_so_psa d s KD)
          | 7%N => exact (kk_op7 (amallocD RESV) afreeD psa_so set_so_psa d s KD)
          | 8%N => exact (kk_op8 (amallocD RESV) afreeD psa_so set_so_psa d s KD)
          | 9%N => exact (kk_op9 (amallocD RESV) afreeD psa_so set_so_psa d s KD)
          | 11%N => exact (kk_op11 (amallocD RESV) afreeD psa_so set_so_psa d s KD)
          | 12%N => exact (kk_op12 (amallocD RESV) afreeD psa_so set_so_psa d s KD)
          | ?k' => fail 99 "BlkConcA: no lemma for arm" k'
          end
      | |- ?g => fail 99 "BlkConcA: not an arm step" g
      end.
  Qed.

  (** reset 13: with the stream facts [PSd] (BlkKeepPs.kk_op13) *)
  Theorem blk_keep_13A : forall zsd zsi, BKKA zsd zsi PSd 13%N.
  Proof.
    intros zsd zsi d s B HB DI PS BD KD.
    change (dtD_step (zlib_targetDA RESV ZSA ZKDA ZKIA zsd zsi) 13%N d s) with (ZSA 13%N d s).
    apply (kk_op13 (amallocD RESV) afreeD psa_so set_so_psa B HB d s).
    split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
  Qed.

  (** push 10 *)
  Theorem blk_keep_pushA : forall zsd zsi, BKKA zsd zsi PSd 10%N.
  Proof.
    intros zsd zsi d s B HB DI PS BD KD.
    change (dtD_step (zlib_targetDA RESV ZSA ZKDA ZKIA zsd zsi) 10%N d s) with (ZSA 10%N d s).
    apply (kk_op10 (amallocD RESV) afreeD psa_so set_so_psa B HB d s).
    split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
  Qed.

  (** params 4: THE ARM THE CARRIER IS FOR *)
  Theorem blk_keep_paramsA : forall zsd zsi, BKKA zsd zsi PSd 4%N.
  Proof.
    intros zsd zsi d s B HB DI PS BD KD.
    change (dtD_step (zlib_targetDA RESV ZSA ZKDA ZKIA zsd zsi) 4%N d s) with (ZSA 4%N d s).
    apply (kk_op4 (amallocD RESV) afreeD psa_so set_so_psa B HB d s).
    split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
  Qed.

  (** set-dictionary 6 *)
  Theorem blk_keep_setdictA : forall zsd zsi, BKKA zsd zsi PSd 6%N.
  Proof.
    intros zsd zsi d s B HB DI PS BD KD.
    change (dtD_step (zlib_targetDA RESV ZSA ZKDA ZKIA zsd zsi) 6%N d s) with (ZSA 6%N d s).
    apply (kk_op6 (amallocD RESV) afreeD psa_so set_so_psa B HB d s).
    split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
  Qed.
End BlkConcA.
