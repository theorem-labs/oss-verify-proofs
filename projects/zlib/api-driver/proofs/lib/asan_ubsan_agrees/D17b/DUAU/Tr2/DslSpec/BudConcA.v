(* RETARGET r1 (                      ,                      , for            ;                   port_r4 +            ): D17b/DUAU/Tr2/DslSpec/BudConcA.v = the 11-15 ASan+UBSan text D17b/Both/DslSpec/BudConcA.v (unreplayed       copy, md5         ), image-free. Module paths D17b.Both -> D17b.DUAU.Tr2, and            's one re-point (      ): D17b.Both.DslSpec.ArmBudA2 -> D17b.DUAU.Tr2.ArmBudA (name-compatible: bud_keepA / blk_keepA, the same Section variables and bodies). No statement or proof changed. *)
(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                2 border Require(s) re-pointed at the twin's D17b/ texts, 5 line(s) changed; nothing else differs *)
(* b6 DRAFT, UNBUILT: both twin of                    (template md5         ); made by                         *)
(*         (C-ASan part 2, DRAFT,           ): BudConc on the ASan instance: ArmBudA2.bud_keepA at
   z_stepD_all / zkillD_def / zkillD_inf over the ASan allocator (amallocD RESV, afreeD, psa_so, set_so_psa). The model
   lemmas (BudKeepA.KR_op*, BudKeepB.kb_op*, BudKeepC.kb_op4 / kb_op10) are generic in the allocator, so this file is
   BudConc with the instance substituted. Each arm's lemma is picked by the arm number (a lazymatch on the literal), not
   by trying them in turn: a lemma for the wrong arm does not fail fast on this instance (BudConc's first [exact ..]
   ran past 300 s here). *)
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

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
(* keep the ASan allocator rigid, so that cbn in arm 27 does not unfold it *)
Local Opaque OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.

Section BudConcA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation ZSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.z_stepD_all (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa).
  #[local] Abbreviation ZKDA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.zkillD_def (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD).
  #[local] Abbreviation ZKIA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.zkillD_inf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD).
  #[local] Abbreviation BKA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV ZSA ZKDA ZKIA).

  (** a KR program keeps every budget, one frame up *)
  Lemma tall_of_KRA : forall (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z) d s B, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudKeepD.KR m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudDef.dbud B d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Keeps.tall (fun p : (Z * DS) * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudDef.dbud (B + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudDef.BUD_W) (snd (fst p))) (m d s).
  Proof.
    intros m d s B H BD. eapply tall_mono; [exact (KR_dbud m B H d s BD)|]. cbn. intros p Hp.
    eapply dbud_mono; [exact Hp| unfold BUD_W; lia].
  Qed.

  (** the arms that file no def stream *)
  Definition bud_ndA (k : N) : bool :=
    match k with
    | 0%N | 1%N | 2%N | 14%N | 15%N | 16%N | 17%N | 18%N | 19%N | 20%N | 21%N | 22%N | 23%N | 24%N | 25%N | 26%N
    | 27%N => true
    | _ => false
    end.

  Theorem bud_keep_ndA : forall zsd zsi k, bud_ndA k = true -> BKA zsd zsi (fun _ => True) k.
  Proof.
    intros zsd zsi k Hk d s B _ _ _ BD. apply tall_of_KRA; [| exact BD].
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
            | ?k' => fail 99 "BudConcA: no lemma for arm" k'
            end
        | |- ?g => fail 99 "BudConcA: not an arm step" g
        end.
  Qed.

  (** arm 27 alone (the spine's mutate lift) *)
  Theorem bud_keep_mutA : forall zsd zsi, BKA zsd zsi (fun _ => True) 27%N.
  Proof. intros zsd zsi. apply bud_keep_ndA. reflexivity. Qed.

  (** the deflate arms that need no stream fact (BudKeepB).  zlib 1.4 (      ,           ): without reset (13), as
      BudConc.bud_df *)
  Definition bud_dfA (k : N) : bool :=
    match k with
    | 3%N | 5%N | 6%N | 7%N | 8%N | 9%N | 11%N | 12%N => true
    | _ => false
    end.

  Theorem bud_keep_dfA : forall zsd zsi k, bud_dfA k = true -> BKA zsd zsi (fun _ => True) k.
  Proof.
    intros zsd zsi k Hk d s B HB _ _ BD.
    assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [dtD_step zlib_targetDA zlib_targetD]. unfold z_stepD.
    destruct (N.eqb_spec k 27) as [->|N27]; [discriminate Hk|].
    destruct k as [|p]; [discriminate Hk|].
    repeat (destruct p as [p|p|]; try discriminate Hk); cbv beta iota;
      lazymatch goal with
      | |- context [z_stepD_all _ _ _ _ ?k] =>
          lazymatch k with
          | 3%N => exact (kb_op3 (amallocD RESV) afreeD psa_so set_so_psa B H0 d s BD)
          | 5%N => exact (kb_op5 (amallocD RESV) afreeD psa_so set_so_psa B H0 d s BD)
          | 6%N => exact (kb_op6 (amallocD RESV) afreeD psa_so set_so_psa B H0 d s BD)
          | 7%N => exact (kb_op7 (amallocD RESV) afreeD psa_so set_so_psa B H0 d s BD)
          | 8%N => exact (kb_op8 (amallocD RESV) afreeD psa_so set_so_psa B H0 d s BD)
          | 9%N => exact (kb_op9 (amallocD RESV) afreeD psa_so set_so_psa B H0 d s BD)
          | 11%N => exact (kb_op11 (amallocD RESV) afreeD psa_so set_so_psa B H0 d s BD)
          | 12%N => exact (kb_op12 (amallocD RESV) afreeD psa_so set_so_psa B H0 d s BD)
          | ?k' => fail 99 "BudConcA: no lemma for arm" k'
          end
      | |- ?g => fail 99 "BudConcA: not an arm step" g
      end.
  Qed.

  (** arm 13 alone (A13_resetA's lift).  zlib 1.4 (      ,           ): with the stream facts [PSd]
      (BudKeepC.kb_op13); its citer (ZdBudLiftA.LIFT_A13) passes MPS_A as push does *)
  Theorem bud_keep_13A : forall zsd zsi, BKA zsd zsi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 13%N.
  Proof.
    intros zsd zsi d s B HB DI PS BD.
    change (dtD_step (zlib_targetDA RESV ZSA ZKDA ZKIA zsd zsi) 13%N d s) with (ZSA 13%N d s).
    apply (kb_op13 (amallocD RESV) afreeD psa_so set_so_psa B HB d s).
    split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]].
  Qed.

  (** push (BudKeepC): every def slot's stream has its facts ([PSd]); the byte facts come from dinv *)
  Theorem bud_keep_pushA : forall zsd zsi, BKA zsd zsi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 10%N.
  Proof.
    intros zsd zsi d s B HB DI PS BD.
    change (dtD_step (zlib_targetDA RESV ZSA ZKDA ZKIA zsd zsi) 10%N d s) with (ZSA 10%N d s).
    apply (kb_op10 (amallocD RESV) afreeD psa_so set_so_psa B HB d s).
    split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]].
  Qed.

  (** params (BudKeepC): the same facts *)
  Theorem bud_keep_paramsA : forall zsd zsi, BKA zsd zsi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudKeepC.PSd 4%N.
  Proof.
    intros zsd zsi d s B HB DI PS BD.
    change (dtD_step (zlib_targetDA RESV ZSA ZKDA ZKIA zsd zsi) 4%N d s) with (ZSA 4%N d s).
    apply (kb_op4 (amallocD RESV) afreeD psa_so set_so_psa B HB d s).
    split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]].
  Qed.
End BudConcA.
