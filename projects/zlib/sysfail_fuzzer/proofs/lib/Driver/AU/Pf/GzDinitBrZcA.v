(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate Api14.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2 ExecF NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinitSimS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DSA := (dstate aptrA zt zobj).

Section GzDinitModelA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

   
  Lemma zliftZC_unfoldA : forall {A} RNG (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DSA) (a : A)
      (g : zghost) s Q ms,
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    (implMDA RNG (zliftZC (amallocD RESV) afreeD req garb m d) s Q ms <->
     implMDA RNG (bindD (replayD (amallocD RESV) afreeD (rev (zg_log g)))
                   (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 (zg_tick g)))
                     (fun _ => bindD (if has_deny (zg_log g)
                                      then modifyD (fun d0 => sd_t d0 (zt_set_errno (d_t d0) DslZlibS.ENOMEM))
                                      else retD tt)
                       (fun _ => retD a))) d) s Q ms).
  Proof.
    intros A RNG req garb m d a g s Q ms E. rewrite !ZliftSKitA.implMDA_is_implMF. unfold zliftZC. split; intros H0.
    - apply ZliftSKitF.implMF_get_r in H0. cbv beta in H0. rewrite E in H0. exact H0.
    - apply ZliftSKitF.implMF_get_l. cbv beta. rewrite E. exact H0.
  Qed.

  

  Lemma zliftZC_of_zliftD_anyA : forall {A} RNG (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DSA)
      (a : A) (g : zghost) s (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) ms,
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    implMDA RNG (zliftD (amallocD RESV) afreeD req garb m d) s
      (fun r s' RNG' ms' => Q (fst r, if has_deny (zg_log g)
                                      then sd_t (snd r) (zt_set_errno (d_t (snd r)) DslZlibS.ENOMEM) else snd r)
                              s' RNG' ms') ms ->
    implMDA RNG (zliftZC (amallocD RESV) afreeD req garb m d) s Q ms.
  Proof.
    intros A RNG req garb m d a g s Q ms E H.
    apply (proj1 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req garb m d a g RNG s _ ms E)) in H.
    apply (proj2 (zliftZC_unfoldA RNG req garb m d a g s Q ms E)).
    rewrite ZliftSKitA.implMDA_is_implMF in H |- *.
    eapply ZliftSKitF.implMF_bind_contP; [| exact H|].
    { eapply ZcLift.mleaves_mono; [apply ZcLift.replayD_leaves| intros; exact I]. }
    intros u d' s' RNG' ms' _ H'. apply ZliftSKitF.implMF_modify_r in H'. apply ZliftSKitF.implMF_modify_l.
    cbv beta in H' |- *.
    destruct (has_deny (zg_log g)).
    - apply ZliftSKitF.implMF_modify_l. exact H'.
    - exact H'.
  Qed.

   
  Lemma zliftZC_runeqA : forall {A} RNG (req garb : Z -> Z -> Z) (m1 m2 : zhooks zghost -> SM zghost A) (d : DSA) (a : A)
      (g : zghost) s Q ms,
    m1 (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    m2 (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    implMDA RNG (zliftZC (amallocD RESV) afreeD req garb m1 d) s Q ms ->
    implMDA RNG (zliftZC (amallocD RESV) afreeD req garb m2 d) s Q ms.
  Proof.
    intros A RNG req garb m1 m2 d a g s Q ms E1 E2 H.
    apply (proj1 (zliftZC_unfoldA RNG req garb m1 d a g s Q ms E1)) in H.
    exact (proj2 (zliftZC_unfoldA RNG req garb m2 d a g s Q ms E2) H).
  Qed.

   
  Lemma dinit_modelA : forall RNG (zc : ZCall) (level strategy : Z) (d : DSA) st Q ms,
    implMDA RNG (zliftZC (amallocD RESV) afreeD req_zc G0
                   (fun hk => Deflate.deflateInit2_m hk zc level Z_DEFLATED 31 8 strategy) d) st Q ms ->
    implMDA RNG (zliftS (amallocD RESV) afreeD G0
                   (fun hk => Api14.deflateInit2_14_m (gh_z hk) zc level 8 31 8 strategy) d) st Q ms.
  Proof.
    intros RNG zc level strategy d st Q ms H.
    assert (R0 : GzDinitSimS.dsim_rel (zt_sys (d_t d)) (zt_errno (d_t d)) (gs0 d)
                   (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])).
    { unfold gs0. cbn. repeat split. }
    destruct (GzDinitSimS.dsim_dinit14 G0 _ _ zc level 8 31 8 strategy _ _ R0) as (a & gs' & gz' & ES & ED & R').
    destruct R' as (Ht & Hs & Hc & Hl & Hsy & He).
    assert (ED' : Deflate.deflateInit2_m (hooksD req_zc G0) zc level Z_DEFLATED 31 8 strategy
                    (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, gz')).
    { rewrite <- ZLogCompress.deflateInit2_14_G0. exact ED. }
    apply (zliftZC_runeqA RNG req_zc G0 (fun hk => Deflate.deflateInit2_m hk zc level Z_DEFLATED 31 8 strategy)
             (fun hk => Api14.deflateInit2_14_m hk zc level 8 31 8 strategy) d a gz' st Q ms ED' ED) in H.
    exact (ZliftSKitA.zliftS_of_zcA (amallocD RESV) afreeD RNG _ G0
             (fun G hk => Api14.deflateInit2_14_m hk zc level 8 31 8 strategy) d a gz' gs' st Q ms ED ES Hl Ht Hsy He H).
  Qed.
End GzDinitModelA.
