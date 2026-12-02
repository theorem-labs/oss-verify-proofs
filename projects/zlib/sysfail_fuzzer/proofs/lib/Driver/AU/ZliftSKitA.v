(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section ZliftSKitA.
  Context {rc : runConstT}.
  Context {ptr : Type}.
  Variable dmalloc : Z -> Monad.M PStateA (option ptr).
  Variable dfree : ptr -> Monad.M PStateA unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).
  #[local] Abbreviation zexit := ZliftSKitP.zexit.
  #[local] Abbreviation iMF := (ZliftSKitF.implMF psegsAUS (at_nodeA psegsAUS) fstepS).

   
  Lemma implMDA_is_implMF : forall {A} RNG (c : Monad.M PStateA A) (s : PStateA)
      (Q : A -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    implMDA RNG c s Q ms = iMF RNG c s Q ms.
  Proof. reflexivity. Qed.

   
  Lemma zliftS_unfoldA :
    forall RNG A garb (m : GH -> SM zgS A) (d : DS) (a : A) (g : zgS) (s : PStateA)
           (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
      m (hooksS garb) (gs0 d) = Prog.MRet (a, g) ->
      (implMDA RNG (zliftS dmalloc dfree garb m d) s Q ms <->
       implMDA RNG (bindD (replayD dmalloc dfree (rev (gs_log g))) (fun _ => bindD (modifyD (zexit g)) (fun _ => retD a)) d)
         s Q ms).
  Proof. exact (ZliftSKitF.zliftS_unfoldF psegsAUS (at_nodeA psegsAUS) fstepS dmalloc dfree). Qed.

   
  Lemma zliftS_retA :
    forall RNG A garb (a : A) (d : DS) (s : PStateA) (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop)
           (ms : machine_state),
      implMDA RNG (zliftS dmalloc dfree garb (fun _ => ZIface.sret a) d) s Q ms <-> implMDA RNG (retD a d) s Q ms.
  Proof. exact (ZliftSKitF.zliftS_retF psegsAUS (at_nodeA psegsAUS) fstepS dmalloc dfree). Qed.

  

  Lemma zliftS_idleA :
    forall RNG A garb (m : GH -> SM zgS A) (r : A) (d : DS) (s : PStateA)
           (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
      m (hooksS garb) (gs0 d) = Prog.MRet (r, gs0 d) ->
      evtF psegsAUS RNG (Q (r, d) s RNG) ms ->
      implMDA RNG (zliftS dmalloc dfree garb m d) s Q ms.
  Proof.
    intros RNG A garb m r d s Q ms HR HE.
    apply (proj2 (zliftS_unfoldA RNG A garb m d r (gs0 d) s Q ms HR)).
    cbn [gs_log gs0 rev replayD].
    change (iMF RNG (bindD (modifyD (zexit (gs0 d))) (fun _ => retD r) d) s Q ms).
    apply ZliftSKitF.implMF_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
  Qed.

   
  Lemma zliftS_seqA :
    forall RNG A B garb (m1 : GH -> SM zgS A) (m2 : A -> GH -> SM zgS B) (d : DS)
           (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list zev)
           (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list zev) (s : PStateA)
           (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop)
           (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
      m1 (hooksS garb) (gs0 d) = Prog.MRet (a1, mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) ->
      (forall l, m2 a1 (hooksS garb) (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l)
                 = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l))) ->
      implMDA RNG (zliftS dmalloc dfree garb m1 d) s Q1 ms ->
      (forall d1 s1' RNG1 ms1, Q1 (a1, d1) s1' RNG1 ms1 ->
         implMDA RNG1 (zliftS dmalloc dfree garb (m2 a1) d1) s1' Q ms1) ->
      implMDA RNG (zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.
  Proof. exact (ZliftSKitF.zliftS_seqF psegsAUS (at_nodeA psegsAUS) fstepS dmalloc dfree). Qed.

   
  Lemma zliftS_tblA :
    forall RNG A garb (m : GH -> SM zgS A) (d : DS) (a : A) (g : zgS) (s : PStateA)
           (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
      m (hooksS garb) (gs0 d) = Prog.MRet (a, g) ->
      ZcLift.frees_ok (rev (gs_log g)) [] ->
      implMDA RNG (zliftS dmalloc dfree garb m (sd_blocks d [])) s
        (fun r s' RNG' ms' => Q (fst r, sd_blocks (snd r) (d_blocks (snd r) ++ d_blocks d)) s' RNG' ms') ms ->
      implMDA RNG (zliftS dmalloc dfree garb m d) s Q ms.
  Proof. exact (ZliftSKitF.zliftS_tblF psegsAUS (at_nodeA psegsAUS) fstepS dmalloc dfree). Qed.

   
  Lemma zliftS_of_zcA :
    forall RNG A garb (mz : forall G, ZIface.zhooks G -> SM G A) (d : DS) (a : A) (gz : zghost)
           (gs : zgS) (s : PStateA) (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
      mz zghost (hooksD req_zc garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, gz) ->
      mz zgS (gh_z (hooksS garb)) (gs0 d) = Prog.MRet (a, gs) ->
      gs_log gs = zg_log gz -> gs_tick gs = zg_tick gz -> gs_sys gs = zt_sys (d_t d) ->
      gs_errno gs = (if has_deny (zg_log gz) then ENOMEM else zt_errno (d_t d)) ->
      implMDA RNG (zliftZC dmalloc dfree req_zc garb (mz zghost) d) s Q ms ->
      implMDA RNG (zliftS dmalloc dfree garb (fun hk => mz zgS (gh_z hk)) d) s Q ms.
  Proof. exact (ZliftSKitF.zliftS_of_zcF psegsAUS (at_nodeA psegsAUS) fstepS dmalloc dfree). Qed.
End ZliftSKitA.
