(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzipMessageReplace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg GzOpenSAU ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorMsgKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorNullKitSAU GzipErrorCasesAU GzErrorFreeKitSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation DSA := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation PStateA := ModelA.PStateA.
Local Notation footprint := ExecF.footprint.
Local Notation psegsAUS := DAUSImg.psegsAUS.
Section Message.
Context {rc : runConstT}.
Variable RESV : list (Z * Z).

  Lemma from_malloc : forall (RNG : footprint) (g : gzst) (err : Z) (s : list Z) (d : DSA) (st : PStateA)
      (Q : gzst * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (Q1 : option (Prog.blk * (Z -> Z)) * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (ms : machine_state) (result : option (Prog.blk * (Z -> Z))) (code : Z) (events : list ZHooksD.zev),
    gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR -> (forall l, ZHooksS.gh_malloc (ZHooksS.hooksS ZHooksD.G0) (gz_msg_size g s)
       (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
         (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) l) =
       Prog.MRet (result, ZHooksS.mkGS (DslBytes.m32 (DState.d_alloc_n d + 1)) (DState.d_sched32 d)
         (DState.d_cfg d) (DslZlibS.zt_sys (DState.d_t d)) code (events ++ l))) ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => ZHooksS.gh_malloc hk (gz_msg_size g s)) d) st Q1 ms ->
    (forall d1 s1 RNG1 ms1, Q1 (result, d1) s1 RNG1 ms1 ->
       ExecF.evtF psegsAUS RNG1 (Q (gz_error_m g err (Some s) (option_map fst result), d1) s1 RNG1) ms1) ->
    ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err (Some s) d) st Q ms.
  Proof.
    intros RNG g err s d st Q Q1 ms result code events Em NEM run HM K.
    unfold GzOpenSAU.gz_error_zA, GzErrorS.gz_error_h.
    rewrite (proj2 (Z.eqb_neq err Z_MEM_ERROR) NEM).
    eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG unit gzst ZHooksD.G0
              (fun hk => GzErrorS.gz_msg_free_h hk g)
              (fun _ hk => ZIface.sbind (ZHooksS.gh_malloc hk (gz_msg_size g s))
                             (fun r => ZIface.sret (gz_error_m g err (Some s) (option_map fst r))))
              d tt (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) []
              (gz_error_m g err (Some s) (option_map fst result)) (DslBytes.m32 (DState.d_alloc_n d + 1))
              (DslZlibS.zt_sys (DState.d_t d)) code events st
              (fun r s' R ms' => snd r = d /\ s' = st /\ R = RNG /\ ms' = ms)).
    - exact (GzErrorMsgKitSA.gea_nomsg_free_runA ZHooksD.G0 g d Em).
    - intros l. unfold ZIface.sbind, ZIface.sret.
      rewrite (run l).
      cbn [Prog.mbind fst snd]. reflexivity.
    - apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG unit ZHooksD.G0 _ tt d st);
        [exact (GzErrorMsgKitSA.gea_nomsg_free_runA ZHooksD.G0 g d Em)|].
      apply ExecF.evtF_done. cbn [snd]. repeat split.
    - intros d1 s1' RNG1 ms1 (E1 & -> & -> & ->). cbn [snd] in E1. subst d1. cbv beta.
      eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG _ gzst ZHooksD.G0
                (fun hk => ZHooksS.gh_malloc hk (gz_msg_size g s))
                (fun r hk => ZIface.sret (gz_error_m g err (Some s) (option_map fst r)))
                d result (DslBytes.m32 (DState.d_alloc_n d + 1)) (DslZlibS.zt_sys (DState.d_t d)) code
                events
                (gz_error_m g err (Some s) (option_map fst result)) (DslBytes.m32 (DState.d_alloc_n d + 1))
                (DslZlibS.zt_sys (DState.d_t d)) code [] st Q1 Q ms).
      + specialize (run []). now rewrite app_nil_r in run.
      + intros l. reflexivity.
      + exact HM.
      + intros d1 s1 RNG1 ms1 HQ1. cbv beta.
        apply (proj2 (ZliftSKitA.zliftS_retA (ModelA.amallocD RESV) ModelA.afreeD RNG1 gzst ZHooksD.G0
                        (gz_error_m g err (Some s) (option_map fst result)) d1 s1 Q ms1)).
        apply ImplAKit.implMDA_ret.
        exact (K d1 s1 RNG1 ms1 HQ1).
  Qed.
  Lemma denied : forall (RNG : footprint) (g : gzst) (err : Z) (s : list Z) (d : DSA) (st : PStateA)
      (Q : gzst * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (Q1 : option (Prog.blk * (Z -> Z)) * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (ms : machine_state),
    gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR -> GzipErrorCasesAU.gzerr_aefA d = true ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => ZHooksS.gh_malloc hk (gz_msg_size g s)) d) st Q1 ms ->
    (forall d1 s1 RNG1 ms1, Q1 (None, d1) s1 RNG1 ms1 ->
       ExecF.evtF psegsAUS RNG1 (Q (GzErrorNullKitSAU.gzerr_nullA g Z_MEM_ERROR, d1) s1 RNG1) ms1) ->
    ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err (Some s) d) st Q ms.
  Proof.
    intros RNG g err s d st Q Q1 ms none nonmem fail malloc finish.
    eapply (from_malloc RNG g err s d st Q Q1 ms None DslZlibS.ENOMEM [ZHooksD.ZD (DState.d_alloc_n d)] none nonmem).
    - intros l. apply GzErrorMsgKitSA.gea_malloc_noneA. exact fail.
    - exact malloc.
    - intros d1 s1 R ms1 post. rewrite (GzErrorMsgKitSA.gea_value_oomA g err s nonmem). exact (finish _ _ _ _ post).
  Qed.
  Lemma granted : forall (RNG : footprint) (g : gzst) (err : Z) (s : list Z) (d : DSA) (st : PStateA)
      (Q : gzst * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (Q1 : option (Prog.blk * (Z -> Z)) * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (ms : machine_state),
    gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR -> GzipErrorCasesAU.gzerr_aefA d = false ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
         (fun hk => ZHooksS.gh_malloc hk (gz_msg_size g s)) d) st Q1 ms ->
    (forall d1 s1 RNG1 ms1, Q1 (Some (Z.to_N (DState.d_alloc_n d), ZHooksD.G0 (DState.d_alloc_n d)), d1) s1 RNG1 ms1 ->
       ExecF.evtF psegsAUS RNG1 (Q (gz_set_errmsg err (GzMsg (Z.to_N (DState.d_alloc_n d)) (gz_path g ++ [58;32] ++ s)) g, d1) s1 RNG1) ms1) ->
    ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err (Some s) d) st Q ms.
  Proof.
    intros RNG g err s d st Q Q1 ms none nonmem allowed malloc finish.
    eapply (from_malloc RNG g err s d st Q Q1 ms (Some (Z.to_N (DState.d_alloc_n d), ZHooksD.G0 (DState.d_alloc_n d)))
      (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZA (Z.to_N (DState.d_alloc_n d)) (gz_msg_size g s)] none nonmem).
    - intros l. apply GzErrorMsgKitSA.gea_malloc_someA. exact allowed.
    - exact malloc.
    - intros d1 s1 R ms1 post. cbn [option_map fst]. rewrite (GzErrorMsgKitSA.gea_value_okA g err s _ nonmem).
      exact (finish _ _ _ _ post).
  Qed.
  Lemma replace_after_free RNG g err s d b st Q Q1 ms :
    let freed := GzErrorNullKitSAU.gzerr_nullA g (gz_err g) in
    gz_msg_freed g = Some b -> err <> Z_MEM_ERROR ->
    ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g (gz_err g) None d) st Q1 ms ->
    (forall d1 st1 R ms1, Q1 (freed,d1) st1 R ms1 ->
       ImplA.implMDA R (GzOpenSAU.gz_error_zA RESV freed err (Some s) d1) st1 Q ms1) ->
    ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err (Some s) d) st Q ms.
  Proof.
    intros freed old nonmem release finish. unfold GzOpenSAU.gz_error_zA in *.
    eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g (gz_err g) None)
          (fun cleared => GzErrorS.gz_error_h hk cleared err (Some s))).
    - symmetry. apply GzipMessageReplace.replace_message.
    - set (n := gz_msg_size freed s).
      assert (verdict : exists next events code, forall l,
          ZHooksS.gh_malloc (ZHooksS.hooksS ZHooksD.G0) n (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d)
            (DState.d_cfg d) (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) l)
          = Prog.MRet (next, ZHooksS.mkGS (DslBytes.m32 (DState.d_alloc_n d+1)) (DState.d_sched32 d)
            (DState.d_cfg d) (DslZlibS.zt_sys (DState.d_t d)) code (events++l))).
      { destruct (GzipErrorCasesAU.gzerr_aefA d) eqn:bit.
        - exists None, [ZHooksD.ZD (DState.d_alloc_n d)], DslZlibS.ENOMEM. intros l. apply GzErrorMsgKitSA.gea_malloc_noneA. exact bit.
        - exists (Some (Z.to_N (DState.d_alloc_n d),ZHooksD.G0 (DState.d_alloc_n d))),
            [ZHooksD.ZA (Z.to_N (DState.d_alloc_n d)) n], (DslZlibS.zt_errno (DState.d_t d)).
          intros l. apply GzErrorMsgKitSA.gea_malloc_someA. exact bit. }
      destruct verdict as (next & events & code & alloc).
      eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG gzst gzst ZHooksD.G0
        (fun hk => GzErrorS.gz_error_h hk g (gz_err g) None)
        (fun cleared hk => GzErrorS.gz_error_h hk cleared err (Some s)) d freed
        (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b]
        (gz_error_m freed err (Some s) (option_map fst next)) (DslBytes.m32 (DState.d_alloc_n d+1))
        (DslZlibS.zt_sys (DState.d_t d)) code events st Q1).
      + apply GzErrorFreeKitSAU.gzerr_free_runA; [exact old|now left].
      + intros l. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h. change (gz_msg_freed freed) with (@None N).
        rewrite (proj2 (Z.eqb_neq err Z_MEM_ERROR) nonmem). unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind].
        fold n. rewrite (alloc l). reflexivity.
      + exact release.
      + exact finish.
  Qed.
  Lemma new_id RNG g err s d st Q ms :
    gz_msg g = GzNoMsg ->
    ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err (Some s) d) st Q ms ->
    ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err (Some s) d) st
      (fun r st' R ms' => Q r st' R ms' /\ forall x e, In (x,e) (DState.d_blocks (snd r)) ->
          In (x,e) (DState.d_blocks d) \/ x = Z.to_N (DState.d_alloc_n d)) ms.
  Proof.
    intros empty native. destruct (GzipMessageReplace.allocation_id ZHooksD.G0 g err s (DState.d_alloc_n d)
      (DState.d_sched32 d) (DState.d_cfg d) (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) empty)
      as (value & final & run & ids).
    eapply ImplAKit.implMDA_mono.
    - eapply ZliftTblA.zliftS_tblA with (m := fun hk => GzErrorS.gz_error_h hk g err (Some s))
        (a:=value) (g:=final); [exact run|exact native].
    - intros r st' R ms' [done rows]. split; [exact done|]. intros x e present.
      destruct (rows x e present) as [old|(n & grant)]; [left; exact old|right; exact (ids x n grant)].
  Qed.
End Message.
