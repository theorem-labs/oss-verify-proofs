(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzCompModelL GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Open Scope Z_scope.
Open Scope dmd_scope.

Section DirectLift.
  Context {rc : runConstT}.
  Context {ptr : Type}.
  Variable dmalloc : Z -> Monad.M PStateA (option ptr).
  Variable dfree : ptr -> Monad.M PStateA unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).
  #[local] Abbreviation zexit := ZliftSKitP.zexit.
  #[local] Abbreviation iMF := (ZliftSKitF.implMF psegsAUS (at_nodeA psegsAUS) fstepS).

  Lemma updated RNG A garb (comp : GH -> SM zgS A) (r : A) (d : DS) (g : zgS) (s : PStateA)
      (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) ms :
    comp (hooksS garb) (gs0 d) = Prog.MRet (r, g) -> gs_log g = [] ->
    evtF psegsAUS RNG (Q (r, zexit g d) s RNG) ms ->
    implMDA RNG (zliftS dmalloc dfree garb comp d) s Q ms.
  Proof.
    intros model empty native.
    apply (proj2 (ZliftSKitA.zliftS_unfoldA dmalloc dfree RNG A garb comp d r g s Q ms model)).
    rewrite empty. change (iMF RNG (bindD (modifyD (zexit g)) (fun _ => retD r) d) s Q ms).
    apply ZliftSKitF.implMF_modify_l. exact native.
  Qed.

  Local Notation lift := (zliftS dmalloc dfree ZHooksD.G0).
   
  Lemma return_error RNG g err msg rest (d : DS) st
      (Q : (Z * gzst * list Z) * DS -> PStateA -> footprint -> machine_state -> Prop) ms :
    implMDA RNG (lift (fun hk => GzErrorS.gz_error_h hk g err msg) d) st
      (fun r st' R ms' => Q (rest (fst r), snd r) st' R ms') ms ->
    implMDA RNG (lift (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg)
      (fun g' => ZIface.sret (rest g'))) d) st Q ms.
  Proof.
    intros report. destruct (GzCompModelL.gz_error_h_run g err msg (gs0 d))
      as (g' & [tick sched cfg sys code log] & run & hs & hc).
    cbn [gs_sched32 gs_cfg gs0] in hs,hc. subst sched cfg.
    eapply (ZliftSKitA.zliftS_seqA dmalloc dfree RNG gzst _ ZHooksD.G0
      (fun hk => GzErrorS.gz_error_h hk g err msg) (fun g' _ => ZIface.sret (rest g'))
      d g' tick sys code log (rest g') tick sys code [] st
      (fun r st' R ms' => Q (rest (fst r),snd r) st' R ms')).
    - exact run.
    - reflexivity.
    - exact report.
    - intros d' st' R ms' finished. apply ZliftSKitA.zliftS_idleA with (r:=rest g'); [reflexivity|now apply evtF_done].
  Qed.

  

  Lemma failed_write RNG (comp : GH -> SM zgS (Z * gzst * list Z)) (d : DS) tick sys code
      g err msg rest st (Q : (Z * gzst * list Z) * DS -> PStateA -> footprint -> machine_state -> Prop) ms :
    let gh := mkGS tick (d_sched32 d) (d_cfg d) sys code [] in
    comp (hooksS ZHooksD.G0) (gs0 d) = ZIface.sbind (GzErrorS.gz_error_h (hooksS ZHooksD.G0) g err msg)
      (fun g' => ZIface.sret (rest g')) gh ->
    evtF psegsAUS RNG (fun next => implMDA RNG (lift (fun hk => GzErrorS.gz_error_h hk g err msg) (zexit gh d)) st
      (fun r st' R ms' => Q (rest (fst r), snd r) st' R ms') next) ms ->
    implMDA RNG (lift comp d) st Q ms.
  Proof.
    intros gh model native.
    set (post := fun (_ : unit) (hk : GH) => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun g' => ZIface.sret (rest g'))).
    eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk => ZIface.sbind ((fun _ => Prog.MRet (tt,gh)) : SM zgS unit)
      (fun a => post a hk)); [symmetry; exact model|].
    destruct (GzCompModelL.gz_error_ret_run g err msg rest gh)
      as (value & [tick2 sched cfg sys2 code2 log] & run & hs & hc).
    cbn [gs_sched32 gs_cfg] in hs,hc. subst sched cfg.
    eapply (ZliftSKitA.zliftS_seqA dmalloc dfree RNG unit _ ZHooksD.G0
      (fun _ _ => Prog.MRet (tt,gh)) post d tt tick sys code [] value tick2 sys2 code2 log st
      (fun r st' R next => implMDA R (lift (fun hk => GzErrorS.gz_error_h hk g err msg) (snd r)) st'
        (fun v st'' R' ms' => Q (rest (fst v),snd v) st'' R' ms') next)).
    - reflexivity.
    - intros l. exact (GzCompModelL.lfr_gz_error_ret g err msg rest gh _ _ run l).
    - eapply updated with (r:=tt) (g:=gh); [reflexivity|reflexivity|exact native].
    - intros d' st' R next error. apply return_error. exact error.
  Qed.

  Definition direct_post RNG (d : DS) st (Q : (Z * gzst * list Z) * DS -> PStateA -> footprint -> machine_state -> Prop)
      (ok : bool) gf ef gh : machine_state -> Prop :=
    if ok then Q ((0,gf,ef), zexit gh d) st RNG
    else fun next => implMDA RNG (lift (fun hk => GzErrorS.gz_error_h hk
          (if gs_errno gh =? GzWrite_m.EAGAIN_W then gz_set_again 1 gf else gf)
          GzWrite_m.ZW_ERRNO (Some (StrError.strerror_m (gs_errno gh)))) (zexit gh d)) st
          (fun r st' R ms' => Q ((-1, fst r, ef),snd r) st' R ms') next.

  Lemma direct_outcome RNG (d : DS) g ext flush ok gf ef gh st Q ms :
    gz_size g <> 0 -> gz_direct g <> 0 ->
    GzWrite_m.wr_direct (hooksS ZHooksD.G0) (S (Z.to_nat (gz_avail_in g))) g ext (gs0 d) = Prog.MRet ((ok,gf,ef),gh) ->
    evtF psegsAUS RNG (direct_post RNG d st Q ok gf ef gh) ms ->
    implMDA RNG (lift (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) d) st Q ms.
  Proof.
    intros size direct run native.
    pose proof (GzCompModelL.wr_direct_ghost _ _ _ _ _ _ _ _ run) as (empty & sched & cfg & _).
    destruct gh as [tick sched' cfg' sys code log]. cbn [gs_log gs_sched32 gs_cfg gs0] in empty,sched,cfg. subst log sched' cfg'.
    set (gh := mkGS tick (d_sched32 d) (d_cfg d) sys code []) in *.
    assert (branch : GzWrite_m.gz_comp_x (hooksS ZHooksD.G0) (GzErrorS.gz_error_h (hooksS ZHooksD.G0))
       StrError.strerror_m g ext flush (gs0 d) = if ok then Prog.MRet ((0,gf,ef),gh) else
       ZIface.sbind (GzErrorS.gz_error_h (hooksS ZHooksD.G0) (if code =? GzWrite_m.EAGAIN_W then gz_set_again 1 gf else gf)
           GzWrite_m.ZW_ERRNO (Some (StrError.strerror_m code))) (fun g' => ZIface.sret (-1,g',ef)) gh).
    { unfold GzWrite_m.gz_comp_x. rewrite (proj2 (Z.eqb_neq _ _) size).
      cbn -[GzWrite_m.wr_direct GzWrite_m.gz_comp_tail hooksS gs0 GzErrorS.gz_error_h GzWrite_m.werr].
      rewrite (proj2 (Z.eqb_neq _ _) direct).
      cbn -[GzWrite_m.wr_direct GzWrite_m.gz_comp_tail hooksS gs0 GzErrorS.gz_error_h GzWrite_m.werr].
      unfold ZIface.sbind at 1. cbv beta. rewrite run. destruct ok; reflexivity. }
    destruct ok.
    - eapply updated with (g:=gh) (r:=(0,gf,ef)); [exact branch|reflexivity|exact native].
    - eapply (failed_write RNG _ d tick sys code _ _ _ (fun g' => (-1,g',ef))); [exact branch|exact native].
  Qed.
   
  Lemma same_replay {A B : Type} RNG (src : GH -> SM zgS A) (dst : GH -> SM zgS B) d a b gh s
      (P : A * DS -> PStateA -> footprint -> machine_state -> Prop)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) ms :
    src (hooksS ZHooksD.G0) (gs0 d) = Prog.MRet (a, gh) ->
    dst (hooksS ZHooksD.G0) (gs0 d) = Prog.MRet (b, gh) ->
    implMDA RNG (lift src d) s P ms ->
    (forall d' s' R next, P (a,d') s' R next -> evtF psegsAUS R (Q (b,d') s' R) next) ->
    implMDA RNG (lift dst d) s Q ms.
  Proof.
    intros first second native ret.
    apply (proj1 (ZliftSKitA.zliftS_unfoldA dmalloc dfree RNG A ZHooksD.G0 _ d a gh s P ms first)) in native.
    apply (proj2 (ZliftSKitA.zliftS_unfoldA dmalloc dfree RNG B ZHooksD.G0 _ d b gh s Q ms second)).
    eapply ZliftSKitF.implMF_bind_contP with (P:=fun _ _ => True); [intros s'; apply ZcLift.leaves_true|exact native|].
    intros u d' s' R next _ done. apply ZliftSKitF.implMF_modify_r in done. apply ZliftSKitF.implMF_modify_l.
    apply (proj2 (ZliftSKitF.implMF_retD psegsAUS (at_nodeA psegsAUS) fstepS R a (zexit gh d') s' P next)) in done.
    apply (proj1 (ZliftSKitF.implMF_retD psegsAUS (at_nodeA psegsAUS) fstepS R b (zexit gh d') s' Q next)).
    eapply evtF_cut; [exact done|]. intros last yes. now apply ret.
  Qed.
   
  Lemma known_error RNG g err msg (d : DS) st
      (Q : gzst * DS -> PStateA -> footprint -> machine_state -> Prop) ms :
    implMDA RNG (lift (fun hk => GzErrorS.gz_error_h hk g err msg) d) st Q ms ->
    implMDA RNG (lift (fun hk => GzErrorS.gz_error_h hk g err msg) d) st
      (fun r st' R ms' => Q r st' R ms' /\ exists alloc, fst r = gz_error_m g err msg alloc) ms.
  Proof.
    intros native. destruct (GzCompModelL.gz_error_h_run g err msg (gs0 d)) as (v & gh & run & _).
    destruct (GzCompModelL.gz_error_h_result _ _ _ _ _ _ run) as [alloc model].
    eapply same_replay with (src:=fun hk => GzErrorS.gz_error_h hk g err msg) (P:=Q); [exact run|exact run|exact native|].
    intros d' s' R next post. apply evtF_done. split; [exact post|now exists alloc].
  Qed.
End DirectLift.
