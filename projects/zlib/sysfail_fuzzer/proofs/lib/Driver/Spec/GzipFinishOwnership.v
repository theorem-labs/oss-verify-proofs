(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishModel GzCompModelL GzCompRunCPf
  GzWritePf GzErrorS StrError GzWrite_m GzWriteRun ZHooksS SysState.
Module B := GzCompRunCPf.
Module E := GzWritePf.GzWdir_q2.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation hk := (ZHooksS.hooksS ZHooksD.G0).

Lemma loop_blocks b gh co h tail gh' :
  let start := GzCompModelL.comp_g0 b in
  GzWriteRun.gz_wokwc b -> gz_avail_in b=0 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzWrite_m.dloop hk (GzWrite_m.dfuel start) start [] GzWrite_m.ZW_FINISH 0 gh = MRet ((co,h,tail),gh') ->
  gz_blks h = gz_blks b.
Proof.
  intros start [well extra] empty sys run.
  assert (flags : 0<=GzWrite_m.ZW_FINISH<=5) by (split; discriminate).
  destruct (gz_next_in b) as [q|a] eqn:cursor.
  - assert (initial : B.wokBw b).
    { split; [apply B.wokB_of_wokc; [exact well|congruence]|exact extra]. }
    assert (reset : B.dl_rel b start).
    { unfold start,GzCompModelL.comp_g0. destruct (gz_reset b =? 0); [now apply B.dl_refl|].
      pose proof (B.rs_keep b initial) as first.
      exact (B.dl_trans _ _ _ first (B.dl_reset 0 _ (or_introl eq_refl) (proj1 first))). }
    destruct (B.dloop_runL (GzWrite_m.dfuel start) start GzWrite_m.ZW_FINISH 0 [] (proj1 reset) flags gh sys) as
      (v & actual & events & same & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & blocks & _)).
    rewrite run in same. injection same as <- _. exact (eq_trans blocks (proj1 (proj2 reset))).
  - assert (initial : E.dwok b []).
    { split; [now apply B.wokr_of_wokc|]. split; [exact extra|]. split; [now exists a|].
      rewrite empty. split; [lia|]. split; [exact (Z.le_refl 0)|constructor]. }
    assert (reset : E.ddr b [] start []).
    { unfold start,GzCompModelL.comp_g0. destruct (gz_reset b =? 0); [now apply E.ddr_refl|].
      pose proof (E.rs_keep_d b [] initial) as first.
      exact (E.ddr_trans _ _ _ _ _ _ first (E.ddr_reset 0 _ _ (or_introl eq_refl) (proj1 first))). }
    destruct (E.dloop_runL_d (GzWrite_m.dfuel start) start [] GzWrite_m.ZW_FINISH 0 [] (proj1 reset) flags gh sys) as
      (v & actual & events & same & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & blocks & _)).
    rewrite run in same. injection same as <- _. exact (eq_trans blocks (proj1 (proj2 reset))).
Qed.

Lemma successful g gh r h unused post :
  gz_size g<>0 -> gz_direct g=0 -> r<> -1 -> GzWriteRun.gz_wokwc (GzipFinishModel.inner_handle g) ->
  SysState.sys_wf (ZHooksS.gs_sys gh) -> GzipFinishModel.inner g hk gh = MRet ((r,h,unused),post) ->
  gz_blks (GzipFinishModel.restore g h)=gz_blks g.
Proof.
  intros size direct ok well sys run. unfold GzipFinishModel.inner in run.
  set (b:=GzipFinishModel.inner_handle g) in *.
  rewrite (GzCompModelL.comp_x_tail b [] GzWrite_m.ZW_FINISH gh size direct eq_refl) in run.
  unfold GzWrite_m.gz_comp_tail in run.
  change (GzWrite_m.ZW_FINISH =? GzWrite_m.ZW_NO_FLUSH) with false in run.
  rewrite andb_false_r in run. fold (GzCompModelL.comp_g0 b) in run.
  set (start:=GzCompModelL.comp_g0 b) in *.
  destruct (GzCompModelL.dloop_mret (GzWrite_m.dfuel start) start [] GzWrite_m.ZW_FINISH 0 gh)
    as ([[co gf] ef] & gh1 & loop & _).
  unfold sbind at 1 in run. cbv beta in run. rewrite loop in run. cbn [mbind fst snd] in run.
  destruct co as [|ret|].
  - injection run as _ <- _ _. exact (loop_blocks b gh _ gf ef gh1 well eq_refl sys loop).
  - change (sbind (GzErrorS.gz_error_h hk (GzCompModelL.comp_wrg GzWrite_m.ZW_FINISH ret (ZHooksS.gs_errno gh1) gf)
        GzWrite_m.ZW_ERRNO (Some (StrError.strerror_m (ZHooksS.gs_errno gh1))))
        (fun h' => sret (-1,h',ef)) gh1 = MRet ((r,h,unused),post)) in run.
    exfalso. exact (ok (GzCompModelL.err_ret_m1 _ _ _ _ _ _ _ _ _ run)).
  - exfalso. exact (ok (GzCompModelL.err_ret_m1 _ _ _ _ _ _ _ _ _ run)).
Qed.
