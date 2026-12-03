(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadRun GzReadRunPf GzReadUiPf GzReadFuel
  GzReadFuelSPf GzReadTurnKeep GzRunFacts GzRunS StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchModelP GzLiftSeqP GzLiftDropP.
Import ListNotations. Local Open Scope Z_scope.
Definition returned {ptr} (d dx:dstate ptr DslZlibS.zt DslZlibS.zobj) g (r:Z*gzst) :=
  let h:=snd r in let code:=fst r in (code= -1 \/ code=0) /\ gz_pos h=gz_pos g /\ gz_skip h=gz_skip g /\
  gz_self h=gz_self g /\ (forall id,In id (gz_blks h) -> In id (gz_blks g) \/ d_alloc_n d<=Z.of_N id) /\
  d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\ d_alloc_n d<=d_alloc_n dx /\
  (code=0 -> gz_how h<>LOOK -> gz_have h=0 -> (gz_eof h=0 \/ 0<gz_avail_in h) ->
     gz_how h=GZIP /\ 0<gz_size h /\ GzReadFuelSPf.fj h (ZHooksS.gs0 dx) /\
     GzReadFuelSPf.fm h (ZHooksS.gs0 dx)<GzReadFuelSPf.fm g (ZHooksS.gs0 d) /\
     d_alloc_n dx+GzReadRun.gz_phi h<=d_alloc_n d+GzReadRun.gz_phi g).
Theorem leaves {ptr S:Type} (alloc:Z->Monad.M S (option ptr)) (free:ptr->Monad.M S unit) g d :
  let program:=fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g in
  let run:=ZHooksS.zliftS alloc free ZHooksD.G0 program in
  GzReadFuelSPf.fj g (ZHooksS.gs0 d) -> gz_have g=0 -> gz_how g=LOOK -> 0<=d_alloc_n d -> d_alloc_n d+5<2^31 ->
  Forall (fun entry=>Z.of_N (fst entry)<d_alloc_n d) (d_blocks d) -> NoDup (map fst (d_blocks d)) ->
  ZcLift.mleaves (fun r dx=>returned d dx g r) run d /\
  ZcLift.mleaves (fun _ dx=>forall id e,ZHooksD.blk_lookup id (d_blocks dx)=Some e ->
    ZHooksD.blk_lookup id (d_blocks d)=Some e \/ d_alloc_n d<=Z.of_N id) run d /\
  ZcLift.mleaves (fun _ dx=>forall id e,ZHooksD.blk_lookup id (d_blocks d)=Some e ->
    ZHooksD.blk_lookup id (d_blocks dx)=Some e \/ In id (gz_blks g)) run d.
Proof.
  intros program run fj zero raw base budget old unique.
  pose proof fj as ((rh & msg) & work & wf & _).
  destruct (GzReadRunPf.gz_look_runLdW GzReadUiPf.gz_init2_ui GzReadUiPf.gz_resetH_ui ZHooksD.G0 g
    ltac:(intros;unfold ZHooksD.G0;lia) (GzReadRunPf.ilt_of_rhinvE g (conj rh msg)) rh work (ZHooksS.gs0 d) wf)
    as ([code h] & gh & es & execution & log & sched & cfg & events & tick & cost & req & peak & valid & ((members & self & _) & _)).
  cbn [snd] in members,self. rewrite app_nil_r in log.
  assert (fit:d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)<2^31).
  { unfold GzReadRunPf.n_look in cost;cbn [snd fst] in cost.
    pose proof (GzReadRunPf.phi_range g);pose proof (GzReadRunPf.phi_range h);destruct (code=? -1);lia. }
  split.
  2: { split.
       - eapply (GzLiftSeqP.gzl_fresh alloc free _ ZHooksD.G0 program d (code,h) gh (gz_blks g));first [eassumption|now rewrite log,rev_involutive].
       - eapply (GzLiftDropP.gzl_dropped alloc free _ ZHooksD.G0 program d (code,h) gh (gz_blks g));first [eassumption|now rewrite log,rev_involutive|exact (proj1 (Forall_forall _ _) old)]. }
  assert (owned:forall id,In id (gz_blks h) -> In id (gz_blks g) \/ d_alloc_n d<=Z.of_N id).
  { intros id named;apply (Permutation_in id members) in named.
    destruct (GzRunFacts.gz_kept_incl es (gz_blks g) id named) as [prior|born];[now left|right].
    eapply GzLiftSeqP.gzl_granted_ge;eassumption. }
  destruct (proj1 GzReadTurnKeep.turn_keep g (ZHooksS.gs0 d) code h gh (conj rh zero) execution) as (status & pos & skip & size).
  eapply ZcLift.mleaves_mono;[eapply (GzLiftSeqP.gzl_lift_leaves alloc free _ ZHooksD.G0 program d (code,h) gh);exact execution|].
  intros r dx (-> & sch & config & count & sys & _). unfold returned;cbn [fst snd].
  assert (spent:d_alloc_n dx=d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)).
  { rewrite count,tick;unfold GzRunFacts.gz_tick_end;rewrite ZLiftFacts.ticks_eq;cbn [ZHooksS.gs_tick ZHooksS.gs0];lia. }
  split;[tauto|]. split;[exact pos|]. split;[exact skip|]. split;[exact self|]. split;[exact owned|].
  split;[exact sch|]. split;[exact config|]. split;[lia|].
  intros -> changed empty active.
  pose proof (GzReadFuelSPf.look_exit ZHooksD.G0 g (ZHooksS.gs0 d) (0,h) gh rh wf execution) as (_ & _ & _ & modes).
  cbn [snd] in modes. assert (gzip:gz_how h=GZIP) by (rewrite raw in modes;tauto).
  destruct (GzReadFuelSPf.fl_turn_look g (ZHooksS.gs0 d) 0 h gh fj zero raw execution ltac:(discriminate) changed empty active) as [fj1 lower].
  assert (same:ZHooksS.gs_sys gh=ZHooksS.gs_sys (ZHooksS.gs0 dx)) by (symmetry;exact sys).
  split;[exact gzip|]. split;[apply size;[discriminate|exact changed]|]. split.
  - eapply GzFetchModelP.fj_sys;[exact same|exact fj1].
  - split;[rewrite <-(GzFetchModelP.fm_sys h _ _ same);exact lower|]. rewrite GzReadRunPf.n_look_0 in cost;lia.
Qed.
