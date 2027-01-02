(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzReadRunPf GzReadUiPf GzReadFuel GzReadFuelSPf
  GzReadM GzReadCP0 GzRunS GzRunFacts GzReadTurnKeep StrError DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchModelP GzLiftSeqP.
Import ListNotations. Local Open Scope Z_scope.
Definition again h := gz_have h=0 /\ (gz_eof h=0 \/ 0<gz_avail_in h).
Definition returned {ptr} (d dx:dstate ptr DslZlibS.zt DslZlibS.zobj) g (r:Z*list Z*gzst) :=
  let h:=snd r in gz_self h=gz_self g /\
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b) /\
  0<gz_size h /\ gz_how h<>COPY /\ (fst (fst r)<> -1 -> again h ->
    GzReadFuelSPf.fj h (ZHooksS.gs0 dx) /\
    GzReadFuelSPf.fm h (ZHooksS.gs0 dx)<GzReadFuelSPf.fm g (ZHooksS.gs0 d) /\
    d_alloc_n dx+GzReadRun.gz_phi h<=d_alloc_n d+GzReadRun.gz_phi g).
Theorem leaves {ptr S:Type} (alloc:Z->Monad.M S (option ptr)) (free:ptr->Monad.M S unit) fuel g d :
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> GzReadFuelSPf.fj g (ZHooksS.gs0 d) -> gz_have g=0 -> gz_how g=GZIP ->
  0<=d_alloc_n d -> d_alloc_n d+2<2^31 ->
  ZcLift.mleaves (fun r dx=>returned d dx g r) (ZHooksS.zliftS alloc free ZHooksD.G0
    (fun hk=>GzReadFuel.rd_decomp StrError.strerror_m fuel hk g GzReadM.GzToOut (2*gz_size g))) d.
Proof.
  intros enough inv empty how nonnegative space.
  pose proof inv as ((rh & msg) & work & sys & _).
  pose proof (GzReadRunPf.size_pos_gzip g rh how) as size.
  destruct (GzReadRunPf.decomp_out_runLd GzReadUiPf.gz_inflate_hm_ui ZHooksD.G0 fuel g (conj rh msg) work size
    (ZHooksS.gs0 d) sys) as ([[code bytes] h] & gh & es & execution & log & sched & cfg & events & tick & cost & req & peak & wf & ((_ & order & self) & _)).
  cbn [snd] in order,self. rewrite GzReadRunPf.n_dout_val in cost.
  assert (fit:d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)<2^31).
  { pose proof (GzReadRunPf.nowin_range g);pose proof (GzReadRunPf.phi_range h).
    assert (gz_size g=?0=false) as live by (apply Z.eqb_neq;lia).
    unfold GzReadRun.gz_phi at 1 in cost;rewrite live in cost.
    destruct ((code=? -1)||GzReadRun.gz_atE h)%bool;lia. }
  assert (members:forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b).
  { intros b inside;apply (Permutation_in b order) in inside.
    destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b inside) as [old|new];[now left|right].
    eapply GzLiftSeqP.gzl_granted_ge;[exact events|exact nonnegative|exact fit|exact new]. }
  eapply ZcLift.mleaves_mono;[eapply GzLiftSeqP.gzl_lift_leaves;exact execution|].
  intros r dx (-> & _ & _ & count & sy & _). unfold returned;cbn [fst snd].
  split;[exact self|]. split;[exact members|]. split.
  { destruct (proj2 GzReadTurnKeep.turn_keep fuel g _ code bytes h gh (conj rh empty) how execution) as (_ & _ & _ & unchanged);lia. }
  split.
  { exact (GzReadCP0.gz_decomp_cp0 StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) fuel g GzReadM.GzToOut
       (2*gz_size g) (ZHooksS.gs0 d) (code,bytes,h) gh ltac:(rewrite how;discriminate) execution). }
  intros rc [zero more].
  destruct (GzReadFuelSPf.fl_turn_decomp fuel g (ZHooksS.gs0 d) code bytes h gh (Nat.le_trans _ _ _ GzReadFuelSPf.CD_le enough)
    inv empty how execution rc zero more) as [next smaller].
  assert (same:ZHooksS.gs_sys gh=ZHooksS.gs_sys (ZHooksS.gs0 dx)) by (symmetry;exact sy).
  split;[eapply GzFetchModelP.fj_sys;[exact same|exact next]|]. split.
  - rewrite <-(GzFetchModelP.fm_sys h _ _ same);exact smaller.
  - assert (closed:GzReadRun.gz_atE h=false).
    { unfold GzReadRun.gz_atE;destruct more as [->|available];[reflexivity|].
      replace (gz_avail_in h=?0) with false by (symmetry;apply Z.eqb_neq;lia);apply Bool.andb_false_r. }
    apply Z.eqb_neq in rc;rewrite rc,closed in cost;cbn [orb] in cost.
    rewrite count,tick;unfold GzRunFacts.gz_tick_end;rewrite ZLiftFacts.ticks_eq;cbn [ZHooksS.gs0 ZHooksS.gs_tick];lia.
Qed.
