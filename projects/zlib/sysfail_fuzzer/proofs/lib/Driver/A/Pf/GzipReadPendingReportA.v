(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzBoundS ZHooksS SysState StrError
  GzipReadSmallCopyModel GzipReadSmallCopyError GzipReadFileErrorModel GzipReadPendingSkipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzReadPW2 SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require D_DISPATCH_proofSA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadPendingSkipContractsA GzipReadSkipLoopA GzipReadFileLoopLiftA
  GzipReadFileLoopRunA GzipReadFileHandleA GzipReadSmallCopyReportedPostA GzipReadSkipDiagnosticA GzipReadSkipFailureA GzipReadSkipDiagnosedA.
Import ListNotations. Local Open Scope Z_scope.
Module Tail := GzipReadSkipDiagnosedA.
Module Model := GzipReadPendingSkipModel.
Module Contract := GzipReadPendingSkipContractsA.
Module Small := GzipReadSmallCopyModel.
Module Error := GzipReadSmallCopyError.
Module Run := GzipReadFileLoopRunA.
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).

Lemma permitted g : (GzReadM.gz_serious g && (gz_again g=?0))%bool=false -> gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0.
Proof.
  intros flag;apply Bool.andb_false_iff in flag as [normal|retry].
  - unfold GzReadM.gz_serious in normal. apply Bool.negb_false_iff,Bool.orb_true_iff in normal as [ok|buf].
    + left;now apply Z.eqb_eq in ok.
    + right;left;now apply Z.eqb_eq in buf.
  - right;right;now apply Z.eqb_neq in retry.
Qed.

Theorem finish {rc:runConstT} resv D n sf f ff L R st lb lib fk lo B p ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms r bytes next err :
  33248<=D -> 0<n<=32768 -> Contract.pending g -> gz_have g=0 -> gz_eof g=0 -> Contract.margin g n ->
  (GzReadM.gz_serious g && (gz_again g=?0))%bool=false ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0=(r,bytes,next,err) -> r<0 ->
  (bytes=[] \/ (err<>SysState.EAGAIN /\ (0<sf)%nat /\ (0<f)%nat /\
    (gz_skip g=Z.of_nat (length bytes) -> n<2*gz_size g))) ->
  GzipReadSkipLoopA.call resv D tc L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms ->
  ImplA.implMDA R (lift resv (Model.program (S sf) f (S ff) n g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros deep width (mode & how & size & pending) zero readable bound gate trace failed quiet call.
  pose proof call as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & pre & _ & hand & _).
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & _ & _ & _ & copy).
  pose proof rh as (_ & _ & buffers & _).
  destruct buffers as [(impossible & _)|(_ & bi & ii & bo & oo & _ & _ & opened & capacity)];[lia|].
  set (gf:=Small.stored bo oo bytes (Error.flagged g err)).
  assert (space:GzipReadFileHandleA.room g (n+131072)) by
    (unfold GzipReadFileHandleA.room,GzBoundS.gz_sum,Contract.margin in *;lia).
  assert (reports:GzipReadFileErrorModel.report err bytes) by (destruct quiet as [->|[other _]];[now right|now left]).
  pose proof pre as [(_ & _ & _ & _ & _ & sys & _) _].
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ (proj1 (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys))) as wf.
  pose proof (Small.fill_length g _ r bytes next err size wf trace) as fits.
  rewrite (proj2 (Z.ltb_ge 0 r) ltac:(lia)) in fits.
  set (value:=fun h=>if gz_have h=?0 then ([],h) else Tail.value n h).
  eapply GzipReadFileLoopLiftA.diagnostic with (g:=gf)(next:=next)(err:=err)(value:=value).
  - rewrite (Model.reported_refill sf f ff n g bo oo (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
      _ _ [] r bytes next err zero readable how opened gate failed reports trace).
    apply (f_equal (fun a=>a (ZHooksS.gs0 (GzipReadFileFrameA.state d next err)))).
    apply Error.after_diagnosis. intros alloc. set (h:=gz_error_m gf (-1) (Some (StrError.strerror_m err)) alloc).
    assert (have:gz_have h=Z.of_nat (length bytes)) by (unfold h,gf;destruct alloc;reflexivity).
    unfold value;fold h;rewrite have. destruct bytes as [|b bs].
    + exact (Model.failed_empty sf f (S ff) n _ h have).
    + destruct quiet as [bad|(other & seekfuel & readfuel & small)];[discriminate|].
      assert (positive:0<Z.of_nat (length (b::bs))) by (cbn;lia).
      rewrite (proj2 (Z.eqb_neq (Z.of_nat (length (b::bs))) 0) ltac:(lia)).
      destruct (Tail.shape g bo oo (b::bs) err alloc rh zero opened ltac:(lia) other)
        as (live & _ & sk & pos & md & H & sz & eof & av & ag & serious & self). fold gf h in live,sk,pos,md,H,sz,eof,av,ag,serious,self.
      rewrite Model.failed_buffered by lia.
      destruct sf as [|sf],f as [|f];try lia. apply Tail.model;first [assumption|lia|rewrite sk,have,sz;exact small|congruence].
  - apply D_DISPATCH_proofSA.implMDA_evtF_postSA. eapply ImplAKit.implMDA_mono.
    + apply (GzipReadSkipDiagnosticA.run resv D tc L R m st d lb lib fk lo B p g n junk ra sp gp tp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms bo oo r bytes next err);
        first [eassumption|apply permitted;exact gate|unfold tc,GzOpenS.GZERROR_TICKS;lia].
    + intros [h dx] sx Rx cut (mx & libx & fcx & j & t0 & t1 & t2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & t3 & t4 & t5 & t6 & fr &
        -> & saved & whole & bkeep & lkeep & fresh & clocks & (alloc & shape) & ids).
      change (h=gz_error_m gf (-1) (Some (StrError.strerror_m err)) alloc) in shape.
      assert (have:gz_have h=Z.of_nat (length bytes)) by (rewrite shape;unfold gf;destruct alloc;reflexivity).
      assert (reading:gz_mode h=GZ_READ /\ gz_self h=gz_self g) by
        (rewrite shape;unfold gf,Error.flagged,GzipReadFileErrorModel.flagged;destruct alloc,(err=?SysState.EAGAIN);split;first [exact mode|reflexivity]).
      unfold Run.result;cbn [fst snd]. eapply evtF_mono with
        (P:=Run.result D L Rx mx dx lb libx fk p h n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (value h,dx) sx Rx).
      * unfold value;rewrite have. destruct bytes as [|b bs].
        -- eapply (GzipReadSkipFailureA.empty resv D (tc-1) L Rx mx sx dx lb libx fk lo B p h n junk ra sp gp tp
          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j);first [eassumption|exact (proj1 reading)|lia].
        -- destruct quiet as [bad|(other & _ & _ & small)];[discriminate|].
           assert (positive:0<Z.of_nat (length (b::bs))) by (cbn;lia).
           rewrite (proj2 (Z.eqb_neq (Z.of_nat (length (b::bs))) 0) ltac:(lia)).
           destruct (Tail.shape g bo oo (b::bs) err alloc rh zero opened ltac:(lia) other)
             as (live & _ & sk & pos & md & H & sz & eof & av & ag & serious & self).
           fold gf in sk,pos,md,H,sz,eof,av,ag,serious,self;rewrite <-shape in sk,pos,md,H,sz,eof,av,ag,serious,self.
           assert (bounded:0<gz_have h<2^31) by
             (pose proof (GzReadM.gz_rhinv_want g rh) as [_ cap];lia).
           eapply evtF_cut;[exact (GzipReadSkipFailureA.buffered resv D (tc-1) L Rx mx sx dx lb libx fk lo B p h n junk ra sp gp tp
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j t0 t1 t2 y1 y2 y3 y4 y5 y6 y7 t3 t4 t5 t6 fr fcx
             (proj1 reading) bounded ltac:(lia) saved)|].
           intros landing frame. apply (Tail.native resv D (tc-1) L Rx sx lb libx fk lo B p n ra sp gp tp
                s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mx dx h junk fcx landing);first
               [exact frame|assumption|lia|rewrite av;apply copy;exact how|unfold Contract.margin in *;lia|rewrite sk,have,sz;exact small|congruence].
      * intros ret answer. eapply GzipReadSmallCopyReportedPostA.prefix with (resv:=resv)(T:=tc)(st:=st)(fc:=fc)(mid:=mx)(fc1:=fcx)(h:=h);
          first [eassumption|exact (proj2 reading)|lia].
Qed.

Theorem empty {rc:runConstT} resv D n sf f ff L R st lb lib fk lo B p ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms r next err :
  33248<=D -> 0<n<=32768 -> Contract.pending g -> gz_have g=0 -> gz_eof g=0 -> Contract.margin g n ->
  (GzReadM.gz_serious g && (gz_again g=?0))%bool=false ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0=(r,[],next,err) -> r<0 ->
  GzipReadSkipLoopA.call resv D tc L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms ->
  ImplA.implMDA R (lift resv (Model.program (S sf) f (S ff) n g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros. eapply finish with (bytes:=[]);first [eassumption|now left].
Qed.

 
Definition nonempty_for {rc:runConstT} resv D n f ff (at_result:gzst->list Z->Prop->Prop) :=
  forall sf,Contract.at_frame resv D n f ff sf ->
  forall L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms
      r (b:Z) bytes next err,
  Contract.pending g -> gz_have g=0 -> gz_eof g=0 -> Contract.margin g n -> Model.turn_bound g<=Z.of_nat (S sf) ->
  (GzReadM.gz_serious g && (gz_again g=?0))%bool=false ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0=(r,b::bytes,next,err) ->
  r<0 -> err<>SysState.EAGAIN ->
  GzipReadSkipLoopA.call resv D tc L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms ->
  at_result g (b::bytes) (ImplA.implMDA R (lift resv (Model.program (S sf) f ff n g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms).

Definition nonempty {rc:runConstT} resv D n f ff := nonempty_for resv D n f ff (fun _ _ goal=>goal).

Definition exact_direct {rc:runConstT} resv D n f ff := nonempty_for resv D n f ff
  (fun g bytes goal=>gz_skip g=Z.of_nat (length bytes) -> 2*gz_size g<=n -> goal).

Lemma from_exact {rc:runConstT} resv D n f ff : 33248<=D -> 0<n<=32768 -> (0<f)%nat -> (0<ff)%nat ->
  exact_direct resv D n f ff -> nonempty resv D n f ff.
Proof.
  intros deep width readfuel fetchfuel rest sf recurse L R st lb lib fk lo B p ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms r b bytes next err pending empty eof room turns flag trace failed other call.
  destruct (Z.eq_dec (gz_skip g) (Z.of_nat (length (b::bytes)))) as [exactly|unequal],(Z_le_dec (2*gz_size g) n) as [large|small].
  1: eapply (rest sf recurse);eassumption.
  all: destruct ff as [|ff];[lia|];eapply (finish resv D n sf f ff) with (bytes:=b::bytes);
    first [eassumption|idtac].
  all: right;destruct pending as (_ & _ & _ & sk);unfold Model.turn_bound in turns;rewrite empty,eof,Z.eqb_refl in turns;intuition lia.
Qed.

Theorem reduce {rc:runConstT} resv D n f ff : 33248<=D -> 0<n<=32768 -> (0<ff)%nat ->
  nonempty resv D n f ff -> Contract.reported resv D n f ff.
Proof.
  intros deep width fuel residual sf recurse L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d g junk fc ms pending zero eof room remaining flag (r & bytes & next & err & trace & failed & report) call.
  destruct bytes as [|b rest].
  - destruct ff as [|k];[lia|]. eapply empty;first [eassumption].
  - eapply (residual sf recurse);first [eassumption|destruct report;congruence].
Qed.
