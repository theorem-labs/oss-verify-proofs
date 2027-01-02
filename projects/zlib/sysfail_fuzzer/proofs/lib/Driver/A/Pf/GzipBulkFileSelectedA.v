(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadTurnProgress GzReadFuelSPf GzReadRun DslZlibS GzBoundS ZHooksS GzReadFuel GzErrorS StrError SysState
  GzipReadFileEofModel GzipReadFileErrorModel GzipReadFileLoopModel GzipReadFileReloadModel GzipReadFileRetryModel GzipReadFileModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzStackDepthsSA GzReadSAW2 GzWriteSA GzRepsCA GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkFileResultA GzipBulkFileRetryA GzipBulkReadComposeA GzipBulkReadLoopA
 GzipReadFileHandleA GzipReadFileFrameA GzipReadFileLoopSuccessA GzipReadFileLoopReportA GzipReadFileRetryStepA
 GzipReadFileLoopLiftA GzipReadFileLiftA GzipReadRetryFactsA.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameA. Module Loop:=GzipBulkReadLoopA. Module Comp:=GzipBulkReadComposeA.
Module File:=GzipReadFileModel. Module Reload:=GzipReadFileReloadModel. Module Retry:=GzipReadFileRetryModel. Module Handle:=GzipReadFileHandleA.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation io:=AddrAS.d_sc_io. Local Notation wz:=(Z_to_bv 64).
Local Notation tab d lib:=(bmapA (d_blocks d) lib). Local Notation fp d lib p g:=(gzfpA (tab d lib) p g).
Local Notation win d lib p g n:=(fun a=>fp d lib p g a \/ GzReadP.in_buf io n a).
Local Notation hand:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation sys d:=(DslZlibS.zt_sys (d_t d)). Local Notation err d:=(DslZlibS.zt_errno (d_t d)).
Local Notation state:=GzipReadFileFrameA.state. Local Notation lift resv:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem turn {rc:runConstT} resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st0 fc0 :
  33040<=D -> n<=32768 -> (base=io \/ n=1) ->
  F.pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  Loop.turn resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (Loop.exit D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) GzReadLoopInvP.C_COPYD.
Proof.
  intros depth max placed original source fuel ih R m st d lib fc g acc ms width measure ready ticks case_.
  set (got:=len acc) in *. set (left:=n-got) in *. set (T:=Loop.budget d0 d).
  destruct ready as (head & pre & pin & held & file & flags & read & skip & low & sum & prefix & [suffix tail] &
    previous & lists0 & blocks0 & maps0 & clock & upper & self0 & owners0 & fresh0).
  fold T in pre. fold got left in head,tail,upper.
  destruct case_ as (empty & live & nonlook & enough & how);rewrite Z.min_l in enough by lia.
  destruct ((proj1 (proj2 (proj1 held))) read) as (rh & wq & ui & wb & cp).
  assert (active:gz_eof g=0) by (pose proof (cp how);tauto).
  assert (positive:0<gz_size g) by (pose proof (GzReadFuelSPf.size_bound g rh);destruct (Z.eq_dec (gz_size g) 0) as [z|nz];[destruct (proj2 flags z);tauto|lia]).
  assert (address:base=io) by (destruct placed;[assumption|unfold left,got in *;lia]). subst base.
  assert (disjoint:Comp.disjoint lib0 (GzReadP.in_buf io n)).
  { eapply Comp.static;[exact (proj1 (proj1 original))|]. assert (io+32768<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity);lia. }
  assert (budget:GzOpenS.GZERROR_TICKS<=T) by (unfold T,Loop.budget,GzReadP.GZREAD_TICKS_S,GzReadPW2.GZREAD_TICKS_W,GzOpenS.GZERROR_TICKS in *;lia).
  assert (direct:File.direct g left) by (exact (conj skip (conj empty (conj (or_introl active) (conj how enough))))).
  assert (space:Handle.room g left) by (unfold Handle.room,GzBoundS.GZ_BND,GzBoundS.GZ_STEP,GZ_OFF_MAX in *;lia).
  pose proof (proj1 (proj2 file)) as wf.
  set (exit_:=Loop.exit D L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) in *.
  assert (publish:forall bytes h dx sx Rx terminal,
     GzipReadRetryFactsA.fresh d dx -> GzReadRun.gz_rdWB (Loop.finish n bytes h) ->
     GzipReadFileReportedReturnA.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        bytes (Loop.finish n bytes h) dx sx Rx terminal -> exit_ (bytes,h,dx) sx Rx terminal).
  { intros bytes h dx sx Rx terminal recent backing result.
    exact (GzipBulkFileResultA.publish resv D L orig R Rx entry st0 d0 lb lib0 fk lo B p n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      fc0 m st d lib fc g bytes h dx sx terminal ltac:(lia) disjoint original source previous blocks0 lists0 self0 owners0 fresh0
      (proj1 clock) recent backing result). }
  destruct head as (j0 & j8 & j56 & r2 & r4 & r9 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> & slots).
  destruct (Reload.load g left (sys d)) as [[[r bytes] sy] er] eqn:trace.
  set (out:=acc++bytes). set (k:=len bytes).
  assert (count:len out=got+k) by (unfold out,got,k;rewrite length_app,Nat2Z.inj_add;reflexivity).
  destruct (Z.ltb_spec r 0) as [negative|normal].
  - destruct ((er=?SysState.EAGAIN) && negb (length bytes=?0)%nat)%bool eqn:again.
    + apply Bool.andb_true_iff in again as [code data]. apply Z.eqb_eq in code;subst er.
      assert (nonempty:bytes<>[]) by (intros ->;discriminate).
      pose proof (Retry.residual left g (sys d) r bytes sy (proj1 width) wf negative nonempty trace) as partial;fold k in partial.
      set (dx:=state d sy SysState.EAGAIN). set (h:=Retry.resumed g bytes).
      assert (left1:n-len out=left-k) by (rewrite count;unfold left;ring).
      eapply (GzipReadFileLiftA.transport resv R _ (Loop.model fuel f (n-len out) out h) d sy SysState.EAGAIN st).
      * unfold Loop.model;rewrite left1.
        exact (Retry.turn StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
          ZHooksD.G0 fuel f left acc g (d_alloc_n d) (d_sched32 d) (d_cfg d) (sys d) (err d) [] r bytes sy width direct wf negative nonempty trace).
      * apply A_zallocA.implMDA_prefix. eapply evtF_mono.
        -- exact (GzipReadFileRetryStepA.run resv D T L R m st d lb lib fk lo B p g n acc suffix j0 j8 j56 ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
            r2 r4 r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes sy ltac:(lia) ltac:(unfold left,got in *;lia) max
            enough read how empty active pre pin held slots prefix tail trace negative nonempty space).
        -- intros last (u0 & u1 & u2 & y1 & y2 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & r9' & mx & spare & machine &
              parent & strong & current & _ & [pad8 [pad56 saved]] & produced & remaining & post & _ & shorter & _).
           fold out dx h in machine,parent,current,produced,remaining,post,shorter. fold got left in machine.
           pose proof (proj1 (proj1 held)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & ranges & _).
           destruct (GzipBulkFileRetryA.next f d0 n fuel acc g d r bytes sy width max measure ticks direct file positive ranges
             ltac:(unfold Handle.room in *;lia) low upper negative nonempty trace) as (nextfuel & nextticks & nextfile & nextflags & low1 & sum1 & position).
           destruct (Comp.through_handle resv (GzReadP.in_buf io n) (win d lib p g n) (fp d lib p g) D GzReadPW2.GZREAD_TICKS_W L orig R R
             entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0 st d m lib fc g st dx mx lib fc ltac:(lia) disjoint original previous blocks0 lists0
             self0 owners0 (fun _ hit=>hit) (fun _ hit=>hit) post ltac:(intros id e hit;now left)
             ltac:(intros id e object _ _ hit;eapply bmapA_In;exact hit) ltac:(intros;assumption)) as (whole & blocks & lists).
           eapply (ih R mx st dx lib fc h out last);[lia|exact nextfuel| |exact nextticks].
           split.
           ++ exists j0,pad8,pad56,(wz left),(wz left),r9',(wz (AddrAS.f_gz_read+1308)),u0,u1,u2,(wz 0),y1,y2,
               (wz (ShadowA.shadow_of (GzCallInstSA.gzc_errno_addrA tp))),y4,y5,y6,y7,u3,u4,u5,u6,fr;exact (conj machine saved).
           ++ unfold Loop.contents;cbv zeta;split;[exact parent|]. split;[exact strong|]. split;[exact current|].
              split;[exact nextfile|]. split;[exact nextflags|]. split;[exact read|]. split;[exact skip|]. split;[exact low1|]. split;[exact sum1|].
              split;[exact produced|]. split;[exists spare;exact remaining|]. split;[exact whole|]. split;[exact lists|]. split;[exact blocks|].
              exact (conj maps0 (conj clock (conj position (conj self0 (conj owners0 fresh0))))).
    + assert (reported:GzipReadFileErrorModel.report er bytes).
      { destruct (Z.eq_dec er SysState.EAGAIN) as [->|other];[right|now left]. destruct bytes;[reflexivity|].
        rewrite Z.eqb_refl in again;discriminate. }
      pose proof (GzipReadFileEofModel.short_result (S (Z.to_nat left)) (gz_fd g) left [] _ 0 r bytes sy er ltac:(cbn;lia) wf ltac:(lia) trace) as short.
      set (gf:=GzipReadFileErrorModel.flagged (gz_set_again 0 g) er).
      eapply (GzipReadFileLoopLiftA.diagnostic resv R _ d st exit_ _ gf sy er (fun h=>(out,File.advance h k))).
      * exact (GzipReadFileLoopModel.report_turn StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
          ZHooksD.G0 f fuel left acc g (d_alloc_n d) (d_sched32 d) (d_cfg d) (sys d) (err d) [] r bytes sy er width direct negative reported trace).
      * eapply ImplAKit.implMDA_mono.
        -- exact (GzipReadFileLoopReportA.run_budget resv T budget D L R m st d lb lib fk lo B p g n acc suffix j0 j8 j56
            ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes sy er
            ltac:(unfold GzStackDepthsSA.GZERROR_STACK_SA;lia) ltac:(unfold left,got in *;lia) max enough read how empty active pre pin held slots prefix tail trace
            negative reported ltac:(unfold Handle.room,k in *;lia)).
        -- intros [h dx] sx Rx terminal (physical & eof & recent & alloc & shape).
           change (gz_eof h=0) in eof. change (h=gz_error_m gf (-1) (Some (StrError.strerror_m er)) alloc) in shape.
           assert (same:Loop.finish n out (File.advance h k)=File.advance h k).
           { unfold Loop.finish;change (gz_eof (File.advance h k)) with (gz_eof h);rewrite eof,Z.eqb_refl,Bool.andb_false_r;reflexivity. }
           eapply publish;[exact recent|rewrite same,shape;unfold gf,GzipReadFileErrorModel.flagged;destruct (er=?SysState.EAGAIN),alloc;exact wb|
             rewrite same;exact physical].
  - pose proof (Reload.last_size g left _ r bytes sy er (proj1 width) wf normal trace) as last_size.
    assert (fit:k<=left) by (destruct (r=?0);unfold k;lia).
    set (h:=Reload.advanced g r bytes). set (dx:=state d sy er).
    assert (same:Loop.finish n out h=Reload.returned g r bytes).
    { unfold Loop.finish,Reload.returned. rewrite count. unfold h.
      destruct (Z.eqb_spec r 0) as [->|positive_result].
      - change (gz_eof (Reload.advanced g 0 bytes)) with 1.
        replace (n-(got+k)=?0) with false by (symmetry;apply Z.eqb_neq;unfold left,k in *;lia);reflexivity.
      - replace (n-(got+k)) with 0 by (unfold left,k in *;lia);reflexivity. }
    eapply (GzipReadFileLiftA.lift resv R _ d st (out,h) sy er exit_).
    + exact (Reload.last_turn StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
        ZHooksD.G0 fuel f left acc g (d_alloc_n d) (d_sched32 d) (d_cfg d) (sys d) (err d) [] r bytes sy er width direct (fun _=>cp how) normal last_size trace).
    + eapply evtF_mono.
      * exact (GzipReadFileLoopSuccessA.run_budget T resv D L R m st d lb lib fk lo B p g n acc suffix j0 j8 j56 ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          r2 r4 r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes sy er ltac:(lia) ltac:(unfold left,got in *;lia) max enough
          read how empty active pre pin held slots prefix tail trace normal (fun _=>cp how) ltac:(unfold Handle.room,k in *;lia)).
      * intros terminal physical. eapply publish;[intros id e hit;now left|rewrite same;unfold Reload.returned,Reload.advanced,Reload.ready;destruct (r=?0);exact wb|
             rewrite same;exact physical].
Qed.
