(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS GzGetsM GzReadM
  GzipBufferedGets GzipReadSmallCopyModel GzipReadFileReloadModel GzipGetsFileLoop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsFileStepA GzipGetsFileFrameA GzipGetsFilePostA GzipReadFrameA
  GzipGetsBufferedEntryA GzipGetsBufferedReturnA GzipGetsRefillWalkA GzipGetsContinueA GzipReadFileFrameA GzipReadFileStartFrameA GzipReadFileHandleA
  GzipFetchCallerFrameA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module W := GzipGetsRefillWalkA.
Module Step := GzipGetsFileStepA.
Module F := GzipGetsFileFrameA.
Module Loop := GzipGetsFileLoop.
Module FC := GzipFetchCallerFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation back := (wz (AddrAS.f_gzgets+884)).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation updated := GzipReadFileFrameA.state.
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).
Local Notation outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  (GzipGetsBufferedEntryA.slots junk p n 3++GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).

Definition returned_line ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc (line:list Z) ms :=
  let value:=match line with []=>0 | _=>io end in
  exists u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6,
    ms=MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz value) y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      u3 u4 u5 u6) fr (ret_pc ra) fc None (ms_mem ms) (seg_rom psegsAS).

Local Lemma last_state {ptr obj} (d:DState.dstate ptr DslZlibS.zt obj) sy1 e1 sy2 e2 :
  updated (updated d sy1 e1) sy2 e2=updated d sy2 e2.
Proof. destruct d;reflexivity. Qed.

Theorem run {rc:runConstT} resv D T L R st lb lib fk lo B p base n original junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc fuel m d g prior old
    r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 line final next errno :
  let top:=bv_unsigned sp in let off:=count prior in let left:=n-off-1 in
  4528<=D -> off+1<n<=32768 -> gz_mode base=GZ_READ -> 0<=gz_have base -> GzBoundS.gz_bndU base ->
  GzBoundS.gz_runU (DState.d_steps d-1) base -> F.progress base g prior -> Loop.refill_ready g ->
  Forall (fun x=>0<=x<256) prior -> skipn (length prior) old=skipn (length prior) original ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  FC.saved FC.gzgets p m R top lo (outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m io [CB 32769 old] ->
  Loop.collect fuel left prior g (sy d)=Loop.Done line final next errno ->
  evtF psegsAS R (fun ms=>
    F.frame D L R m st d (updated d next errno) lb lib fk lo B p base n original sp tp fc true line final (ms_mem ms) /\
    (-2^31<=errno<2^31) /\ returned_line ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc line ms)
    (MS (W.loop_regs p top back gp tp t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7
      (wz (io+off)) r6 r7 r8 (wz 0) left t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS)).
Proof.
  revert m d g prior old r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
  induction fuel as [|fuel IH];intros m d g prior old r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    top off left depth width read base_empty base_bound budget progress refillable octets
    suffix entry pinned represented saved prefix whole trace;cbn [Loop.collect] in trace;[discriminate|].
  destruct (gz_out g) as [[bo oo]|] eqn:out;[|discriminate].
  destruct (GzipReadFileReloadModel.load g (2*gz_size g) (sy d)) as [[[r bytes] loaded] er] eqn:load.
  destruct (Loop.supplies r er bytes) eqn:ok;[|discriminate]. apply Loop.supplies_spec in ok.
  pose proof refillable as (empty & how & skip & normal).
  assert (mode:gz_mode g=GZ_READ) by (destruct progress as (_ & _ & mode & _);congruence).
  pose proof (proj1 ((proj1 (proj2 (proj1 represented))) mode)) as valid.
  assert (cap:0<2*gz_size g).
  { destruct valid as (_ & _ & [(_ & _ & missing)|(pos & _)] & _);[congruence|lia]. }
  pose proof (F.room resv D T L R m st d lb lib fk lo B p g prior base ra sp tp fc r bytes loaded er
    entry represented progress ltac:(lia) mode empty base_empty base_bound ltac:(lia) load) as room.
  set (h:=GzipReadSmallCopyModel.fetched g bo oo r bytes) in *. set (dx:=updated d loaded er).
  pose proof (GzipReadFileHandleA.errno_after _ _ _ _ _ _ _ _ _ _ load ltac:(lia)) as err_range.
  eapply evtF_cut;[exact (Step.run resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    bo oo r bytes loaded er depth width cap mode skip how empty ltac:(tauto) out ok room load entry pinned represented saved prefix whole)|].
  intros ms step. pose proof (F.step resv D T L R m st d lb lib fk lo B p g n prior old original base junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc bo oo r bytes loaded er ms
    depth width mode base_empty progress budget octets suffix step) as frame.
  destruct step as (obj & first & orig & filled & hand & kept_prefix & kept_whole & result).
  unfold Step.outcome in result. fold dx h off in frame,result. fold left in frame,result.
  set (chunk:=GzipBufferedGets.chunk h left) in *. set (piece:=GzipBufferedGets.line chunk) in *.
  assert (mode_h:gz_mode h=GZ_READ) by (unfold h,GzipReadSmallCopyModel.fetched;destruct (r<?0),(r=?0);exact mode).
  assert (read_h:GzReadM.gz_rhinv h) by exact (proj1 ((proj1 (proj2 (proj1 hand))) mode_h)).
  destruct (Z.eqb_spec (gz_have h) 0) as [ended|active].
  - injection trace as <- <- <- <-. apply evtF_done. split;[exact frame|]. split;[lia|].
    destruct result as (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & mf & -> & _).
    unfold returned_line;repeat eexists.
  - assert (have:0<gz_have h) by (pose proof read_h as (_ & _ & _ & hv & _);lia).
    lazymatch goal with |- ?Q=>assert (finish: Loop.stopped left h=true -> GzipGetsBufferedReturnA.returned_at first dx lib p h prior piece old lo
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms -> Q) end.
    { intros stops native. rewrite stops in frame,trace. injection trace as <- <- <- <-. apply evtF_done.
      split;[exact frame|]. split;[lia|].
      destruct native as (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & mf & -> & _).
      pose proof (GzipBufferedGets.copy_window h left read_h have ltac:(unfold left;lia)) as (take & _).
      fold chunk piece in take. assert (bytes_nonempty:prior++piece<>[]) by (intro bad;apply app_eq_nil in bad;destruct bad as [_ ->];cbn in take;lia).
      unfold returned_line. destruct (prior++piece);[contradiction|repeat eexists]. }
    destruct (Z.leb_spec left (gz_have h)) as [fits|short].
    + eapply finish;[unfold Loop.stopped;rewrite (proj2 (Z.leb_le _ _) fits);reflexivity|exact result].
    + destruct (GzGetsM.eol_index chunk 0) as [k|] eqn:idx.
      * eapply finish;[unfold Loop.stopped;fold chunk;rewrite idx,Bool.orb_true_r;reflexivity|exact result].
      * assert (more:Loop.stopped left h=false) by (unfold Loop.stopped;fold chunk;rewrite (proj2 (Z.leb_gt _ _) short),idx;reflexivity).
        rewrite more in trace,frame. destruct frame as (current & size & drained).
        set (joined:=prior++chunk) in *. set (gx:=GzGetsM.gz_x_consume (gz_have h) h) in *.
        destruct result as (cursor & u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & mf &
          -> & hx & _ & output & all & fx & parent & px & _).
        cbn [ms_mem MS] in current. pose proof current as (first_post & _ & progress' & _ & bytes_ok & _).
        assert (used:count joined=off+gz_have h) by (unfold joined;rewrite length_app,Nat2Z.inj_add,size;reflexivity).
        pose proof (Loop.drained_ready g bo oo r bytes refillable) as ready.
        set (new_array:=GzStateP.zbytes joined++skipn (length joined) old) in *.
        assert (suffix':skipn (length joined) new_array=skipn (length joined) original).
        { unfold new_array;rewrite F.written_suffix. apply F.later_suffix with (i:=length prior);[unfold joined;rewrite length_app;lia|exact suffix]. }
        assert (trace':Loop.collect fuel (n-count joined-1) joined gx (sy dx)=Loop.Done line final next errno).
        { replace (n-count joined-1) with (left-gz_have h) by (unfold left;lia);exact trace. }
        pose proof (IH mf dx gx joined new_array (wz 0) (wz (gz_have h)) (wz cursor) u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6
          depth ltac:(unfold left in short;lia) read base_empty base_bound budget progress' ready bytes_ok suffix'
          parent px hx fx output all trace') as rest.
        rewrite used in rest. replace (n-(off+gz_have h)-1) with (left-gz_have h) in rest by (unfold left;lia).
        replace (io+(off+gz_have h)) with (io+off+gz_have h) in rest by ring.
        eapply evtF_mono;[exact rest|]. intros last (last_frame & errno_ok & returns).
        split;[|exact (conj errno_ok returns)]. unfold dx in last_frame;rewrite last_state in last_frame.
        eapply F.prepend with (d:=dx)(m:=mf);[reflexivity|exact first_post|exact last_frame].
Qed.
