(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU GzipFetchLayoutAU.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Cells Frame Walk ITree SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzGetsM GzBoundS GzRunS ZHooksS GzStateBlkA LibBlkMapA
  GzReadRunL GzReadRun GzReadRunPd GzZeroModelL GzBytesS GzipGetsRefillModel GzipGetsFileLoop GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW GzReadPW2 GzStateP GzReadP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_model gzgets_siteP_loop gzgets_siteP_runW GzGetsOut43.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzReadSAU GzCallAU GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeFetchAU GzipGetsLayoutFetchRoundAU GzipGetsFileStepAU
  GzipGetsRefillWalkAU GzipGetsBufferedReturnAU GzipGetsContinueAU GzipGetsLineAU 
  GzipReadFieldsAU GzipReadBufferLoopFrameAU GzipGetcCallerAU GzipGetsBufferedEntryAU GzipGetcIdleAU
  GzipRuntimePinAU GzipReadFrameAU GzipFetchCallerFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadFiledA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipGetsNativeFetchAU.
Module FC := GzipFetchCallerFrameAU.
Module S := GzipGetsFileStepAU.
Module L := gzgets_siteP_loop.
Module B := GzipBufferedGets.
Module Model := GzipGetsRefillModel.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Local Notation pin := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation cells p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  (GzipGetsBufferedEntryAU.slots junk p n 3++GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation dsa := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block := (AsanCtrl.aptr*Z*Z)%type.
Section Loop.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation raw := GzipGetsFileLoop.terminated_line.
Context (D child:Z) (AL:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
  (lb:list block) (fk:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
  (lo bound p n:Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) (junk:list byte) (fuel:nat).
Context (native:GzipFetchIndexedAU.specification resv child) (layout:GzipFetchLayoutAU.required AL fk) (fits:0<child<=D-144) (aligned:child mod 8=0) (deep:4528<=D)
  (pointer:0<p<2^64) (efuel:(GzReadM.GZ_RD_FUEL<=fuel)%nat).
Variable tracked : footprint -> (word->option byte) -> ModelA.PStateA -> dsa -> list block -> gzst -> Prop.
Hypothesis track_fetch : forall T R m st d lib g fc Rx mx sx dx libx h fcx code es,
  tracked R m st d lib g -> pre resv D T AL R m st d lb lib fk ra sp tp fc lo bound -> handle m d lib p g ->
  gzgets_siteP_model.gm_PDR g (code,h) (GzRunS.gz_kept (gz_blks g) es) ->
  GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] es -> F.fresh_blocks d dx -> F.kept_blocks d dx g ->
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b) ->
  d_alloc_n dx=d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es) -> d_cfg dx=d_cfg d -> GzCallAU.gz_lkeepA d dx lib libx ->
  post D sp tp AL R lb lib fk (fp d lib p g) lo m sx dx mx libx fcx bound Rx -> handle mx dx libx p h ->
  tracked Rx mx sx dx libx h.
Hypothesis track_store : forall T R m st d lib h fc final next,
  tracked R m st d lib h -> pre resv D T AL R m st d lb lib fk ra sp tp fc lo bound -> handle m d lib p h ->
  gz_self next=gz_self h -> gz_blks next=gz_blks h ->
  post D sp tp AL R lb lib fk (fun a=>fp d lib p h a \/ GzReadP.in_buf io n a) lo m st d final lib fc bound R ->
  tracked R final st d lib next.

Definition finished (r:(option (list Z)*gzst)*dsa) st R (ms:machine_state) :=
  let '((out,g),d):=r in exists lib fr fc u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 final full,
  ms=MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz (match out with None=>0|Some _=>io end)) y1 y2 y3 y4 y5 y6 y7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) fr (ret_pc ra) fc None final (seg_rom psegsAUS) /\
  tracked R final st d lib g /\ handle final d lib p g /\ GzipGetsLineAU.line final out /\
  rw_cells psegsAUS final io [CB 32769 full] /\ mem_inv psegsAUS final /\ stk psegsAUS final lo (bv_unsigned sp) /\ frm0 fc.

Local Lemma line_at m bytes :
  Forall (fun b=>0<=b<256) bytes -> count bytes+1<=32768 ->
  GzReadSAU.buf_bytesA io (bytes++[0]) m -> GzipGetsLineAU.line m (Some (bytes++[0])).
Proof.
  intros range size buffer. split;[apply in_or_app;right;now left|]. split.
  - apply Forall_app;split;[exact range|constructor;[lia|constructor]].
  - split;[unfold Prelim.zlength;rewrite length_app,Nat2Z.inj_add;cbn;lia|apply rw_cells_bytes_at in buffer;cbn [cells_bytes cbytes] in buffer;now rewrite app_nil_r in buffer].
Qed.

Local Lemma returned_model A (model:ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (value:A) d :
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (value,ZHooksS.gs0 d) ->
  lift model d=retD value d.
Proof.
  intro eqn. rewrite ZliftSKitP.zliftS_gs0,eqn. cbn [ZHooksS.gs0 ZHooksS.gs_log rev ZHooksD.replayD].
  unfold bindD,modifyD,retD,mbind,mret;cbn [ITree.ebind ITree.bind fst snd].
  change (@mret ModelA.PStateA _ (value,ZliftSKitP.zexit (ZHooksS.gs0 d) d)=mret (value,d)). now rewrite ZliftSKitP.zexit_gs0.
Qed.

Definition reads_empty (passes:nat) := forall T R m st d lib g fc fr prior old
    r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  let off:=count prior in let left:=n-off-1 in
  off+1<n<=32768 -> (Z.to_nat left<=passes)%nat -> GzReadRunL.gz_psiL g+9<=T ->
  0<=gz_pos g -> gz_pos g+left<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP ->
  tracked R m st d lib g -> pre resv D T AL R m st d lb lib fk ra sp tp fc lo bound -> pin m tp ->
  handle m d lib p g -> FC.saved FC.gzgets p m R (bv_unsigned sp) lo (cells p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  gz_mode g=GZ_READ -> gz_have g=0 -> gz_skip g=0 -> (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0) -> GzReadSAUW2.rd_f2sA g d ->
  Forall (fun b=>0<=b<256) prior -> GzReadSAU.buf_bytesA io prior m -> rw_cells psegsAUS m io [CB 32769 old] ->
  impl R (lift (L.LM fuel n passes left prior g) d) st finished
    (MS (GzipGetsRefillWalkAU.loop_regs p (bv_unsigned sp) F.resume gp tp t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7
      (wz (io+off)) r6 r7 r8 (wz 0) left t3 t4 t5 t6) fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom psegsAUS)).

Lemma consume passes (IH:reads_empty passes) tx Rx mx sx dx libx h frx fcx ms prior old (failed:bool) g :
  let code:=if failed then -1 else 0 in let off:=count prior in let left:=n-off-1 in
  off+1<n<=32768 -> (Z.to_nat left<=S passes)%nat -> 0<gz_have h -> GzReadM.gz_rhinv h -> gz_skip h=0 ->
  GzReadRunL.gz_psiL (GzGetsM.gz_x_consume (gz_have h) h)+9<=tx -> 0<=gz_pos h+gz_have h ->
  gz_pos h+left<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> GzReadSAUW2.rd_f2sA h dx ->
  tracked Rx mx sx dx libx h -> pre resv D tx AL Rx mx sx dx lb libx fk ra sp tp fcx lo bound ->
  handle mx dx libx p h -> Forall (fun b=>0<=b<256) prior ->
  S.after_refill failed resv D tx AL Rx mx sx dx lb libx fk lo bound p h n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 frx fcx ms ->
  impl Rx (lift (gzgets_siteP_model.gm_kround fuel n passes left prior g (code,h)) dx) sx finished ms.
Proof.
  intros code off left width rounds positive rh skips anew low room stateh tracking' parent represented bytes result.
  pose proof (GzipReadFieldsAU.status_fields _ _ _ _ (proj1 (proj1 represented))) as (ranges & _).
  pose proof parent as [_ (_ & _ & _ & formed & _)]. assert (left_pos:0<left) by (unfold left;lia).
  unfold S.after_refill in result;fold off left in result;rewrite (proj2 (Z.eqb_neq (gz_have h) 0) ltac:(lia)) in result.
    set (chunk:=B.chunk h left) in *;set (line:=B.line chunk) in *;set (k:=count line).
    destruct (B.copy_window h left rh positive left_pos) as (len & copy & case_);fold chunk line k in len,copy,case_.
    assert (inrange:Forall (fun b=>0<=b<256) line).
    { rewrite <-copy. apply GzipFreadFiledA.byte_range;exact ranges. }
    pose proof (Model.positive fuel n passes left prior g h code (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 dx) rh positive left_pos) as step.
    fold chunk line k in step. unfold GzipGetsFileLoop.stopped in step;fold chunk in step.
    assert (finish: gzgets_siteP_model.gm_kround fuel n passes left prior g (code,h) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 dx)=
         Prog.MRet ((Some ((prior++line)++[0]),GzGetsM.gz_x_consume k h),ZHooksS.gs0 dx) ->
      GzipGetsBufferedReturnAU.returned_at mx dx libx p h prior line old lo (bv_unsigned sp) ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 frx fcx ms ->
      impl Rx (lift (gzgets_siteP_model.gm_kround fuel n passes left prior g (code,h)) dx) sx finished ms).
    { intros value (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & final & eqn & active & data & all & writes & mono & valid & stack).
      rewrite (returned_model _ _ _ dx value). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret,evtF_done.
      assert (stored:post D sp tp AL Rx lb libx fk (fun a=>fp dx libx p h a \/ GzReadP.in_buf io n a) lo mx sx dx final libx fcx bound Rx).
      { eapply GzipReadBufferLoopFrameAU.caller;first [exact parent|exact represented|eassumption|lia|idtac].
        eapply munch_weaken;[|exact writes]. intros a away;cbn [outside] in *;fold k off;unfold left in len;intuition lia. }
      pose proof (track_store tx Rx mx sx dx libx h fcx final (GzGetsM.gz_x_consume k h) tracking' parent represented eq_refl
        (gzgets_siteP_runW.gzs43_blks_consume k h) stored) as done.
      unfold finished. exists libx,frx,fcx,u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,final. eexists.
      split;[now rewrite Z_to_bv_bv_unsigned in eqn|]. split;[exact done|]. split;[exact active|]. split.
      - apply line_at;[apply Forall_app;auto|rewrite length_app,Nat2Z.inj_add;fold off k;unfold left in len;lia|exact data].
      - exact (conj all (conj valid (conj stack formed))). }
    destruct (Z.leb_spec left (gz_have h)) as [full|short];[apply finish;[exact step|exact result]|].
    destruct (GzGetsM.eol_index chunk 0) as [i|] eqn:indexed;[apply finish;[exact step|exact result]|].
    destruct result as (cursor & u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & final &
      eqn & active & no_more & out & all & frame & before' & pin' & stored & writes & mono).
    set (h':=GzGetsM.gz_x_consume (gz_have h) h) in *.
    set (acc:=prior++chunk) in *. assert (amount:count chunk=gz_have h)
      by (unfold chunk;rewrite B.chunk_length,Z.min_l by (first [exact rh|lia]);reflexivity).
    assert (len_acc:count acc=off+gz_have h) by (unfold acc;rewrite length_app,Nat2Z.inj_add,amount;reflexivity).
    assert (next_left:n-count acc-1=left-gz_have h) by (unfold left;lia).
    assert (next_model:lift (gzgets_siteP_model.gm_kround fuel n passes left prior g (code,h)) dx=
      lift (L.LM fuel n passes (left-gz_have h) acc h') dx).
    { rewrite !ZliftSKitP.zliftS_gs0. rewrite step. reflexivity. }
    rewrite next_model,eqn. unfold GzipGetsContinueAU.at_next in *.
    pose proof (Model.drain_position h left rh low room ltac:(lia)) as (lower & upper & sized).
    pose proof (track_store tx Rx mx sx dx libx h fcx final h' tracking' parent represented eq_refl
      (gzgets_siteP_runW.gzs43_blks_consume (gz_have h) h) stored) as tracked'.
    assert (parts:Forall (fun b=>0<=b<256) acc).
    { apply Forall_app;split;[exact bytes|]. unfold chunk,B.chunk.
      apply GzGetsOut43.Forall_firstn43,GzGetsOut43.ub_avail43,GzBytesS.gz_ranges_bytes;exact ranges. }
    pose proof (IH tx Rx final sx dx libx h' fcx frx acc _ (wz 0) (wz (gz_have h)) (wz cursor)
      u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 ltac:(rewrite len_acc;unfold left in short;lia)
      ltac:(rewrite next_left;lia) anew lower ltac:(rewrite next_left;exact upper) tracked' before' pin' active frame
      (proj1 rh) no_more skips ltac:(contradiction) stateh parts out all) as rest.
    cbv zeta in rest. rewrite next_left,len_acc in rest. replace (io+(off+gz_have h)) with (io+off+gz_have h) in rest by ring.
    exact rest.
Qed.

Theorem run passes : reads_empty passes.
Proof.
  induction passes as [|passes IH]; intros T R m st d lib g fc fr prior old r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    off left width rounds time low room tracking before pinned hand saved mode empty skip fresh closed bytes prefix array.
  { unfold left in rounds;lia. }
  assert (low_g:GzBoundS.gz_lowU g) by (unfold GzBoundS.gz_lowU;rewrite skip,empty;lia).
  assert (space:GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP) by (unfold GzBoundS.gz_sum;rewrite skip,empty;unfold left in *;lia).
  pose proof (GzReadSkipW.psiL_range g) as potential.
  refine (GzipGetsLayoutFetchRoundAU.run resv D T child AL R m st d lb lib fk ra sp gp tp fc lo bound p g n prior old junk fuel passes
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr finished native layout fits aligned deep
    ltac:(change (9<=T);lia) width before pinned hand saved prefix array pointer mode empty skip fresh low_g space closed efuel _).
  intros failed h es dx sx Rx mx libx frx fcx ms code tx relation skips pos events paid new older tick config kept stateh fetched parent represented result.
  assert (new_owned:forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b).
  { intros b member. pose proof (proj2 (proj1 (proj1 relation))) as [order _].
    apply (GzZeroModelL.kept_fresh es (d_alloc_n d) (gz_blks g) b);try exact events.
    - exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 before))))))))).
    - pose proof before as [_ (_ & _ & _ & _ & _ & _ & _ & lo_tick & cap & _)].
      pose proof (GzReadSkipW.psiL_range h);pose proof (GzReadRunPd.chg_range g).
      unfold GzReadRunL.gz_fetch_nL in paid. destruct (GzReadRun.gz_exitR (code,h));cbn [snd] in paid;lia.
    - exact (Permutation.Permutation_in b order member). }
  pose proof (track_fetch T R m st d lib g fc Rx mx sx dx libx h fcx code es tracking before hand relation events new older new_owned tick config kept fetched represented) as tracking'.
  pose proof (proj1 (proj1 (proj1 (proj1 relation)))) as rh;change (GzReadM.gz_rhinv h) in rh.
  pose proof (proj1 (proj2 fetched)) as formed.
  destruct (Z.eqb_spec (gz_have h) 0) as [none|some].
  - unfold S.after_refill in result;fold off left in result;rewrite none,Z.eqb_refl in result.
    rewrite (returned_model _ _ _ dx (Model.empty fuel n passes left prior g h failed _ _ empty none ltac:(unfold off in width;lia))).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret,evtF_done.
    destruct result as (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & final & state & active & flag & data & writes & mono & valid & stack & frame).
    set (next:=if failed then h else gz_set_past 1 h) in *.
    assert (tracked_final:tracked Rx final sx dx libx next).
    { eapply track_store;[exact tracking'|exact parent|exact represented|destruct failed;reflexivity|destruct failed;reflexivity|exact frame]. }
    destruct prior as [|b prior];cbn [raw GzipGetsFileLoop.terminated_line] in state,data |- *.
    + exists libx,frx,fcx,u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,final,old.
      exact (conj state (conj tracked_final (conj active (conj I (conj data (conj valid (conj stack formed))))))).
    + destruct data as [out full].
      exists libx,frx,fcx,u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,final. eexists. split;[exact state|].
      split;[exact tracked_final|]. split;[exact active|].
      split;[apply line_at;[exact bytes|unfold off in width;lia|exact out]|exact (conj full (conj valid (conj stack formed)))].
  - pose proof (GzipReadFieldsAU.have_range h rh) as hv.
    assert (positive:0<gz_have h) by lia.
    eapply (consume passes IH tx Rx mx sx dx libx h frx fcx ms prior old failed g);
      first [exact width|exact rounds|exact positive|exact rh|exact skips|exact stateh|exact tracking'|exact parent|
        exact represented|exact bytes|exact result|exact (Model.budget _ _ _ _ _ _ relation paid positive time)|lia].
Qed.
End Loop.
