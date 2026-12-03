(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzErrorS StrError GzipReadFileModel GzipReadTurnProgress GzBoundS DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA AddrAUS GzCallAU GzCallInstSAU GzDpostMonoAU GzDpostSeqAU GzWriteSAU GzReadSAUW2 GzReadSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadHeadAU GzipBulkReadLoopAU GzipReadPrefixOutputAU
  GzipAvailFrameAU GzipGetcInvokeAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU.
Local Notation img:=psegsAUS. Local Notation io:=AddrAUS.d_sc_io. Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation tab d lib:=(bmapA (d_blocks d) lib). Local Notation step:=GzipReadFileModel.advance.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA. Local Notation W:=GzReadSAUW2.blk_mkeepA.
Local Notation DS:=(dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Definition stopped remain n code:=(remain=?n) || (code=? -1).
Definition finished remain n g:=let h:=step g n in if remain=?n then h else if gz_eof h=?0 then h else gz_set_past 1 h.
Section Native.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition outcome D T L R m st d lb lib fk lo B p g dest got remain k code
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc (writes:list (Z*Z)) (last:machine_state) :=
  let mf:=ms_mem last in
  F.post D sp tp L R lb lib fk (fun a=>p<=a<p+96) lo m st d mf lib fc B R /\
  F.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ pin mf tp /\ munch writes m mf /\ wmono img m mf /\
  if stopped remain k code then
    hand mf d lib p (finished remain k g) /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
      last=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (got+k)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        fr (ret_pc ra) fc None mf (seg_rom img)
  else hand mf d lib p (step g k) /\
    GzipBulkReadHeadAU.at_head R mf lo p (dest+k) (got+k) (remain-k) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc last.
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma bind f fuel remain acc (bytes:list Z) code g d R st Q ms (returned:machine_state->Prop) :
  let k:=len bytes in evtF img R returned ms ->
  (stopped remain k code=true -> forall last,returned last -> Q (acc++bytes,step g k,d) st R last) ->
  (stopped remain k code=false -> forall last,returned last ->
    impl R (lift (Loop.model fuel f (remain-k) (acc++bytes) (step g k)) d) st Q last) ->
  impl R (lift (GzReadLoopInvP.PROG f fuel remain acc k bytes (code=? -1) g) d) st Q ms.
Proof.
  intros k native done resume.
  assert (same:((remain-k=?0) || (code=? -1))%bool=stopped remain k code).
  { unfold stopped;f_equal;destruct (Z.eqb_spec remain k) as [->|different];[rewrite Z.sub_diag;reflexivity|apply Z.eqb_neq;lia]. }
  unfold GzReadLoopInvP.PROG;rewrite same;destruct (stopped remain k code).
  - apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_retA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ d st Q ms)).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret;eapply evtF_mono;[exact native|apply done;reflexivity].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA;eapply SysStepF.implF_from_evtF.
    eapply evtF_mono;[exact native|apply resume;reflexivity].
Qed.
End Native.
Section Result.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (f:nat) (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (orig:footprint)
  (entry:word->option byte) (d0:DS) (lb lib0:list block) (fk:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (lo B p n:Z) (g0:gzst)
  (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation fp:=(gzfpA (tab d0 lib0) p g0).
Local Notation window:=(fun a=>fp a \/ GzReadP.in_buf io n a).
Local Notation exit_:=(Loop.exit D L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation holds:=(Loop.holds resv D f L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 exit_).
Definition continuing fuel (acc bytes:list Z) g d :=
  let out:=acc++bytes in let h:=step g (len bytes) in
  GzipReadTurnProgress.state fuel (n-len out) h d /\ Loop.ticks f d0 n fuel out h d /\
  GzReadSAUW2.rd_f2sA h d /\ GzipGetcInvokeAU.conditions h /\ gz_mode h=GZ_READ /\ gz_skip h=0 /\
  GzBoundS.gz_lowU h /\ GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP /\
  d_alloc_n d0<=d_alloc_n d<=d_alloc_n d0+GzReadP.GZREAD_TICKS_S /\
  gz_pos h+gz_skip h<=GzBoundS.GZ_BND+len out /\ gz_self h=gz_self g0 /\
  (forall id,In id (gz_blks h) -> In id (gz_blks g0) \/ d_alloc_n d0<=Z.of_N id) /\
  (forall id e,ZHooksD.blk_lookup id (d_blocks d)=Some e -> ZHooksD.blk_lookup id (d_blocks d0)=Some e \/ d_alloc_n d0<=Z.of_N id).

Theorem run fuel R m st d lib fc g acc (bytes:list Z) code ms (writes:list (Z*Z)) :
  let got:=len acc in let remain:=n-got in let k:=len bytes in let out:=acc++bytes in let T:=Loop.budget d0 d in
  0<remain<=32768 -> k<=remain -> n<=32768 -> holds fuel ->
  (forall a width,io<=a -> a+width<=io+n -> disjoint_from writes a width) ->
  F.post D sp tp L orig lb lib0 fk window lo entry st d m lib fc B R ->
  GzCallAU.gz_lkeepA d0 d lib0 lib -> GzCallAU.gz_bkeepA d0 d lib0 fp -> W g0 g (tab d0 lib0) (tab d lib) ->
  GzReadSAU.buf_bytesA io out m -> (exists suffix,rw_cells img m (io+len out) [CB (Z.to_nat (n-len out)) suffix]) ->
  (stopped remain k code=false -> continuing fuel acc bytes g d) ->
  evtF img R (outcome resv D T L R m st d lb lib fk lo B p g (io+got) got remain k code ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc writes) ms ->
  impl R (lift (GzReadLoopInvP.PROG f fuel remain acc k bytes (code=? -1) g) d) st exit_ ms.
Proof.
  intros got remain k out T width fits max ih apart previous lists blocks maps data tail continues native.
  assert (count:len out=got+k) by (unfold out,got,k;rewrite length_app,Nat2Z.inj_add;reflexivity).
  assert (combine:forall mf,F.post D sp tp L R lb lib fk (fun a=>p<=a<p+96) lo m st d mf lib fc B R ->
    F.post D sp tp L orig lb lib0 fk window lo entry st d mf lib fc B R).
  { intros mf effect. eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
    - eapply GzDpostSeqAU.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact previous|exact effect].
    - intros a [old|field];[exact old|left;left;lia]. }
  assert (buffer:forall mf,munch writes m mf -> wmono img m mf -> GzReadSAU.buf_bytesA io out mf /\
      exists suffix,rw_cells img mf (io+len out) [CB (Z.to_nat (n-len out)) suffix]).
  { intros mf change mono. destruct tail as (spare & old). split.
    - eapply rw_cells_transport;[exact data|exact change|exact mono|]. cbn [cells_size csize];rewrite Nat.add_0_r;apply apart;unfold remain in *;lia.
    - exists spare;eapply rw_cells_transport;[exact old|exact change|exact mono|]. cbn [cells_size csize].
      rewrite Nat.add_0_r,Z2Nat.id by (unfold remain in *;lia);apply apart;unfold remain in *;lia. }
  eapply (bind resv f fuel remain acc bytes code g d R st exit_ ms);[exact native| |].
  - intros done last (effect & after & strong & changes & mono & route). rewrite done in route.
    destruct route as (physical & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & machine).
    destruct (buffer _ changes mono) as (data1 & spare & tail1).
    assert (model:Loop.finish n out (step g k)=finished remain k g).
    { unfold Loop.finish,finished;rewrite count;fold remain.
      destruct (Z.eqb_spec remain k) as [full|short].
      - replace (n-(got+k)) with 0 by (unfold remain in full;lia);reflexivity.
      - assert (leftover:(n-(got+k)=?0)=false) by (apply Z.eqb_neq;unfold remain in short;lia). rewrite leftover.
        destruct (gz_eof (step g k)=?0);reflexivity. }
    unfold Loop.exit;cbv zeta;fold out k;rewrite model.
    exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fc,(ms_mem last),lib.
    split;[rewrite count;exact machine|]. split;[exact (combine _ effect)|]. split;[exact lists|]. split;[exact physical|].
    split;[exact blocks|]. split;[exact data1|]. split.
    + unfold finished;destruct (remain=?k),(gz_eof (step g k)=?0);exact maps.
    + split;[apply (GzipReadPrefixOutputAU.joined_whole (ms_mem last) n out spare);[unfold remain in *;lia|exact data1|exact tail1]|unfold remain in *;lia].
  - intros more last (effect & after & strong & changes & mono & route). rewrite more in route. destruct route as (physical & head).
    destruct (buffer _ changes mono) as (data1 & tail1).
    destruct (continues more) as (fuel1 & ticks1 & file & flags & mode & clean & low & sum & allocations & position & self & owners & fresh).
    assert (less:remain<>k) by (intros ->;unfold stopped in more;rewrite Z.eqb_refl in more;discriminate).
    change (impl R (lift (Loop.model fuel f (remain-k) out (step g k)) d) st exit_ last).
    replace (remain-k) with (n-len out) by (rewrite count;unfold remain;ring).
    eapply (ih R (ms_mem last) st d lib fc (step g k) out last).
    + unfold remain in *;lia.
    + exact fuel1.
    + unfold Loop.ready;cbv zeta;fold T. split.
      * rewrite count;replace (io+(got+k)) with (io+got+k) by ring;replace (n-(got+k)) with (remain-k) by (unfold remain;ring);exact head.
      * exact (conj after (conj strong (conj physical (conj file (conj flags (conj mode (conj clean (conj low (conj sum
          (conj data1 (conj tail1 (conj (combine _ effect) (conj lists (conj blocks (conj maps (conj allocations
          (conj position (conj self (conj owners fresh))))))))))))))))))).
    + exact ticks1.
Qed.
End Result.
