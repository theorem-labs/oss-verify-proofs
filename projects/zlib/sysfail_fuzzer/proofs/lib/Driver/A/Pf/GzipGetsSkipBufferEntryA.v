(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadAtSkipBufferModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame GzHandleSA ShadowA RTlsA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzRepsCA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA GzRhinvCA LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsOneInputsA GzipGetsBufferedEntryA
  GzipGetsSkipBufferA GzipGetsRefillStartA GzipGetsMemchrWindowA GzipReadAtSkipBufferHandleA GzipReadAtSkipBufferWalkA
  GzipReadSourceA GzipGetsRefillEntryA GzipGetsRefillFrameA
  GzipGetsPublicEntryA GzipReadCallFrameA GzipFetchCallerFrameA GzipGetcIdleA GzipReadBufferLoopFrameA
  GzipReadFileStartFrameA GzipRuntimePinA GzipReadFrameA CharNativeRepresentationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
Import ListNotations. Local Open Scope Z_scope.
Module Op := SA_A43_proof.
Module Source := GzipGetsMemchrWindowA.
Module E := GzipGetsBufferedEntryA.
Module Skip := GzipGetsSkipBufferA.
Module Model := GzipReadAtSkipBufferModel.
Module FC := GzipFetchCallerFrameA.
Module Frame := GzipReadBufferLoopFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ra := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation post := GzipGetcIdleA.native_post.
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation window d lib p g n := (fun a=>gzfpA (bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

Definition after_skip {rc:runConstT} resv D F FB R d s m c p g n fc ms :=
  let top:=ac_s1 F in let sp:=wz top in let lo:=ac_lo F in let fk:=ac_fk (arm_ctxA F FB) in let gx:=Model.skipped g in
  exists la lib er junk s9 s10 old cursor final t0 t1 t2 a3 a5 a6 a7 r7 r8 t3 t4 t5 t6 fr,
    ms=Skip.selected p top (gz_have gx) cursor n (wz (ac_gp F)) thread t0 t1 t2 a3 a5 a6 a7 r7 r8
      t3 t4 t5 t6 fr fc final /\
    A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er /\ handle m d lib p g /\
    pre resv D 0 (ac_L F) R m s d (ac_lb F++la) lib fk ra sp thread fc lo (ac_ab F) /\
    rw_cells psegsAS m io [CB 32769 old] /\ rw_cells psegsAS final io [CB 32769 old] /\
    bv_unsigned sp=top /\ handle final d lib p gx /\ rw_cells psegsAS final (p+8) [C8 (wz cursor)] /\
    FC.saved FC.gzgets p final R top lo (GzipGetsRefillEntryA.outer F FB p n junk s9 s10) /\
    pre resv D 0 (ac_L F) R final s d (ac_lb F++la) lib fk ra sp thread fc lo (ac_ab F) /\ pin final thread /\
    post D sp thread (ac_L F) R (ac_lb F++la) lib fk (window d lib p g n) lo m s d final lib fc (ac_ab F) R.

Definition before_line {rc:runConstT} resv D F FB R d s m c p g n fc ms :=
  let top:=ac_s1 F in let sp:=wz top in let lo:=ac_lo F in let fk:=ac_fk (arm_ctxA F FB) in
  exists la lib er junk s9 s10 old cursor mid t0 t1 t2 r0 r1 b0 b1 b2 b3 a5 a6 a7 r5 r7 r8 r9 r10 r11 t3 t4 t5 t6 fr,
    ms=E.setup_state 796 p ra (wz (top-176)) (wz (ac_gp F)) thread t0 t1 t2 r0 r1 b0 b1 b2 b3 (wz (-5)) a5 a6 a7
       r5 r7 r8 r9 r10 r11 t3 t4 t5 t6 fr fc mid /\
    A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er /\ handle m d lib p g /\
    pre resv D 0 (ac_L F) R m s d (ac_lb F++la) lib fk ra sp thread fc lo (ac_ab F) /\ pin m thread /\
    rw_cells psegsAS m io [CB 32769 old] /\ rw_cells psegsAS mid io [CB 32769 old] /\ bv_unsigned sp=top /\
    handle mid d lib p (Model.skipped g) /\ rw_cells psegsAS mid (p+8) [C8 (wz cursor)] /\
    rw_cells psegsAS mid p [C4 (wz (gz_have (Model.skipped g)))] /\
    FC.saved FC.gzgets p mid R top lo (E.slots junk p n (p+120)++
      GzipReadFrameA.grd_savedA (wz SHB) s10 s9 (wz n) (wz (FB+208)) (wz p) (wz 2) (wz (V_A F))
      (wz (shadow_of FB)) (wz FB) sp (wz (ac_sp F)) ra) /\
    p+248<=top-176 /\ munch (Skip.writes top p) m mid /\ wmono psegsAS m mid.

Theorem run_prefix {rc:runConstT} resv D F FB R d0 d s m c sv i e g p n fc ms :
  4528<=D<=ARM_STACK_A-SA_DS_FRAME -> Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv ->
  Op.room43 d0 0 d -> Op.hslot43 d c i e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  gz_mode g=GZ_READ -> gz_again g=0 -> 0<gz_skip g<=gz_have g -> 1<=n<=32768 -> frm0 fc ->
  (exists m0,DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  GzipGetsPublicEntryA.callsite F FB p n fc m ms -> evtF psegsAS R (before_line resv D F FB R d s m c p g n fc) ms.
Proof.
  intros depth ctx state room slot payload mode again covered width form runtime
    (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s9 & s10 & t3 & t4 & t5 & t6 & fr & ->).
  pose proof ctx as (ok & upper & fb & slen & _). pose proof state as (fp & mc & driver & fake).
  pose proof room as (_ & _ & _ & inv).
  destruct (GzipGetsOneInputsA.geometry F FB R d s m c sv i e g p 176 ltac:(lia) ok upper fb slen fp mc driver fake inv slot payload)
    as (la & lib & er & opened & hand & pword & above & block & hfp & base & geo & area & apart & valid & stack & topw).
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (lo:=ac_lo F) in *.
  destruct (GzipGetsRefillFrameA.ready resv D F FB R d0 d s m c sv la lib er p g fc m depth ctx fp room opened hand
    form runtime (munch_refl _ _) (wmono_refl _ _) valid) as (parent & pinned & _ & old & buffer & _).
  fold top sp lo in parent.
  destruct (Frame.bounds resv D 0 (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ra sp thread fc lo (ac_ab F)
    p g ltac:(lia) parent hand) as (_ & hhigh & floor & lower & blocks). rewrite topw in lower.
  destruct (GzipReadSourceA.output _ _ _ _ _ _ m d p g (gz_skip g) (Source.opened_heap _ _ _ _ _ _ _ _ _ _ opened)
    hand mode covered) as (hv & er32 & _ & have & position & sk & errcell & cursor & obj & alloc & _ & _ & _ & _ & ptr & _).
  pose proof (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 hand))) as (_ & _ & modecell & _ & againcell & _).
  rewrite mode in modecell;rewrite again in againcell.
  assert (allowed:gz_err g=0 \/ gz_err g= -5 \/ 0<gz_have g) by (right;right;lia).
  pose proof (E.enter_with_skip (gz_skip g) ltac:(lia) ra sp (wz (ac_gp F)) thread t0 t1 t2 (wz (ac_sp F)) sp (wz p) n
    a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz p) (wz (FB+208)) (wz n)
    s9 s10 (wz SHB) t3 t4 t5 t6 fr fc m R p lo (gz_err g) (gz_have g)
    pword above block hfp base geo area apart valid stack modecell errcell have againcell sk er32 ltac:(lia)
    allowed ltac:(lia)) as enter.
  rewrite topw in enter,geo,area,apart.
  eapply evtF_cut;[exact enter|]. intros cut (m1 & junk & -> & saved & entry_writes & good & free & wm).
  assert (pnonneg:0<=p) by (pose proof (proj1 (proj1 slot));lia).
  assert (shadow_keep:forall mid,munch (Skip.writes top p) m mid -> gz_blkA mid p).
  { intros mid changes. pose proof block as (_ & _ & band).
    eapply gz_blkA_munch;[exact pnonneg| |exact block|exact changes].
    intros a shadow. cbn [Skip.writes outside];unfold amem_rng,HIGHMEM_LO,SHB,ATOP_MIN in *;
      pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;intuition lia. }
  assert (block1:gz_blkA m1 p).
  { apply shadow_keep. eapply munch_weaken;[|exact entry_writes]. intros x away;cbn [Skip.writes outside] in *;tauto. }
  eapply evtF_cut.
  - eapply Skip.skip_have with (have:=gz_have g)(pos:=gz_pos g)(cursor:=cursor)(lo:=lo);first [eassumption|
      eapply rw_cells_transport;[eassumption|exact entry_writes|exact wm|cbn [disjoint_from cells_size csize];intuition lia]].
  - intros cut (m2 & junk' & r0 & r1 & b0 & b1 & b2 & b3 & r5 & r7 & r8 & r9 & r10 & r11 &
      -> & saved' & count' & ptr' & pos' & zero & turned & wm2 & good' & free').
    assert (through:munch (Skip.writes top p) m m2).
    { eapply munch_trans;[|exact turned]. eapply munch_weaken;[|exact entry_writes].
      intros a away;cbn [Skip.writes outside] in *;tauto. }
    pose proof (wmono_trans _ _ _ _ wm wm2) as mono.
    assert (gx:handle m2 d lib p (Model.skipped g)).
    { eapply (GzipReadAtSkipBufferHandleA.updated m m2 d lib p g top cursor);first [eassumption|lia|idtac].
      eapply munch_weaken;[|exact through]. intros x away;cbn [GzipReadAtSkipBufferWalkA.writes Skip.writes outside] in *;intuition lia. }
    assert (buffer2:rw_cells psegsAS m2 io [CB 32769 old]).
    { eapply rw_cells_transport;[exact buffer|exact through|exact mono|].
      change (disjoint_from (Skip.writes top p) io 32769).
      assert (io+32769<=AddrAS.img_hi /\ AddrAS.img_hi<=ATOP_MIN) by (split;apply Z.leb_le;reflexivity).
      pose proof (@ATOP_lo rc);cbn [Skip.writes disjoint_from];intuition lia. }
    apply evtF_done. exists la,lib,er,junk',s9,s10,old,(cursor+gz_skip g),m2,t0,t1,t2,r0,r1,b0,b1,b2,b3,a5,a6,a7,
      r5,r7,r8,r9,r10,r11,t3,t4,t5,t6,fr.
    refine (conj eq_refl (conj opened (conj hand (conj parent (conj pinned (conj buffer (conj buffer2 (conj topw
      (conj gx (conj ptr' (conj count' (conj _ (conj apart (conj through mono)))))))))))))).
    exact (conj (shadow_keep m2 through) (conj (conj saved' (conj free' (conj good' (conj geo area)))) (conj (or_introl apart) hfp))).
Qed.

Lemma handle_after {rc:runConstT} resv D F FB R d s m la lib p g mid final fc :
  let top:=ac_s1 F in
  pre resv D 0 (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ra (wz top) thread fc (ac_lo F) (ac_ab F) ->
  ATOP<=top-176 -> handle mid d lib p g -> munch [(io,io+1);(top-176,top)] mid final ->
  wmono psegsAS mid final -> handle final d lib p g.
Proof.
  intros top parent floor active edits mono.
  eapply (CharNativeRepresentationA.handle_kept mid final d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) p g active mono).
  pose proof parent as [(heap & _) _].
  intros id addr len member. pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap member) as (low & _ & high).
  pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ heap member) as (positive & _).
  change (AddrAS.img_hi<=addr) in low. change (addr+len<=ATOP) in high.
  assert (io+1<=AddrAS.img_hi /\ io+1<=SHB) by (split;apply Z.leb_le;reflexivity).
  split;[lia|]. intros x inside. pose proof (@ATOP_hi rc). pose proof (@ATOP_lo rc).
  assert (shadow:SHB<=shadow_of x<HIGHMEM_LO)
    by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  split;apply edits;rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in *;lia);
    unfold ATOP_MIN,HIGHMEM_LO in *;cbn [outside];intuition lia.
Qed.

Theorem run {rc:runConstT} resv D F FB R d0 d s m c sv i e g p n fc ms :
  4528<=D<=ARM_STACK_A-SA_DS_FRAME -> Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv ->
  Op.room43 d0 0 d -> Op.hslot43 d c i e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  gz_mode g=GZ_READ -> gz_again g=0 -> 0<gz_skip g<=gz_have g -> 1<n<=32768 -> frm0 fc ->
  (exists m0,DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  GzipGetsPublicEntryA.callsite F FB p n fc m ms -> evtF psegsAS R (after_skip resv D F FB R d s m c p g n fc) ms.
Proof.
  intros depth ctx state room slot payload mode again covered width form runtime site.
  eapply evtF_cut;[exact (run_prefix resv D F FB R d0 d s m c sv i e g p n fc ms depth ctx state room slot payload
    mode again covered ltac:(lia) form runtime site)|].
  intros cut (la & lib & er & junk' & s9 & s10 & old & cursor & m2 & t0 & t1 & t2 & r0 & r1 & b0 & b1 & b2 & b3 &
    a5 & a6 & a7 & r5 & r7 & r8 & r9 & r10 & r11 & t3 & t4 & t5 & t6 & fr & -> & opened & hand & parent & pinned &
    buffer & buffer2 & topw & gx2 & ptr' & count' & (block2 & (saved' & free' & good' & geo & area) & _ & hfp) &
    apart & through & wm2).
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (lo:=ac_lo F) in *.
  destruct (Frame.bounds resv D 0 (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ra sp thread fc lo (ac_ab F)
    p g ltac:(lia) parent hand) as (above & hhigh & floor & lower & blocks). rewrite topw in lower.
  pose proof (GzipReadCallFrameA.have_range g (proj1 ((proj1 (proj2 (proj1 hand))) mode))) as have_range.
  eapply evtF_cut;[eapply GzipGetsRefillStartA.header_at with (lo:=lo);first [eassumption|exact block2]|].
    intros cut (final & -> & outer & header & goodf & freef & wm3).
    assert (changed:munch (Skip.writes top p) m final).
    { eapply munch_trans;[exact through|]. eapply munch_weaken;[|exact header]. intros a away;cbn [Skip.writes outside] in *;tauto. }
    pose proof (wmono_trans _ _ _ _ wm2 wm3) as mono.
    assert (keep:forall a cells,rw_cells psegsAS m2 a cells ->
      p<=a -> a+Z.of_nat (cells_size cells)<=p+248 -> rw_cells psegsAS final a cells).
    { intros a cells existing from to. eapply rw_cells_transport;[exact existing|exact header|exact wm3|cbn [disjoint_from];intuition lia]. }
    assert (countf:=keep _ _ count' ltac:(lia) ltac:(cbn [cells_size csize];lia)).
    assert (ptrf:=keep _ _ ptr' ltac:(lia) ltac:(cbn [cells_size csize];lia)).
    assert (gx:handle final d lib p (Model.skipped g)).
    { eapply (handle_after resv D F FB R d s m la lib p _ m2 final fc parent ltac:(lia) gx2);[|exact wm3].
      eapply munch_weaken;[|exact header];intros a out;cbn [outside] in *;tauto. }
    assert (bufferf:rw_cells psegsAS final io [CB 32769 old]).
    { eapply rw_cells_transport;[exact buffer2|exact header|exact wm3|].
      assert (io+32769<=ATOP_MIN) by (apply Z.leb_le;reflexivity). pose proof (@ATOP_lo rc).
      change (disjoint_from [(top-176,top)] io 32769);cbn [disjoint_from];intuition lia. }
    set (slots:=GzipGetsRefillEntryA.outer F FB p n junk' s9 s10) in *.
    change (rw_cells psegsAS final (top-176) slots) in outer.
    assert (size:Z.of_nat (cells_size slots)=176) by reflexivity.
    pose proof (stk_release psegsAS final lo (top-176) slots freef outer ltac:(lia)) as restored.
    rewrite size in restored;replace (top-176+176) with top in restored by ring.
    assert (fpost:post D sp thread (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) (window d lib p g n)
      lo m s d final lib fc (ac_ab F) R).
    { eapply Frame.caller;[lia|lia|exact parent|exact hand| |exact mono|exact goodf|now rewrite topw].
      rewrite topw;eapply munch_weaken;[|exact changed]. intros a away;cbn [Skip.writes outside] in *;intuition lia. }
    destruct (Frame.reenter resv D 0 (ac_L F) R m final s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ra sp thread fc lo
      (ac_ab F) p g n ltac:(lia) ltac:(lia) parent pinned hand fpost) as (pre' & pin').
    assert (blockf:gz_blkA final p).
    { eapply gz_blkA_munch;[pose proof (proj1 (proj1 slot));lia| |exact block2|exact header].
      intros a shadow;pose proof block2 as (_ & _ & band);cbn [outside];unfold amem_rng,HIGHMEM_LO,SHB,ATOP_MIN in *;
        pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;intuition lia. }
    assert (held:FC.saved FC.gzgets p final R top lo slots)
      by exact (conj blockf (conj (conj outer (conj freef (conj goodf (conj geo area)))) (conj (or_introl apart) hfp))).
    eapply evtF_mono;[eapply Skip.select with (cursor:=cursor)(have:=gz_have g-gz_skip g);first [eassumption|exact (proj1 area)|lia]|].
    intros last reached. exists la,lib,er,junk',s9,s10,old,cursor,final,t0,t1,t2,b3,a5,a6,a7,r7,r8,t3,t4,t5,t6,fr.
    exact (conj reached (conj opened (conj hand (conj parent (conj buffer (conj bufferf (conj topw (conj gx
      (conj ptrf (conj held (conj pre' (conj pin' fpost)))))))))))).
Qed.
