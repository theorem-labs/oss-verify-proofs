(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzReadM DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU
  GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipAvailOuterAU GzipRuntimePinAU
  GzipAvailInputAU GzipAvailMoveAU GzAvailLoadWalkPfAU WriterDirectAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation tbl d lib := (bmapA (DState.d_blocks d) lib).
Local Notation mem:=(word->option byte). Local Notation ablk3:=(AsanCtrl.aptr*Z*Z)%type.
Record blocks {rc:runConstT} table (lib:list ablk3) p g bi (obj self:ablk3) : Prop := {
  buffer_member:In obj lib;
  buffer_above:AddrAUS.img_hi<=ab3_addr obj;
  buffer_end:ab3_addr obj+ab3_size obj<=ATOP;
  handle_block:table (gz_self g)=Some self;
  handle_member:In self lib;
  handle_base:ab3_addr self=p;
  handle_size:248<=ab3_size self;
  handle_above:AddrAUS.img_hi<=p;
  handle_end:p+ab3_size self<=ATOP;
  apart:p+248<=ab3_addr obj \/ ab3_addr obj+ab3_size obj<=p;
  input_owned:In bi (GzStateBlkA.gz_ownedA g)
}.

Record fields (m:mem) p g nin base : Prop := {
  handle:gz_blkA m p;
  fd:rw_cells psegsAUS m (p+28) [C4 (wz (gz_fd g))];
  capacity:rw_cells psegsAUS m (p+40) [C4 (wz (gz_size g))];
  buf:rw_cells psegsAUS m (p+48) [C8 (wz base)];
  retry:rw_cells psegsAUS m (p+76) [C4 (wz (gz_again g))];
  eof:rw_cells psegsAUS m (p+88) [C4 (wz 0)];
  next:rw_cells psegsAUS m (p+136) [C8 (wz nin)];
  avail:rw_cells psegsAUS m (p+144) [C4 (wz (gz_avail_in g))]
}.
Section Prepare.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
Lemma owned D T L R m st d lb lib fk ra sp tp fc lo B p g bi ii obj nin off bs :
  GzipAvailFrameAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> rep m (tbl d lib) p g ->
  GzipAvailInputAU.input m (tbl d lib) p g bi ii obj nin off bs -> In obj lib ->
  AddrAUS.img_hi<=ab3_addr obj -> ab3_addr obj+ab3_size obj<=ATOP ->
  exists self, blocks (tbl d lib) lib p g bi obj self.
Proof.
  intros [(heap & _) _] represented input listed above below.
  destruct represented as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?
    & (self & hit & addr & fits) & _ & _ & _ & _ & _ & _ & _ & _ & _ & separated & _).
  assert (member:In self lib) by (eapply bmapA_In;exact hit).
  assert (inside:In bi (GzStateBlkA.gz_ownedA g)).
  { unfold GzStateBlkA.gz_ownedA,gz_blks. rewrite (GzipAvailInputAU.input_model _ _ _ _ _ _ _ _ _ _ input). cbn;auto. }
  pose proof (separated bi obj inside (GzipAvailInputAU.input_block _ _ _ _ _ _ _ _ _ _ input)).
  assert (all:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (GzCallInstSAU.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap all) as start.
  pose proof (GzCallInstSAU.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap all) as (_ & _ & end_).
  change (AddrAUS.img_hi<=ab3_addr self) in start. exists self. rewrite <-addr in *;constructor;intuition lia.
Qed.

Theorem call D T L R m st d lb lib fk p g lo B
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (f:bvmap 5 word) (fc:bv 32) :
  let q:=bv_unsigned sp-80 in
  let joined:=(fun u0 u1 u2 u3:word=>GzAvailLoadWalkPfAU.gav_join_postAU p ra sp gp tp u0 u1 u2
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 t4 t5 t6 f fc) in
  80<=D -> bv_unsigned a0=p -> 0<gz_size g -> (gz_err g=0 \/ gz_err g= -5) -> gz_eof g=0 ->
  GzipAvailFrameAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  rep m (tbl d lib) p g -> GzStateBlkA.gz_in_heapA (tbl d lib) g (lb++lib) -> GzReadM.gz_rhinv g ->
  evtF psegsAUS R (fun ms=>let mf:=ms_mem ms in
    exists bi ii obj self nin off bs,
    let base:=ab3_addr obj in let moved:=GzipAvailMoveAU.compact bs (gz_avail_in g) off in
    (exists u0 u1 u2 u3,joined u0 u1 u2 u3 mf lo ms) /\
    GzipAvailInputAU.input m (tbl d lib) p g bi ii obj nin off bs /\ blocks (tbl d lib) lib p g bi obj self /\
    GzipAvailFrameAU.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ weak mf tp /\ (strong m tp->strong mf tp) /\
    fields mf p g nin base /\ gz_fpA R p /\
    rw_cells psegsAUS mf base [CB (length bs) moved] /\ length moved=length bs /\
    firstn (Z.to_nat (gz_avail_in g)) moved=GzStateP.zbytes (gz_slice ii off (off+gz_avail_in g)) /\
    shz psegsAUS mf base (count bs) /\
    munch [(q,bv_unsigned sp);(base,base+gz_avail_in g)] m mf /\ wmono psegsAUS m mf)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      f (wz AddrAUS.f_gz_avail) fc None m (seg_rom psegsAUS)).
Proof.
  intros q joined deep addr size err eof0 call pin rep0 heap read.
  destruct (GzipAvailInputAU.entry resv D T L R m st d lb lib fk ra sp tp fc lo B a0 p g deep addr ltac:(lia) err eof0 call rep0 heap read)
    as (bi & ii & obj & nin & off & bs & data & listed & above & below & raw).
  destruct (owned D T L R m st d lb lib fk ra sp tp fc lo B p g bi ii obj nin off bs call rep0 data listed above below)
    as (self & region).
  pose proof data as [model hit ilen fits pending range cursor cell len live [sh app] fd32 fd0 cap0 ag0].
  pose proof raw as (_ & _ & _ & _ & eofcell & aicell & nextcell & incell & gz & _ & _ & geo & fp & _ & _ & cover).
  pose proof call as [(_ & _ & _ & _ & _ & sys & errno & _ & floor & _) (thread & _)].
  pose proof (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_hi rc) as hi. pose proof (@ATOP_lo rc) as floor0.
  set (base:=ab3_addr obj) in *. assert (start:0<AddrAUS.img_hi /\ GzCallInstSAU.gzc_errno_addrA (wz GzCallInstSAU.gzc_RATPA)+4<=AddrAUS.img_hi)
    by (split;[apply Z.ltb_lt|apply Z.leb_le];reflexivity).
  assert (shadow:shz psegsAUS m base (count bs) /\ amem_rng base (count bs)) by (rewrite len;auto).
  pose proof region as [_ _ _ _ _ _ hlen habove hbelow separated _].
  eapply evtF_mono;[eapply (GzipAvailMoveAU.call resv D T L R m st d lb lib fk p lo B obj bs (gz_err g) (gz_avail_in g) nin off);
    first [exact deep|exact call|exact raw|exact listed|exact above|exact below|exact cell|exact shadow|
      solve [intros pos;exact (proj2 (cursor pos))]|lia]|].
  intros ms (join & (actual & -> & byteslen & prefix & result) & mu & wm).
  set (mf:=ms_mem ms) in *. fold base q in mu.
  assert (valid:mem_inv psegsAUS mf).
  { destruct join as (u0 & u1 & u2 & u3 & a1' & a2' & a3' & a4' & a5' & a6' & a7' & j & m' & eqn & rest).
    destruct rest as (_ & _ & safe & _). unfold mf. rewrite eqn. exact safe. }
  assert (transport:forall a cs,p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
      rw_cells psegsAUS m a cs -> rw_cells psegsAUS mf a cs).
  { intros a cs pa end_ old. eapply rw_cells_transport;[exact old|exact mu|exact wm|].
    cbn [disjoint_from]. unfold q;intuition lia. }
  assert (shadow_free:forall y,SHB<=y<HIGHMEM_LO -> outside [(q,bv_unsigned sp);(base,base+gz_avail_in g)] y).
  { intros y band. cbn [outside]. unfold amem_rng,HIGHMEM_LO,SHB,q in *;intuition lia. }
  assert (stronger:GzipAvailFrameAU.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ weak mf tp /\ (strong m tp->strong mf tp)).
  { pose proof (GzipAvailOuterAU.heap_store resv D T L R st d lb lib fk lo B ra sp tp fc m mf q base (gz_avail_in g) obj
      (DslZlibS.zt_errno (DState.d_t d)) ltac:(lia) call pin ltac:(unfold q;lia) listed above (Z.le_refl _) ltac:(lia)) as keep.
    rewrite GzipAvailOuterAU.state_same in keep. apply keep;[|exact wm|exact valid|].
    - eapply munch_weaken;[|exact mu]. intros x out;cbn [outside] in *;tauto.
    - eapply rw_cells_transport;[exact (proj1 errno)|exact mu|exact wm|].
      rewrite thread;cbn [disjoint_from cells_size csize];unfold q;intuition lia. }
  exists bi,ii,obj,self,nin,off,bs. cbv zeta. fold base. split;[exact join|].
  split;[exact data|]. split;[exact region|]. destruct stronger as (after & afterpin & keep).
  split;[exact after|]. split;[exact afterpin|]. split;[exact keep|]. split.
  - constructor;[eapply gz_blkA_munch;[lia|exact shadow_free|exact gz|exact mu]|..].
    all:eapply transport;[lia|cbn [cells_size csize];lia|eassumption].
  - split;[exact cover|]. split;[exact result|]. split;[exact byteslen|]. split;[now rewrite prefix|].
    split;[|exact (conj mu wm)]. eapply GzLeafStateAU.shz_agreeA;[lia|exact (proj1 shadow)| |].
    all:try (intros x inbuf);apply mu;rewrite wa_unsigned;try apply shadow_free;
      match goal with |- context [shadow_of ?y]=>pose proof (WriterDirectAU.gwdA_shadow_band 0 0 0 0 0 0 0 0 y ltac:(lia)) end;
      unfold SHB,HIGHMEM_LO in *;intuition lia.
Qed.
End Prepare.
