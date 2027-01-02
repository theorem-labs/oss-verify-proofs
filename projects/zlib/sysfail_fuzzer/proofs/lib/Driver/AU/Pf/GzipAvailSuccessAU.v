(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipAvailBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzqLocalsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU F_errno_location.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailPrepareAU GzipAvailStartAU GzipAvailOuterAU GzipAvailTurnsAU
  GzAvailLoadWalkPfAU GzRdOpsNrLeafPfAU GzLoadWalkPfAU WriterCommitAU GzipAvailFinishAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module W:=GzAvailLoadWalkPfAU. Module S:=GzipAvailStartAU. Module P:=GzipAvailPrepareAU.
Module O:=GzipAvailOuterAU. Module F:=GzipAvailFrameAU. Module Loop:=GzipAvailTurnsAU.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation mem:=(word->option byte). Local Notation ablk3:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation E:=S.E. Local Notation depth:=TrampSysStmt2SAU.READ_DEPTH_A.
Module G:=GzLoadWalkPfAU.
Local Notation site:=(wz (AddrAUS.f_gz_avail+436)).
Module K:=GzipAvailFinishAU.
Section Success.
Context {rc:runConstT} (resv:list (Z*Z)) (D T:Z) (L:AU.AsanW.ABase.alayout) (R:footprint) (st:ModelA.PStateA)
    (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib:list ablk3) (fk:list AU.AsanW.ABase.ablock).
Local Notation sys:=(DslZlibS.zt_sys (DState.d_t d)). Local Notation errno0:=(DslZlibS.zt_errno (DState.d_t d)).
Theorem cases ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc lo B p g table bi obj self nin old ms m1 j r got sy er :
  let top:=bv_unsigned sp in let inner:=top-80 in let q:=inner-128 in let H:=top-68 in let base:=ab3_addr obj in let ai:=gz_avail_in g in
  let cap:=count old in let n:=cap-ai in let after:=GzipAvailBytes.replace_bytes old (Z.to_nat ai) got in
  let sv:=W.gav_savedAU s6 s5 s4 s3 s2 s1 s0 ra in
  let svin:=G.gld_savedAU s11 s10 s9 s8 s7 (wz (shadow_of p+6)) (wz (shadow_of p+18)) (wz (Z.shiftr p 3+17))
      (wz SHB) (wz (p+136)) (wz (p+48)) (wz (p+144)) site in
  let phase:=(H,H+4)::F.writes (q-depth) q tp (base+ai) n in
  208+depth<=D -> (0<=r \/ (r= -1 /\ er=11 /\ got<>[])) -> P.blocks table lib p g bi obj self -> cap<=ab3_size obj -> 0<cap<=65536 -> 0<=ai<=cap ->
  amem_rng base cap -> gz_fpA R p -> F.pre resv D T L R m1 st (F.state d sys 0) lb lib fk ra sp tp fc lo B ->
  rw_cells psegsAUS m1 inner [CB 12 j] -> rw_cells psegsAUS m1 (inner+16) sv -> P.fields m1 p (gz_set_again 0 g) nin base ->
  Loop.exit resv D T L R st d lb lib fk lo B p (gz_fd g) ai E obj old ra sp gp tp site
      (wz (p+144)) (wz (p+48)) (wz (p+136)) (wz SHB) (wz (Z.shiftr p 3+17)) (wz (shadow_of p+18)) (wz (shadow_of p+6))
      s7 s8 s9 s10 s11 f fc m1 r got sy er ms ->
  evtF psegsAUS R (fun final=>let mf:=ms_mem final in
     K.returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc mf final /\
     K.accepted_flag resv (r<?0) D T L R st (F.state d sy er) lb lib fk ra sp tp fc lo B p base (ai+count got)
       (if r=?0 then 1 else 0) old m1 mf phase after) ms.
Proof.
  intros top inner q H base ai cap n after sv svin phase deep outcome region fits width bounds app cover origin head saved fields
    (mr & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & shape & ready & _).
  destruct ready as (parent & pin & kp & data & clean & blk & fd & countcell & innerframe & amount & erange & reads & mono).
  fold inner q H base ai cap svin phase in reads. pose proof region as [listed above below _ selfmem addr hsize hbase hend apart _].
  pose proof origin as [(_ & _ & _ & _ & ceiling & sys0 & _ & _ & floor & _) (thread & align & _ & _ & upper & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_hi rc). pose proof (@ATOP_lo rc).
  change depth with 4144 in deep.
  assert (small:0<AddrAUS.img_hi /\ TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\
      errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi /\ AddrAUS.img_hi<=SHB)
    by (repeat split;first [apply Z.ltb_lt;reflexivity|apply Z.leb_le;reflexivity]).
  destruct (S.facts resv D T L R mr st (F.state d sy er) lb lib fk ra sp tp fc lo B parent) as (places & _).
  destruct (places 80 top ltac:(lia) ltac:(unfold top;lia) (Z.le_refl _) align) as (geo & fp).
  destruct (places 128 inner ltac:(lia) ltac:(unfold inner,top;lia) ltac:(unfold inner,top;lia)
    ltac:(unfold inner,top;rewrite Zminus_mod,align;reflexivity)) as (igeo & ifp).
  assert (rq:lo<=q-depth) by (change depth with 4144;unfold q,inner,top;lia).
  assert (broad:munch (F.writes (q-depth) top tp (base+ai) n) m1 mr).
  { eapply munch_weaken;[|exact reads]. intros x out;unfold phase,F.writes in *;cbn [outside] in *;
      unfold H,q,inner in *;change depth with 4144 in *;intuition lia. }
  pose proof (K.handle_kept resv D T L R m1 mr st (F.state d sys 0) lb lib fk ra sp tp fc lo B
    (q-depth) top (base+ai) n table p (gz_set_again 0 g) bi obj self nin origin ltac:(destruct region;constructor;assumption)
    fields rq ltac:(lia) ltac:(unfold n,cap,base in *;lia) ltac:(unfold amem_rng,n,cap,base in *;intuition lia) broad mono) as untouched.
  destruct untouched as [block fd' cap' incell retry eofcell next aicell].
  assert (parent_keep:forall a cs,inner<=a -> a+Z.of_nat(cells_size cs)<=top -> (a+Z.of_nat(cells_size cs)<=H \/ H+4<=a) ->
     rw_cells psegsAUS m1 a cs -> rw_cells psegsAUS mr a cs).
  { intros a cs left right away oldcell. eapply rw_cells_transport;[exact oldcell|exact reads|exact mono|].
    unfold phase,F.writes,TrampSysStmt.errno_ivl;rewrite thread;cbn [disjoint_from];unfold inner,q,H,top,n,base in *;intuition lia. }
  assert (frame:rw_cells psegsAUS mr inner (CB 12 j::C4 (wz (count got))::sv)).
  { apply (GzqLocalsP.rw_cells_app2 _ _ _ [CB 12 j;C4 (wz (count got))] sv).
    - apply (GzqLocalsP.rw_cells_app2 _ _ _ [CB 12 j] [C4 (wz (count got))]).
      + eapply parent_keep;[lia|change (inner+12<=top);unfold inner;lia|left;change (inner+12<=H);unfold inner,H;lia|exact head].
      + change (rw_cells psegsAUS mr (inner+12) [C4 (wz (count got))]);replace (inner+12) with H by (unfold inner,H;ring);exact countcell.
    - eapply parent_keep;[change (inner<=inner+16);lia|change (inner+16+64<=top);unfold inner;lia|right;change (H+4<=inner+16);unfold inner,H;lia|exact saved]. }
  pose proof parent as [(_ & _ & _ & _ & _ & sysr & _ & _ & _ & valid & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sysr) as (_ & stack & _).
  assert (len:length after=length old) by (apply GzipAvailBytes.size;unfold cap,n in *;lia).
  assert (done_:forall final mb flag b1 b2,
     K.flagged p (r<?0) mr mb flag -> flag=(if r=?0 then 1 else 0) ->
     G.gld_ret_postAU site gp tp t0 t1 t2 (wz (p+144)) (wz (p+48)) (wz 0) b1 b2 a3 a4 a5 a6 a7
      (wz (p+136)) (wz SHB) (wz (Z.shiftr p 3+17)) (wz (shadow_of p+18)) (wz (shadow_of p+6))
      s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc mb inner lo final ->
     evtF psegsAUS R (fun exit=>let mf:=ms_mem exit in
       K.returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc mf exit /\
       K.accepted_flag resv (r<?0) D T L R st (F.state d sy er) lb lib fk ra sp tp fc lo B p base (ai+count got)
         (if r=?0 then 1 else 0) old m1 mf phase after) final).
  { intros final mb flag b1 b2 (eofb & retryb & mue & wme & ok) -> (-> & stackb).
    assert (cb:forall a cs, (a+Z.of_nat (cells_size cs)<=p+76 \/ p+92<=a) -> rw_cells psegsAUS mr a cs -> rw_cells psegsAUS mb a cs).
    { intros a cs split oldc. eapply rw_cells_transport;[exact oldc|exact mue|exact wme|destruct (r<?0);unfold K.flag_window;cbn [disjoint_from];intuition lia]. }
    assert (blkb:gz_blkA mb p).
    { eapply (gz_blkA_munch (K.flag_window p (r<?0)) mr mb);[lia| |exact blk|exact mue].
      intros x h;destruct (r<?0);unfold K.flag_window;cbn [outside];destruct blk as (_ & _ & appp);unfold amem_rng,HIGHMEM_LO,SHB in *;intuition lia. }
    assert (entry:W.gav_done_preAU p ai nin base (count got) mb R top lo j sv).
    { unfold W.gav_done_preAU. split;[lia|]. split;[lia|]. split;[unfold n in *;lia|].
      split;[eapply cb;[cbn [cells_size csize];lia|exact aicell]|].
      split;[eapply cb;[cbn [cells_size csize];lia|exact next]|].
      split;[eapply cb;[cbn [cells_size csize];lia|exact incell]|]. split;[exact blkb|].
      split;[|split;[left;unfold top;lia|exact cover]]. unfold W.gav_midAU.
      split;[apply cb;[right;unfold inner,top;lia|exact frame]|exact (conj stackb (conj ok (conj geo fp)))]. }
    replace (ret_pc _) with site by (apply bv_eq;vm_compute;reflexivity).
    eapply evtF_mono;[eapply W.gz_avail_load_done_walkAU;exact entry|].
    intros end_ (c1 & mf & -> & countf & nextf & muf & good & stkf & wmf).
    cbv zeta. split.
    - unfold K.returned. do 14 eexists. unfold top;rewrite Z_to_bv_bv_unsigned;reflexivity.
    - exact (K.complete_flag resv (r<?0) D T L R st (F.state d sy er) lb lib fk ra sp tp fc lo B table p g bi obj self old after
        m1 mr mb mf phase (ai+count got) (if r=?0 then 1 else 0) ltac:(lia) parent pin kp region fits len
        data clean blk reads mono eofb retryb mue wme countf nextf muf wmf good). }
  destruct outcome as [pos|(-> & -> & gotnz)].
  { rewrite (proj2 (Z.ltb_ge r 0) pos) in done_ |- *. destruct (Z.eq_dec r 0) as [eof|positive].
  - subst r. cbn [Z.leb] in shape. rewrite shape.
    pose proof (rw_cells_merge psegsAUS mr (inner+ -128) [] (G.gld_spillAU p H) svin innerframe) as merged.
    eapply evtF_cut;[eapply G.gz_load_read_eof_walkAU;[exact eofcell|exact blk| |left;unfold inner,top;lia|exact cover]|].
    + unfold G.gld_midAU. split;[exact merged|].
      assert (lo<=q<=top) by (unfold q,inner,top;lia). split;[exact (proj1 (stk_split _ _ lo q _ stack ltac:(unfold top in *;lia)))|].
      exact (conj valid (conj igeo ifp)).
    + intros terminal (mb & returned & eb & u & good & wm). eapply done_;[exact (K.eof_step p mr mb 1 retry eb u wm good)|reflexivity|exact returned].
  - rewrite (proj2 (Z.leb_gt r 0) ltac:(lia)) in shape.
    eapply done_;[exact (K.eof_step p mr mr 0 retry eofcell (munch_refl _ _) (wmono_refl _ _) valid)|
      rewrite (proj2 (Z.eqb_neq r 0) positive);reflexivity|exact shape]. }
  cbn [Z.leb Z.ltb Z.eqb] in shape,done_ |- *. rewrite shape.
  destruct (S.facts resv D T L R mr st (F.state d sy 11) lb lib fk ra sp tp fc lo B parent) as
    (_ & (epos & ebelow & ealign & eapp & eshadow & efp & esfp) & _ & _ & errno & scope).
  destruct (scope H ltac:(unfold H,top;lia) ltac:(unfold H,top;lia)) as [hfp hsfp].
  destruct (Loop.count_shadow resv D T L R st d lb lib fk lo B ra sp tp fc sy 11 mr ltac:(change depth with 4144;lia) parent) as (hshadow & halign & happ).
  assert (errready:G.gld_again_preAU p E H (count got) 0 mr R inner lo svin).
  { unfold G.gld_again_preAU. do 6 (split;[assumption|]). split;[exact countcell|].
    do 5 (split;[assumption|]). split;[unfold cap,n in *;lia|]. split;[exact retry|]. split;[exact blk|]. split.
    - unfold G.gld_midAU;split;[exact innerframe|]. split;[eapply (proj1 (stk_split _ _ lo q _ stack ltac:(unfold q,inner,top;lia)))|].
      exact (conj valid (conj igeo ifp)).
    - split;[left;unfold inner,top;lia|]. split;[left;lia|]. split;[right;unfold H,top;lia|exact cover]. }
  eapply evtF_cut;[eapply G.gz_load_read_fail_walkAU;[exact ifp|lia]|]. intros last ->.
  eapply evtF_cut;[eapply G.gz_load_err_again_walkAU;[exact errready|destruct got;[contradiction|cbn;lia]]|].
  intros terminal (mb & returned & marked & touch & good & wm).
  eapply done_;[exact (K.retry_step p mr mb eofcell marked touch wm good)|reflexivity|exact returned].
Qed.
Theorem call ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc lo B p g table bi obj self nin old ms m1 j r got sy er :
  let top:=bv_unsigned sp in let inner:=top-80 in let q:=inner-128 in let H:=top-68 in let base:=ab3_addr obj in let ai:=gz_avail_in g in
  let cap:=count old in let n:=cap-ai in let after:=GzipAvailBytes.replace_bytes old (Z.to_nat ai) got in
  let sv:=W.gav_savedAU s6 s5 s4 s3 s2 s1 s0 ra in
  let svin:=G.gld_savedAU s11 s10 s9 s8 s7 (wz (shadow_of p+6)) (wz (shadow_of p+18)) (wz (Z.shiftr p 3+17))
      (wz SHB) (wz (p+136)) (wz (p+48)) (wz (p+144)) site in
  let phase:=(H,H+4)::F.writes (q-depth) q tp (base+ai) n in
  208+depth<=D -> 0<=r -> P.blocks table lib p g bi obj self -> cap<=ab3_size obj -> 0<cap<=65536 -> 0<=ai<=cap ->
  amem_rng base cap -> gz_fpA R p -> F.pre resv D T L R m1 st (F.state d sys 0) lb lib fk ra sp tp fc lo B ->
  rw_cells psegsAUS m1 inner [CB 12 j] -> rw_cells psegsAUS m1 (inner+16) sv -> P.fields m1 p (gz_set_again 0 g) nin base ->
  Loop.exit resv D T L R st d lb lib fk lo B p (gz_fd g) ai E obj old ra sp gp tp site
      (wz (p+144)) (wz (p+48)) (wz (p+136)) (wz SHB) (wz (Z.shiftr p 3+17)) (wz (shadow_of p+18)) (wz (shadow_of p+6))
      s7 s8 s9 s10 s11 f fc m1 r got sy er ms ->
  evtF psegsAUS R (fun final=>let mf:=ms_mem final in
     K.returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc mf final /\
     K.accepted resv D T L R st (F.state d sy er) lb lib fk ra sp tp fc lo B p base (ai+count got)
       (if r=?0 then 1 else 0) old m1 mf phase after) ms.
Proof.
  intros top inner q H base ai cap n after sv svin phase deep pos region fits width bounds app cover origin head saved fields exit.
  pose proof (cases ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc lo B p g table bi obj self nin old ms m1 j r got sy er
    deep (or_introl pos) region fits width bounds app cover origin head saved fields exit) as finished.
  rewrite (proj2 (Z.ltb_ge r 0) pos) in finished;exact finished.
Qed.
End Success.
