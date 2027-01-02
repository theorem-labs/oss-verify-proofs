(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipInputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipFreshStatement GzInflCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipInflateLiftA GzipInflateReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead InflateCarDef GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
Import -(notations) ZIface InflateState GzHeader.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflCtx6a.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
#[local] Abbreviation psa_so := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
#[local] Abbreviation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation to_ablockS := GzCallA.to_ablockS.
#[local] Abbreviation bmapA := LibBlkMapA.bmapA.
Local Notation wz z := (Z_to_bv 64 z).


#[local] Abbreviation inf_blksS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks.

Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.GzipFreshStatement.
Module Lift := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipInflateLiftA.
Module Returns := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipInflateReturnA.
Import GzInflCallSA.
Local Abbreviation AI := AInstanceFSA.AI_SA.
Local Abbreviation gz_infrep := GzRepsCA.gz_infrepCA.
Local Abbreviation sm_freeS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free.
Local Abbreviation ck_tabs_shz0S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmt.ck_tabs_shz0.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzDecompWalkPfA GzRdOpsNrLeafPfA.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzDecompWalkPfA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipDecompGrowth.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcL0 GzStateP Pf.GzqRepCellsP WriteKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostSeqA GzCallInstSA GzRepsCA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwhookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLookCopyPostA GzipDecompUserStepA GzipDecompJunkA GzipDecompResumeA GzipLookReturnedA.
Module StepProof:=GzipDecompUserStepA.
Module F:=StepProof.Effects.F.
Module C:=GzCallInstSA.
Module N:=GzRdOpsNrLeafPfA.
Module H:=GzHandleSA.
Local Notation segs:=psegsAS.
Local Notation rep:=(GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation buffer m a bs:=(rw_cells segs m a [CB (length bs) (Stdio.to_bytes bs)]).

Section Advance.
Context {rc:runConstT} (resv:list (Z*Z)) (L:alayout) (RNG:footprint) (d:DSA) (s:PStateA)
  (LB LBL:list ablk3) (FK:list ablock) (m:mem) (gp tp s3 last:word) (SP p lo B inp internal base had:Z)
  (g:gzst) (z:zstrm) (ist:inflate_state) (acc:list Z).
Variables (junk:list byte) (link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11:word).
Local Notation saved:=(Walk.gdc_spillA junk p++Walk.gdc_savedA v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 link).
Local Notation used:=(zlength acc).
Local Notation outp:=(base+used).
Local Notation out_cap:=(had-used).
Local Notation inb:=(GzReadM.gz_in_bytes g).
Local Notation sp:=(wz (SP + -144)).
Local Notation ret:=(wz (AddrAS.f_gz_decomp+232)).
Local Notation old:=(bmapA (DState.d_blocks d) LBL).
Local Notation win:=(fun a=>GzStateBlkA.gzfpA old p g a \/ base<=a<base+had).
Local Notation atdispatch rv room u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 fr fc mf:=
  (Walk.gdc_at_msA (AddrAS.f_gz_decomp+268) p had s3 (wz rv) ret gp tp u0 u1 u2 (wz room)
     a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 fr fc mf SP).

Definition dispatch_post D ds ps Rx h next room rv (final:machine_state) :=
  exists lib u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 fr fc' mf,
    let table:=bmapA (DState.d_blocks ds) lib in
    final=atdispatch rv room u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 fr fc' mf /\
    F.post D sp tp L RNG LB LBL FK win lo m ps ds mf lib fc' B Rx /\ GzCallA.gz_lkeepA d ds LBL lib /\
    (forall b obj,old b=Some obj -> table b=Some obj) /\
    DState.d_alloc_n d<=DState.d_alloc_n ds<=DState.d_alloc_n d+1 /\
    DState.d_cfg ds=DState.d_cfg d /\ DState.d_sched32 ds=DState.d_sched32 d /\
    DslZlibS.zt_sys (DState.d_t ds)=DslZlibS.zt_sys (DState.d_t d) /\
    rep mf table p h /\ GzStateBlkA.gz_in_heapA table h lib /\ rw_cells segs mf (SP + -144) saved /\
    buffer mf base next /\ rw_cells segs mf (p+160) [C8 (wz (base+zlength next))] /\
    rw_cells segs mf (p+168) [C4 (wz room)] /\ 0<=room<2^31 /\ -2^31<=rv<2^31 /\ N.nrl_fpA Rx 144 SP /\ GzipDecompGrowth.grew d ds g h.

Theorem run D T fc ist' zr header ds ps Rx ms :
  0<=D -> F.pre resv D T L RNG m s d LB LBL FK ret sp tp fc lo B ->
  N.nrl_geoA 144 SP lo -> N.nrl_fpA RNG 144 SP ->
  rep m old p g -> GzStateBlkA.gz_in_heapA old g (LB++LBL) -> GzReadM.gz_rinv g ->
  gz_strm g=GzInf z ist -> 0<gz_avail_in g -> used<had ->
  GzipLookCopyDataA.buffer_locations old g inp internal -> GzipDecompStaticOutputA.inside base had ->
  rw_cells segs m (SP + -144) saved -> buffer m base acc ->
  (gzi_postA AI gz_infrep (wz (AddrAS.f_gz_decomp + 232)) (wz (SP + -144)) gp tp (wz p) (wz (p + 68)) (wz (p + 168)) (s3) (wz (p + 144)) (wz (p + 136)) (wz (shadow_of p + 18)) (wz (-3)) (wz SHB) (wz had) (wz (shadow_of p + 21)) (last) L RNG d s LB LBL FK lo (p + 136) inp outp out_cap
           inb ist m) (((ist',zr),header),ds) ps Rx ms ->
  let ans:=((ist',zr),header) in let h:=GzDcL0.dg2 acc g ans in let next:=GzDcL0.dacc acc ans in
  let room:=had-zlength next in let rv:=zr_rc zr in
  evtF segs Rx (dispatch_post D ds ps Rx h next room rv) ms.
Proof.
  intros depth entry geo fp orig owned inv stream pending left locations fixed saved0 prior returned ans h next room rv.
  unfold dispatch_post.
  assert (used_ok:0<=used<had) by (unfold zlength in *;lia).
  pose proof (proj1 inv) as rh. pose proof (GzReadM.gz_rhinv_want _ rh) as size.
  assert (cap:0<had<2^31) by (change (0<had<2147483648);unfold GzipDecompStaticOutputA.inside in fixed;lia).
  destruct (StepProof.recover resv L RNG d s LB LBL FK m gp tp s3 last SP p lo inp internal base had used g z ist D T fc B
    ist' zr header ds ps Rx ms depth entry geo fp orig owned inv stream pending used_ok locations fixed returned)
    as (lib & post & listkeep & ticks & cfg & schedule & sy & hp1 & rel & ids & carry & live & repr & cursor & (raw & produced) & frame).
  pose proof entry as [(hp0 & _ & _ & _ & _ & _ & _ & _ & floor & _) _].
  pose proof (GzipLookReturnedA.fields L RNG m (psa_m s) _ LB LBL FK p g hp0 orig rh) as (block0 & hfp0 & ptop & _).
  pose proof geo as (stacklo & _ & ceiling & high & _). change (ATOP+4096<=lo) in floor.
  assert (spval:bv_unsigned sp=SP + -144) by (apply Mem.wa_unsigned;unfold HIGHMEM_LO in high;lia).
  assert (ih:gzi_in_blocksA (LB++LBL) p 248).
  { destruct orig as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (k & hit & addr & len) & _).
    exists k;split;[apply in_or_app;right;eapply LibBlkMapA.bmapA_In;exact hit|];lia. }
  destruct (GzipDecompResumeA.inspect L RNG d s LB LBL FK m gp tp s3 last SP p had lo inp outp out_cap inb ist
     ist' zr header ds ps Rx ms returned block0 hfp0 fp ih) as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
       fr & fc' & mf & machine & out & block & hfp & sf & valid & stack & _).
  pose proof returned as (growth & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
    fr0 & fc0 & mu & nb & fresh & eqms & form & shape & err & cnt & interval & nd & related & heap & same_so &
    sched & ram & runtime & errno & stk & sh & pres & sign & perm & engine & cur & bytes & consumed & fits & _).
  assert (history:GzipDecompGrowth.grew d ds g h).
  { eapply (GzipDecompGrowth.inflate d ds g z ist ans nb acc).
    - rewrite shape at 1;reflexivity.
    - exact (proj2 ids).
    - intros id recent;exact (proj1 (interval id recent)).
    - exact stream.
    - exact perm. }
  subst ms. cbn [Walk.gdc_at_msA ms_mem ms_fcsr MS] in post,hp1,repr,cursor,produced,frame.
  change (-2^31<=rv<2^31) in sign.
  assert (account:zlength next=used+zlength (zr_output zr)) by
    (unfold next,ans,GzDcL0.dacc,zlength;cbn [fst snd];rewrite length_app;lia).
  assert (left_ok:0<=room<2^31) by (unfold room;rewrite account;unfold zlength in *;lia).
  replace (out_cap - zlength (zr_output zr)) with room in out by (unfold room;lia).
  destruct cursor as (_ & _ & dest & _).
  replace (p+136+AddrAS.o_z_stream__next_out) with (p+160) in dest by (change AddrAS.o_z_stream__next_out with 24;lia).
  replace (outp+zlength (zr_output zr)) with (base+zlength next) in dest by lia.
  assert (saved1:rw_cells segs mf (SP + -144) saved).
  { eapply A_uwhookA.rw_cells_eqonU;[exact saved0|]. intros a where_;apply frame;right.
    change (Z.of_nat (cells_size saved)) with 144 in where_;lia. }
  assert (previous:buffer mf base acc).
  { eapply A_uwhookA.rw_cells_eqonU;[exact prior|]. intros a where_;apply frame;left;cbn [cells_size csize] in where_;unfold zlength;lia. }
  assert (total:buffer mf base next).
  { unfold next,ans,GzDcL0.dacc;cbn [fst snd];rewrite length_app;unfold Stdio.to_bytes;rewrite map_app.
    eapply WriteKitP.rw_cells_CB_merge2;[exact previous|].
    replace outp with (outp+0) at 1 by ring. exact (GzqRepCellsP.rw_cells_slice segs mf outp _ 0 1 produced). }
  destruct (Z.ltb_spec 0 (zlength next)) as [nonempty|empty].
  - set (h0:=GzDcL0.dg2c g ans) in *.
    assert (nextmodel:h=gz_set_junk 0 h0) by (unfold h;rewrite GzDcL0.dg2_eq;rewrite (proj2 (Z.ltb_lt _ _) nonempty);reflexivity).
    pose proof repr as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & r1 & r2 &
       self & cells & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
    pose proof (GzqRepCellsP.rw_cells_slice segs mf p _ 12 1 cells) as mode.
    change (rw_cells segs mf (p+68) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk))]) in mode.
    eapply evtF_mono.
    + apply (Walk.gz_decomp_infl_out_walkA s3 last ret gp tp t0 t1 t2 (wz rv) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
       fr fc' mf p had room (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk) Rx SP lo junk link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).
      rewrite spval in stack. split;[lia|]. split;[unfold room;lia|]. split;[lia|]. split;[exact out|]. split;[exact mode|]. split;[exact block|].
      split;[exact (conj saved1 (conj stack (conj valid (conj geo sf))))|]. split;[left;lia|exact hfp].
    + intros final (scratch & mf' & -> & saved' & flag & wrote & valid' & stack' & mono).
      assert (physical:rep mf' (bmapA (DState.d_blocks ds) lib) p h).
      { rewrite nextmodel;eapply GzipDecompJunkA.clear_flag;[exact hp1|exact repr|exact live|exact (proj1 rh)|exact wrote|exact mono|exact flag]. }
      assert (live':GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks ds) lib) h lib) by (rewrite nextmodel;exact live).
      assert (joined:F.post D sp tp L RNG LB LBL FK win lo m ps ds mf' lib fc' B Rx).
      { eapply (GzipLookCopyPostA.advance resv D T L RNG Rx m s d LB LBL FK ret sp tp fc lo B ps ds mf lib fc' mf' lo win [(p+68,p+72)]);
          first [exact entry|exact post|exact wrote|exact mono|exact valid'|solve [rewrite spval;exact stack']|solve [rewrite spval;lia]|idtac].
        constructor;[right|constructor]. split;[|intros;left;left;cbn in *;lia].
        destruct self as (k & mapped & addr & enough);exists k. split;[apply in_or_app;left;apply in_map,in_or_app;right;eapply LibBlkMapA.bmapA_In;exact mapped|];cbn;lia. }
      assert (out_safe:base+zlength next<=p \/ p+248<=base).
      { assert (img:AddrAS.d_sc_io+32769<=AddrAS.img_hi) by (vm_compute;discriminate).
        destruct orig as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (obj & found & addr & extent) & _).
        pose proof (GzipDecompApartA.above_image L RNG _ LB LBL FK m hp0 obj (LibBlkMapA.bmapA_In _ _ _ _ found)).
        unfold GzipDecompStaticOutputA.inside in fixed;unfold room in left_ok;left;lia. }
      assert (bytes':buffer mf' base next).
      { eapply rw_cells_transport;[exact total|exact wrote|exact mono|]. cbn [disjoint_from fst snd cells_size csize];unfold zlength in out_safe;intuition lia. }
      assert (ptr':rw_cells segs mf' (p+160) [C8 (wz (base+zlength next))]) by
        (eapply rw_cells_transport;[exact dest|exact wrote|exact mono|];cbn [disjoint_from fst snd cells_size csize];intuition lia).
      assert (cap':rw_cells segs mf' (p+168) [C4 (wz room)]) by
        (eapply rw_cells_transport;[exact out|exact wrote|exact mono|];cbn [disjoint_from fst snd cells_size csize];intuition lia).
      exists lib,t0,t1,t2,scratch,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fc',mf'.
      repeat first [assumption|apply conj;[assumption|]|apply conj;[reflexivity|]].
  - assert (nextmodel:h=GzDcL0.dg2c g ans) by (unfold h;rewrite GzDcL0.dg2_eq;rewrite (proj2 (Z.ltb_ge _ _) empty);reflexivity).
    eapply evtF_mono.
    + eapply (Walk.gz_decomp_infl_noout_walkA s3 last ret gp tp t0 t1 t2 (wz rv) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
       fr fc' mf p had room Rx SP);first [assumption|unfold room;lia].
    + intros final (scratch & ->). exists lib,t0,t1,t2,scratch,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fc',mf.
      rewrite nextmodel in history |- *. repeat first [assumption|apply conj;[assumption|]|apply conj;[reflexivity|]].
Qed.
End Advance.
