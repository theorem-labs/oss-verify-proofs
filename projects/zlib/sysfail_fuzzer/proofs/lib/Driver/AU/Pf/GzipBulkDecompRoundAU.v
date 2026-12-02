(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Frame Mem Cells Step Tac ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipReadTurnProgress ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkDecompResultAU GzipBulkDecompStepAU
  GzipReadBufferLoopFrameAU GzipBulkReadFieldsAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Frame:=GzipBulkDecompFrameAU.
Module F:=GzipAvailFrameAU. Module Base:=GzipDecompUserAU.Base.
Module Join:=GzipBulkProgressJoinAU. Module Body:=GzipReadFrameAU.
Local Notation img:=psegsAUS. Local Notation io:=AddrAUS.d_sc_io. Local Notation wz:=(Z_to_bv 64).
Local Notation tab d lib:=(bmapA (d_blocks d) lib). Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation frame:=GzipBulkFetchCallAU.frame_size.
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Theorem run {rc:runConstT} resv D child T0 f L orig entry st0 d0 lb lib0 fk lo B p n g0 ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 R m mf st d lib fc g acc fuel saved link
    t0 t1 t2 v0 v1 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 t3 t4 t5 t6 fr :
  let top:=bv_unsigned sp in let q:=top-frame in let got:=len acc in let dst:=io+got in let remain:=n-got in
  let T:=Loop.budget d0 d in let Q:=Loop.exit D L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 in
  4368<=D -> 0<child<=D-frame -> child mod 8=0 -> bv_unsigned link mod 2=0 ->
  GzipDecompUserAU.Iter.Native.INFZ_STACK_A<=child-160 -> 208+GzStackDepthsSA.GZERROR_STACK_SA<=child-160 ->
  GzipFetchLayoutAU.required L fk -> In [Base.AMALLOC_PC; GzInflCallSAU.GZI_UPW_MRA_SAU] (Base.al_U L) ->
  0<remain<=32768 -> n<=32768 -> (GzReadM.GZ_RD_FUEL<=f)%nat ->
  F.pre resv D T0 L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> gz_in_heapA (tab d0 lib0) g0 lib0 ->
  Loop.holds resv D f L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Q fuel ->
  Loop.contents resv D L orig entry d0 lb lib0 fk lo B p io n g0 ra sp tp R m st d lib fc g acc ->
  GzipReadTurnProgress.state (S fuel) remain g d -> Loop.ticks f d0 n (S fuel) acc g d -> GzReadLoopInvP.C_GZIPD remain g ->
  Body.grd_midA m R top lo saved -> Z.of_nat (cells_size saved)=frame ->
  munch (GzipFetchGzipDispatchAU.writes p) m mf -> wmono img m mf -> mem_inv img mf ->
  rw_cells img mf (p+160) [C8 (wz dst)] -> rw_cells img mf (p+168) [C4 (wz remain)] ->
  (forall code bytes h dx sx Rx mx libx fcx u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fx,
    GzipDecompUserAU.Run.returned mx (tab dx libx) p dst remain bytes h -> gz_in_heapA (tab dx libx) h libx ->
    F.pre resv D (Loop.budget d0 dx) L Rx mx sx dx lb libx fk ra sp tp fcx lo B -> pin mx tp ->
    Body.grd_midA mx Rx top lo saved -> len bytes<=remain -> (code=0 \/ code= -1) -> GzipReadFileHandleA.room (gz_set_have 0 h) (len bytes) ->
    exists writes, (forall a width,io<=a -> a+width<=io+n -> disjoint_from writes a width) /\
    evtF img Rx (Join.outcome resv D (Loop.budget d0 dx) L Rx mx sx dx lb libx fk lo B p (gz_set_have 0 h) dst got remain (len bytes) code
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fcx writes)
      (MS (mkR link (wz q) gp tp u0 u1 u2 v0 v1 (wz code) y1 y2 y3 y4 y5 y6 y7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 u3 u4 u5 u6)
        fx link fcx None mx (seg_rom img))) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (Loop.model (S fuel) f remain acc g) d) st Q
    (MS (mkR link (wz q) gp tp t0 t1 t2 v0 v1 (wz p) a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_decomp) fc None mf (seg_rom img)).
Proof.
  intros top q got dst remain T Q depth fits align even inflate error layout row width size enough original owned ih resources measure ticks
    (empty & active & notlook & large & notcopy) frame0 span stores mono valid outptr outcap finish.
  pose proof resources as (parent & pinned & held & file & flags & mode & _ & _ & _ & _ & _ & _ & _ & _ & _ & clock & _).
  fold T in parent. rewrite Z.min_l in large by (clear -width;lia).
  assert (live:gz_eof g=0 \/ gz_avail_in g<>0) by (destruct (Z.eq_dec (gz_eof g) 0);tauto).
  destruct (GzipBulkReadFieldsAU.dispatch m _ p g (proj1 (proj1 held)) (proj1 ((proj1 (proj2 (proj1 held))) mode)))
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & modes).
  assert (how:gz_how g=GZIP) by (unfold LOOK,COPY,GZIP in *;tauto).
  pose proof (GzipReadBufferLoopFrameAU.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth parent held)
    as (above & upper & floor & ceiling & _).
  assert (address:0<p<2^64) by (assert (pos_img:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity);pose proof (bv_unsigned_in_range _ sp) as addr_sp;clear -above upper floor ceiling pos_img addr_sp;lia).
  assert (region:GzipDecompStaticOutputAU.inside dst remain) by (clear -width size;unfold GzipDecompStaticOutputAU.inside,dst,remain,got in *;lia).
  pose proof (Frame.enter resv D T child L R m st d lb lib fk ra link sp tp fc lo B saved fits even
    ltac:(clear -clock;unfold T,Loop.budget,GzReadPW2.GZDECOMP_TICKS_W,GzReadPW2.GZREAD_TICKS_W,GzReadP.GZREAD_TICKS_S in *;lia) parent frame0) as sub.
  eapply (GzipBulkDecompStepAU.run resv child L R m mf st d lb lib fk link (wz q) gp tp fc lo B p g dst remain f fuel acc);
    first [eassumption|exact (proj1 fits)|idtac].
  intros [[code bytes] h] dx sx Rx last setup
    (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & fx & fcx & mx & libx & -> &
      inner & blocks & lists & fresh & grows & schedule & config & owned1 & maps & physical & codes) file1 observed.
  cbn [fst snd] in blocks,lists,fresh,grows,schedule,config,owned1,maps,physical,codes,file1 |- *.
  destruct (Frame.restore resv D T child L R Rx m mf mx st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g dst remain saved
    fits align span region parent pinned held frame0 setup inner schedule config grows) as (frame1 & outer & restart).
  pose proof parent as [_ (_ & _ & _ & _ & _ & _ & _ & _ & capacity & _)].
  destruct (restart (Loop.budget d0 dx) ltac:(clear -capacity;unfold T,Loop.budget in *;lia)) as (pre1 & pin1).
  assert (aligned:ret_pc link=link) by (rewrite <-(Z_to_bv_bv_unsigned link);apply ret_pc_even;[apply bv_unsigned_in_range|exact even]).
  rewrite aligned.
  eapply (GzipBulkDecompResultAU.run resv D T0 f L orig entry st0 d0 lb lib0 fk lo B p n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    fc0 R m st d lib fc g acc fuel code bytes h Rx mx sx dx libx fcx);try eassumption.
  intros bounded room. apply (finish code bytes h dx sx Rx mx libx fcx u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fx);
    first [eassumption|tauto].
Qed.
