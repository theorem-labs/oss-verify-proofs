(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Frame Step Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA DslZlibS GzReadRun GzReadRunPf GzReadM GzReadFuelSPf GzBoundS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzWriteSAU GzRepsCAU GzCallAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompLoopStateAU GzipFetchDecompCallAU
  GzipFetchLookReturnAU GzipReadFrameAU GzipLookReturnedAU.
Import ListNotations. Local Open Scope Z_scope.
Module Chain:=GzipDecompLoopStateAU. Module F:=GzipAvailFrameAU. Module Loop:=GzipFetchLoopSetupAU.
Module W:=GzReadSAUW2. Module Base:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation changes d lib p g:=(fun a=>GzStateBlkA.gzfpA (tab d lib) p g a \/ GzReadP.no_buf a).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Section Loop.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:Base.alayout) (lb:list block) (fk:list Base.ablock) (lo B p:Z)
 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) (pad:list byte)
 (R0:footprint) (m0:word->option byte) (d0:DS) (st0:ModelA.PStateA) (lib0:list block) (g0:gzst) (fc0:bv 32).
Local Notation top:=(bv_unsigned sp). Local Notation q:=(top-192).
Local Notation saved:=(CB 88 pad::GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Local Notation trace:=(Chain.chain D L lb fk lo B p sp tp R0 m0 d0 lib0 g0).
Local Notation ticks:=GzReadPW2.GZFETCH_TICKS_W.
Definition ready n R m st d lib g fc :=
  trace R m st d lib fc g /\ hand m d lib p g /\ W.rd_f2sA g d /\
  GzReadFuelSPf.fj g (ZHooksS.gs0 d) /\ gz_have g=0 /\ GzReadFuelSPf.fm g (ZHooksS.gs0 d)<Z.of_nat n /\
  DState.d_alloc_n d+GzReadRun.gz_phi g<=DState.d_alloc_n d0+GzReadRun.gz_phi g0 /\
  GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP /\
  (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0) /\
  rw_cells img m q saved /\ Loop.locals p q m /\ GzRdOpsNrLeafPfAU.nrl_geoA 192 top lo /\
  GzRdOpsNrLeafPfAU.nrl_fpA R 192 top.
Definition result (r:Z*gzst) dx sx Rx ms :=
  exists u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr fx final libx,
   ms=MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz (fst r)) y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
       fr (ret_pc ra) fx None final (seg_rom img) /\
   trace Rx final sx dx libx fx (snd r) /\ hand final dx libx p (snd r) /\ gz_mode (snd r)=GZ_READ /\
   W.rd_f2sA (snd r) dx /\ GzReadRun.gz_msgok (snd r).
Hypothesis original:F.pre resv D ticks L R0 m0 st0 d0 lb lib0 fk ra sp tp fc0 lo B.
Hypothesis width:192<D.
Lemma extend R m st d lib fc g Rx mx sx dx libx fcx h :
  trace R m st d lib fc g -> F.post D sp tp L R lb lib fk (changes d lib p g) lo m sx dx mx libx fcx B Rx ->
  GzCallAU.gz_bkeepA d dx lib (changes d lib p g) -> GzCallAU.gz_lkeepA d dx lib libx ->
  Chain.Blocks.fresh_blocks d dx -> gz_self h=gz_self g ->
  (forall id, In id (gz_blks h) -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id) ->
  DState.d_alloc_n d<=DState.d_alloc_n dx -> DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d ->
  trace Rx mx sx dx libx fcx h.
Proof.
  intros before after kept lists fresh self owners spent sch cfg.
  eapply (Chain.extend D L lb fk lo B p sp tp R0 m0 d0 lib0 g0 R m st d lib fc g Rx mx sx dx libx fcx h);
    [exact before| |exact fresh|exact sch|exact cfg|exact (proj1 (proj2 after))].
  eapply (Chain.F.add D L lb fk lo B p 0 ra sp tp resv ticks R0 m0 st0 d0 lib0 g0 fc0 original ltac:(lia));
    first [exact (proj1 before)|eassumption|intros a [hit|empty];[now left|contradiction]].
Qed.

Lemma enter n m : (GzReadM.GZ_RD_FUEL<=n)%nat -> hand m0 d0 lib0 p g0 -> hand m d0 lib0 p g0 ->
  W.rd_f2sA g0 d0 -> GzReadFuelSPf.fj g0 (ZHooksS.gs0 d0) -> gz_have g0=0 ->
  GzBoundS.gz_lowU g0 -> GzBoundS.gz_sum g0<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP ->
  (gz_size g0=0 -> gz_how g0=LOOK /\ gz_again g0=0) ->
  F.pre resv D ticks L R0 m st0 d0 lb lib0 fk ra sp tp fc0 lo B ->
  munch [(q,top)] m0 m -> wmono img m0 m -> rw_cells img m q saved -> Loop.locals p q m ->
  ready n R0 m st0 d0 lib0 g0 fc0.
Proof.
  intros fuel initial active file fj zero low upper fresh after pushed mono frame locals.
  pose proof (GzipFetchDecompCallAU.push_at resv ticks D L R0 m st0 d0 lb lib0 fk ra sp tp fc0 lo B
    ltac:(apply Z.leb_le;reflexivity) width after) as inner.
  pose proof (Chain.start (D-192) L lb fk lo B p (wz q) tp R0 m d0 lib0 g0
     GzipFetchGzipIssueAU.link resv GzReadPW2.GZDECOMP_TICKS_W st0 fc0 inner) as root.
  pose proof (Chain.effects _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ root) as identity.
  assert (unused:F.post (D-192) (wz q) tp L R0 lb lib0 fk (changes d0 lib0 p g0) lo m st0 d0 m lib0 fc0 B R0).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply Chain.C.gzc_apres_monoA|exact identity|].
    intros a [hit|none];[now left|unfold GzReadP.in_buf in none;lia]. }
  destruct (GzipFetchLookReturnAU.restore resv D L R0 R0 m0 m m st0 st0 d0 d0 lb lib0 lib0 fk ra sp tp fc0 fc0 lo B p g0 saved
     width original initial pushed mono frame eq_refl unused) as (_ & geo & cover & _ & _ & public).
  assert (whole:trace R0 m st0 d0 lib0 fc0 g0).
  { split.
    - eapply Chain.F.start. eapply GzDpostMonoAU.gz_call_post_monoA;[apply Chain.C.gzc_apres_monoA|exact public|].
      intros a [hit|none];[now left|contradiction].
    - split;[intros id e was;now left|]. exact (conj eq_refl (conj eq_refl (proj1 (proj2 public)))). }
  pose proof (GzReadFuelSPf.fm_lt_fuel g0 _ fj) as within.
  split;[exact whole|]. split;[exact active|]. split;[exact file|]. split;[exact fj|]. split;[exact zero|].
  split;[lia|]. split;[lia|]. exact (conj low (conj upper (conj fresh (conj frame (conj locals (conj geo cover)))))).
Qed.

Lemma next_pre n R m st d lib g fc site : ready n R m st d lib g fc -> hand m0 d0 lib0 p g0 -> pin m0 tp ->
  bv_unsigned site mod 2=0 -> F.pre resv D 4 L R m st d lb lib fk site sp tp fc lo B /\ pin m tp.
Proof.
  intros (history & _ & _ & _ & _ & _ & allowance & _) first pinned even.
  pose proof original as [_ (_ & _ & _ & _ & _ & _ & _ & _ & limit & _)]. change (DState.d_alloc_n d0+9<2^31) in limit.
  pose proof (GzReadRunPf.phi_range g0). pose proof (GzReadRunPf.phi_range g).
  eapply (Chain.pre_at D L lb fk lo B p sp tp R0 m0 d0 lib0 g0 ra resv ticks st0 fc0 original);
    first [eassumption|lia].
Qed.
End Loop.
