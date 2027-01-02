(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Frame Step Cells Tac ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipReadTicks GzipReadTurnProgress ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadTurnFetchP GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFetchRestoreAU GzipReadFrameAU
  GzipReadCallFrameAU CharNativeRepresentationAU GzipOpenReturnAU GzRdOpsNrLeafPfAU GzipReadBufferLoopFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module S:=GzipBulkFetchStepAU. Module Call:=GzipBulkFetchCallAU. Module Loop:=GzipBulkReadLoopAU.
Module Body:=GzipReadFrameAU. Module F:=GzipAvailFrameAU. Module B:=GzipBulkFetchBufferAU.
Local Notation wz:=(Z_to_bv 64). Local Notation img:=psegsAUS. Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Section Round.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem run D child T0 f L orig entry st0 d0 lb lib0 fk ra sp gp tp fc0 lo Bnd p base n g0
    R m st d lib fc g acc fuel saved t0 t1 t2 v0 v1 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 t3 t4 t5 t6 fr Q :
  let top:=bv_unsigned sp in let q:=top-Call.frame_size in let link:=Call.resume in let remain:=n-len acc in
  let contents:=Loop.contents resv D L orig entry d0 lb lib0 fk lo Bnd p base n g0 ra sp tp in
  let k:=GzReadTurnFetchP.rtf_K f fuel remain acc in let limit:=d_alloc_n d0+GzReadP.GZREAD_TICKS_S in
  4368<=D -> GzipFetchIndexedAU.specification resv child -> GzipFetchLayoutAU.required L fk ->
  0<child<=D-Call.frame_size -> child mod 8=0 -> 0<remain<=32768 -> n<=32768 -> (GzReadM.GZ_RD_FUEL<=f)%nat ->
  F.pre resv D T0 L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo Bnd -> gz_in_heapA (tab d0 lib0) g0 lib0 ->
  B.destination base n fk -> GzipBulkReadComposeAU.disjoint lib0 (GzReadP.in_buf base n) ->
  contents R m st d lib fc g acc -> GzipReadTurnProgress.state (S fuel) remain g d -> Loop.ticks f d0 n (S fuel) acc g d ->
  GzReadLoopInvP.C_FETCH remain g -> Body.grd_midA m R top lo saved -> Z.of_nat (cells_size saved)=Call.frame_size ->
  (forall code h dx sx Rx mx libx fcx, contents Rx mx sx dx libx fcx h acc -> GzipReadTicks.bounded limit (k (code,h)) (ZHooksS.gs0 dx) ->
    (~(code= -1 /\ gz_have h=0) -> GzipReadTurnProgress.state fuel remain h dx) -> (code=0 \/ code= -1) ->
    Body.grd_midA mx Rx top lo saved -> gz_blkA mx p -> gz_fpA Rx p -> p+248<=lo ->
    forall u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fx,
    impl Rx (lift (k (code,h)) dx) sx Q
      (MS (mkR link (wz q) gp tp u0 u1 u2 v0 v1 (wz code) b1 b2 b3 b4 b5 b6 b7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 u3 u4 u5 u6)
        fx link fcx None mx (seg_rom img))) ->
  impl R (lift (Loop.model (S fuel) f remain acc g) d) st Q
    (MS (mkR link (wz q) gp tp t0 t1 t2 v0 v1 (wz p) a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom img)).
Proof.
  intros top q link remain contents k limit depth native layout fits align width size enough original owned placed disjoint
    resources progress ticks (empty & live & how) (slots & stack & valid & geo & coverage) frame_size next.
  pose proof resources as (parent & pinned & held & file & conditions & mode & clear & low & space & _ & _ & _ & _ & _ & _ & clock & _).
  destruct (GzipReadBufferLoopFrameAU.bounds resv D (Loop.budget d0 d) L R m st d lb lib fk ra sp tp fc lo Bnd p g depth parent held)
    as (ptr & extent & floor & room & _).
  assert (range:0<p<2^64) by (assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity);pose proof (bv_unsigned_in_range _ sp);unfold top in *;lia).
  assert (active:gz_eof g=0 \/ gz_avail_in g<>0) by (destruct (Z.eq_dec (gz_eof g) 0);tauto).
  rewrite Z.min_l in how by lia.
  eapply (S.run resv D (Loop.budget d0 d) child L R m st d lb lib fk ra sp gp tp fc lo Bnd p g f saved fuel remain acc);
    first [eassumption|exact (proj2 conditions)|unfold Loop.budget,GzReadPW2.GZFETCH_TICKS_W,GzReadPW2.GZREAD_TICKS_W,GzReadP.GZREAD_TICKS_S in *;lia|idtac].
  intros [code h] dx sx Rx mx libx fcx returned.
  destruct (GzipBulkFetchRestoreAU.run resv D T0 f L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo Bnd p base n g0 R m st d lib fc g acc fuel
    saved code h dx sx Rx mx libx fcx ltac:(lia) (proj1 width) size enough original owned placed disjoint resources progress ticks empty active how returned)
    as (restored & bound & smaller).
  pose proof restored as (parent1 & pin1 & held1 & _).
  destruct returned as (gh & es & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & codeok & _ & _ & _ & _ & _ & _ & effect & slots1 & _).
  pose proof (proj1 effect) as (growth & valid1 & whole & _).
  destruct (GzipOpenReturnAU.ranges resv Call.frame_size D (Loop.budget d0 d) L R Rx m st d lb lib fk ra sp tp fc lo Bnd
    ltac:(unfold Call.frame_size;lia) parent growth) as (room1 & _ & _ & image & band).
  fold top in whole,room1,band. pose proof (proj1 (stk_split img mx lo q top whole ltac:(unfold q,Call.frame_size in *;lia))) as short.
  assert (frame1:Body.grd_midA mx Rx top lo saved) by exact (conj slots1 (conj short (conj valid1 (conj geo (conj image band))))).
  pose proof (proj1 (proj1 held1)) as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao &
    pad1 & pad2 & zr1 & zr2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & blk).
  pose proof (CharNativeRepresentationAU.footprint L Rx (ModelA.psa_m sx) mx dx lb libx fk p h held1 (proj1 (proj1 parent1))) as fp.
  apply (next code h dx sx Rx mx libx fcx restored bound smaller codeok frame1 blk fp ltac:(lia)).
Qed.
End Round.
