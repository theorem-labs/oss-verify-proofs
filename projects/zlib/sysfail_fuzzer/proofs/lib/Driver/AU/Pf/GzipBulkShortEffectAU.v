(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBulkBufferedModel GzipBufferedRead GzipReadTicks GzipReadTurnProgress GzBoundS GzStateBlkA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAU GzReadSAUW2 GzWriteSAU GzRepsCAU ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadLoopAU GzipBulkReadComposeAU GzipBulkReadDestinationAU
 GzipBulkBufferedNativeAU GzipBulkBufferedOutputAU GzipGetcCallerAU GzipReadBufferLoopFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Dst:=GzipBulkReadDestinationAU. Module Comp:=GzipBulkReadComposeAU.
Module M:=GzipBulkBufferedModel. Module Buf:=GzipBufferedRead. Module Move:=GzipBulkBufferedNativeAU. Module Output:=GzipBulkBufferedOutputAU.
Module W:=GzReadSAUW2. Module C:=GzCallAU.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation img:=psegsAUS.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation win base n d lib p g:=(fun a=>fp d lib p g a \/ GzReadP.in_buf base n a).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre:=GzipGetcCallerAU.pre.

Section Return.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (orig:footprint) (entry:word->option byte)
 (d0:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib0:list (AsanCtrl.aptr*Z*Z)) (fk:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (lo B p base n:Z) (g0:gzst)
  (ra sp tp:word).
Definition state T R m st d lib fc g acc :=
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B /\ hand m d lib p g /\ gz_mode g=GZ_READ /\
  GzReadSAU.buf_bytesA base acc m /\ (exists rest,rw_cells img m (base+len acc) [CB (Z.to_nat (n-len acc)) rest]) /\
  Loop.F.post D sp tp L orig lb lib0 fk (win base n d0 lib0 p g0) lo entry st d m lib fc B R /\
  C.gz_lkeepA d0 d lib0 lib /\ C.gz_bkeepA d0 d lib0 (fp d0 lib0 p g0) /\ W.blk_mkeepA g0 g (tab d0 lib0) (tab d lib) /\
  gz_self g=gz_self g0 /\ (forall b,In b (gz_blks g) -> In b (gz_blks g0) \/ d_alloc_n d0<=Z.of_N b).
Lemma from_contents R m st d lib fc g acc :
  Loop.contents resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp R m st d lib fc g acc ->
  state (Loop.budget d0 d) R m st d lib fc g acc.
Proof.
  intros (parent & _ & held & _ & _ & mode & _ & _ & _ & bytes & room & effect & live & keep & map & _ & _ & self & ids & _).
  exact (conj parent (conj held (conj mode (conj bytes (conj room (conj effect (conj live (conj keep (conj map (conj self ids)))))))))).
Qed.
Lemma finish st0 fc0 T R m st d lib fc g acc gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 mf ms :
  4368<=D -> 0<n<=32768 -> 0<n-len acc -> Dst.placed entry fk B base n ->
  pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  state T R m st d lib fc g acc ->
  hand mf d lib p (if gz_eof g=?0 then g else gz_set_past 1 g) ->
  munch [(p+92,p+96)] m mf -> wmono img m mf -> mem_inv img mf -> stk img mf lo (bv_unsigned sp) ->
  Move.abi mf fc (len acc) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms ->
  Loop.exit D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (acc,g,d) st R ms.
Proof.
  intros depth width left placed0 original held0 (parent & held & mode & data & [rest tail] & prev & live & keep & map & self & ids)
    updated changed mono valid stack abi.
  pose proof (Dst.transport resv D GzReadPW2.GZREAD_TICKS_W L orig R entry m st0 st d0 d lb lib0 lib fk ra sp tp fc0 fc lo B p g0 base n
     placed0 ltac:(lia) original held0 prev) as placed.
  destruct (Dst.geometry resv D T L R m st d lb lib fk ra sp tp fc lo B p g base n placed width depth parent held) as (_ & apart & _ & _).
  destruct (Dst.geometry resv D _ L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0 base n placed0 width depth original held0) as (_ & _ & _ & disjoint).
  assert (effect:Loop.F.post D sp tp L R lb lib fk (win base n d lib p g) lo m st d mf lib fc B R).
  { eapply (Dst.caller resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g base n placed width depth parent held);try assumption.
    eapply munch_weaken;[|exact changed]. intros x out;cbn [outside fst snd] in *;intuition lia. }
  destruct (Comp.through_handle resv (GzReadP.in_buf base n) (win base n d lib p g) (fp d lib p g) D GzReadPW2.GZREAD_TICKS_W L orig R R entry st0 d0 lb lib0 fk
     ra sp tp fc0 lo B p g0 st d m lib fc g st d mf lib fc ltac:(lia) disjoint original prev keep live self ids
     (fun _ member=>member) (fun _ member=>member) effect ltac:(intros id e hit;now left)
     ltac:(intros id e block _ _ hit;eapply bmapA_In;exact hit) ltac:(intros;assumption)) as (posted & bkeep & lkeep).
  assert (data1:GzReadSAU.buf_bytesA base acc mf).
  { eapply rw_cells_transport;[exact data|exact changed|exact mono|].
    cbn [disjoint_from cells_size csize fst snd];rewrite Nat.add_0_r;intuition lia. }
  assert (tail1:rw_cells img mf (base+len acc) [CB (Z.to_nat (n-len acc)) rest]).
  { eapply rw_cells_transport;[exact tail|exact changed|exact mono|].
    cbn [disjoint_from cells_size csize fst snd];rewrite Nat.add_0_r,Z2Nat.id by lia;intuition lia. }
  destruct abi as (i0 & i1 & i2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & i3 & i4 & i5 & i6 & fr & ->).
  exists i0,i1,i2,a1,a2,a3,a4,a5,a6,a7,i3,i4,i5,i6,fr,fc,mf,lib. split;[reflexivity|]. split;[exact posted|].
  split;[exact lkeep|]. unfold Loop.finish. rewrite (proj2 (Z.eqb_neq (n-len acc) 0) ltac:(lia)).
  destruct (gz_eof g=?0); cbn [negb andb];split;[exact updated| |exact updated|].
  all: split;[exact bkeep|];split;[exact data1|];split;[exact map|];split;[exact (Output.joined_whole base mf n acc rest ltac:(lia) data1 tail1)|lia].
Qed.
End Return.
