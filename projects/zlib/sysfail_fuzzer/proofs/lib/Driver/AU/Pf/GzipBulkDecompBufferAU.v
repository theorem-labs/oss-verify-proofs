(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Step Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzWriteSAU GzRepsCAU GzReadSAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserPlacement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU GzipDecompUserPreserveAU
 GzipBulkReadComposeAU GzipReadStaticAU GzipAvailFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module Comp:=GzipBulkReadComposeAU.
Local Notation img:=psegsAUS. Local Notation io:=AddrAUS.d_sc_io. Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation fp d lib p g:=(gzfpA (bmapA (d_blocks d) lib) p g).
Local Notation buf:=GzReadSAU.buf_bytesA.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

Theorem append {rc:runConstT} resv D T L R m st d lb lib fk ra sp tp fc lo B p g n acc bytes Rx sx dx mx libx fcx :
  let got:=len acc in let dst:=io+got in let remain:=n-got in
  let X:=fun a=>fp d lib p g a \/ GzReadP.in_buf dst remain a in
  0<remain -> n<=32768 -> len bytes<=remain ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g -> buf io acc m ->
  F.post D sp tp L R lb lib fk X lo m sx dx mx libx fcx B Rx -> buf dst bytes mx ->
  buf io (acc++bytes) mx /\ (exists suffix,rw_cells img mx (io+len (acc++bytes)) [CB (Z.to_nat (n-len (acc++bytes))) suffix]).
Proof.
  intros got dst remain X positive size consumed parent held prefix effect new.
  assert (fixed:GzipDecompStaticOutputAU.inside io got) by (unfold GzipDecompStaticOutputAU.inside,got,remain in *;lia).
  assert (area:LazyCallRegion.agrees img (fun a=>io<=a<io+got) m mx).
  { intros a inside. pose proof (proj1 effect) as (_ & _ & _ & _ & _ & _ & memory & _).
    pose proof (GzipReadStaticAU.arguments_at resv D T L R m st d lb lib fk ra sp tp fc lo B p g 0
      (length acc) (length acc) (map (Z_to_bv 8) acc) parent held) as args.
    rewrite Z.add_0_r in args. destruct (args prefix ltac:(lia) ltac:(unfold got in *;lia) ltac:(unfold got,remain in *;lia) ltac:(lia)) as (buffer & _).
    destruct buffer as (_ & _ & escape). destruct (escape a ltac:(unfold GzReadP.in_buf,got in *;lia)) as (handle_off & runtime_off).
    assert (range:0<io /\ io+32769<2^64) by (split;apply Z.ltb_lt;reflexivity).
    apply memory;[unfold got,remain in *;lia|apply (GzipUserPlacement.client _ _ _ io got);[exact (conj GzipUserPlacement.concrete fixed)|exact inside]|].
    intros [[used|writing]|sys];[exact (handle_off used)|unfold GzReadP.in_buf,dst,remain in writing;lia|exact (runtime_off sys)]. }
  pose proof (proj2 (GzipDecompUserPreserveAU.prefix io got m mx acc area (conj (Z.le_refl _) prefix))) as before.
  split.
  - unfold buf;rewrite length_app,map_app. apply stage_siteSA_io_proof.rw_cells_CB_appA;[exact before|exact new].
  - apply GzipDecompStaticOutputAU.bytes. unfold GzipDecompStaticOutputAU.inside.
    rewrite length_app,Nat2Z.inj_add,Z2Nat.id by (unfold remain,got in *;lia). unfold remain,got in *;lia.
Qed.

Lemma blocks d dx lib (X region:Z->Prop) :
  Comp.disjoint lib region -> GzCallAU.gz_bkeepA d dx lib (fun a=>X a \/ region a) -> GzCallAU.gz_bkeepA d dx lib X.
Proof.
  intros apart wide id e hit. destruct (wide id e hit) as [keep|released];[now left|right].
  intros k listed ptr a range. destruct (released k listed ptr a range) as [used|inside];[exact used|].
  exfalso;exact (apart k listed a range inside).
Qed.
