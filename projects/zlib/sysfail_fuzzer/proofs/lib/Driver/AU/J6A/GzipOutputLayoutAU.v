(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require IbCtx6a IbRt6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Output := GzipDecompStaticOutputAU.
Local Notation io := AddrAUS.d_sc_io.
Local Notation top := AddrAUS.img_hi.

Definition protected a n := 0<=a /\ a+n<=top /\ (a+n<=io \/ io+32769<=a).
Definition location p n := top<=p \/ Output.inside p n.

Lemma apart p k a n x : location p k -> protected a n -> a<=x<a+n -> ~(p<=x<p+k).
Proof. unfold location, Output.inside, protected;lia. Qed.

Lemma output_lower_bound p k : location p k -> io<=p.
Proof. unfold location, Output.inside;lia. Qed.

Lemma ro F m m' : agree_out F m m' ->
  (forall a n, protected a n -> disj_franges F a n) ->
  IbCtx6a.roda_clear m -> IbCtx6a.roda_clear m'.
Proof.
  intros frame preserve clear x inside. rewrite (frame x); [now apply clear|].
  apply (preserve IbCtx6a.RODA_LO (IbCtx6a.RODA_HI - IbCtx6a.RODA_LO));
    unfold protected, IbCtx6a.RODA_LO, IbCtx6a.RODA_HI in *; lia.
Qed.

Lemma rw F m m' a cs : agree_out F m m' ->
  (forall a n, protected a n -> disj_franges F a n) ->
  protected a (Z.of_nat (cells_size cs)) ->
  Step.rw_cells s6a_segs m a cs -> Step.rw_cells s6a_segs m' a cs.
Proof.
  intros frame preserve range cells.
  pose proof (cells_bytes_length cs (proj1 (proj1 cells))) as width.
  eapply IbRt6a.rw_cells_agree; [exact frame|rewrite width| |exact cells];now apply preserve.
Qed.

Lemma runtime F m m' : agree_out F m m' ->
  (forall a n, protected a n -> disj_franges F a n) ->
  RtCellsA.rt_cellsA m -> RtCellsA.rt_cellsA m'.
Proof.
  intros frame preserve [[got var] [uar [uargot [mem layout]]]].
  destruct mem as [flags [inited [blocked clear]]]. destruct layout as [slots bounds].
  unfold RtCellsA.rt_cellsA, RtCellsA.rt_asan_mem, RtCellsA.rt_layoutA, shbase_ok, uar_on in *.
  Local Ltac static_cells frame preserve H := eapply rw; [exact frame|exact preserve| |exact H];
     unfold protected, RtCellsA.A_UARGOT, A_SHGOT, A_SHVAR, A_UAR; cbn [cells_size csize];lia.
  Local Ltac static_value frame preserve H := eapply cell_agree_out; [exact frame|apply preserve| | |exact H];
     unfold protected;cbn [Z.of_nat Pos.of_succ_nat Pos.succ];lia.
  split; [split; [static_cells frame preserve got|static_cells frame preserve var]|].
  split; [static_cells frame preserve uar|]. split; [static_cells frame preserve uargot|].
  split; [split; [static_value frame preserve flags|split; [static_value frame preserve inited|split; [static_value frame preserve blocked|static_value frame preserve clear]]]|].
  split; [static_cells frame preserve slots|static_cells frame preserve bounds].
Qed.
