(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzRepsCAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Lemma dispatch m tab p g : rep m tab p g -> GzReadM.gz_rhinv g ->
  rw_cells img m p [C4 (wz (gz_have g))] /\ rw_cells img m (p+88) [C4 (wz (gz_eof g))] /\
  rw_cells img m (p+144) [C4 (wz (gz_avail_in g))] /\ rw_cells img m (p+72) [C4 (wz (gz_how g))] /\
  rw_cells img m (p+40) [C4 (wz (gz_size g))] /\ 0<=gz_have g<2^31 /\ -2^31<=gz_eof g<2^31 /\
  0<=gz_avail_in g<2^31 /\ 0<=gz_size g<=65536 /\ (gz_how g=0 \/ gz_how g=1 \/ gz_how g=2).
Proof.
  intros (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
    zr1 & zr2 & self & cells & _) read.
  pose proof (proj1 read) as mode. pose proof (GzReadFuelSPf.size_bound g read) as sz.
  unfold GzReadM.GZ_RD_BUF_MAX in sz.
  pose proof read as (_ & how & _ & have & bound & avail & _ & _ & _ & eof & _).
  pose proof (GzqRepCellsP.rw_cells_slice img m p _ 16 1 cells) as endcell.
  pose proof (GzqRepCellsP.rw_cells_slice img m p _ 13 1 cells) as howcell.
  change (rw_cells img m (p+88) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef))]) in endcell.
  change (rw_cells img m (p+72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))]) in howcell.
  unfold GzStateP.pick,GzStateP.gz_rd in endcell,howcell;rewrite mode,Z.eqb_refl in endcell,howcell.
  split;[replace p with (p+0) at 1 by ring;exact (GzqRepCellsP.rw_cells_slice img m p _ 0 1 cells)|].
  split;[exact endcell|]. split;[exact (GzqRepCellsP.rw_cells_slice img m p _ 27 1 cells)|].
  split;[exact howcell|]. split;[exact (GzqRepCellsP.rw_cells_slice img m p _ 7 1 cells)|].
  split;[destruct (Z_lt_dec 0 (gz_have g)) as [yes|no'];[specialize (bound yes)|];lia|].
  split;[lia|]. split;[lia|]. split;[lia|exact how].
Qed.
