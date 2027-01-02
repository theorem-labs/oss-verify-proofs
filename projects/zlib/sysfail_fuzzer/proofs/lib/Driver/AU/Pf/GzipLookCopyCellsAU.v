(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Walk Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailCellsAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Definition kept p a:=~(p<=a<p+4) /\ ~(p+8<=a<p+16) /\ ~(p+72<=a<p+76) /\ ~(p+144<=a<p+148).

Lemma update m mf p g bo oo q pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 :
  let cs:=GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 in
  let h:=GzipLookCopyModel.state g in let n:=gz_avail_in g in
  gz_mode g=GZ_READ -> gz_out g=Some (bo,oo) -> gz_next_in g=GpBuf q -> 0<n ->
  rw_cells image m p cs -> wmono image m mf -> (forall a,p<=a<p+248 -> kept p a -> mf (wa a)=m (wa a)) ->
  rw_cells image mf p [C4 (wz n)] -> rw_cells image mf (p+8) [C8 (wz oa)] ->
  rw_cells image mf (p+72) [C4 (wz 1)] -> rw_cells image mf (p+144) [C4 (wz 0)] ->
  rw_cells image mf p (GzStateP.gz_cells h pa ma ia oa nx st jk hw ef rs fn (ia+q) no ao pd1 pd2 zr1 zr2).
Proof.
  intros cs h n mode out next present before mono agree have cursor how count.
  unfold h,GzipLookCopyModel.state;rewrite out.
  set (g':=gz_set_how COPY (gz_set_avail_in 0 (gz_set_x n 0 (gz_pos g) (gz_set_out (Some (bo,GzReadM.write_at oo 0 (GzReadM.gz_in_bytes g))) g)))).
  set (new:=GzStateP.gz_cells g' pa ma ia oa nx st jk hw ef rs fn (ia+q) no ao pd1 pd2 zr1 zr2).
  assert (read:GzStateP.gz_rd g'=true) by (unfold GzStateP.gz_rd;change (gz_mode g=?GZ_READ=true);rewrite mode;reflexivity).
  assert (active:GzStateP.gz_next_live g'=true) by (unfold GzStateP.gz_next_live;rewrite read;change (0<?n=true);apply Z.ltb_lt;exact present).
  assert (part:forall i j,(forall a,p+Z.of_nat (cells_size (firstn i cs))<=a<
    p+Z.of_nat (cells_size (firstn i cs))+Z.of_nat (cells_size (firstn j (skipn i cs))) -> p<=a<p+248 /\ kept p a) ->
    rw_cells image mf (p+Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs))).
  { intros i j bounds;eapply GzStateP.rw_cells_agree;[apply GzqRepCellsP.rw_cells_slice;exact before|exact mono|].
    intros a range;destruct (bounds a range);auto. }
  change (rw_cells image mf p (firstn 1 new++firstn 1 (skipn 1 new)++firstn 1 (skipn 2 new)++firstn 10 (skipn 3 new)++
    firstn 1 (skipn 13 new)++firstn 12 (skipn 14 new)++firstn 1 (skipn 26 new)++firstn 1 (skipn 27 new)++skipn 28 new)).
  apply (GzipAvailCellsAU.join _ p _ (p+4));[exact have| |reflexivity].
  apply (GzipAvailCellsAU.join _ (p+4) _ (p+8));[| |unfold new;cbn;lia].
  2:apply (GzipAvailCellsAU.join _ (p+8) _ (p+16));[| |unfold new;cbn;lia].
  2:change (rw_cells image mf (p+8) [C8 (wz (if GzStateP.gz_next_live g' then oa+0 else nx))]);rewrite active,Z.add_0_r;exact cursor.
  2:apply (GzipAvailCellsAU.join _ (p+16) _ (p+72));[| |unfold new;cbn;lia].
  3:apply (GzipAvailCellsAU.join _ (p+72) _ (p+76));[| |unfold new;cbn;lia].
  3:change (rw_cells image mf (p+72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g') COPY hw))]);rewrite read;exact how.
  3:apply (GzipAvailCellsAU.join _ (p+76) _ (p+136));[| |unfold new;cbn;lia].
  4:apply (GzipAvailCellsAU.join _ (p+136) _ (p+144));[| |unfold new;cbn;lia].
  4:pose proof (part 26%nat 1%nat ltac:(unfold cs,kept;cbn;intuition lia)) as ptr;
    change (rw_cells image mf (p+136) [C8 (wz (if n=?0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)))]) in ptr;
    rewrite next,(proj2 (Z.eqb_neq n 0) ltac:(lia)) in ptr;exact ptr.
  4:apply (GzipAvailCellsAU.join _ (p+144) _ (p+148));[exact count| |unfold new;cbn;lia].
  1:apply (part 1%nat 1%nat).
  2:apply (part 3%nat 10%nat).
  3:apply (part 14%nat 12%nat).
  4:apply (part 28%nat 4%nat).
  all:unfold cs,kept;cbn;intros;intuition lia.
Qed.
