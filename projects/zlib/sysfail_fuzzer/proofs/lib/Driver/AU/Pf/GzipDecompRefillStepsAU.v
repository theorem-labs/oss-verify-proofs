(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import AddrAUS DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDecompWalkPfAU GzRdOpsNrLeafPfAU GzAvailIdlePfAU.
Import ListNotations. Local Open Scope Z_scope.
Module W := GzDecompWalkPfAU.
Module N := GzRdOpsNrLeafPfAU.
Local Notation img:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation dr:=GzRepsCAU.gz_defrepCA.
Local Notation ir:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA dr ir).
Definition link:=wz (AddrAUS.f_gz_decomp+216).

Lemma fields {rc:runConstT} m table p g R top :
  rep m table p g -> GzReadM.gz_rhinv g -> N.nrl_fpA R 160 top -> gz_fpA R p ->
  W.gdc_rd_preAU p (gz_avail_in g) m R top /\
  rw_cells img m (p+120) [C4 (wz (gz_err g))] /\ gz_s32 (gz_err g) /\
  rw_cells img m (p+76) [C4 (wz (gz_again g))] /\ (gz_again g=0 \/ gz_again g=1).
Proof.
  intros physical rh fframe fp. pose proof rh as (mode & _ & _ & _ & _ & count & _ & _ & again & _).
  pose proof (GzReadM.gz_rhinv_want g rh) as [_ size].
  destruct (GzAvailIdlePfAU.gzrepA_avail_cellsA dr ir m table p g physical mode) as (err & _ & block).
  destruct physical as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
     self & cells & _ & _ & _ & _ & ranges & _).
  split;[|split;[exact err|];split;[unfold gz_ranges in ranges;tauto|];split;[|exact again]].
  - split;[lia|]. split;[exact (GzqRepCellsP.rw_cells_slice img m p _ 27 1 cells)|].
    exact (conj block (conj fframe fp)).
  - exact (GzqRepCellsP.rw_cells_slice img m p _ 14 1 cells).
Qed.

Definition reached p cap mid prev gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top (code:Z) h ms :=
  let state pc rv ra x y z:=W.gdc_at_msAU pc p cap rv prev ra gp tp t0 t1 t2 x y z a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top in
  if code=? -1 then exists x y,ms=state (AddrAUS.f_gz_decomp+668) (wz (gz_err h)) link x y a2
  else if gz_avail_in h=?0 then
    if gz_again h=?0 then ms=state AddrAUS.f_gz_error mid (wz (AddrAUS.f_gz_decomp+984))
       (wz p) (wz (-5)) (wz AddrAUS.d_gzread____str__3)
    else exists x y,ms=state (AddrAUS.f_gz_decomp+668) prev link x y a2
  else ms=state AddrAUS.f_inflate mid (wz (AddrAUS.f_gz_decomp+252)) (wz (p+136)) (wz 0) a2.

Theorem run {rc:runConstT} table R p cap mid prev gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top code h :
  code= -1 \/ code=0 -> rep m table p h -> GzReadM.gz_rhinv h -> N.nrl_fpA R 160 top -> gz_fpA R p ->
  evtF img R (reached p cap mid prev gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top code h)
    (W.gdc_at_msAU (AddrAUS.f_gz_decomp+216) p cap mid prev link gp tp t0 t1 t2
      (wz code) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros result phys invariant frame fp. destruct (fields m table p h R top phys invariant frame fp) as (read & err & signed_err & again & bit).
  destruct result as [error|ok];subst code;unfold reached;cbv zeta;cbn [Z.eqb Z.pos_sub Pos.eqb].
  - exact (W.gz_decomp_avail_fail_walkAU mid prev link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      fr fc m p cap (gz_avail_in h) (gz_err h) R top read signed_err err).
  - destruct (gz_avail_in h=?0) eqn:count.
    + apply Z.eqb_eq in count;rewrite count in read.
      destruct bit as [blocked|repeat_];rewrite blocked || rewrite repeat_.
      * rewrite blocked in again. exact (W.gz_decomp_avail_empty_err_walkAU mid prev link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p cap R top read again).
      * rewrite repeat_ in again. exact (W.gz_decomp_avail_empty_again_walkAU mid prev link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p cap 1 R top read again ltac:(lia)).
    + apply Z.eqb_neq in count. exact (W.gz_decomp_avail_ok_walkAU mid prev link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p cap (gz_avail_in h) R top read count).
Qed.
