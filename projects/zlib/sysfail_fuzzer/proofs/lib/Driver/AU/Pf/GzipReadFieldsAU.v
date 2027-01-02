(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Walk Arr.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzRepsCAU.
Import ListNotations.
Local Open Scope Z_scope.
Module P := GzStateP.
Local Notation image := psegsAUS.
Local Notation wz := (Z_to_bv 64).

Ltac gr_sv p AL SZ RV FPS :=
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia);
  pose proof (nshz_248 p ltac:(lia) AL) as N31;
  unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
  rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  unfold shadow_of;
  set (SV:=Z.shiftr p 3 + SHB) in *;
  assert (ESV:id (SV=Z.shiftr p 3 + SHB)) by reflexivity;clearbody SV.
Ltac first_shadow SZ SV :=
  let RD := fresh in
  pose proof (u8ro_read psegsAUS _ SV (repeat (Z_to_bv 8 0) 31) 0 (Z_to_bv 8 0) (wa SV) SZ
              (zeros_nth 31 0%nat ltac:(lia)) ltac:(lia) ltac:(f_equal;lia)) as RD.

Lemma status_fields m L p g :
  GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m L p g ->
  gz_ranges g /\ gz_blkA m p /\ rw_cells image m (p+24) [C4 (wz (gz_mode g))] /\
  rw_cells image m (p+120) [C4 (wz (gz_err g))] /\ rw_cells image m (p+76) [C4 (wz (gz_again g))] /\
  rw_cells image m p [C4 (wz (gz_have g))].
Proof.
  intros (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao &
    pad & pad2 & zr1 & zr2 & self & cells & _ & _ & _ & _ & ranges & _ & _ & _ & _ & block).
  unfold P.gz_cells,P.c4,P.c8 in cells. rdk_split_groups cells [1;3;1;9;1;8;1;8]%nat.
  split;[exact ranges|]. split;[exact block|]. do 3 (split;[assumption|]);assumption.
Qed.

Lemma have_range g : GzReadM.gz_rhinv g -> 0<=gz_have g<2^31.
Proof.
  intros (_ & _ & _ & low & window & _ & _ & _ & _ & _ & _ & _ & _ & _ & bound & _).
  destruct (Z_lt_dec 0 (gz_have g)) as [pos|zero];[specialize (window pos)|];lia.
Qed.
