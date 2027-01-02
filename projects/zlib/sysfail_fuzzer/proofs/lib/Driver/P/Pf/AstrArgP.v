(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg RMallocRep RMalloc_iface RMalloc_ifaceP SchedRepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzCallConcP GzVprintfS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require AstrWordP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma astr_arg_vpP {rc : runConstT} :
  forall (st : PState) (LB LBs : list block) (m : mem) (L : N -> option block) (p : Z) (g : gzst) (sp tp : word),
    rw_cells DPSImg.psegsS m S_SC_ASTR
      [CB (Z.to_nat (GzPrintfArmS.ASTR_MAX + 1))
          (repeat (Z_to_bv 8 65) (Z.to_nat GzPrintfArmS.ASTR_MAX) ++ [Z_to_bv 8 0])] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP st LB m ->
    (forall x, GzStateP.gzfp L p g x -> in_block LB x) ->
    (forall b, In b LBs -> In b LB) ->
    ATOP <= bv_unsigned sp ->
    tp = Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP ->
    @GzVprintfS.arg_vp rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rclient
      m L p g LBs sp tp (Z_to_bv 64 S_SC_ASTR) (Printf_model.PA_s (repeat 65 (Z.to_nat GzPrintfArmS.ASTR_MAX))).
Proof.
  intros st LB LBs m L p g sp tp CELL HP FP _ _ ETP. subst tp.
   
  assert (AM0 : 0 <= GzPrintfArmS.ASTR_MAX) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (X0 : 0 < S_SC_ASTR) by (apply Z.ltb_lt; vm_compute; reflexivity).
  assert (X64 : S_SC_ASTR < 2^64) by (apply Z.ltb_lt; vm_compute; reflexivity).
  assert (XW : AstrWordP.astr_nul_wP <= S_SC_ASTR + GzPrintfArmS.ASTR_MAX + 1)
    by (apply Z.leb_le; vm_compute; reflexivity).
  assert (WX : S_SC_ASTR + GzPrintfArmS.ASTR_MAX + 1 <= AstrWordP.astr_nul_wP + 8)
    by (apply Z.leb_le; vm_compute; reflexivity).
  assert (SLK : (- (S_SC_ASTR + GzPrintfArmS.ASTR_MAX + 1)) mod 8
                = AstrWordP.astr_nul_wP + 8 - (S_SC_ASTR + GzPrintfArmS.ASTR_MAX + 1))
    by (apply Z.eqb_eq; vm_compute; reflexivity).
  assert (W47 : AstrWordP.astr_nul_wP + 8 <= 2^47) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (W64 : AstrWordP.astr_nul_wP + 8 <= 2^64) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (ILO : AddrPS.img_lo <= S_SC_ASTR) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (IHI : AstrWordP.astr_nul_wP + 8 <= AddrPS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (S2 : AddrPS.seg2_lo <= S_SC_ASTR) by (apply Z.leb_le; vm_compute; reflexivity).
  pose proof (@AstrWordP.astr_nul_w_atopP rc) as WA.
  pose proof (proj2 AstrWordP.astr_nul_w_segP) as WROM.
  assert (EA : bv_unsigned (Z_to_bv 64 S_SC_ASTR) = S_SC_ASTR) by (apply MState.unsigned_lit; lia).
   
  remember (Z.to_nat GzPrintfArmS.ASTR_MAX) as n eqn:EN.
  assert (NL : Z.of_nat n = GzPrintfArmS.ASTR_MAX) by (subst n; apply Z2Nat.id; exact AM0).
  destruct CELL as ((_ & BY) & _).
  cbn [cells_bytes cbytes] in BY. rewrite app_nil_r in BY.
   
  cbn [GzVprintfS.arg_vp]. rewrite EA.
  assert (ZL : Prelim.zlength (repeat 65 n) = GzPrintfArmS.ASTR_MAX)
    by (unfold Prelim.zlength; rewrite repeat_length; exact NL).
  rewrite ZL.
   
  remember (Z.to_nat (AstrWordP.astr_nul_wP + 8 - (S_SC_ASTR + GzPrintfArmS.ASTR_MAX + 1))) as k eqn:EK.
  assert (KL : Z.of_nat k = AstrWordP.astr_nul_wP + 8 - (S_SC_ASTR + GzPrintfArmS.ASTR_MAX + 1))
    by (subst k; apply Z2Nat.id; lia).
  pose (f := fun i : nat => match mrd DPSImg.psegsS m (wa (S_SC_ASTR + GzPrintfArmS.ASTR_MAX + 1 + Z.of_nat i)) with
                            | Some b => b | None => Z_to_bv 8 0 end).
  exists (map f (seq 0 k)).
  assert (SL : Prelim.zlength (map f (seq 0 k)) = Z.of_nat k)
    by (unfold Prelim.zlength; rewrite length_map, length_seq; reflexivity).
  rewrite SL, KL.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
  -  
    unfold F_fmt_fp_lib.zb. rewrite map_repeat. cbv beta.
    replace (repeat (Z_to_bv 8 65) n ++ Z_to_bv 8 0 :: map f (seq 0 k))
      with ((repeat (Z_to_bv 8 65) n ++ [Z_to_bv 8 0]) ++ map f (seq 0 k)) by (rewrite <- app_assoc; reflexivity).
    apply (proj2 (bytes_at_app DPSImg.psegsS m S_SC_ASTR _ _)). split; [exact BY|].
    assert (LA : S_SC_ASTR + Z.of_nat (length (repeat (Z_to_bv 8 65) n ++ [Z_to_bv 8 0]))
                 = S_SC_ASTR + GzPrintfArmS.ASTR_MAX + 1)
      by (rewrite length_app, repeat_length, Nat2Z.inj_add, NL; cbn [length]; lia).
    rewrite LA.
    unfold bytes_at. rewrite length_map, length_seq.
    split; [lia|]. split; [lia|].
    intros i Hi.
    rewrite nth_error_map.
    rewrite (nth_error_nth' (seq 0 k) 0%nat) by (rewrite length_seq; exact Hi).
    rewrite seq_nth by exact Hi. cbn [option_map Nat.add].
    unfold f.
    destruct (mrd DPSImg.psegsS m (wa (S_SC_ASTR + GzPrintfArmS.ASTR_MAX + 1 + Z.of_nat i))) as [b|] eqn:E;
      [reflexivity| exfalso].
    unfold mrd in E. destruct (m (wa (S_SC_ASTR + GzPrintfArmS.ASTR_MAX + 1 + Z.of_nat i))); [discriminate|].
    apply (WROM (S_SC_ASTR + GzPrintfArmS.ASTR_MAX + 1 + Z.of_nat i)); [lia| exact E].
  -  
    apply Forall_forall. intros c Hc. apply repeat_spec in Hc. subst c. lia.
  -  
    rewrite SLK. lia.
  - exact X0.
  - lia.
  -  
    unfold GzCallP.gz_str_kept. intros x Hx. split.
    + apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_range_addr
               LBs (bv_unsigned sp) S_SC_ASTR (GzPrintfArmS.ASTR_MAX + 1) x); [| lia].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_range. right. left.
      refine (conj S2 (conj _ (conj _ (conj _ (conj _ _))))); [lia| ..];
        first [ left; apply Z.leb_le; vm_compute; reflexivity | right; apply Z.leb_le; vm_compute; reflexivity ].
    + unfold GzCallP.gz_xsys. intros [R|[R|R]]; [ | | unfold SchedRepS.sched_fpS in R; destruct R as [R|R]].
      all: lazymatch type of R with
           | ?Lo <= _ < ?Hi =>
               let B := fresh "B" in
               assert (B : (S_SC_ASTR + GzPrintfArmS.ASTR_MAX + 1 <=? Lo) || (Hi <=? S_SC_ASTR) = true)
                 by (vm_compute; reflexivity);
               apply orb_true_iff in B; destruct B as [B|B]; apply Z.leb_le in B; lia
           end.
  -  
    left. lia.
  -  
    intros x Hx G. destruct (FP x G) as (b & Hb & Hr).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof st LB m b HP Hb)
      as (_ & _ & _ & _ & IMG).
    destruct IMG as [I|I]; lia.
Qed.
