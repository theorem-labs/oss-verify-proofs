(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg GzCallAU GzCallInstSAU GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrMsgRo2A GzErrMsgH3A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnp6a GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipPinAU.
Local Open Scope Z_scope.
Local Notation image := DAUSImg.psegsAUS.
Local Notation P := CalleeSnp6a.A6A_PFX.
Definition prefix_clean := GzipPinAU.prefix_clean.
Definition prefix_byte y := AsanEmbed.shad P <= y <= AsanEmbed.shad (P+8).
Lemma prefix_bounds y : prefix_byte y -> 0 <= y < 2^64 /\ ABase.AIMG_HI < y /\ SHB <= y < HIGHMEM_LO.
Proof. unfold prefix_byte; intros range. change (0 <= y < 2^64 /\ ABase.AIMG_HI < y /\ SHB <= y < HIGHMEM_LO).
  unfold AsanEmbed.shad,AsanEmbed.ASHOFF,CalleeSnp6a.A6A_PFX in range.
  unfold ABase.AIMG_HI,SHB,HIGHMEM_LO. rewrite !Z.shiftr_div_pow2 in range by lia. change (2^3) with 8 in range.
  Z.div_mod_to_equations. lia. Qed.
Section Keep.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Lemma prefix_client blocks q y : prefix_byte y -> AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) blocks q y.
Proof.
  intros range. set (x := 8 * (y-AsanEmbed.ASHOFF)).
  assert (stripe : P-7 <= x < P+9).
  { unfold prefix_byte,AsanEmbed.shad in range. unfold x. rewrite !Z.shiftr_div_pow2 in range by lia; change (2^3) with 8 in range.
    Z.div_mod_to_equations. lia. }
  right. right. right. exists x. split.
  - right. left. rewrite AInstanceFSAU.AI_SA_aci. eapply GlobalShadowAU.covb_in_ranges; [exact stripe|vm_compute; reflexivity].
  - unfold AsanEmbed.shad,x. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia.
Qed.
Lemma prefix_apres blocks q X m m' : prefix_clean m ->
  GzCallInstSAU.gzc_apresA AI blocks q X m m' -> (forall y, prefix_byte y -> ~ X y) -> prefix_clean m'.
Proof.
  intros clean frame outside. eapply Shadow.unpoisoned_agree; [exact clean|]. intros y where_.
  change (prefix_byte y) in where_. exact (proj1 (frame y (proj1 (prefix_bounds y where_)) (prefix_client blocks q y where_) (outside _ where_))).
Qed.
Lemma prefix_stack m m' lo top : prefix_clean m -> ATOP <= lo -> GzCallAU.gz_stk_chgA image lo top m m' -> prefix_clean m'.
Proof.
  intros clean floor [_ unchanged]. eapply Shadow.unpoisoned_agree; [exact clean|]. intros y where_.
  change (prefix_byte y) in where_. destruct (prefix_bounds _ where_) as (bound & _ & band). pose proof (@ATOP_lo rc).
  apply unchanged. rewrite wa_unsigned by lia. unfold HIGHMEM_LO in band. lia.
Qed.
Lemma outside_block L R s blocks m k y : AMalloc_iface.AHEAP AI L R s blocks m -> In (GzCallAU.to_ablockS k) blocks ->
  prefix_byte y -> ~ (ab3_addr k <= y < ab3_addr k + ab3_size k).
Proof.
  intros heap live which. destruct (prefix_bounds _ which) as (_ & _ & band).
  destruct k as [[id addr] size]. pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ id addr size heap live) as (_ & (region & _) & _).
  change (~ (addr <= y < addr+size)). unfold ABase.ablk, ABase.KLS, AsanEmbed.ASHOFF, Shadow.KHIGH in region. unfold SHB,HIGHMEM_LO in band. lia.
Qed.
Lemma outside_controls y : prefix_byte y ->
  ~ GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA (Z_to_bv 64 GzCallInstSAU.gzc_RATPA) y.
Proof. intros which sys. pose proof (GzCallInstSAU.gzc_xsys_imgA _ sys). pose proof (prefix_bounds _ which). lia. Qed.

Lemma after_error L R st LB LBL FK m m' q tp bl p g :
  tp = Z_to_bv 64 GzCallInstSAU.gzc_RATPA -> amem_rng p 248 ->
  AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA LB LBL FK) m ->
  GzCallInstSAU.gzc_apresA AI (GzCallAU.gz_blocksA LB LBL FK) q (fun a => GzOpenSAU.gz_error_xA (bmapA bl LBL) p g a \/
     GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA tp a) m m' ->
  prefix_clean m -> prefix_clean m'.
Proof.
  intros -> app heap keep clean. eapply prefix_apres; [exact clean|exact keep|].
  intros y which [[field|[field|(id & _ & b & k & _ & mapped & range)]]|sys].
  1,2: pose proof (prefix_bounds _ which) as (_ & _ & band); unfold amem_rng, HIGHMEM_LO, SHB in *; lia.
  - refine (outside_block L R st _ m k y heap _ which range). unfold GzCallAU.gz_blocksA.
    apply in_or_app. left. apply in_map. apply in_or_app. right. exact (bmapA_In _ _ _ _ mapped).
  - exact (outside_controls _ which sys).
Qed.

Lemma format_prefix R m : prefix_clean m -> GlobShzA.glob_shz_tabA m ->
  ExecF.rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) -> CalleeSnp6a.pfx_ok R m.
Proof.
  intros clean table shadow. split; [exact clean|]. split.
  - eapply GzErrMsgRo2A.gem_ro_asan_winA; [exact table| | |]; unfold CalleeSnp6a.A6A_PFX; lia.
  - eapply GzErrMsgH3A.gem_win_shad_rngA; [exact shadow| | |]; unfold CalleeSnp6a.A6A_PFX; lia.
Qed.
End Keep.
