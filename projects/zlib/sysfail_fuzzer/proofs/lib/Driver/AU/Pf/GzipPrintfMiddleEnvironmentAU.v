(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem RunConst Frame Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateBlkA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzDpostSeqAU GzWriteSAU GzStateAU StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit I_vsnprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a AsanFwrite6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation table d lib := (bmapA (DState.d_blocks d) lib).
Local Notation block := GzCallAU.to_ablockS.
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation hull a n := (mkRegion a (a+n) (64*(a/64)) (64*((a+n+63)/64))).

Section Environment.
Context {rc : runConstT}.

Local Lemma gzv_nodup_listA : forall {T : Type} (l : list T), stdpp.base.NoDup l -> List.NoDup l.
Proof.
  intros T l H. induction H as [| x l Hx _ IH]; constructor; [| exact IH].
  intros HIn. apply Hx. clear Hx IH. revert HIn.
  induction l as [| y l IHl]; intros HIn; [destruct HIn |].
  destruct HIn as [-> | HIn]; [constructor 1 | constructor 2; exact (IHl HIn)].
Qed.

Lemma stack_region R m sp depth top lo :
  ATOP <= lo -> lo <= sp-depth -> 128+ICVSN_DEPTH+64 <= depth -> sp <= top <= 2^47 ->
  StackA.stk_shz0 psegsAUS m sp depth -> stk_shw psegsAUS m sp depth ->
  rng R (shadow_of lo) (shadow_of top - shadow_of lo) ->
  let hi := sp-128 in let low := hi-ICVSN_DEPTH in
  rclean m (hull low ICVSN_DEPTH) /\ rrng R (hull low ICVSN_DEPTH).
Proof.
  intros floor room cost bounds zero writable reads. cbv zeta. unfold ICVSN_DEPTH in *.
  set (a := sp-128-8064). set (Lw := 64*(a/64)). set (Hw := 64*((a+8064+63)/64)).
  assert (order : sp-depth <= Lw <= a /\ a+8064 <= Hw <= sp).
  { unfold Lw,Hw,a; Z.div_mod_to_equations; lia. }
  assert (lin : 0 <= sp-depth /\ HIGHMEM_LO <= a /\ a+8064+8<=2^47) by (unfold HIGHMEM_LO,a; pose proof (@ATOP_lo rc);lia).
  assert (aligned : Lw mod 64=0 /\ Hw mod 64=0) by (unfold Lw,Hw; rewrite !(Z.mul_comm 64), !Z.mod_mul by lia; auto).
  assert (zw : shz psegsAUS m a 8064).
  { apply shz0_shz; [lia|lia|]. eapply (ShadowKitA.shz0_sub psegsAUS m (sp-depth) depth); [lia|lia|lia|lia|lia|exact zero]. }
  assert (window : Callee6a.asan_win m a 8064).
  { split; [right; change (HIGHMEM_LO <= a /\ a+(8064+8) <= 2^47); lia|]. split; [lia|]. exists Lw,Hw. split; [tauto|]. split;[tauto|]. split;[lia|]. split;[lia|].
    eapply (ShadowKitA.shw_sub psegsAUS m (sp-depth) depth); [lia|lia|lia|lia|lia|exact writable]. }
  split; [exact (proj1 (AsanFwrite6a.rclean_of_shz_win m a 8064 ltac:(lia) ltac:(lia) zw window))|].
  unfold rrng; cbn [r_rhi r_rlo]. fold Lw Hw. unfold AsanEmbed.shad, AsanEmbed.ASHOFF.
  eapply rng_sub; [exact reads| |]; unfold shadow_of,SHB; rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations;lia.
Qed.

Lemma listed LB lib FK (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) b k : table d lib b = Some k -> In (block k) (blocks LB lib FK).
Proof. intro found. unfold blocks. apply in_or_app; left. apply in_map. apply in_or_app; right. eapply bmapA_In; exact found. Qed.

Lemma footprint_block : forall (d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list (AsanCtrl.aptr*Z*Z)) (FK : list ABase.ablock) (p : Z) (g : gzst) (x : Z),
    GzStateBlkA.blk_isA (table d LBL) (gz_self g) p 248 -> GzStateBlkA.gz_in_heapA (table d LBL) g LBL ->
    gzfpA (table d LBL) p g x ->
    exists k, In (GzCallAU.to_ablockS k) (blocks LB LBL FK)
      /\ LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
  Proof using.
    intros d LB LBL FK p g x (kS & LkS & AkS & SkS) IH [Hx | (b & k & Hb & _ & Hk & Hr)].
    - destruct IH as (_ & INH & _).
      assert (SIN : In (gz_self g) (gz_blks g))
        by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); left; reflexivity).
      destruct (INH (gz_self g) SIN) as (k' & Lk' & Ik'). rewrite LkS in Lk'. injection Lk' as Ek. subst k'.
      exists kS. split; [| clear - Hx AkS SkS; lia].
      unfold GzCallAU.gz_blocksA. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Ik'.
    - exists k. split; [| exact Hr].
      unfold GzCallAU.gz_blocksA. apply in_or_app; left. apply in_map. apply in_or_app; right.
      exact (LibBlkMapA.bmapA_In _ _ _ _ Hk).
Qed.

Lemma handle_windows AI gd gi R L st LB lib FK (m:mem) d p g b data k dst n spk sp :
  GzWriteSAU.gz_whandleAU gd gi m d lib p g -> AMalloc_iface.AHEAP AI L R st (blocks LB lib FK) m ->
  gz_in g=Some (b,data) -> table d lib b=Some k -> 0<n -> ab3_addr k<=dst -> dst+n<=ab3_addr k+ab3_size k ->
  let W := [(p+136,p+144);(dst+n-1,dst+n)] in let fp := gzfpA (table d lib) p g in
  0<=p /\ p+248<=ATOP /\ ABase.AIMG_HI<=dst /\ dst+n<=ATOP /\
  GzDpostSeqAU.gz_wfx_okA (blocks LB lib FK) spk sp fp W /\
  (forall a, ~fp a -> outside W a) /\ (forall a, dst<=a<dst+n -> fp a).
Proof.
  intros wh heap input mapped positive low high. cbv zeta.
  destruct wh as (_ & rep & _ & _ & [undup _]).
  destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (ks & self & addr & cap) & _).
  pose proof (listed LB lib FK d _ _ self) as sin. pose proof (listed LB lib FK d _ _ mapped) as bin.
  pose proof (AMalloc_iface.AI_block_bounds AI L R st _ m (block ks) heap sin) as [sf [_ stp]].
  pose proof (AMalloc_iface.AI_block_bounds AI L R st _ m (block k) heap bin) as [bf [_ btp]].
  change (ABase.AIMG_HI<=ab3_addr ks) in sf. change (ab3_addr ks+ab3_size ks<=ATOP) in stp.
  change (ABase.AIMG_HI<=ab3_addr k) in bf. change (ab3_addr k+ab3_size k<=ATOP) in btp.
  pose proof (GzStateP.in_owned_in g b data input) as owned.
  assert (neq : b<>gz_self g).
  { intro same. subst b. unfold gz_ownedA in owned. apply gzv_nodup_listA in undup. unfold gz_blks in undup,owned. inversion undup. cbn in owned. contradiction. }
  assert (dest : forall a, dst<=a<dst+n -> gzfpA (table d lib) p g a).
  { intros a inside. right. exists b,k. split; [apply in_cons;exact owned|]. split; [exact neq|]. split; [exact mapped|lia]. }
  split; [unfold ABase.AIMG_HI in sf;lia|]. split;[lia|]. split;[lia|]. split;[lia|]. split.
  - constructor; [right; split; [exists ks;split; [exact sin|];cbn [fst snd];lia|intros a within;left;cbn [fst snd] in within;lia]|].
    constructor; [right;split;[exists k;split;[exact bin|];cbn [fst snd];lia|intros a within;apply dest;cbn [fst snd] in within;lia]|constructor].
  - split;[|exact dest]. intros a absent. cbn [outside fst snd]. split; [|split;[|exact I]].
    + destruct (Z_le_gt_dec (p+144) a), (Z_lt_ge_dec a (p+136)); try lia. exfalso;apply absent;left;lia.
    + destruct (Z_le_gt_dec (dst+n) a), (Z_lt_ge_dec a (dst+n-1)); try lia. exfalso; apply absent,dest;lia.
Qed.
End Environment.
