(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval FP Mem Frame Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallAU GzCallInstSAU GzFkwrInstAU GzVprintfSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AFake_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzPrintfFkAU GzipPrintfNestedAU GzipPrintfCallFrameAU
  CharNativeMemoryAU CharNativeRepresentationAU.
Import ListNotations.
Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module C := GzCallInstSAU.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation sh := shadow_of.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation arena := B.al_fake.
Local Notation size := K.FAKESZ.
Local Notation changed L lo top := (CharNativeMemoryAU.completed (arena L) lo top).
Section Retained.
Context {rc : runConstT}.
Lemma changes L R st blocks m mm lo top fb :
  lo<=top-128-FrameA.SM_STK -> GzipPrintfNestedAU.history L R st blocks m mm lo top fb ->
  munch (changed L lo top) m mm /\ wmono image m mm.
Proof.
  intros room (mb & ma & write0 & wm0 & mi0 & stack0 & heap0 & sz0 & agreement & old & mapped & sz1 & mi1 &
    heap1 & positive & aligned & valid & lower & upper & stores & wm2 & rest).
  set (q:=top-128) in *. pose proof (proj1 stack0) as floor.
  pose proof (GzPrintfFkAU.sm_munchA L mb ma q ltac:(lia) agreement sz0 sz1) as write1.
  pose proof (GzPrintfFkAU.wmono_of_mappedA _ _ mapped) as wm1.
  assert (shadow_range : sh (arena L)<=sh fb /\ sh fb+8<=sh (arena L)+size/8).
  { clear -lower upper. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. unfold B.al_fake,K.FAKESZ in *. Z.div_mod_to_equations;lia. }
  assert (step_room : lo<=q /\ q+32<=top) by (unfold FrameA.SM_STK in room;unfold q in *;lia).
  split.
  - intros a separate. unfold CharNativeMemoryAU.completed in separate. cbn [outside fst snd] in separate.
    rewrite stores,write1,write0; unfold GzipPrintfCallFrameAU.call_writes; cbn [outside fst snd]; intuition lia.
  - exact (wmono_trans image _ _ _ (wmono_trans image _ _ _ wm0 wm1) wm2).
Qed.

Lemma blocks_kept L R st blocks m mm lo top fb :
  heap L R st blocks m -> ATOP+4096<=lo -> lo+4096<=top-128 -> top<2^47 -> top mod 32=0 ->
  GzipPrintfNestedAU.history L R st blocks m mm lo top fb ->
  forall id b n,In (B.mkABlock (B.ABHeap id) b n) blocks ->
  0<n /\ (forall a,b<=a<b+n -> mm (wz a)=m (wz a) /\ mm (wz (sh a))=m (wz (sh a))).
Proof.
  intros allocated floor depth upper aligned hist.
  destruct (changes L R st blocks m mm lo top fb ltac:(unfold FrameA.SM_STK;lia) hist) as [stores _].
  apply (CharNativeMemoryAU.allocated_bytes L R st blocks m mm lo top (top-128)); try solve [assumption|lia|Z.div_mod_to_equations;lia].
  intros a outside4. apply stores.
  unfold CharNativeMemoryAU.windows,CharNativeMemoryAU.ranges in outside4.
  unfold CharNativeMemoryAU.completed; cbn [outside fst snd] in *;tauto.
Qed.
Lemma static_apart L lo top a n :
  B.ablk (arena L) (arena L+size) -> ATOP<=lo -> 0<=a -> a+n<=B.AIMG_HI ->
  disjoint_from (changed L lo top) a n.
Proof.
  intros geo floor positive upper. pose proof (B.ablk_lin _ _ geo) as (start & nonnegative & finish & _).
  pose proof (@ATOP_lo rc). unfold B.AIMG_HI in *.
  assert (AddrAUS.img_hi<=sh (arena L)) by
    (unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold CharNativeMemoryAU.completed. cbn [disjoint_from fst snd]. intuition lia.
Qed.

Lemma padded_heap_apart L R st blocks m lo top a n :
  heap L R st blocks m -> B.ablk (arena L) (arena L+size) -> ATOP+4096<=lo ->
  GzVprintfSAU.gzv_heapA blocks a n -> 0<n ->
  disjoint_from (changed L lo top) a (n+(-(a+n)) mod 8).
Proof.
  intros allocated arena_geo floor (k & listed & lower & upper) positive.
  destruct k as [[id base] count]. change (In (B.mkABlock (B.ABHeap id) base count) blocks) in listed.
  change (base<=a) in lower. change (a+n<=base+count) in upper.
  destruct (H.AI_block AI L R st blocks m id base count allocated listed) as (_ & (geo & _) & _).
  pose proof (B.ablk_lin _ _ geo) as (app & base0 & app_top & app_upper).
  pose proof (B.ablk_disj_band _ _ geo) as gap.
  pose proof (B.ablk_lin _ _ arena_geo) as (_ & arena0 & arena_top & arena_upper).
  pose proof (AInstanceFSAU.AHI_hb_fake _ _ _ _ _ _ _ _ allocated listed) as separated.
  pose proof (B.shad_in_band (arena L) ltac:(unfold K.FAKESZ in *;lia)) as sb.
  pose proof (B.shad_in_band (arena L+size-8) ltac:(unfold K.FAKESZ in *;lia)) as se.
  rewrite !GzipPrintfNestedAU.shadow_base in sb,se.
  assert (last : sh (arena L+size-8) = sh (arena L)+size/8-1).
  { unfold shadow_of,B.al_fake,K.FAKESZ. rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia. }
  rewrite last in se.
  assert (pad : 0<=(-(a+n)) mod 8<8) by (apply Z.mod_pos_bound;lia).
  assert (rounded : (a+n+(-(a+n)) mod 8) mod 8 = 0) by (Z.div_mod_to_equations;lia).
  assert (base_alignment : arena L mod 8=0) by (unfold B.al_fake;Z.div_mod_to_equations;lia).
  assert (boundary_alignment : B.KLS mod 8=0) by reflexivity.
  unfold CharNativeMemoryAU.completed. cbn [disjoint_from fst snd].
  split; [left;lia|]. split; [destruct separated;Z.div_mod_to_equations;lia|].
  split; [destruct gap;Z.div_mod_to_equations;lia|exact I].
Qed.
Lemma clients old new s t x :
  incl old new -> t<=s -> C.gzc_aclientA AI old s x -> C.gzc_aclientA AI new t x.
Proof.
  intros include smaller [stack|[global|[(b & listed & inside)|(a & [above|[static|(k & f & n & listed & within)]] & ->)]]].
  - left;lia.
  - right;left;exact global.
  - right;right;left. exists b. split; [apply include|];assumption.
  - right;right;right. exists a. split;[now left|reflexivity].
  - right;right;right. exists a. split;[right;now left|reflexivity].
  - right;right;right. exists a. split;[right;right;exists k,f,n;split;[apply include|];assumption|reflexivity].
Qed.

Lemma arguments L R st old new m mm lo top fb sp sq tp table p g slots args :
  heap L R st old m -> B.ablk (arena L) (arena L+size) -> ATOP+4096<=lo -> lo+4096<=top-128 ->
  GzipPrintfNestedAU.history L R st old m mm lo top fb -> incl old new -> bv_unsigned sq<=bv_unsigned sp ->
  GzVprintfSAU.args_vpA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (C.gzc_aclientA AI) m table p g old sp tp slots args ->
  GzVprintfSAU.args_vpA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (C.gzc_aclientA AI) mm table p g new sq tp slots args.
Proof.
  intros allocated arena_geo floor depth hist include smaller.
  destruct (changes L R st old m mm lo top fb ltac:(unfold FrameA.SM_STK;lia) hist) as [stores mono].
  revert slots. induction args as [|value args more]; intros [|w slots] values; try exact I; try exact values.
  cbn [GzVprintfSAU.args_vpA] in *. destruct values as [value0 rest].
  split; [|exact (more slots rest)]. destruct value; try exact value0.
  destruct value0 as (pad & bytes & chars & need & positive & limit & position & separate & backing).
  set (a:=bv_unsigned w) in *. set (n:=Prelim.zlength s+1) in *.
  set (k:=(-(a+n)) mod 8) in *. assert (krange:0<=k<8) by (unfold k;apply Z.mod_pos_bound;lia).
  assert (npos:0<n) by (unfold n,Prelim.zlength;lia).
  set (pad':=firstn (Z.to_nat k) pad).
  replace (a+Prelim.zlength s+1) with (a+n) in need by (unfold n;lia). fold k in need.
  assert (length' : Prelim.zlength pad'=k) by (unfold pad',Prelim.zlength in *;rewrite length_firstn;lia).
  assert (prefix : bytes_at image m a (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: pad')).
  { replace (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: pad) with
        ((F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: pad') ++ skipn (Z.to_nat k) pad) in bytes
      by (unfold pad';rewrite <- app_assoc;cbn [app];now rewrite firstn_skipn).
    exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) bytes)). }
  assert (away : disjoint_from (changed L lo top) a (n+k)).
  { destruct backing as [[(base & count & row & ordinary & first & last) _]|[owned _]].
    - pose proof GlobShzA.asan_globals_whereA as locations. rewrite Forall_forall in locations.
      specialize (locations (base,count) row). cbn [fst snd] in locations.
      eapply static_apart; [exact arena_geo|lia|lia|].
      unfold B.AIMG_HI. destruct locations as [[h1 h2]|[[h1 h2]|bad]]; [lia|lia|contradiction].
    - exact (padded_heap_apart L R st old m lo top a n allocated arena_geo floor owned npos). }
  exists pad'. fold a n k. split.
  - eapply bytes_at_transport; [exact prefix|exact stores|].
    rewrite length_app,F_fmt_fp_lib.zb_length. cbn [length]. unfold Prelim.zlength in length'. unfold n in away.
    replace (Z.of_nat (length s + S (length pad'))) with (Prelim.zlength s+1+k) by (unfold Prelim.zlength;lia).
    exact away.
  - split;[exact chars|]. replace (a+Prelim.zlength s+1) with (a+n) by (unfold n;lia). fold k. rewrite length'. split;[lia|]. split;[exact positive|]. split;[lia|].
    split;[destruct position;[left|right];lia|]. split;[intros x range;apply separate;lia|].
    assert (keep : GzCallAU.gz_str_keptA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (C.gzc_aclientA AI) old sp tp a n ->
      GzCallAU.gz_str_keptA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (C.gzc_aclientA AI) new sq tp a n).
    { intros all x range. destruct (all x range) as [client off]. split; [eapply clients; eassumption|exact off]. }
    destruct backing as [[glob [ro|original]]|[(b & listed & low & hi) original]].
    + left. split; [exact glob|left]. intros x range. destruct (ro x range) as [[client off]|readonly];
        [left;split;[eapply clients;eassumption|exact off]|now right].
    + left. split;[exact glob|right;now apply keep].
    + right. split;[exists b;split;[apply include;exact listed|now split]|now apply keep].
Qed.
End Retained.
