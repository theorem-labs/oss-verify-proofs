(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzVprintfSAU GzCallAU GzCallInstSAU GzCallInstAhSAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit I_printf_commonG I_vsnprintf_hA F_printf_iface3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AMallocTail AMallocTailI AInstanceFSAU StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA AsanFwrite6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation block := GzCallAU.to_ablockS.
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation arg := GzVprintfSAU.arg_vpA.
Local Notation values := GzVprintfSAU.args_vpA.
Local Notation hull a n := (mkRegion a (a+n) (64*(a/64)) (64*((a+n+63)/64))).
Local Notation pad a n := ((-(a+n)) mod 8).

Local Lemma gzv_pad8_monoA : forall a b, a <= b -> a + (- a) mod 8 <= b + (- b) mod 8.
Proof. intros a b H. Z.div_mod_to_equations. lia. Qed.
Lemma win_shad_rng_imgA : forall (RNG : footprint) P n,
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
  AddrAUS.img_lo <= P -> 0 < n -> P + n + 64 <= AddrAUS.img_hi -> CalleeF6a.win_shad_rng RNG P n.
Proof.
  intros RNG P n R H1 H2 H3.
  unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact R| |];
    unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
    Z.div_mod_to_equations; lia.
Qed.
Lemma pc_strH_of_arg3 : forall RNG m D DS lo sp w s,
  arg_ok3 0 0 0 D DS RNG m lo sp 0 w (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_s s) -> zlength s + 1 <= 2^40 -> pc_strH RNG m (bv_unsigned w) s.
Proof.
  intros RNG m D DS lo sp w s H HB. cbn [arg_ok3] in H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D2 & D3 & D4 & D5 & D6 & RG & r & RC & IR & RR).
  set (P := bv_unsigned w) in *.
  assert (L0 : 0 <= zlength s) by (unfold zlength; lia).
  assert (LS : 0 <= zlength slack) by (unfold zlength; lia).
  assert (BY2 : bytes_at psegsAUS m P ((F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]) ++ slack))
    by (rewrite <- app_assoc; exact BY).
  destruct (proj1 (bytes_at_app _ _ _ _ _) BY2) as [BYa _].
  destruct RC as [SH _]. unfold inreg in IR.
  split; [exact BYa|]. split; [exact HF|]. split; [lia|]. split; [lia|]. split.
  - exists (r_rlo r), (r_rhi r). split.
    + eapply shclean_sub; [exact SH | lia | lia | lia].
    + exact RR.
  - split; [eapply rng_sub'; [exact RG | lia] | exact HB].
Qed.
Section Strings.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation heap := (AMalloc_iface.AHEAP AI).

Lemma static_region R m a n : 0 < n -> ArmStmtSAU.glob_shzSAU m -> GzVprintfSAU.gzv_globA a n ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) ->
  rng R a (n+pad a n) /\ 232 <= a /\ n <= 2^40 /\ exists row, rclean m row /\ inreg row a n /\ rrng R row.
Proof.
  intros positive [globals _] (P & size & row & ordinary & inside & endrow) image shadow.
  pose proof (GlobShzA.glob_okA m P size globals row ordinary) as [clean win].
  pose proof GlobShzA.asan_globals_whereA as locations. rewrite Forall_forall in locations.
  specialize (locations (P,size) row). cbn [fst snd] in locations.
  assert (pb : AddrAUS.img_lo <= P /\ P+size+64 <= AddrAUS.img_hi).
  { destruct locations as [[h1 h2]|[[h1 h2]|bad]]; [lia|lia|contradiction]. }
  pose proof (AsanFwrite6a.rclean_of_shz_win m P size ltac:(lia) ltac:(lia) clean win) as [rclean_row _].
  pose proof (win_shad_rng_imgA R P size shadow ltac:(lia) ltac:(lia) ltac:(lia)) as rrange.
  split; [eapply rng_sub; [exact image|lia|pose proof (Z.mod_pos_bound (-(a+n)) 8 ltac:(lia)); lia]|].
  split; [lia|]. split; [lia|]. exists (hull P size). split; [exact rclean_row|]. split; [unfold inreg;cbn;lia|exact rrange].
Qed.

Lemma heap_region L R s bs m a n : 0<n -> heap L R s bs m -> GzVprintfSAU.gzv_heapA bs a n ->
  rng R a (n+pad a n) /\ 232<=a /\ n<=2^40 /\ exists row, rclean m row /\ inreg row a n /\ rrng R row.
Proof.
  intros positive allocated (k & listed & start & finish).
  destruct (GzCallInstSAU.gzc_aheap_winA AI 0 ltac:(split; apply Z.leb_le; reflexivity) L R s bs m k a n allocated listed start finish positive) as [win wrng].
  pose proof (GzCallInstAhSAU.gzc_aheap_blk_shA AI L R s bs m k a n allocated listed start finish positive) as sh.
  pose proof (AMalloc_iface.AI_block_bounds AI L R s bs m (block k) allocated listed) as [img [_ top]].
  change (ABase.AIMG_HI <= ab3_addr k) in img.
  pose proof (AsanFwrite6a.rclean_of_shz_win m a n ltac:(unfold ABase.AIMG_HI in img; lia) positive sh win) as [clean _].
  destruct (AMallocTailI.AI_SA_tail8 L R s bs m (fst (fst k)) (ab3_addr k) (ab3_size k) allocated listed)
    as (tail & _ & bytes & covering).
  pose proof (gzv_pad8_monoA (a+n) (ab3_addr k+ab3_size k) finish) as padded.
  split; [eapply rng_sub; [exact covering|lia|lia]|]. split; [unfold ABase.AIMG_HI in img;lia|].
  split; [exact (proj1 (proj2 win))|]. exists (hull a n). split; [exact clean|]. split; [split; cbn;lia|exact wrng].
Qed.

Lemma listed_after LB old new FK k (oldfp newfp : Z->Prop) a :
  In (block k) (blocks LB old FK) -> ab3_addr k <= a < ab3_addr k+ab3_size k -> ~oldfp a -> ~newfp a ->
  (forall key, In key old -> In key new \/ (forall x, ab3_addr key <= x < ab3_addr key+ab3_size key -> oldfp x \/ newfp x)) ->
  In (block k) (blocks LB new FK).
Proof.
  intros member within outside0 outside1 keep. unfold blocks in *.
  apply in_app_or in member as [mapped|fake]; [|apply in_or_app; right; exact fake].
  apply in_map_iff in mapped as (k' & same & entry).
  assert (key : k'=k) by (destruct k as [[ptr addr] sz], k' as [[ptr' addr'] sz']; unfold block in same; cbn in same; congruence).
  subst k'. apply in_or_app; left. apply in_map. apply in_app_or in entry as [driver|lib]; [now apply in_or_app; left|].
  destruct (keep _ lib) as [still|lost]; [now apply in_or_app; right|]. destruct (lost _ within); contradiction.
Qed.

Lemma read_format R m A fmt :
  ArmStmtSAU.glob_shzSAU m -> GzVprintfSAU.gzv_globA A (zlength fmt+1) ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) ->
  bytes_at psegsAUS m A (F_fmt_fp_lib.zb fmt++[Z_to_bv 8 0]) -> Forall (fun x=>0<x<256) fmt ->
  65536 <= A -> pc_str R m A fmt.
Proof.
  intros glob location image shadow bytes valid floor.
  destruct (static_region R m A (zlength fmt+1) ltac:(unfold zlength;lia) glob location image shadow)
    as (_ & _ & _ & region & clean & [start finish] & cover).
  split; [exact bytes|]. split; [exact valid|]. split; [lia|]. split.
  - destruct location as (P & size & row & _ & _ & ending). pose proof GlobShzA.asan_globals_rowsA as bounds.
    rewrite Forall_forall in bounds. specialize (bounds (P,size) row). cbn [fst snd] in bounds.
    change (A+zlength fmt+1<=AddrAUS.img_hi). lia.
  - exists (r_rlo region),(r_rhi region). split; [|exact cover].
  eapply shclean_sub; [exact (proj1 clean)|lia|unfold zlength;lia|lia].
Qed.

Lemma format_string R m A fmt :
  ArmStmtSAU.glob_shzSAU m -> GzVprintfSAU.gzv_globA A (zlength fmt+1) ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) ->
  bytes_at psegsAUS m A (F_fmt_fp_lib.zb fmt++[Z_to_bv 8 0]) -> Forall (fun x=>0<x<256) fmt ->
  65536 <= A -> A+zlength fmt+1 <= F_printf_iface.STATIC_SPLIT -> pc_str R m A fmt.
Proof. intros. eapply read_format; eassumption. Qed.

Theorem arguments sched errno sys client R L st LB old lib FK m0 m m' map0 map1 p g0 g1 sp tp slots args W dst n lo call_sp :
  let oldfp := gzfpA map0 p g0 in let cutfp := gzfpA map1 p g1 in
  values sched errno sys client m0 map0 p g0 (blocks LB old FK) sp tp slots args ->
  values sched errno sys client m map1 p g1 (blocks LB old FK) sp tp slots args ->
  heap L R st (blocks LB lib FK) m' -> ArmStmtSAU.glob_shzSAU m' ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) ->
  (forall k, In k old -> In k lib \/ (forall x, ab3_addr k <= x < ab3_addr k+ab3_size k -> oldfp x \/ cutfp x)) ->
  munch W m m' -> (forall x, ~ cutfp x -> outside W x) ->
  (forall x, dst<=x<dst+n -> cutfp x) -> 0<n -> ATOP <= lo -> call_sp <= bv_unsigned sp ->
  pc_argsH R m' slots args /\ args_ok3 0 0 0 dst n R m' lo call_sp 0 slots args.
Proof.
  cbv zeta. intros old_args cut_args allocated glob image shadow kept stores unchanged owns positive stack_floor sp_bound.
  revert slots old_args cut_args. induction args as [|a args IH]; intros slots old_args cut_args;
    destruct slots as [|w slots]; try solve [split; exact I | contradiction].
  destruct old_args as [old_arg old_tail], cut_args as [cut_arg cut_tail].
  destruct (IH slots old_tail cut_tail) as [read_tail safe_tail].
  destruct a as [str|i|u|dbl|i|u]; try solve [split; split; first [exact I|exact cut_arg|exact read_tail|exact safe_tail]].
  set (pos := bv_unsigned w) in *. set (sz := zlength str + 1).
  destruct old_arg as (opad & _ & _ & _ & _ & _ & _ & old_safe & _).
  destruct cut_arg as (slack & original & chars & need & pos0 & top & placement & separate & backing).
  fold pos in original,need,pos0,top,placement,separate,backing,old_safe. rewrite <- Z.add_assoc in need. fold sz in need.
  assert (sz0 : 0<sz) by (unfold sz, zlength;lia).
  assert (pad_bound : 0 <= pad pos sz < 8) by (apply Z.mod_pos_bound;lia).
  assert (window : rng R pos (sz+pad pos sz) /\ 232<=pos /\ sz<=2^40 /\
    exists row, rclean m' row /\ inreg row pos sz /\ rrng R row).
  { destruct backing as [[static _]|[(k & listed & start & finish) _]].
    - exact (static_region R m' pos sz sz0 glob static image shadow).
    - apply (heap_region L R st _ m' pos sz sz0 allocated). exists k. split; [|split; assumption].
      eapply (listed_after LB old lib FK k (gzfpA map0 p g0) (gzfpA map1 p g1) pos); [exact listed|unfold sz in sz0;lia| | |exact kept].
      + apply old_safe. unfold sz, zlength in *;lia.
      + apply separate. unfold sz, zlength in *;lia. }
  destruct window as (access & pos232 & len & region).
  set (sl := firstn (Z.to_nat (pad pos sz)) slack).
  assert (slen : zlength sl = pad pos sz).
  { unfold sl, sz, zlength in *. rewrite length_firstn. lia. }
  assert (subset : bytes_at psegsAUS m pos (F_fmt_fp_lib.zb str ++ Z_to_bv 8 0 :: sl)).
  { replace (F_fmt_fp_lib.zb str ++ Z_to_bv 8 0 :: slack) with
       ((F_fmt_fp_lib.zb str ++ Z_to_bv 8 0 :: sl) ++ skipn (Z.to_nat (pad pos sz)) slack) in original
      by (unfold sl;rewrite <-app_assoc;cbn [app]; now rewrite firstn_skipn).
    exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) original)). }
  assert (bslen : Z.of_nat (length (F_fmt_fp_lib.zb str ++ Z_to_bv 8 0 :: sl)) = sz+pad pos sz)
    by (unfold sz, zlength in *; rewrite length_app, F_fmt_fp_lib.zb_length; cbn [length]; lia).
  assert (bytes : bytes_at psegsAUS m' pos (F_fmt_fp_lib.zb str ++ Z_to_bv 8 0 :: sl)).
  { eapply GzHandleSAU.bytes_at_munch_out; [exact subset|exact stores|]. intros idx bound.
    apply unchanged, separate. unfold sz in *. lia. }
  assert (apart : pos+sz+pad pos sz<=dst \/ dst+n<=pos).
  { destruct (Z_le_gt_dec (pos+sz+pad pos sz) dst) as [ending|before]; [now left|right].
    destruct (Z_le_gt_dec (dst+n) pos); [assumption|exfalso].
    apply (separate (Z.max pos dst)); [unfold sz in *;lia|]. apply owns;lia. }
  assert (safe : arg_ok3 0 0 0 dst n R m' lo call_sp 0 w (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_s str)).
  { exists sl. fold pos. rewrite slen. split;[exact bytes|]. split;[exact chars|].
    split;[unfold sz; rewrite <- Z.add_assoc; reflexivity|]. split;[exact pos0|]. split;[unfold sz in *;lia|].
    split;[right;lia|]. split;[right;lia|]. split;[right;lia|]. split;[unfold sz in *;lia|].
    split;[unfold sz in *;lia|]. split;[exact access|exact region]. }
  split;split;first [exact safe|exact read_tail|exact safe_tail|exact (pc_strH_of_arg3 R m' dst n lo call_sp w str safe len)].
Qed.
End Strings.
