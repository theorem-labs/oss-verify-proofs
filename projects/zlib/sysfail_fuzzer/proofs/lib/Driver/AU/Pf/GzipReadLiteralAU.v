(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RoBytes6a GlobShzA Callee6a CalleeI6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA A_mnBrB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorMsgRouteKit2SAU GzErrMsgRo2A GzErrMsgH3A.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation segs := DAUSImg.psegsAUS.
#[local] Abbreviation mem := (word -> option byte).

Lemma readonly_bytes (m m' : mem) a bs :
  mem_inv segs m -> mem_inv segs m' -> AddrAUS.img_lo <= a ->
  a + Z.of_nat (length bs) <= AddrAUS.seg1_lo -> bytes_at segs m a bs -> bytes_at segs m' a bs.
Proof.
  intros old new low high (pos & bound & read). split; [exact pos|]. split; [exact bound|].
  intros i inside. destruct (RoBytes6a.ro_byte_img (a + Z.of_nat i) ltac:(change (AddrAUS.img_lo <= a + Z.of_nat i < AddrAUS.seg1_hi); lia))
    as [b ro]. rewrite (mem_inv_ro_read segs m' _ _ new ro), <- (mem_inv_ro_read segs m _ _ old ro).
  exact (read i inside).
Qed.

Lemma shadow_window {rc : runConstT} p lo sp a :
  amem_rng p 248 -> ATOP <= lo -> lo <= sp - 80 -> AddrAUS.img_lo <= a < AddrAUS.seg1_lo ->
  disjoint_from [(sp-80,sp);(p+120,p+124)] (shadow_of a) 1 /\
  disjoint_from [(p+128,p+136)] (shadow_of a) 1 /\
  disjoint_from [(lo,sp-80)] (shadow_of a) 1.
Proof.
  intros memp floor room addr. pose proof (@ATOP_lo rc) as top.
  unfold amem_rng, HIGHMEM_LO, SHB in memp. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
  cbn [disjoint_from]. change (2^3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Lemma shadow_keep W (m m' : mem) a :
  munch W m m' -> disjoint_from W (shadow_of a) 1 -> 0 <= shadow_of a < 2^64 ->
  m' (wa (shadow_of a)) = m (wa (shadow_of a)).
Proof.
  intros keep apart bound. apply keep. rewrite wa_unsigned by lia.
  exact (disjoint_outside W (shadow_of a) 1 (shadow_of a) apart ltac:(lia)).
Qed.

Lemma message_length {rc : runConstT} RNG old m a (str : list byte) q :
  mem_inv segs old -> mem_inv segs m ->
  bytes_at segs old a (str ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) str ->
  AddrAUS.img_lo <= a -> a + Z.of_nat (length str) + 8 <= AddrAUS.seg1_lo ->
  shz segs m a (Z.of_nat (length str) + 1) -> GlobShzA.glob_shz_tabA m ->
  RtCellsA.rt_cellsA m -> CalleeI6a.rt_real_slots m ->
  HIGHMEM_LO <= q - Callee6a.AM_STK -> q <= 2^47 -> StackA.stk_shz0 segs m q Callee6a.AM_STK ->
  MemRel.mapped m (q - Callee6a.AM_STK) Callee6a.AM_STK ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
  rng RNG (q - Callee6a.AM_STK) Callee6a.AM_STK ->
  exists slack, A_strlenA.strlen_okA RNG m q a str slack.
Proof.
  intros old_inv inv bytes nonul low high shadow globals rt slots room q47 zero mapped image image_shadow stack.
  destruct (RoBytes6a.bytes_at_img m 7 (a + Z.of_nat (length str) + 1) inv ltac:(lia) ltac:(lia)) as (slack & extra & count).
  exists slack. eapply GzErrorMsgRouteKit2SAU.gemr_strlen_okA.
  - apply (readonly_bytes old m _ _ old_inv inv low); [rewrite length_app; cbn; lia|exact bytes].
  - exact nonul.
  - exact extra.
  - rewrite count. pose proof (Z.mod_pos_bound (- (a + Z.of_nat (length str) + 1)) 8 ltac:(lia)). lia.
  - lia.
  - rewrite count. cbn. lia.
  - exact shadow.
  - apply (GzErrMsgRo2A.gem_ro_asan_winA m _ _ globals); lia.
  - exact rt.
  - exact slots.
  - exact inv.
  - exact room.
  - exact q47.
  - exact zero.
  - exact mapped.
  - left. rewrite count. cbn. unfold HIGHMEM_LO in room. lia.
  - exact image.
  - exact stack.
  - eapply ExecF.rng_sub; [exact image|exact low|]. rewrite count. cbn. lia.
  - apply (GzErrMsgH3A.gem_win_shad_rngA RNG _ _ image_shadow); lia.
Qed.
