(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                 (ASan text md5                                 ): its Require lines and qualified names point at Both/, and the numbers of its rules are re-ported (            has every changed line,              every number in the image's range). Comments below are the ASan text's and may name ASan numbers. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_UwA.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 case R (g-residue,           ): updatewindow with the window already set, over the relation:
   uw_allA runs pc-inflate's A_updwinStmt contracts auwA_enterW and auwA_from_win (and mmap-port's __asan_memcpy
   contract under the latter) from LMEMA and gives LMEMA for the model's window update (J6U/UpdWin6.uwc) at the return.
   This part: the memory helpers (writable / stack ranges from LMEMA's mapping, munch as agree_out). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
Import ListNotations.
Local Open Scope Z_scope.

Lemma wr_of_mapped : forall (M : word -> option byte) a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= a -> a + n <= 2 ^ 64 -> 0 <= n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped M a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M a n.
Proof.
  intros M a n Ha Hn Hn0 Hm. split; [lia|]. split; [lia|]. intros i Hi.
  assert (U : bv_unsigned (wa (a + i)) = a + i) by (change (wa (a + i)) with (zw (a + i)); apply u_zw_small; lia).
  rewrite ref_wview_overlay by (rewrite U; lia). apply Hm. rewrite U. lia.
Qed.

Lemma stk_of_mapped : forall (M : word -> option byte) lo hi, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> hi <= 2 ^ 64 -> lo <= hi ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped M lo (hi - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M lo hi.
Proof.
  intros M lo hi Hl Hh Hlh Hm. split; [lia|]. split; [lia|]. intros a Ha.
  assert (U : bv_unsigned (wa a) = a) by (change (wa a) with (zw a); apply u_zw_small; lia).
  assert (D : M (wa a) <> None) by (apply Hm; rewrite U; lia).
  split; [rewrite ref_wview_overlay by (rewrite U; lia); exact D|].
  rewrite ref_mrd_overlay by (rewrite U; lia). destruct (M (wa a)) as [b|] eqn:E; [exists b; reflexivity | contradiction].
Qed.

Lemma outside_decA : forall W x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x \/ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [H|H]; destruct (Z_le_gt_dec lo x); destruct (Z_lt_ge_dec x hi);
    first [left; split; [lia | exact H] | right; intros (A & B); first [lia | exact (H B)]].
Qed.

Lemma agree_of_munch : forall W F (m m' : word -> option byte), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' ->
  (forall x, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m m'.
Proof.
  intros W F m m' Hm HF x Hx. destruct (outside_decA W (bv_unsigned x)) as [Ho|Hn]; [exact (Hm x Ho)|].
  exfalso. exact (Hx (HF _ Hn)).
Qed.
