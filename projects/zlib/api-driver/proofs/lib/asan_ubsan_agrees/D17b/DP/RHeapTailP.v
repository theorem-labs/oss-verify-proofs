(*         (Part D,           ;             's 10-28               on the strlen slack): the PLAIN twin of                  A live
   heap block's bytes read up to the next 8-byte boundary after its end, whatever their values. The block is a slot of a mallocng
   group; the group's region is page-aligned and writable in full (RMallocRep.rmrep_shadow), and it lies outside the image, so
   each of its bytes is a byte of the memory map. [RHEAP_tail_rd] is the ruled statement; [RHEAP_rd_upto8] reads from any point
   of the block. The proofs are RHeapTailU's over DPImg / AddrP. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import F_malloc_free MallocHINV MallocFacts_A Malloc_iface InitMem F_malloc_top Malloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocRep RMallocTree RMallocKit_B RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require MallocFacts_inv2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** a writable byte outside the image is a byte of the memory map, so it reads *)
Lemma heap_byte_rd : forall (m : word -> option byte) x, 0 <= x < 2^64 -> (x < AddrP.img_lo \/ AddrP.img_hi <= x) ->
  wview psegs m (wa x) <> None -> mrd psegs m (wa x) <> None.
Proof.
  intros m x RX HX W. unfold mrd. destruct (m (wa x)) as [b|] eqn:E; [discriminate|].
  exfalso. apply W. unfold wview. rewrite E. rewrite (wa_unsigned x) by lia.
  rewrite p_find_segment_1 by lia.
  destruct (Z.leb_spec0 AddrP.img_lo x); destruct (Z.leb_spec0 (x + 1) AddrP.seg1_lo);
  destruct (Z.leb_spec0 AddrP.seg1_lo x); destruct (Z.leb_spec0 (x + 1) AddrP.seg2_lo);
  destruct (Z.leb_spec0 AddrP.seg2_lo x); destruct (Z.leb_spec0 (x + 1) AddrP.seg3_lo);
  destruct (Z.leb_spec0 AddrP.seg3_lo x); destruct (Z.leb_spec0 (x + 1) AddrP.img_hi);
    cbn [andb]; first [lia| reflexivity].
Qed.

(** [n] writable bytes outside the image read as some [n] bytes *)
Lemma wr_bytes_rd : forall (m : word -> option byte) a n, 0 <= n -> wr_at psegs m a n ->
  (forall i, 0 <= i < n -> a + i < AddrP.img_lo \/ AddrP.img_hi <= a + i) ->
  exists bs, bytes_at psegs m a bs /\ Z.of_nat (length bs) = n.
Proof.
  intros m a n N0 (A0 & AN & W) OUT.
  set (f := fun i : nat => match mrd psegs m (wa (a + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end).
  exists (map f (seq 0 (Z.to_nat n))).
  assert (L : length (map f (seq 0 (Z.to_nat n))) = Z.to_nat n) by (rewrite length_map, length_seq; reflexivity).
  split; [| rewrite L; lia].
  split; [exact A0|]. split; [rewrite L; lia|].
  intros i Hi. rewrite L in Hi. rewrite nth_error_map, nth_error_seq.
  replace ((i <? Z.to_nat n)%nat) with true by (symmetry; apply Nat.ltb_lt; exact Hi). cbn [option_map]. rewrite Nat.add_0_l.
  unfold f. pose proof (heap_byte_rd m (a + Z.of_nat i) ltac:(lia) (OUT (Z.of_nat i) ltac:(lia)) (W (Z.of_nat i) ltac:(lia))) as RD.
  destruct (mrd psegs m (wa (a + Z.of_nat i))); [reflexivity| contradiction].
Qed.

Lemma round_up_pg_mod8 : forall x, round_up_pg x mod 8 = 0.
Proof.
  intros x. unfold round_up_pg, PGSZ. change (4096 - 1) with (Z.ones 12). rewrite Z.land_ones by lia. change (2 ^ 12) with 4096.
  Z.div_mod_to_equations. lia.
Qed.

Section HeapTailP.
  Context {rc : runConstT}.

(** from any point of a live block, the bytes up to the next 8-byte boundary after its end read, below ATOP *)
Lemma RHEAP_rd_upto8 : forall s L m b x, RHEAP s L m -> In b L -> blk_addr b <= x <= blk_addr b + blk_size b ->
  exists bs, bytes_at psegs m x bs
    /\ x + Z.of_nat (length bs) = blk_addr b + blk_size b + (- (blk_addr b + blk_size b)) mod 8
    /\ x + Z.of_nat (length bs) <= ATOP.
Proof.
  intros s L m b x (st & LB0 & HP & _ & MR & [_ AR]) HIN Hx. pose proof (MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
  assert (IN0 : In b LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP| exact HIN]).
  destruct (rblock_inside st LB0 m b MF MR IN0) as (r & g & idx & Hr & Hk & SL & LOB & HIB & BZ & R4 & RC & RI1).
  pose proof MR as (WF & _ & _ & _ & _ & SH). destruct (SH _ _ Hr Hk) as (WR & _).
  pose proof WF as (_ & WRg & _). destruct (WRg _ _ Hr) as (RB0 & RAL & _ & RC' & RF).
  pose proof (round_up_pg_mod8 (r_len r)) as RU8.
  set (E := blk_addr b + blk_size b) in *.
  set (R := r_base r + round_up_pg (r_len r)) in *.
  assert (R8 : R mod 8 = 0) by (unfold R; clear - RAL RU8; Z.div_mod_to_equations; lia).
  assert (EK : E + (- E) mod 8 <= R) by (clear - HIB R8; Z.div_mod_to_equations; lia).
  assert (E8 : 0 <= (- E) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  set (k := E + (- E) mod 8 - x).
  destruct (wr_bytes_rd m x k ltac:(unfold k; lia)) as (bs & BY & LEN).
  - destruct WR as (W0 & WN & W). split; [lia|]. split; [unfold k; lia|].
    intros i Hi. replace (x + i) with (r_base r + (x - r_base r + i)) by lia. apply W. unfold k in Hi. lia.
  - intros i Hi. unfold k in Hi. lia.
  - exists bs. split; [exact BY|]. unfold k in LEN. split; lia.
Qed.

(** THE RULED STATEMENT: a live block's tail up to the next 8-byte boundary reads *)
Lemma RHEAP_tail_rd : forall s L m b, RHEAP s L m -> In b L ->
  exists bs, bytes_at psegs m (blk_addr b + blk_size b) bs /\ length bs = Z.to_nat ((- (blk_addr b + blk_size b)) mod 8).
Proof.
  intros s L m b HP HIN.
  pose proof (RHEAP_block_range_proof _ _ _ _ HP HIN) as RG. unfold rblock_range in RG.
  destruct (RHEAP_rd_upto8 s L m b (blk_addr b + blk_size b) HP HIN ltac:(lia)) as (bs & BY & LEN & _).
  exists bs. split; [exact BY| lia].
Qed.
End HeapTailP.
