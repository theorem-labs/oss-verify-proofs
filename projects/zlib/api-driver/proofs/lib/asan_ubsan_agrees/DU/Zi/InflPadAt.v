(** * DU/Zi/InflPadAt: PRIME_UNDERFLOW's one premise (      , Part D, PAD_OBLIV /       ,           ;             
                 ). The 4 bytes below inp are some pd: 4 bytes in memory, which the call layer reads as its record's pad,
    with InflatePadOk.pad_ok (they are zero, or inflate_fast cannot run in this call, so their values do not matter:
    pc-inflate's pad_obliv_ok). One definition over any segment list, for the U and P statements alike; the model file
    InflatePadOk stays free of the memory library. NEW. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem.   (* bytes_at *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflatePadOk.
Import ListNotations.
Open Scope Z_scope.

Definition pad_at (segs : list Segment) (m : word -> option byte) (inp : Z) (inb : list Z) (out_cap : Z) : Prop :=
  exists pd, InflatePadOk.pad_bytes pd /\ bytes_at segs m (inp - 4) (to_bytes pd) /\ InflatePadOk.pad_ok pd inb out_cap.

(** the zero bytes (dsl: sc_in's arena header; the fa callers) *)
Lemma pad_at_zero : forall segs m inp inb out_cap,
  bytes_at segs m (inp - 4) (to_bytes [0; 0; 0; 0]) -> pad_at segs m inp inb out_cap.
Proof.
  intros segs m inp inb out_cap H. exists [0; 0; 0; 0].
  split; [exact InflatePadOk.pad_bytes_zero|]. split; [exact H| left; reflexivity].
Qed.

(** a call k bytes into a buffer [l] that has 4 zero bytes below it (uncompress2's source over sc_in's arena header):
    the 4 bytes below are a slice of [0;0;0;0] ++ l, the zeros at k = 0, else the short case must hold *)
Lemma pad_at_slice : forall segs m a (l inb : list Z) k out_cap,
  bytes_at segs m (a - 4) (to_bytes [0; 0; 0; 0]) -> bytes_at segs m a (to_bytes l) -> Forall (fun b => 0 <= b < 256) l ->
  0 <= k <= ZIface.zlength l -> (k = 0 \/ ZIface.zlength inb < 6 \/ out_cap < 258) ->
  pad_at segs m (a + k) inb out_cap.
Proof.
  intros segs m a l inb k out_cap PAD INB LB Hk C. unfold ZIface.zlength in Hk.
  assert (BL : bytes_at segs m (a - 4) (to_bytes ([0; 0; 0; 0] ++ l))).
  { unfold to_bytes. rewrite map_app. apply (proj2 (bytes_at_app segs m (a - 4) _ _)). split; [exact PAD|].
    cbn [length map]. replace (a - 4 + Z.of_nat 4) with a by lia. exact INB. }
  set (L := [0; 0; 0; 0] ++ l) in *.
  assert (LL : length L = (4 + length l)%nat) by reflexivity.
  assert (LF : Forall (fun b => 0 <= b < 256) L).
  { apply Forall_app. split; [repeat constructor; lia | exact LB]. }
  assert (LBy : forall j, 0 <= nth j L 0 < 256).
  { intros j. destruct (Nat.lt_ge_cases j (length L)) as [Hj|Hj].
    - exact (proj1 (Forall_forall _ L) LF _ (nth_In L 0 Hj)).
    - rewrite nth_overflow by exact Hj. lia. }
  set (kk := Z.to_nat k).
  exists (firstn 4 (skipn kk L)).
  split; [split|].
  - rewrite length_firstn, length_skipn, LL. lia.
  - intros i Hi. rewrite nth_firstn. destruct (Z.to_nat i <? 4)%nat; [rewrite nth_skipn; apply LBy | lia].
  - split.
    + unfold to_bytes in BL. rewrite <- (firstn_skipn kk L), map_app in BL.
      apply (proj1 (bytes_at_app segs m (a - 4) _ _)) in BL. destruct BL as [_ BL].
      rewrite length_map, length_firstn in BL.
      rewrite <- (firstn_skipn 4 (skipn kk L)), map_app in BL.
      apply (proj1 (bytes_at_app segs m _ _ _)) in BL. destruct BL as [BL _].
      replace (a + k - 4) with (a - 4 + Z.of_nat (Nat.min kk (length L))) by (rewrite LL; subst kk; lia).
      exact BL.
    + destruct C as [K0|C]; [left | right; exact C]. subst kk. rewrite K0. reflexivity.
Qed.
