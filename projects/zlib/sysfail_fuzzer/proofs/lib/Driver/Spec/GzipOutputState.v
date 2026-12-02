(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Mem Step Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzWriteRun GzCompModelL GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
Import ListNotations.
Local Open Scope Z_scope.

Inductive branch := Call | Drained | Send.
Definition need (ao flush ret : Z) := (ao =? 0) || (negb (flush =? 0) && (negb (flush =? 4) || (ret =? 1))).
Definition choose (ao flush ret next q : Z) :=
  if need ao flush ret then if next <? q then Send else Drained else Call.

Lemma skip ao flush ret : ao <> 0 -> (flush = 0 \/ (flush = 4 /\ ret <> 1)) -> need ao flush ret = false.
Proof.
  intros nz [->|[-> not_end]]; unfold need; rewrite (proj2 (Z.eqb_neq _ _) nz); cbn; auto.
  now rewrite (proj2 (Z.eqb_neq _ _) not_end).
Qed.
Lemma pending ao flush ret : (ao = 0 \/ (flush <> 0 /\ (flush <> 4 \/ ret = 1))) -> need ao flush ret = true.
Proof.
  intros [->|[nz [nf | ->]]]; unfold need; try reflexivity;
    rewrite (proj2 (Z.eqb_neq _ _) nz); try rewrite (proj2 (Z.eqb_neq _ _) nf);
    destruct (ao =? 0), (flush =? 4); reflexivity.
Qed.

Inductive update := Wrote (next : Z) | Reuse.
Definition result op g := match op with
| Wrote n => gz_set_next n (gz_set_again 0 g)
| Reuse => gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g) g))
end.
Definition valid op g q := match op with Wrote n => gz_next g <= n <= q | Reuse => True end.
Definition touched p a := p+8 <= a < p+16 \/ p+76 <= a < p+80 \/ p+160 <= a < p+172.

Lemma ranges op g : gz_ranges g -> gz_ranges (result op g).
Proof. destruct op; [apply GzCompModelL.ranges_wout|apply GzCompModelL.ranges_bufr]. Qed.

Lemma same_blocks op g : GzStateRebuildP.gz_same_blocks g (result op g).
Proof. destruct op; repeat split; try reflexivity; left; reflexivity. Qed.

Lemma invariant op g q : gz_next_out g = GpBuf q -> valid op g q ->
  (GzWriteRun.gz_wokwc g -> GzWriteRun.gz_wokwc (result op g)) /\
  (GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw (result op g)).
Proof.
  intros cursor allowed. split;
    intros ((mode & bound & size & direct & skip & again & reset & finish & zero & live) & extra);
    split; [|destruct op; exact extra| |destruct op; exact extra].
  all: destruct op as [n|]; cbn [valid] in allowed.
  all: split; [exact mode|]; split; [exact bound|]; split; [exact size|]; split; [exact direct|]; split; [exact skip|];
    split; [first [left; reflexivity|exact again]|]; split; [exact reset|]; split; [exact finish|]; split; [exact zero|].
  all: intros nonempty; destruct (live nonempty) as (sz & input & pending & plain & compressed);
    split; [exact sz|]; split; [exact input|]; split; [exact pending|]; split; [exact plain|]; intros comp.
  all: destruct (compressed comp) as (b & bytes & z & ds & high & buf & len & values & stream & head & w & lit & hdr &
                                       end_at & start & avail & max & capacity);
    rewrite cursor in end_at; injection end_at as <-.
  all: first [exists b,bytes,z,ds,q; split; [exact buf|]; split; [exact len|]; split; [exact values|]; split; [exact stream|];
        split; [exact head|]; split; [exact w|]; split; [exact lit|]; split; [exact hdr|]; split; [exact cursor|];
        change (0 <= n /\ n <= q /\ q <= gz_size g /\ gz_avail_out g = gz_size g-q); lia|
      exists b,bytes,z,ds,0; split; [exact buf|]; split; [exact len|]; split; [exact values|]; split; [exact stream|];
        split; [exact head|]; split; [exact w|]; split; [exact lit|]; split; [exact hdr|]; split; [reflexivity|];
        change (0 <= 0 /\ 0 <= 0 /\ 0 <= gz_size g /\ gz_size g = gz_size g-0); lia].
Qed.

Lemma window g q z ds : gz_mode g = GZ_WRITE -> gz_strm g = GzDef z ds -> gz_next_out g = GpBuf q ->
  gz_out_live g = (gz_next g,q).
Proof. intros mode stream cursor; unfold gz_out_live; now rewrite mode,stream,cursor. Qed.

Lemma output_window op g q z ds : gz_mode g = GZ_WRITE -> gz_strm g = GzDef z ds -> gz_next_out g = GpBuf q ->
  gz_out_live (result op g) = match op with Wrote n => (n,q) | Reuse => (0,0) end.
Proof.
  intros mode stream cursor. destruct op.
  - exact (window (result (Wrote next) g) q z ds mode stream cursor).
  - exact (window (result Reuse g) 0 z ds mode stream eq_refl).
Qed.

Lemma slice segs m p cs i n : rw_cells segs m p cs ->
  rw_cells segs m (p+Z.of_nat (cells_size (firstn i cs))) (firstn n (skipn i cs)).
Proof.
  intros rep. rewrite <-(firstn_skipn i cs) in rep. apply Startup_kit.rw_cells_app in rep as [_ tail].
  rewrite <-(firstn_skipn n (skipn i cs)) in tail.
  now apply Startup_kit.rw_cells_app in tail as [saved _].
Qed.

Lemma cells segs m m' p op g q z ds pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  let layout := fun h => GzStateP.gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 in
  let g' := result op g in
  gz_mode g = GZ_WRITE -> gz_direct g = 0 -> gz_size g <> 0 -> gz_strm g = GzDef z ds -> gz_next_out g = GpBuf q ->
  rw_cells segs m p (layout g) -> wmono segs m m' ->
  (forall a, p <= a < p+248 -> ~ touched p a -> m' (wa a) = m (wa a)) ->
  rw_cells segs m' (p+8) [GzStateP.c8 (oa+gz_next g')] -> rw_cells segs m' (p+76) [GzStateP.c4 (gz_again g')] ->
  rw_cells segs m' (p+160) [GzStateP.c8 (GzStateP.gz_ptr_val oa (gz_next_out g'))] ->
  rw_cells segs m' (p+168) [GzStateP.c4 (gz_avail_out g')] -> rw_cells segs m' p (layout g').
Proof.
  intros layout g' mode direct size stream cursor rep mono kept f8 f76 f160 f168.
  set (src := layout g).
  set (head := firstn 2 src). set (middle := firstn 11 (skipn 3 src)).
  set (body := firstn 14 (skipn 15 src)). set (tail := firstn 1 (skipn 31 src)).
  assert (form : layout g' = head ++ [GzStateP.c8 (oa+gz_next g')] ++ middle ++ [GzStateP.c4 (gz_again g')] ++ body ++
      [GzStateP.c8 (GzStateP.gz_ptr_val oa (gz_next_out g'))] ++ [GzStateP.c4 (gz_avail_out g')] ++ tail).
  { assert (live_next : GzStateP.gz_next_live g' = true).
    { destruct op; change (GzStateP.gz_next_live g = true); unfold GzStateP.gz_next_live,GzStateP.gz_rd,GzStateP.gz_bufs;
        rewrite mode,direct,(proj2 (Z.eqb_neq _ _) size); reflexivity. }
    assert (has_def : GzStateP.gz_has_def g' = true).
    { destruct op; change (GzStateP.gz_has_def g = true); unfold GzStateP.gz_has_def; now rewrite stream. }
    unfold head,middle,body,tail,src,layout,GzStateP.gz_cells. rewrite live_next,has_def. destruct op; reflexivity. }
  assert (keep : forall i n off len, Z.of_nat (cells_size (firstn i src)) = off ->
    Z.of_nat (cells_size (firstn n (skipn i src))) = len ->
    (forall a, p+off <= a < p+off+len -> p <= a < p+248 /\ ~ touched p a) ->
    rw_cells segs m' (p+off) (firstn n (skipn i src))).
  { intros i n off len pos width apart. pose proof (slice segs m p src i n rep) as field. rewrite pos in field.
    apply (GzStateP.rw_cells_agree segs m m' _ _ field mono). rewrite width.
    intros a within. exact (kept a (proj1 (apart a within)) (proj2 (apart a within))). }
  Ltac oldpart keep i n off len :=
    let h := fresh in assert (h := keep i n off len eq_refl eq_refl ltac:(unfold touched; intros; lia)); exact h.
  rewrite form. repeat rewrite Startup_kit.rw_cells_app.
  change (rw_cells segs m' p head /\ rw_cells segs m' (p+8) [GzStateP.c8 (oa+gz_next g')] /\ rw_cells segs m' (p+8+8) middle /\
          rw_cells segs m' (p+8+8+60) [GzStateP.c4 (gz_again g')] /\ rw_cells segs m' (p+8+8+60+4) body /\
          rw_cells segs m' (p+8+8+60+4+80) [GzStateP.c8 (GzStateP.gz_ptr_val oa (gz_next_out g'))] /\ rw_cells segs m' (p+8+8+60+4+80+8) [GzStateP.c4 (gz_avail_out g')] /\
          rw_cells segs m' (p+8+8+60+4+80+8+4) tail).
  replace p with (p+0) at 1 by ring.
  repeat match goal with |- _ /\ _ => split end.
  all: match goal with |- rw_cells _ _ ?addr _ => ring_simplify addr end.
  all: first [exact f8|exact f76|exact f160|exact f168|oldpart keep 3%nat 11%nat 16 60|
    oldpart keep 15%nat 14%nat 80 80|oldpart keep 31%nat 1%nat 172 76|replace p with (p+0) at 1 by ring; oldpart keep 0%nat 2%nat 0 8].
Qed.
