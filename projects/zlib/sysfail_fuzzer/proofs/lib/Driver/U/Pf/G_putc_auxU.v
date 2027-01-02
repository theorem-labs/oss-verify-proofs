(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_in_appendU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.
Local Notation wz z := (Z_to_bv 64 z).

Lemma Forall_firstn_Z : forall (P : Z -> Prop) n l, Forall P l -> Forall P (firstn n l).
Proof. intros P n l. revert n. induction l as [|x l IH]; intros [|n] H; cbn; auto. inversion H; subst. constructor; auto. Qed.

Lemma Forall_skipn_Z : forall (P : Z -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof. intros P n l. revert n. induction l as [|x l IH]; intros [|n] H; cbn; auto. inversion H; subst. auto. Qed.

Lemma byte_list_splice : forall s off bs, GzWrite_m.byte_list s -> GzWrite_m.byte_list bs ->
  GzWrite_m.byte_list (GzWrite_m.splice s off bs).
Proof.
  intros s off bs Hs Hb. unfold GzWrite_m.byte_list, GzWrite_m.splice, GzWrite_m.zfirst, GzWrite_m.zskip in *.
  apply Forall_app. split; [apply Forall_firstn_Z; exact Hs |]. apply Forall_app. split; [exact Hb |].
  apply Forall_skipn_Z; exact Hs.
Qed.

Lemma wokw_append : forall g c (ni : gzptr) have q,
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> 0 <= c < 256 ->
  ni = GpBuf q -> 0 <= q -> have = q + gz_avail_in g -> 0 <= gz_avail_in g -> have < gz_size g ->
  GzWriteRun.gz_wokw (gz_set_pos (SysState.s64 (gz_pos g + 1)) (gz_set_avail_in (gz_avail_in g + 1)
    (gz_set_in (GzWrite_m.buf_set (gz_in g) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_in g)) have [c]))
       (gz_set_next_in ni g)))).
Proof.
  intros g c ni have q (HW & HX) SZ CR NQ Q0 EH AV HL.
  split; [| exact HX].
  destruct HW as (M & W1 & W2 & DR & SK & AG & RS & FN & S0 & SN).
  destruct (SN SZ) as (SW & (b & bs & IN & LEN & BL) & NIA & D1 & D0).
  refine (conj M (conj W1 (conj W2 (conj DR (conj SK (conj AG (conj RS (conj FN (conj _ _))))))))).
  - intros E. exfalso. exact (SZ E).
  - intros _. refine (conj SW (conj _ (conj _ (conj D1 D0)))).
    + exists b, (GzWrite_m.splice bs have [c]).
      split; [cbn [gz_in gz_set_pos gz_set_avail_in gz_set_in gz_set_next_in]; rewrite IN; reflexivity |].
      unfold GzWrite_m.zlen in LEN.
      split.
      * unfold GzWrite_m.zlen. rewrite G_in_appendU.splice_length; [exact LEN | lia |].
        unfold GzWrite_m.zlen. cbn [length]. lia.
      * apply byte_list_splice; [exact BL | constructor; [exact CR | constructor]].
    + right. exists q. cbn [gz_next_in gz_avail_in gz_set_pos gz_set_avail_in gz_set_in gz_set_next_in].
      split; [exact NQ |]. split; [exact Q0 |]. split; [lia |].
      cbn [gz_size gz_want gz_set_pos gz_set_avail_in gz_set_in gz_set_next_in]. lia.
Qed.

Lemma cb_val : forall c cb, 0 <= c < 2^64 -> le1 (wz c) = [cb] -> cb = Z_to_bv 8 c.
Proof.
  intros c cb R E. unfold le1 in E. rewrite unsigned_lit in E by lia. cbn in E. injection E as <-. reflexivity.
Qed.

Lemma in_byte_cell : forall gz_defrep gz_infrep (m : mem) L p g b s k,
  gzrep psegsUS gz_defrep gz_infrep m L p g -> gz_size g <> 0 -> gz_in g = Some (b, s) -> L b = Some k ->
  snd (gz_in_live g) < Z.of_nat (length s) ->
  exists w0, rw_cells psegsUS m (blk_addr k + snd (gz_in_live g)) [C1 w0].
Proof.
  intros gz_defrep gz_infrep m L p g b s k Hrep SZ IN Lk HL.
  destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni0 & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
  destruct Hrest as (_ & _ & _ & Hbuf & _).
  assert (BT : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; exact SZ).
  destruct (Hbuf BT) as (Hin & _). rewrite IN in Hin.
  destruct Hin as ((k0 & Lk0 & Ak0 & Sk0) & (Hlo & Hlh) & Hh & j1 & j2 & Hic).
  rewrite Lk in Lk0. injection Lk0 as <-.
  set (lo := fst (gz_in_live g)) in *. set (hi := snd (gz_in_live g)) in *.
  pose proof Hic as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Hj1 & HSL & Hj2 & _).
  change [CB (Z.to_nat lo) j1; CB (Z.to_nat (hi - lo)) (zbytes (gz_slice s lo hi)); CB (length s - Z.to_nat hi) j2]
    with ([CB (Z.to_nat lo) j1; CB (Z.to_nat (hi - lo)) (zbytes (gz_slice s lo hi))] ++ [CB (length s - Z.to_nat hi) j2])
    in Hic.
  apply Malloc_ifaceP.rw_cells_app in Hic. destruct Hic as (_ & HB).
  cbn [cells_size csize] in HB.
  destruct j2 as [| w0 j2']; [cbn [length] in Hj2; lia |].
  exists w0.
  assert (HB2 : rw_cells psegsUS m (ia + Z.of_nat (Z.to_nat lo + (Z.to_nat (hi - lo) + 0)))
                  ([C1 w0] ++ [CB (length s - Z.to_nat hi - 1) j2'])).
  { apply (InitMem.rw_cells_recast psegsUS m _ _ _ HB).
    - cbn [cells_wf cell_wf app]. cbn [length] in Hj2. repeat split; try lia.
    - cbn [cells_bytes cbytes app]. reflexivity.
    - cbn [cells_size csize app]. cbn [length] in Hj2. lia. }
  apply Malloc_ifaceP.rw_cells_app in HB2. destruct HB2 as (H1 & _).
  rewrite Ak0. replace (ia + hi) with (ia + Z.of_nat (Z.to_nat lo + (Z.to_nat (hi - lo) + 0))) by lia.
  exact H1.
Qed.
