(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzStateP to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Common/DrvAgree.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzRep.
  Variable psegsS : list Segment.                
  

  Variable gz_defrep : mem -> (N -> option block) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.

  Definition c4 (v : Z) : cell := C4 (Z_to_bv 64 v).
  Definition c8 (v : Z) : cell := C8 (Z_to_bv 64 v).
  Definition zbytes (l : list Z) : list byte := map (Z_to_bv 8) l.
   
  Definition blk_is (L : N -> option block) (b : N) (a n : Z) : Prop :=
    exists k, L b = Some k /\ blk_addr k = a /\ n <= blk_size k.

   
  Definition gz_rd (g : gzst) : bool := gz_mode g =? GZ_READ.
  Definition gz_bufs (g : gzst) : bool := negb (gz_size g =? 0).
  Definition gz_next_live (g : gzst) : bool := if gz_rd g then 0 <? gz_have g else gz_bufs g && (gz_direct g =? 0).
  Definition gz_has_def (g : gzst) : bool := match gz_strm g with GzDef _ _ => true | _ => false end.
  Definition pick (d : bool) (v raw : Z) : Z := if d then v else raw.
   
  Definition gz_ptr_val (base : Z) (v : gzptr) : Z := match v with GpBuf q => base + q | GpAt a => a end.

   
  Definition msg_ok (m : mem) (L : N -> option block) (g : gzst) (ma : Z) : Prop :=
    match gz_msg g with
    | GzNoMsg => ma = 0
    | GzMsg b s => gz_err g <> Z_MEM_ERROR
                   /\ blk_is L b ma (Z.of_nat (length s) + 1) /\ rw_cells psegsS m ma [CB (length s + 1) (zbytes (s ++ [0]))]
    end.
   
  Definition buf_ok (m : mem) (L : N -> option block) (o : option (N * list Z)) (a lo hi : Z) : Prop :=
    match o with
    | None => True
    | Some (b, s) =>
        blk_is L b a (Z.of_nat (length s)) /\ 0 <= lo <= hi /\ hi <= Z.of_nat (length s)
        /\ exists j1 j2, rw_cells psegsS m a [CB (Z.to_nat lo) j1; CB (Z.to_nat (hi - lo)) (zbytes (gz_slice s lo hi));
                                              CB (length s - Z.to_nat hi) j2]
    end.

   
  Definition gz_owned (g : gzst) : list N := tl (gz_blks g).
  Definition gz_apart (L : N -> option block) (g : gzst) (p : Z) : Prop :=
    forall b k, In b (gz_owned g) -> L b = Some k -> blk_addr k + blk_size k <= p \/ p + 248 <= blk_addr k.

   
  Definition gz_cells (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
      : list cell :=
    [c4 (gz_have g); CB 4 pad1                                          
     ; c8 (if gz_next_live g then oa + gz_next g else nx); c8 (gz_pos g)   
     ; c4 (gz_mode g); c4 (gz_fd g); c8 pa; c4 (gz_size g); c4 (gz_want g)    
     ; c8 ia; c8 oa; c4 (gz_direct g)                                    
     ; c4 (pick (gz_rd g) (gz_junk g) jk); c4 (pick (gz_rd g) (gz_how g) hw); c4 (gz_again g)    
     ; c8 (pick (gz_rd g) (gz_start g) st); c4 (pick (gz_rd g) (gz_eof g) ef); c4 (gz_past g)    
     ; c4 (gz_level g); c4 (gz_strategy g)                               
     ; c4 (pick (negb (gz_rd g)) (gz_reset g) rs); c4 (pick (negb (gz_rd g)) (gz_finish g) fn)    
     ; c8 (gz_skip g); c4 (gz_err g); CB 4 pad2; c8 ma                   
     ; c8 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)); c4 (gz_avail_in g)   
     ; CB 12 zr1                                                         
     ; c8 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no)   
     ; c4 (pick (gz_has_def g) (gz_avail_out g) ao); CB 76 zr2].         

   
  Definition gz_strm_ok (m : mem) (L : N -> option block) (p : Z) (g : gzst) : Prop :=
    match gz_strm g with
    | GzNoStrm => True
    | GzDef z ds => gz_defrep m L (p + 136) z ds /\ ZdRdiBlkDefU.dsk_blk ds
    | GzInf z st => gz_infrep m L (p + 136) z st
    end.
   
  Definition gzrest (m : mem) (L : N -> option block) (p : Z) (g : gzst) (pa ma ia oa : Z) : Prop :=
    blk_is L (gz_path_blk g) pa (Z.of_nat (length (gz_path g)) + 1)
    /\ rw_cells psegsS m pa [CB (length (gz_path g) + 1) (zbytes (gz_path g ++ [0]))]
    /\ msg_ok m L g ma
    /\ (gz_bufs g = true -> buf_ok m L (gz_in g) ia (fst (gz_in_live g)) (snd (gz_in_live g))
                          /\ buf_ok m L (gz_out g) oa (fst (gz_out_live g)) (snd (gz_out_live g)))
    /\ gz_strm_ok m L p g.

   
  Definition gzrep (m : mem) (L : N -> option block) (p : Z) (g : gzst) : Prop :=
    exists (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
      blk_is L (gz_self g) p 248
      /\ rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
      /\ gz_ranges g
      /\ gzrest m L p g pa ma ia oa
      /\ (gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
      /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)
      /\ gz_apart L g p.

  

  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  Definition gz_handle_inv (m : mem) (L : N -> option block) (p : Z) (g : gzst) : Prop :=
    gzrep m L p g
    /\ (gz_mode g = GZ_READ -> gz_rhinv m L p g)
    /\ (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ gz_whinv m L p g).

   
  Definition gzfp (L : N -> option block) (p : Z) (g : gzst) (a : Z) : Prop :=
    (p <= a < p + 248)
    \/ (exists b k, In b (gz_blks g) /\ b <> gz_self g /\ L b = Some k /\ blk_addr k <= a < blk_addr k + blk_size k).

  

  Definition gz_in_heap (L : N -> option block) (g : gzst) (LB : list block) : Prop :=
    NoDup (gz_blks g)
    /\ (forall b, In b (gz_blks g) -> exists k, L b = Some k /\ In k LB)
    /\ (forall b1 b2 k1 k2, In b1 (gz_blks g) -> In b2 (gz_blks g) -> L b1 = Some k1 -> L b2 = Some k2 ->
          blk_id k1 = blk_id k2 -> b1 = b2).
   
  Definition gz_msg_lb (L : N -> option block) (g : gzst) (LB LB' : list block) : Prop :=
    match gz_msg_freed g with
    | Some b => exists k, L b = Some k /\ LB' = lb_remove (blk_id k) LB
    | None => LB' = LB
    end.

  

  Definition gz_wr_apart (L : N -> option block) (blks : list N) (a n : Z) : Prop :=
    forall b k, In b blks -> L b = Some k -> a + n <= blk_addr k \/ blk_addr k + blk_size k <= a.
  

  Definition gz_zs_free (pv a n : Z) : Prop :=
    a + n <= pv \/ pv + 112 <= a \/ (pv <= a /\ a + n <= pv + 16) \/ (pv + 24 <= a /\ a + n <= pv + 40).
  Definition gz_zs_kept (pv a : Z) : Prop := pv + 16 <= a < pv + 24 \/ pv + 40 <= a < pv + 112.
  Definition GZ_DEFREP_FRAME : Prop :=
    forall m L pv z ds a bs, gz_defrep m L pv z ds -> 0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
      gz_zs_free pv a (Z.of_nat (length bs)) -> gz_wr_apart L (gz_def_blks ds) a (Z.of_nat (length bs)) ->
      gz_defrep (write_to_mem m (wa a) bs) L pv z ds.
  Definition GZ_INFREP_FRAME : Prop :=
    forall m L pv z st a bs, gz_infrep m L pv z st -> 0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
      gz_zs_free pv a (Z.of_nat (length bs)) -> gz_wr_apart L (gz_inf_blks st) a (Z.of_nat (length bs)) ->
      gz_infrep (write_to_mem m (wa a) bs) L pv z st.

  

  Definition gz_blks_fp (L : N -> option block) (blks : list N) (a : Z) : Prop :=
    exists b k, In b blks /\ L b = Some k /\ blk_addr k <= a < blk_addr k + blk_size k.
  Definition GZ_DEFREP_HEAP_FRAME : Prop :=
    forall m m' L L' pv z ds, gz_defrep m L pv z ds ->
      (forall b, In b (gz_def_blks ds) -> L' b = L b) -> Frame.wmono psegsS m m' ->
      (forall a, gz_zs_kept pv a \/ gz_blks_fp L (gz_def_blks ds) a -> m' (wa a) = m (wa a)) ->
      gz_defrep m' L' pv z ds.
  Definition GZ_INFREP_HEAP_FRAME : Prop :=
    forall m m' L L' pv z st, gz_infrep m L pv z st ->
      (forall b, In b (gz_inf_blks st) -> L' b = L b) -> Frame.wmono psegsS m m' ->
      (forall a, gz_zs_kept pv a \/ gz_blks_fp L (gz_inf_blks st) a -> m' (wa a) = m (wa a)) ->
      gz_infrep m' L' pv z st.

   
   
   
  Lemma in_owned_path : forall g, In (gz_path_blk g) (gz_owned g).
  Proof. intros g. unfold gz_owned, gz_blks. cbn [tl app]. left. reflexivity. Qed.

  Lemma in_owned_parts : forall g b,
    In b (match gz_in g with Some (b0, _) => [b0] | None => [] end)
    \/ In b (match gz_out g with Some (b0, _) => [b0] | None => [] end)
    \/ In b (match gz_msg g with GzMsg b0 _ => [b0] | GzNoMsg => [] end)
    \/ In b (gz_strm_blks (gz_strm g)) ->
    In b (gz_owned g).
  Proof.
    intros g b H. unfold gz_owned, gz_blks. cbn [tl]. right.
    rewrite !in_app_iff. right. exact H.
  Qed.

  Lemma in_owned_in : forall g b s, gz_in g = Some (b, s) -> In b (gz_owned g).
  Proof. intros g b s E. apply in_owned_parts. left. rewrite E. left. reflexivity. Qed.
  Lemma in_owned_out : forall g b s, gz_out g = Some (b, s) -> In b (gz_owned g).
  Proof. intros g b s E. apply in_owned_parts. right. left. rewrite E. left. reflexivity. Qed.
  Lemma in_owned_msg : forall g b s, gz_msg g = GzMsg b s -> In b (gz_owned g).
  Proof. intros g b s E. apply in_owned_parts. right. right. left. rewrite E. left. reflexivity. Qed.
  Lemma in_owned_strm : forall g b, In b (gz_strm_blks (gz_strm g)) -> In b (gz_owned g).
  Proof. intros g b H. apply in_owned_parts. right. right. right. exact H. Qed.

   
   
   
  Lemma blk_apart_frame : forall m A cs a bs k p,
    rw_cells psegsS m A cs -> blk_addr k = A -> Z.of_nat (cells_size cs) <= blk_size k ->
    blk_addr k + blk_size k <= p \/ p + 248 <= blk_addr k ->
    0 <= a -> p <= a -> a + Z.of_nat (length bs) <= p + 248 -> a + Z.of_nat (length bs) <= 2^64 ->
    rw_cells psegsS (write_to_mem m (wa a) bs) A cs.
  Proof. intros m A cs a bs k p H HA Hs Hap H0 H1 H2 H3. apply rw_cells_frame; [exact H| lia| lia| lia]. Qed.

  Lemma buf_ok_frame : forall m L o ba lo hi p a bs,
    buf_ok m L o ba lo hi ->
    (forall b s k, o = Some (b, s) -> L b = Some k -> blk_addr k + blk_size k <= p \/ p + 248 <= blk_addr k) ->
    0 <= a -> p <= a -> a + Z.of_nat (length bs) <= p + 248 -> a + Z.of_nat (length bs) <= 2^64 ->
    buf_ok (write_to_mem m (wa a) bs) L o ba lo hi.
  Proof.
    intros m L o ba lo hi p a bs H Hap H0 H1 H2 H3. destruct o as [[b s]|]; [|exact I].
    destruct H as ((k & Hk & Ha & Hn) & Hlh & Hh & j1 & j2 & Hc).
    split; [exists k; auto|]. split; [exact Hlh|]. split; [exact Hh|]. exists j1, j2.
    eapply blk_apart_frame; [exact Hc| exact Ha| | exact (Hap b s k eq_refl Hk)| exact H0| exact H1| exact H2| exact H3].
    cbn [cells_size csize]. lia.
  Qed.

  Lemma gzrest_frame : forall m L p g pa ma ia oa a bs,
    GZ_DEFREP_FRAME -> GZ_INFREP_FRAME ->
    gzrest m L p g pa ma ia oa -> gz_apart L g p ->
    0 <= a -> p <= a -> a + Z.of_nat (length bs) <= p + 248 -> gz_zs_free (p + 136) a (Z.of_nat (length bs)) ->
    a + Z.of_nat (length bs) <= 2^64 ->
    gzrest (write_to_mem m (wa a) bs) L p g pa ma ia oa.
  Proof.
    intros m L p g pa ma ia oa a bs FD FI (Hpb & Hpc & Hmsg & Hbuf & Hs) Hap H0 H1 H2 HZ H3.
    split; [exact Hpb|]. split.
    { destruct Hpb as (k & Hk & Ha & Hn).
      eapply blk_apart_frame; [exact Hpc| exact Ha| | exact (Hap _ k (in_owned_path g) Hk)| exact H0| exact H1| lia| exact H3].
      cbn [cells_size csize]. lia. }
    split.
    { unfold msg_ok in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
      destruct Hmsg as (He & (k & Hk & Ha & Hn) & Hc). split; [exact He|]. split; [exists k; auto|].
      eapply blk_apart_frame; [exact Hc| exact Ha| | exact (Hap b k (in_owned_msg g b s Em) Hk)| exact H0| exact H1| lia|
                               exact H3].
      cbn [cells_size csize]. lia. }
    split.
    { intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
      - eapply buf_ok_frame; [exact Hi| | exact H0| exact H1| lia| exact H3].
        intros b s k E Hk. exact (Hap b k (in_owned_in g b s E) Hk).
      - eapply buf_ok_frame; [exact Ho| | exact H0| exact H1| lia| exact H3].
        intros b s k E Hk. exact (Hap b k (in_owned_out g b s E) Hk). }
    { unfold gz_strm_ok in *. destruct (gz_strm g) as [|z ds|z st] eqn:Es; [exact I| |].
      - destruct Hs as [Hd Hk]. split; [|exact Hk].
        apply FD; [exact Hd| exact H0| exact H3| exact HZ|].
        intros b k Hb Hk2. assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
        pose proof (Hap b k (in_owned_strm g b Ho) Hk2). lia.
      - apply FI; [exact Hs| exact H0| exact H3| exact HZ|].
        intros b k Hb Hk2. assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
        pose proof (Hap b k (in_owned_strm g b Ho) Hk2). lia. }
  Qed.

   
   
   
  Lemma rw_cells_agree : forall m m' A cs,
    rw_cells psegsS m A cs -> Frame.wmono psegsS m m' ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsS m' A cs.
  Proof.
    intros m m' A cs [[Hwf (H0 & H1 & Hb)] Hw] Hm Ha. split; [split; [exact Hwf|]|].
    - rewrite cells_bytes_length in H1 by exact Hwf.
      split; [exact H0|]. split; [rewrite cells_bytes_length by exact Hwf; exact H1|].
      intros i Hi. rewrite <- (Hb i Hi). rewrite cells_bytes_length in Hi by exact Hwf.
      unfold mrd. rewrite (Ha (A + Z.of_nat i)) by lia. reflexivity.
    - exact (Frame.wr_at_transport psegsS m m' A _ Hw Hm).
  Qed.

  Lemma buf_ok_agree : forall m m' L o ba lo hi,
    buf_ok m L o ba lo hi -> Frame.wmono psegsS m m' ->
    (forall b s k a, o = Some (b, s) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
       m' (wa a) = m (wa a)) ->
    buf_ok m' L o ba lo hi.
  Proof.
    intros m m' L o ba lo hi H Hm Ha. destruct o as [[b s]|]; [|exact I].
    destruct H as ((k & Hk & HA & Hn) & Hlh & Hh & j1 & j2 & Hc).
    split; [exists k; auto|]. split; [exact Hlh|]. split; [exact Hh|]. exists j1, j2.
    apply (rw_cells_agree m m' ba _ Hc Hm). intros a Hr. apply (Ha b s k a eq_refl Hk).
    cbn [cells_size csize] in Hr. lia.
  Qed.

   
  Definition gz_state_w (p a : Z) : Prop := p <= a < p + 152 \/ p + 160 <= a < p + 176.

   
  Lemma gzrest_munch : forall m m' L p g pa ma ia oa,
    GZ_DEFREP_HEAP_FRAME -> GZ_INFREP_HEAP_FRAME ->
    gzrest m L p g pa ma ia oa -> gz_apart L g p -> Frame.wmono psegsS m m' ->
    

    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
    gzrest m' L p g pa ma ia oa.
  Proof.
    intros m m' L p g pa ma ia oa FDH FIH (Hpb & Hpc & Hmsg & Hbuf & Hs) Hap Hm Ha.
    assert (AW : forall b k a, In b (gz_owned g) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
                 m' (wa a) = m (wa a)).
    { intros b k a Hb Hk Hr. apply Ha.
      - right. exists b, k. split; [exact Hb|]. split; [exact Hk| exact Hr].
      - pose proof (Hap b k Hb Hk). unfold gz_state_w. lia. }
    split; [exact Hpb|]. split.
    { destruct Hpb as (k & Hk & HA & Hn). apply (rw_cells_agree m m' pa _ Hpc Hm). intros a Hr.
      apply (AW _ k a (in_owned_path g) Hk). cbn [cells_size csize] in Hr. lia. }
    split.
    { unfold msg_ok in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
      destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc). split; [exact He|]. split; [exists k; auto|].
      apply (rw_cells_agree m m' ma _ Hc Hm). intros a Hr.
      apply (AW b k a (in_owned_msg g b s Em) Hk). cbn [cells_size csize] in Hr. lia. }
    split.
    { intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
      - apply (buf_ok_agree m m' L _ _ _ _ Hi Hm). intros b s k a E Hk Hr. exact (AW b k a (in_owned_in g b s E) Hk Hr).
      - apply (buf_ok_agree m m' L _ _ _ _ Ho Hm). intros b s k a E Hk Hr. exact (AW b k a (in_owned_out g b s E) Hk Hr). }
    { unfold gz_strm_ok in *. destruct (gz_strm g) as [|z ds|z st] eqn:Es; [exact I| |].
      - destruct Hs as [Hd Hk]. split; [|exact Hk].
        apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity| exact Hm|].
        intros a [Hz|(b & k & Hb & Hk2 & Hr)].
        + apply Ha; [left|]; unfold gz_zs_kept, gz_state_w in *; lia.
        + assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
          exact (AW b k a (in_owned_strm g b Ho) Hk2 Hr).
      - apply (FIH m m' L L (p + 136) z st Hs); [intros; reflexivity| exact Hm|].
        intros a [Hz|(b & k & Hb & Hk2 & Hr)].
        + apply Ha; [left|]; unfold gz_zs_kept, gz_state_w in *; lia.
        + assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
          exact (AW b k a (in_owned_strm g b Ho) Hk2 Hr). }
  Qed.

  

  Lemma gz_reset_m_eq : forall g, gz_reset_m g =
    if gz_mode g =? GZ_READ
    then gz_set_avail_in 0 (gz_set_err Z_OK (gz_set_msg GzNoMsg (gz_set_pos 0 (gz_set_skip 0 (gz_set_again 0
           (gz_set_junk (-1) (gz_set_how LOOK (gz_set_eof 0 (gz_set_past 0 (gz_set_have 0 g))))))))))
    else gz_set_avail_in 0 (gz_set_err Z_OK (gz_set_msg GzNoMsg (gz_set_pos 0 (gz_set_skip 0 (gz_set_again 0
           (gz_set_finish 0 (gz_set_reset 0 (gz_set_past 0 (gz_set_have 0 g))))))))).
  Proof. intros g. unfold gz_reset_m. destruct (gz_mode g =? GZ_READ); reflexivity. Qed.

   
   
   
  Lemma slice_window : forall (s : list Z) lo hi lo' hi' (j1 j2 : list byte),
    0 <= lo -> lo <= lo' -> lo' <= hi' -> hi' <= hi -> hi <= Z.of_nat (length s) -> length j1 = Z.to_nat lo ->
    firstn (Z.to_nat (hi' - lo')) (skipn (Z.to_nat lo') (j1 ++ zbytes (gz_slice s lo hi) ++ j2))
    = zbytes (gz_slice s lo' hi').
  Proof.
    intros s lo hi lo' hi' j1 j2 H0 H1 H2 H3 H4 Hj1. unfold zbytes, gz_slice.
    rewrite skipn_app, (skipn_all2 j1) by lia. cbn [app]. rewrite Hj1.
    rewrite skipn_app, length_map, length_firstn, length_skipn.
    replace (Z.to_nat lo' - Z.to_nat lo - Nat.min (Z.to_nat (hi - lo)) (length s - Z.to_nat lo))%nat with 0%nat by lia.
    cbn [skipn]. rewrite firstn_app, length_skipn, length_map, length_firstn, length_skipn.
    replace (Z.to_nat (hi' - lo') - (Nat.min (Z.to_nat (hi - lo)) (length s - Z.to_nat lo) - (Z.to_nat lo' - Z.to_nat lo)))%nat
      with 0%nat by lia.
    cbn [firstn]. rewrite app_nil_r. rewrite skipn_map, firstn_map. f_equal.
    rewrite skipn_firstn_comm, skipn_skipn, firstn_firstn.
    replace (Nat.min (Z.to_nat (hi' - lo')) (Z.to_nat (hi - lo) - (Z.to_nat lo' - Z.to_nat lo))) with (Z.to_nat (hi' - lo'))
      by lia.
    replace (Z.to_nat lo' - Z.to_nat lo + Z.to_nat lo)%nat with (Z.to_nat lo') by lia. reflexivity.
  Qed.

  Lemma buf_ok_sub : forall m L o a lo hi lo' hi',
    buf_ok m L o a lo hi -> lo <= lo' -> lo' <= hi' -> hi' <= hi -> buf_ok m L o a lo' hi'.
  Proof.
    intros m L o a lo hi lo' hi' H H1 H2 H3. destruct o as [[b s]|]; [|exact I].
    destruct H as (Hblk & [H0 H01] & Hh & j1 & j2 & Hc).
    pose proof Hc as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Hj1 & HS & Hj2 & _).
    split; [exact Hblk|]. split; [lia|]. split; [lia|].
    assert (LW : length (j1 ++ zbytes (gz_slice s lo hi) ++ j2) = length s) by (rewrite !length_app; lia).
    pose proof (slice_window s lo hi lo' hi' j1 j2 H0 H1 H2 H3 Hh Hj1) as SW.
    exists (firstn (Z.to_nat lo') (j1 ++ zbytes (gz_slice s lo hi) ++ j2)),
           (skipn (Z.to_nat hi') (j1 ++ zbytes (gz_slice s lo hi) ++ j2)).
    apply (InitMem.rw_cells_recast psegsS m a _ _ Hc).
    - cbn [cells_wf cell_wf]. rewrite <- SW. rewrite !length_firstn, !length_skipn, LW. repeat split; lia.
    - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite <- SW.
      replace (skipn (Z.to_nat hi') (j1 ++ zbytes (gz_slice s lo hi) ++ j2))
        with (skipn (Z.to_nat (hi' - lo')) (skipn (Z.to_nat lo') (j1 ++ zbytes (gz_slice s lo hi) ++ j2)))
        by (rewrite skipn_skipn; f_equal; lia).
      rewrite firstn_skipn. rewrite firstn_skipn. reflexivity.
    - cbn [cells_size csize]. lia.
  Qed.

  Lemma buf_ok_empty : forall m L o a lo hi, buf_ok m L o a lo hi -> buf_ok m L o a 0 0.
  Proof.
    intros m L o a lo hi H. destruct o as [[b s]|]; [|exact I].
    destruct H as (Hblk & [H0 H01] & Hh & j1 & j2 & Hc).
    pose proof Hc as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Hj1 & HS & Hj2 & _).
    split; [exact Hblk|]. split; [lia|]. split; [lia|].
    exists [], (j1 ++ zbytes (gz_slice s lo hi) ++ j2).
    apply (InitMem.rw_cells_recast psegsS m a _ _ Hc).
    - cbn [cells_wf cell_wf]. split; [reflexivity|]. split; [reflexivity|]. split; [|exact I].
      rewrite !length_app. lia.
    - cbn [cells_bytes cbytes]. change (zbytes (gz_slice s 0 0)) with (@nil byte). cbn [app].
      rewrite !app_nil_r. reflexivity.
    - cbn [cells_size csize]. lia.
  Qed.

   
  Definition gz_win_in (old new : Z * Z) : Prop :=
    new = (0, 0) \/ (fst old <= fst new /\ fst new <= snd new /\ snd new <= snd old).

  Lemma buf_ok_rewin : forall m L o a old new,
    buf_ok m L o a (fst old) (snd old) -> gz_win_in old new -> buf_ok m L o a (fst new) (snd new).
  Proof.
    intros m L o a old new H [E|(H1 & H2 & H3)].
    - rewrite E. exact (buf_ok_empty _ _ _ _ _ _ H).
    - exact (buf_ok_sub _ _ _ _ _ _ _ _ H H1 H2 H3).
  Qed.

   
  Lemma gzrest_rewin_out : forall m L p g g' pa ma ia oa,
    gzrest m L p g pa ma ia oa ->
    gz_path_blk g' = gz_path_blk g -> gz_path g' = gz_path g -> gz_msg g' = gz_msg g -> gz_err g' = gz_err g ->
    gz_in g' = gz_in g -> gz_out g' = gz_out g -> gz_size g' = gz_size g -> gz_in_live g' = gz_in_live g ->
    gz_strm g' = gz_strm g -> gz_win_in (gz_out_live g) (gz_out_live g') ->
    gzrest m L p g' pa ma ia oa.
  Proof.
    intros m L p g g' pa ma ia oa (Hpb & Hpc & Hm & Hb & Hs) E1 E2 E3 E4 E5 E6 E7 E8 E9 Hw.
    unfold gzrest, msg_ok, gz_bufs, gz_strm_ok in *.
    rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9.
    split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hm|]. split; [|exact Hs].
    intros Hb2. destruct (Hb Hb2) as [Hi Ho]. split; [exact Hi|].
    rewrite <- E6. exact (buf_ok_rewin _ _ _ _ _ _ (eq_rect _ (fun o => buf_ok m L o oa _ _) Ho _ (eq_sym E6)) Hw).
  Qed.

   
   
   
  Section Transports.
  Hypothesis FD : GZ_DEFREP_FRAME.
  Hypothesis FI : GZ_INFREP_FRAME.

   
  Lemma gzrep_set_want : forall m L p g v,
    gzrep m L p g -> gz_u32 v ->
    gzrep (write_to_mem m (wa (p + 44)) (cbytes (c4 v))) L p (gz_set_want v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { exact (rw_cells_write psegsS m p _ 44 (c4 (gz_want g)) (c4 v) Hc eq_refl eq_refl I). }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
    split.
    { refine (gzrest_frame m L p g pa ma ia oa (p + 44) (cbytes (c4 v)) FD FI Hrest Hap _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c4]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma gzrep_set_pos : forall m L p g v,
    gzrep m L p g -> gz_s64 v ->
    0 <= v + gz_have g /\ v + gz_skip g + gz_have g <= GZ_OFF_MAX ->      
    gzrep (write_to_mem m (wa (p + 16)) (cbytes (c8 v))) L p (gz_set_pos v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv Hpk.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { exact (rw_cells_write psegsS m p _ 16 (c8 (gz_pos g)) (c8 v) Hc eq_refl eq_refl I). }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv Hpk. unfold gz_ranges, gz_posbound. cbn -[gz_u32 gz_s32 gz_s64 GZ_OFF_MAX]. tauto. }
    split.
    { refine (gzrest_frame m L p g pa ma ia oa (p + 16) (cbytes (c8 v)) FD FI Hrest Hap _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c8]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma gzrep_set_past : forall m L p g v,
    gzrep m L p g -> gz_s32 v ->
    gzrep (write_to_mem m (wa (p + 92)) (cbytes (c4 v))) L p (gz_set_past v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { exact (rw_cells_write psegsS m p _ 92 (c4 (gz_past g)) (c4 v) Hc eq_refl eq_refl I). }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
    split.
    { refine (gzrest_frame m L p g pa ma ia oa (p + 92) (cbytes (c4 v)) FD FI Hrest Hap _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c4]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma gzrep_set_eof : forall m L p g v,
    gzrep m L p g -> gz_s32 v ->
    gzrep (write_to_mem m (wa (p + 88)) (cbytes (c4 v))) L p (gz_set_eof v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    pose proof (rw_cells_write psegsS m p _ 88 (c4 (pick (gz_rd g) (gz_eof g) ef)) (c4 v) Hc eq_refl eq_refl I) as W.
    exists pa, ma, ia, oa, nx, st, jk, hw, v, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { replace (gz_cells (gz_set_eof v g) pa ma ia oa nx st jk hw v rs fn ni no ao pad1 pad2 zr1 zr2)
        with (cell_upd (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 88 (c4 v));
        [exact W|].
      unfold gz_cells. change (gz_rd (gz_set_eof v g)) with (gz_rd g).
      change (gz_next_live (gz_set_eof v g)) with (gz_next_live g).
      change (gz_has_def (gz_set_eof v g)) with (gz_has_def g).
      unfold pick. destruct (gz_rd g); reflexivity. }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
    split.
    { refine (gzrest_frame m L p g pa ma ia oa (p + 88) (cbytes (c4 v)) FD FI Hrest Hap _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c4]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma gzrest_set_err : forall m L p g pa ma ia oa v,
    gzrest m L p g pa ma ia oa -> (forall b s, gz_msg g = GzMsg b s -> v <> Z_MEM_ERROR) ->
    gzrest m L p (gz_set_err v g) pa ma ia oa.
  Proof.
    intros m L p g pa ma ia oa v (Hpb & Hpc & Hm & Hb & Hs) He.
    refine (conj Hpb (conj Hpc (conj _ (conj Hb Hs)))).
    unfold msg_ok in *. change (gz_msg (gz_set_err v g)) with (gz_msg g). change (gz_err (gz_set_err v g)) with v.
    destruct (gz_msg g) as [|b s] eqn:E; [exact Hm|].
    destruct Hm as (_ & H1 & H2). split; [exact (He b s eq_refl)| split; assumption].
  Qed.

  Lemma gzrep_set_err : forall m L p g v,
    gzrep m L p g -> gz_s32 v -> (forall b s, gz_msg g = GzMsg b s -> v <> Z_MEM_ERROR) ->
    gzrep (write_to_mem m (wa (p + 120)) (cbytes (c4 v))) L p (gz_set_err v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv He.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { exact (rw_cells_write psegsS m p _ 120 (c4 (gz_err g)) (c4 v) Hc eq_refl eq_refl I). }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
    split.
    { refine (gzrest_set_err _ _ _ _ _ _ _ _ v _ He).
      refine (gzrest_frame m L p g pa ma ia oa (p + 120) (cbytes (c4 v)) FD FI Hrest Hap _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c4]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma in_owned_inv : forall g b, In b (gz_owned g) ->
    b = gz_path_blk g
    \/ In b (match gz_in g with Some (b0, _) => [b0] | None => [] end)
    \/ In b (match gz_out g with Some (b0, _) => [b0] | None => [] end)
    \/ In b (match gz_msg g with GzMsg b0 _ => [b0] | GzNoMsg => [] end)
    \/ In b (gz_strm_blks (gz_strm g)).
  Proof.
    intros g b H. unfold gz_owned, gz_blks in H. cbn [tl app] in H.
    destruct H as [H|H]; [left; symmetry; exact H| right]. rewrite !in_app_iff in H. exact H.
  Qed.

  Lemma gz_apart_set_msg : forall L g p mg, gz_apart L g p ->
    (forall b s k, mg = GzMsg b s -> L b = Some k -> blk_addr k + blk_size k <= p \/ p + 248 <= blk_addr k) ->
    gz_apart L (gz_set_msg mg g) p.
  Proof.
    intros L g p mg Hap Hn b k Hb Hk. apply in_owned_inv in Hb. cbn [gz_set_msg gz_path_blk gz_in gz_out gz_msg gz_strm] in Hb.
    destruct Hb as [E|[Hb|[Hb|[Hb|Hb]]]].
    - subst b. exact (Hap _ k (in_owned_path g) Hk).
    - apply (Hap b k); [apply in_owned_parts; left; exact Hb| exact Hk].
    - apply (Hap b k); [apply in_owned_parts; right; left; exact Hb| exact Hk].
    - destruct mg as [|b' s']; [destruct Hb|]. destruct Hb as [E|[]]. subst b'. exact (Hn b s' k eq_refl Hk).
    - apply (Hap b k); [apply in_owned_parts; right; right; right; exact Hb| exact Hk].
  Qed.

   
  Lemma gzrep_set_msg_none : forall m L p g,
    gzrep m L p g ->
    gzrep (write_to_mem m (wa (p + 128)) (cbytes (c8 0))) L p (gz_set_msg GzNoMsg g).
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    exists pa, 0, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { exact (rw_cells_write psegsS m p _ 128 (c8 ma) (c8 0) Hc eq_refl eq_refl I). }
    do 4 (split; [assumption|]).
    split; [clear - Hr; revert Hr; unfold gz_ranges, gz_bytes_ok; cbn -[gz_u32 gz_s32 gz_s64]; tauto|].    
    split.
    { destruct (gzrest_frame m L p g pa ma ia oa (p + 128) (cbytes (c8 0)) FD FI Hrest Hap) as (Hpb & Hpc & _ & Hb2 & Hs2);
        [rewrite ?cbytes_length by exact I; cbn [csize c8]; try unfold gz_zs_free; lia ..|].
      exact (conj Hpb (conj Hpc (conj eq_refl (conj Hb2 Hs2)))). }
    split; [exact Hb|]. split; [exact Hm|].
    apply gz_apart_set_msg; [exact Hap|]. intros b s k E. discriminate E.
  Qed.

   
  Lemma gzrep_set_msg_some : forall m L p g a b s,
    gzrep m L p g -> gz_err g <> Z_MEM_ERROR ->
    blk_is L b a (Z.of_nat (length s) + 1) -> rw_cells psegsS m a [CB (length s + 1) (zbytes (s ++ [0]))] ->
    (forall k, L b = Some k -> blk_addr k + blk_size k <= p \/ p + 248 <= blk_addr k) ->
    Forall (fun c => 0 < c < 256) s ->      
    gzrep (write_to_mem m (wa (p + 128)) (cbytes (c8 a))) L p (gz_set_msg (GzMsg b s) g).
  Proof.
    intros m L p g a b s (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) He Hblk Hbytes Hab Hnul.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    exists pa, a, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { exact (rw_cells_write psegsS m p _ 128 (c8 ma) (c8 a) Hc eq_refl eq_refl I). }
    do 4 (split; [assumption|]).
    split; [clear - Hr Hnul; revert Hr; unfold gz_ranges, gz_bytes_ok; cbn -[gz_u32 gz_s32 gz_s64]; tauto|].    
    split.
    { destruct (gzrest_frame m L p g pa ma ia oa (p + 128) (cbytes (c8 a)) FD FI Hrest Hap) as (Hpb & Hpc & _ & Hb2 & Hs2);
        [rewrite ?cbytes_length by exact I; cbn [csize c8]; try unfold gz_zs_free; lia ..|].
      refine (conj Hpb (conj Hpc (conj _ (conj Hb2 Hs2)))).
      split; [exact He|]. split; [exact Hblk|].
      destruct Hblk as (k & Hk & Ha & Hn).
      eapply blk_apart_frame; [exact Hbytes| exact Ha| | exact (Hab k Hk)| | | |];
        rewrite ?cbytes_length by exact I; cbn [cells_size csize c8]; lia. }
    split; [exact Hb|]. split; [exact Hm|].
    apply gz_apart_set_msg; [exact Hap|]. intros b0 s0 k E Hk. injection E as <- <-. exact (Hab k Hk).
  Qed.

  

  Lemma gzrep_set_have : forall m L p g v,
    gzrep m L p g -> gz_u32 v ->
    0 <= gz_pos g + v /\ gz_pos g + gz_skip g + v <= GZ_OFF_MAX ->      
    (gz_next_live (gz_set_have v g) = true -> gz_next_live g = false ->
       forall o, ov_read_bytes psegsS m (wa (p + 56)) 8 = Some (cbytes (c8 o)) ->
                 ov_read_bytes psegsS m (wa (p + 8)) 8 = Some (cbytes (c8 (o + gz_next g)))) ->
    gz_win_in (gz_out_live g) (gz_out_live (gz_set_have v g)) ->
    gzrep (write_to_mem m (wa p) (cbytes (c4 v))) L p (gz_set_have v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv Hpk HN Hw.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    pose proof (rw_cells_read psegsS m p _ 56 (c8 oa) Hc eq_refl) as R56.
    pose proof (rw_cells_read psegsS m p _ 8 (c8 (if gz_next_live g then oa + gz_next g else nx)) Hc eq_refl) as R8.
    pose proof (rw_cells_write psegsS m p _ 0 (c4 (gz_have g)) (c4 v) Hc eq_refl eq_refl I) as W.
    replace (p + Z.of_nat 0) with p in W by lia.
    exists pa, ma, ia, oa, (if gz_next_live g then oa + gz_next g else nx), st, jk, hw, ef, rs, fn, ni, no, ao,
           pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { apply (InitMem.rw_cells_recast psegsS _ p _ _ W).
      - unfold gz_cells. cbn [cells_wf cell_wf c4 c8]. repeat split; assumption.
      - unfold gz_cells.
        destruct (gz_next_live (gz_set_have v g)) eqn:E1; destruct (gz_next_live g) eqn:E2; try reflexivity.
        assert (X := HN eq_refl eq_refl oa R56).
        change (ov_read_bytes psegsS m (wa (p + 8)) 8)
          with (ov_read_bytes psegsS m (wa (p + Z.of_nat 8)) (csize (c8 nx))) in X.
        rewrite R8 in X.
        assert (X2 : cbytes (c8 nx) = cbytes (c8 (oa + gz_next g))) by congruence.
        cbn [cells_bytes cell_upd Nat.eqb]. rewrite X2. reflexivity.
      - reflexivity. }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv Hpk. unfold gz_ranges, gz_posbound. cbn -[gz_u32 gz_s32 gz_s64 GZ_OFF_MAX]. tauto. }
    split.
    { refine (gzrest_rewin_out _ _ _ g (gz_set_have v g) _ _ _ _
                (gzrest_frame m L p g pa ma ia oa p (cbytes (c4 v)) FD FI Hrest Hap _ _ _ _ _)
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hw);
        rewrite ?cbytes_length by exact I; cbn [csize c4]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

  

  Lemma gzrep_set_next : forall m L p g v x,
    gzrep m L p g ->
    (gz_next_live g = true -> forall o, ov_read_bytes psegsS m (wa (p + 56)) 8 = Some (cbytes (c8 o)) ->
                                        cbytes (c8 x) = cbytes (c8 (o + v))) ->
    gz_win_in (gz_out_live g) (gz_out_live (gz_set_next v g)) ->
    gzrep (write_to_mem m (wa (p + 8)) (cbytes (c8 x))) L p (gz_set_next v g).
  Proof.
    intros m L p g v x (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) HN Hw.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    pose proof (rw_cells_read psegsS m p _ 56 (c8 oa) Hc eq_refl) as R56.
    exists pa, ma, ia, oa, x, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { unfold gz_cells. change (gz_next_live (gz_set_next v g)) with (gz_next_live g).
      destruct (gz_next_live g) eqn:E.
      - pose proof (rw_cells_write psegsS m p _ 8 (c8 (if gz_next_live g then oa + gz_next g else nx)) (c8 (oa + v))
                      Hc eq_refl eq_refl I) as W.
        rewrite <- (HN eq_refl oa R56) in W. unfold gz_cells in W. rewrite E in W. exact W.
      - pose proof (rw_cells_write psegsS m p _ 8 (c8 (if gz_next_live g then oa + gz_next g else nx)) (c8 x)
                      Hc eq_refl eq_refl I) as W.
        unfold gz_cells in W. rewrite E in W. exact W. }
    do 4 (split; [assumption|]). split; [exact Hr|].
    split.
    { refine (gzrest_rewin_out _ _ _ g (gz_set_next v g) _ _ _ _
                (gzrest_frame m L p g pa ma ia oa (p + 8) (cbytes (c8 x)) FD FI Hrest Hap _ _ _ _ _)
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hw);
        rewrite ?cbytes_length by exact I; cbn [csize c8]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

  

  Lemma gzrep_set_have_next : forall m L p g h n x,
    gzrep m L p g -> gz_u32 h ->
    0 <= gz_pos g + h /\ gz_pos g + gz_skip g + h <= GZ_OFF_MAX ->      
    (gz_next_live (gz_set_have h g) = true -> forall o, ov_read_bytes psegsS m (wa (p + 56)) 8 = Some (cbytes (c8 o)) ->
                                                        cbytes (c8 x) = cbytes (c8 (o + n))) ->
    gz_win_in (gz_out_live g) (gz_out_live (gz_set_next n (gz_set_have h g))) ->
    gzrep (write_to_mem (write_to_mem m (wa p) (cbytes (c4 h))) (wa (p + 8)) (cbytes (c8 x))) L p
          (gz_set_next n (gz_set_have h g)).
  Proof.
    intros m L p g h n x (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hh Hpk HN Hw.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    pose proof (rw_cells_read psegsS m p _ 56 (c8 oa) Hc eq_refl) as R56.
    pose proof (rw_cells_write psegsS m p _ 0 (c4 (gz_have g)) (c4 h) Hc eq_refl eq_refl I) as W1.
    replace (p + Z.of_nat 0) with p in W1 by lia.
    exists pa, ma, ia, oa, x, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { unfold gz_cells. change (gz_next_live (gz_set_next n (gz_set_have h g))) with (gz_next_live (gz_set_have h g)).
      destruct (gz_next_live (gz_set_have h g)) eqn:E.
      - pose proof (rw_cells_write psegsS _ p _ 8 (c8 (if gz_next_live g then oa + gz_next g else nx)) (c8 (oa + n))
                      W1 eq_refl eq_refl I) as W.
        rewrite <- (HN eq_refl oa R56) in W. exact W.
      - pose proof (rw_cells_write psegsS _ p _ 8 (c8 (if gz_next_live g then oa + gz_next g else nx)) (c8 x)
                      W1 eq_refl eq_refl I) as W.
        exact W. }
    do 4 (split; [assumption|]). split.
    { revert Hr Hh Hpk. unfold gz_ranges, gz_posbound. cbn -[gz_u32 gz_s32 gz_s64 GZ_OFF_MAX]. tauto. }
    split.
    { assert (G1 := gzrest_frame m L p g pa ma ia oa p (cbytes (c4 h)) FD FI Hrest Hap).
      assert (G2 : gzrest (write_to_mem m (wa p) (cbytes (c4 h))) L p g pa ma ia oa)
        by (apply G1; rewrite ?cbytes_length by exact I; cbn [csize c4]; try unfold gz_zs_free; lia).
      refine (gzrest_rewin_out _ _ _ g (gz_set_next n (gz_set_have h g)) _ _ _ _
                (gzrest_frame _ L p g pa ma ia oa (p + 8) (cbytes (c8 x)) FD FI G2 Hap _ _ _ _ _)
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Hw);
        rewrite ?cbytes_length by exact I; cbn [csize c8]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

  


   
  Lemma gzrep_set_again : forall m L p g v,
    gzrep m L p g -> gz_s32 v ->
    gzrep (write_to_mem m (wa (p + 76)) (cbytes (c4 v))) L p (gz_set_again v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { exact (rw_cells_write psegsS m p _ 76 (c4 (gz_again g)) (c4 v) Hc eq_refl eq_refl I). }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
    split.
    { refine (gzrest_frame m L p g pa ma ia oa (p + 76) (cbytes (c4 v)) FD FI Hrest Hap _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c4]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma gzrep_set_skip : forall m L p g v,
    gzrep m L p g -> gz_s64 v ->
    0 <= v /\ gz_pos g + v + gz_have g <= GZ_OFF_MAX ->      
    gzrep (write_to_mem m (wa (p + 112)) (cbytes (c8 v))) L p (gz_set_skip v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv Hpk.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { exact (rw_cells_write psegsS m p _ 112 (c8 (gz_skip g)) (c8 v) Hc eq_refl eq_refl I). }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv Hpk. unfold gz_ranges, gz_posbound. cbn -[gz_u32 gz_s32 gz_s64 GZ_OFF_MAX]. tauto. }
    split.
    { refine (gzrest_frame m L p g pa ma ia oa (p + 112) (cbytes (c8 v)) FD FI Hrest Hap _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c8]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma gzrep_set_junk : forall m L p g v,
    gzrep m L p g -> gz_s32 v ->
    gzrep (write_to_mem m (wa (p + 68)) (cbytes (c4 v))) L p (gz_set_junk v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    pose proof (rw_cells_write psegsS m p _ 68 (c4 (pick (gz_rd g) (gz_junk g) jk)) (c4 v) Hc eq_refl eq_refl I) as W.
    exists pa, ma, ia, oa, nx, st, v, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { replace (gz_cells (gz_set_junk v g) pa ma ia oa nx st v hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
        with (cell_upd (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 68 (c4 v)); [exact W|].
      unfold gz_cells. change (gz_rd (gz_set_junk v g)) with (gz_rd g).
      change (gz_next_live (gz_set_junk v g)) with (gz_next_live g).
      change (gz_has_def (gz_set_junk v g)) with (gz_has_def g).
      unfold pick. destruct (gz_rd g); reflexivity. }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
    split.
    { refine (gzrest_frame m L p g pa ma ia oa (p + 68) (cbytes (c4 v)) FD FI Hrest Hap _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c4]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma gzrep_set_how : forall m L p g v,
    gzrep m L p g -> gz_s32 v ->
    gzrep (write_to_mem m (wa (p + 72)) (cbytes (c4 v))) L p (gz_set_how v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    pose proof (rw_cells_write psegsS m p _ 72 (c4 (pick (gz_rd g) (gz_how g) hw)) (c4 v) Hc eq_refl eq_refl I) as W.
    exists pa, ma, ia, oa, nx, st, jk, v, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { replace (gz_cells (gz_set_how v g) pa ma ia oa nx st jk v ef rs fn ni no ao pad1 pad2 zr1 zr2)
        with (cell_upd (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 72 (c4 v)); [exact W|].
      unfold gz_cells. change (gz_rd (gz_set_how v g)) with (gz_rd g).
      change (gz_next_live (gz_set_how v g)) with (gz_next_live g).
      change (gz_has_def (gz_set_how v g)) with (gz_has_def g).
      unfold pick. destruct (gz_rd g); reflexivity. }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
    split.
    { refine (gzrest_frame m L p g pa ma ia oa (p + 72) (cbytes (c4 v)) FD FI Hrest Hap _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c4]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma gzrep_set_start : forall m L p g v,
    gzrep m L p g -> gz_s64 v ->
    gzrep (write_to_mem m (wa (p + 80)) (cbytes (c8 v))) L p (gz_set_start v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    pose proof (rw_cells_write psegsS m p _ 80 (c8 (pick (gz_rd g) (gz_start g) st)) (c8 v) Hc eq_refl eq_refl I) as W.
    exists pa, ma, ia, oa, nx, v, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { replace (gz_cells (gz_set_start v g) pa ma ia oa nx v jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
        with (cell_upd (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 80 (c8 v)); [exact W|].
      unfold gz_cells. change (gz_rd (gz_set_start v g)) with (gz_rd g).
      change (gz_next_live (gz_set_start v g)) with (gz_next_live g).
      change (gz_has_def (gz_set_start v g)) with (gz_has_def g).
      unfold pick. destruct (gz_rd g); reflexivity. }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
    split.
    { refine (gzrest_frame m L p g pa ma ia oa (p + 80) (cbytes (c8 v)) FD FI Hrest Hap _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c8]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma gzrep_set_reset : forall m L p g v,
    gzrep m L p g -> gz_s32 v ->
    gzrep (write_to_mem m (wa (p + 104)) (cbytes (c4 v))) L p (gz_set_reset v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    pose proof (rw_cells_write psegsS m p _ 104 (c4 (pick (negb (gz_rd g)) (gz_reset g) rs)) (c4 v) Hc eq_refl eq_refl I)
      as W.
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, v, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { replace (gz_cells (gz_set_reset v g) pa ma ia oa nx st jk hw ef v fn ni no ao pad1 pad2 zr1 zr2)
        with (cell_upd (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 104 (c4 v)); [exact W|].
      unfold gz_cells. change (gz_rd (gz_set_reset v g)) with (gz_rd g).
      change (gz_next_live (gz_set_reset v g)) with (gz_next_live g).
      change (gz_has_def (gz_set_reset v g)) with (gz_has_def g).
      unfold pick. destruct (gz_rd g); reflexivity. }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
    split.
    { refine (gzrest_frame m L p g pa ma ia oa (p + 104) (cbytes (c4 v)) FD FI Hrest Hap _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c4]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma gzrep_set_finish : forall m L p g v,
    gzrep m L p g -> gz_s32 v ->
    gzrep (write_to_mem m (wa (p + 108)) (cbytes (c4 v))) L p (gz_set_finish v g).
  Proof.
    intros m L p g v (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hv.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    pose proof (rw_cells_write psegsS m p _ 108 (c4 (pick (negb (gz_rd g)) (gz_finish g) fn)) (c4 v) Hc eq_refl eq_refl I)
      as W.
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, v, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { replace (gz_cells (gz_set_finish v g) pa ma ia oa nx st jk hw ef rs v ni no ao pad1 pad2 zr1 zr2)
        with (cell_upd (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) 108 (c4 v)); [exact W|].
      unfold gz_cells. change (gz_rd (gz_set_finish v g)) with (gz_rd g).
      change (gz_next_live (gz_set_finish v g)) with (gz_next_live g).
      change (gz_has_def (gz_set_finish v g)) with (gz_has_def g).
      unfold pick. destruct (gz_rd g); reflexivity. }
    do 4 (split; [assumption|]). split.
    { revert Hr Hv. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
    split.
    { refine (gzrest_frame m L p g pa ma ia oa (p + 108) (cbytes (c4 v)) FD FI Hrest Hap _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c4]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma gzrep_set_avail_in0 : forall m L p g,
    gzrep m L p g ->
    gzrep (write_to_mem m (wa (p + 144)) (cbytes (c4 0))) L p (gz_set_avail_in 0 g).
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn,
           (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)), no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|]. split.
    { exact (rw_cells_write psegsS m p _ 144 (c4 (gz_avail_in g)) (c4 0) Hc eq_refl eq_refl I). }
    do 4 (split; [assumption|]). split.
    { revert Hr. unfold gz_ranges, gz_u32. cbn -[gz_s32 gz_s64]. intuition lia. }
    split.
    { destruct (gzrest_frame m L p g pa ma ia oa (p + 144) (cbytes (c4 0)) FD FI Hrest Hap)
        as (Hpb & Hpc & Hmsg & Hbuf & Hst);
        [rewrite ?cbytes_length by exact I; cbn [csize c4]; try unfold gz_zs_free; lia ..|].
      refine (conj Hpb (conj Hpc (conj Hmsg (conj _ Hst)))).
      intros Hb2. destruct (Hbuf Hb2) as [Hi Ho]. split; [|exact Ho].
      assert (E : gz_in_live (gz_set_avail_in 0 g) = (0, 0))
        by (unfold gz_in_live; cbn [gz_set_avail_in gz_next_in gz_avail_in]; destruct (gz_next_in g); reflexivity).
      rewrite E. exact (buf_ok_empty _ _ _ _ _ _ Hi). }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

  

  Lemma owned_drop_msg : forall g b, In b (gz_owned (gz_set_msg GzNoMsg g)) -> In b (gz_owned g).
  Proof.
    intros g b H. apply in_owned_inv in H. cbn [gz_set_msg gz_path_blk gz_in gz_out gz_msg gz_strm] in H.
    destruct H as [E|[H|[H|[H|H]]]].
    - subst b. apply in_owned_path.
    - apply in_owned_parts. left. exact H.
    - apply in_owned_parts. right. left. exact H.
    - destruct H.
    - apply in_owned_parts. right. right. right. exact H.
  Qed.

  Lemma owned_not_self : forall L g p b, gz_apart L g p -> blk_is L (gz_self g) p 248 -> In b (gz_owned g) ->
    b <> gz_self g.
  Proof.
    intros L g p b Hap (k & Hk & HA & Hn) Hb E. subst b. pose proof (Hap _ k Hb Hk). lia.
  Qed.

  Lemma buf_ok_agree_L : forall m m' L L' o ba lo hi,
    buf_ok m L o ba lo hi -> Frame.wmono psegsS m m' ->
    (forall b s, o = Some (b, s) -> L' b = L b) ->
    (forall b s k a, o = Some (b, s) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
       m' (wa a) = m (wa a)) ->
    buf_ok m' L' o ba lo hi.
  Proof.
    intros m m' L L' o ba lo hi H Hm HL Ha. destruct o as [[b s]|]; [|exact I].
    destruct H as ((k & Hk & HA & Hn) & Hlh & Hh & j1 & j2 & Hc).
    split; [exists k; rewrite (HL b s eq_refl); auto|]. split; [exact Hlh|]. split; [exact Hh|]. exists j1, j2.
    apply (rw_cells_agree m m' ba _ Hc Hm). intros a Hr. apply (Ha b s k a eq_refl Hk).
    cbn [cells_size csize] in Hr. lia.
  Qed.

  Lemma gzrep_msg_drop : forall m m' L L' p g b s,
    GZ_DEFREP_HEAP_FRAME -> GZ_INFREP_HEAP_FRAME ->
    gzrep m L p g -> gz_msg g = GzMsg b s ->
    (forall b0, b0 = gz_self g \/ In b0 (gz_owned (gz_set_msg GzNoMsg g)) -> L' b0 = L b0) ->
    Frame.wmono psegsS m m' ->
    (forall a, gzfp L p (gz_set_msg GzNoMsg g) a -> m' (wa a) = m (wa a)) ->
    gzrep (write_to_mem m' (wa (p + 128)) (cbytes (c8 0))) L' p (gz_set_msg GzNoMsg g).
  Proof.
    intros m m' L L' p g b s FDH FIH (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
                                      zr1 & zr2 & Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Em HL Hmono Ha.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
     
    assert (OW : forall b0, In b0 (gz_owned (gz_set_msg GzNoMsg g)) -> In b0 (gz_owned g) /\ b0 <> gz_self g).
    { intros b0 H0. pose proof (owned_drop_msg g b0 H0) as H1. split; [exact H1|].
      exact (owned_not_self L g p b0 Hap Hs H1). }
    assert (AW : forall b0 k a, In b0 (gz_owned (gz_set_msg GzNoMsg g)) -> L b0 = Some k ->
                 blk_addr k <= a < blk_addr k + blk_size k -> m' (wa a) = m (wa a)).
    { intros b0 k a H0 Hk Hr2. apply Ha. right. exists b0, k. destruct (OW b0 H0) as [_ NE].
      split; [change (gz_blks (gz_set_msg GzNoMsg g)) with (gz_self (gz_set_msg GzNoMsg g) :: gz_owned (gz_set_msg GzNoMsg g));
              right; exact H0|].
      split; [exact NE|]. split; [exact Hk| exact Hr2]. }
    assert (Hc' : rw_cells psegsS m' p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { apply (rw_cells_agree m m' p _ Hc Hmono). intros a Hr2. apply Ha. left.
      cbn [gz_cells cells_size csize c4 c8] in Hr2. lia. }
    assert (Hap' : gz_apart L' (gz_set_msg GzNoMsg g) p).
    { intros b0 k H0 Hk. rewrite (HL b0 (or_intror H0)) in Hk. exact (Hap b0 k (proj1 (OW b0 H0)) Hk). }
    assert (Hs' : blk_is L' (gz_self (gz_set_msg GzNoMsg g)) p 248).
    { destruct Hs as (k & Hk & HA & Hn). exists k. rewrite (HL _ (or_introl eq_refl)). auto. }
    assert (Hrest' : gzrest m' L' p (gz_set_msg GzNoMsg g) pa 0 ia oa).
    { destruct Hrest as (Hpb & Hpc & _ & Hbuf & Hst).
      split.
      { destruct Hpb as (k & Hk & HA & Hn). exists k. rewrite (HL _ (or_intror (in_owned_path _))). auto. }
      split.
      { destruct Hpb as (k & Hk & HA & Hn). apply (rw_cells_agree m m' pa _ Hpc Hmono). intros a Hr2.
        apply (AW _ k a (in_owned_path _) Hk). cbn [cells_size csize] in Hr2. lia. }
      split; [reflexivity|].
      split.
      { intros Hb2. destruct (Hbuf Hb2) as [Hi Ho]. split.
        - apply (buf_ok_agree_L m m' L L' _ _ _ _ Hi Hmono).
          + intros b0 s0 E. exact (HL b0 (or_intror (in_owned_in (gz_set_msg GzNoMsg g) b0 s0 E))).
          + intros b0 s0 k a E Hk Hr2. exact (AW b0 k a (in_owned_in (gz_set_msg GzNoMsg g) b0 s0 E) Hk Hr2).
        - apply (buf_ok_agree_L m m' L L' _ _ _ _ Ho Hmono).
          + intros b0 s0 E. exact (HL b0 (or_intror (in_owned_out (gz_set_msg GzNoMsg g) b0 s0 E))).
          + intros b0 s0 k a E Hk Hr2. exact (AW b0 k a (in_owned_out (gz_set_msg GzNoMsg g) b0 s0 E) Hk Hr2). }
      { unfold gz_strm_ok in *. cbn [gz_set_msg gz_strm] in *. destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |].
        - destruct Hst as [Hd Hk0]. split; [|exact Hk0].
          apply (FDH m m' L L' (p + 136) z ds Hd); [| exact Hmono|].
          + intros b0 Hb0. apply HL. right. apply in_owned_strm. cbn [gz_set_msg gz_strm]. rewrite Es. exact Hb0.
          + intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
            * apply Ha. left. unfold gz_zs_kept in Hz. lia.
            * assert (Ho : In b0 (gz_owned (gz_set_msg GzNoMsg g)))
                by (apply in_owned_strm; cbn [gz_set_msg gz_strm]; rewrite Es; exact Hb0).
              exact (AW b0 k a Ho Hk2 Hr2).
        - apply (FIH m m' L L' (p + 136) z st0 Hst); [| exact Hmono|].
          + intros b0 Hb0. apply HL. right. apply in_owned_strm. cbn [gz_set_msg gz_strm]. rewrite Es. exact Hb0.
          + intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
            * apply Ha. left. unfold gz_zs_kept in Hz. lia.
            * assert (Ho : In b0 (gz_owned (gz_set_msg GzNoMsg g)))
                by (apply in_owned_strm; cbn [gz_set_msg gz_strm]; rewrite Es; exact Hb0).
              exact (AW b0 k a Ho Hk2 Hr2). } }
    exists pa, 0, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2  .
    split; [exact Hs'|]. split.
    { exact (rw_cells_write psegsS m' p _ 128 (c8 ma) (c8 0) Hc' eq_refl eq_refl I). }
    do 4 (split; [assumption|]).
    split; [clear - Hr; revert Hr; unfold gz_ranges, gz_bytes_ok; cbn -[gz_u32 gz_s32 gz_s64]; tauto|].    
    split.
    { refine (gzrest_frame m' L' p _ pa 0 ia oa (p + 128) (cbytes (c8 0)) FD FI Hrest' Hap' _ _ _ _ _);
        rewrite ?cbytes_length by exact I; cbn [csize c8]; try unfold gz_zs_free; lia. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap'.
  Qed.
  End Transports.

   
  

   
  

  Definition GZ_HINV_FRAME (hinv : mem -> (N -> option block) -> Z -> gzst -> Prop) : Prop :=
    forall m m' L L' p g, hinv m L p g -> Frame.wmono psegsS m m' ->
      (forall b, In b (gz_blks g) -> L' b = L b) ->
      (forall a, gzfp L p g a -> m' (wa a) = m (wa a)) -> hinv m' L' p g.
  Definition GZ_RHINV_FRAME : Prop := GZ_HINV_FRAME gz_rhinv.
  Definition GZ_WHINV_FRAME : Prop := GZ_HINV_FRAME gz_whinv.

  Lemma gzrep_agree : forall m m' L L' p g,
    GZ_DEFREP_HEAP_FRAME -> GZ_INFREP_HEAP_FRAME ->
    gzrep m L p g -> Frame.wmono psegsS m m' ->
    (forall b, In b (gz_blks g) -> L' b = L b) ->
    (forall a, gzfp L p g a -> m' (wa a) = m (wa a)) ->
    gzrep m' L' p g.
  Proof.
    intros m m' L L' p g FDH FIH (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
                                  zr1 & zr2 & Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) Hmono HL Ha.
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    assert (EB : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
    assert (AW : forall b0 k a, In b0 (gz_owned g) -> L b0 = Some k ->
                 blk_addr k <= a < blk_addr k + blk_size k -> m' (wa a) = m (wa a)).
    { intros b0 k a H0 Hk Hr2. apply Ha. right. exists b0, k.
      split; [exact (EB b0 H0)|]. split; [exact (owned_not_self L g p b0 Hap Hs H0)|]. split; [exact Hk| exact Hr2]. }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split.
    { destruct Hs as (k & Hk & HA & Hn). exists k. rewrite (HL _ (or_introl eq_refl)). auto. }
    split.
    { apply (rw_cells_agree m m' p _ Hc Hmono). intros a Hr2. apply Ha. left.
      cbn [gz_cells cells_size csize c4 c8] in Hr2. lia. }
    do 4 (split; [assumption|]). split; [exact Hr|].
    split.
    { destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
      split.
      { destruct Hpb as (k & Hk & HA & Hn). exists k. rewrite (HL _ (EB _ (in_owned_path g))). auto. }
      split.
      { destruct Hpb as (k & Hk & HA & Hn). apply (rw_cells_agree m m' pa _ Hpc Hmono). intros a Hr2.
        apply (AW _ k a (in_owned_path g) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { unfold msg_ok in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
        destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc2). split; [exact He|].
        split; [exists k; rewrite (HL _ (EB _ (in_owned_msg g b s Em))); auto|].
        apply (rw_cells_agree m m' ma _ Hc2 Hmono). intros a Hr2.
        apply (AW b k a (in_owned_msg g b s Em) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { intros Hb2. destruct (Hbuf Hb2) as [Hi Ho]. split.
        - apply (buf_ok_agree_L m m' L L' _ _ _ _ Hi Hmono).
          + intros b0 s0 E. exact (HL b0 (EB _ (in_owned_in g b0 s0 E))).
          + intros b0 s0 k a E Hk Hr2. exact (AW b0 k a (in_owned_in g b0 s0 E) Hk Hr2).
        - apply (buf_ok_agree_L m m' L L' _ _ _ _ Ho Hmono).
          + intros b0 s0 E. exact (HL b0 (EB _ (in_owned_out g b0 s0 E))).
          + intros b0 s0 k a E Hk Hr2. exact (AW b0 k a (in_owned_out g b0 s0 E) Hk Hr2). }
      { unfold gz_strm_ok in *. destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |].
        - destruct Hst as [Hd Hk0]. split; [|exact Hk0].
          apply (FDH m m' L L' (p + 136) z ds Hd); [| exact Hmono|].
          + intros b0 Hb0. apply HL. apply EB. apply in_owned_strm. rewrite Es. exact Hb0.
          + intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
            * apply Ha. left. unfold gz_zs_kept in Hz. lia.
            * assert (Ho : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0).
              exact (AW b0 k a Ho Hk2 Hr2).
        - apply (FIH m m' L L' (p + 136) z st0 Hst); [| exact Hmono|].
          + intros b0 Hb0. apply HL. apply EB. apply in_owned_strm. rewrite Es. exact Hb0.
          + intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
            * apply Ha. left. unfold gz_zs_kept in Hz. lia.
            * assert (Ho : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0).
              exact (AW b0 k a Ho Hk2 Hr2). } }
    split; [exact Hb|]. split; [exact Hm|].
    intros b0 k H0 Hk. rewrite (HL b0 (EB _ H0)) in Hk. exact (Hap b0 k H0 Hk).
  Qed.

  Lemma gz_handle_inv_agree : forall m m' L L' p g,
    GZ_DEFREP_HEAP_FRAME -> GZ_INFREP_HEAP_FRAME -> GZ_RHINV_FRAME -> GZ_WHINV_FRAME ->
    gz_handle_inv m L p g -> Frame.wmono psegsS m m' ->
    (forall b, In b (gz_blks g) -> L' b = L b) ->
    (forall a, gzfp L p g a -> m' (wa a) = m (wa a)) ->
    gz_handle_inv m' L' p g.
  Proof.
    intros m m' L L' p g FDH FIH FR FW (H & Hrd & Hwr) Hmono HL Ha.
    split; [exact (gzrep_agree m m' L L' p g FDH FIH H Hmono HL Ha)|]. split.
    - intros E. exact (FR m m' L L' p g (Hrd E) Hmono HL Ha).
    - intros E. destruct (Hwr E) as [H0 Hw]. split; [exact H0|]. exact (FW m m' L L' p g Hw Hmono HL Ha).
  Qed.
End GzRep.
