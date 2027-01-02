(** * Mg3.MgRRead — gzread on minigzip's read handle keeps the read invariant (       , minigzip S3, 2026-11-03)

    [gzread_ok]: on a handle in one of Mg3.MgRInv's phases with [R] returned so far, gzread(len) (0 < len <= INT_MAX)
    returns -1 with err = Z_MEM_ERROR, or returns the number of bytes [bs] it hands back, at most [len], and the handle
    is again in a phase, now with [R ++ bs] returned.  Every phase keeps [R] followed by [out]'s pending bytes a prefix
    of [x], so every byte gzread ever returns is a prefix of the bytes [F] decodes to ([rph_prefix]).  On the way:
    [gz_decomp_out] / [gz_decomp_user] (gz_decomp to [out] or to the caller's buffer), [gz_fetch_loop_ok],
    [gz_read_loop_ok] (its copy, end-of-file, fetch and direct-inflate arms; COPY never arises). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgWFirst MgWClose MgGzLemmas
  MgIStep MgISess MgRFile MgRLoad MgRInv MgRLook MgRDecomp.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma zlen_lsub_le : forall (l : list Z) o k, 0 <= k -> zlen (lsub l o k) <= k.
Proof. intros l o k H. unfold lsub, zlen. rewrite length_firstn. lia. Qed.

Section RRead.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Variable fd : Z.
(* #2049 (       m15): the read file is named by its inode (MgRFile m11) *)
Variable p : Fs.ino.
Variable F x : list Z.
Hypothesis FM : fmagic F.
Hypothesis R2 : F <> [] -> r2_fit F x.
Hypothesis IS : F <> [] -> istep_fit F.

Local Notation rph := (rph fd F x).

(** Every phase: the bytes returned are a prefix of [x]. *)
Lemma rph_prefix : forall (g : G) off R, rph g off R -> exists t, x = R ++ t.
Proof.
  intros g off R (_ & _ & [(_ & _ & _ & _ & _ & _ & _ & -> & _) | [(_ & _ & _ & _ & (t & Ex) & _)
                           | [(_ & _ & _ & t & Ex) | (_ & _ & _ & _ & t & Ex)]]]).
  - exists x. reflexivity.
  - exists (rpend g ++ t). exact Ex.
  - exists (rpend g ++ t). exact Ex.
  - exists (rpend g ++ t). exact Ex.
Qed.

Lemma rph_errok : forall (g : G) off R, rph g off R -> errok (g_err g).
Proof. intros g off R (_ & H & _). exact H. Qed.

Lemma rph_rcommon : forall (g : G) off R, rph g off R -> rcommon fd g.
Proof. intros g off R (H & _). exact H. Qed.

Lemma rph_past : forall (g : G) off R v, rph g off R -> rph (set_past v g) off R.
Proof. intros g off R v H. exact H. Qed.

Lemma rph_pos : forall (g : G) off R v, rph g off R -> rph (set_pos v g) off R.
Proof. intros g off R v H. exact H. Qed.

(** zlib 1.4 (s2, 2026-11-12): a handle that failed with nothing pending is in the fourth phase. *)
Lemma rph_dead0 : forall (g g0 : G) off0 off R,
  rph g0 off0 R -> rcommon fd g -> g_err g = Z_MEM_ERROR -> rzok g -> x_have (g_x g) = 0 -> 0 <= x_next (g_x g) ->
  rph g off R.
Proof.
  intros g g0 off0 off R H0 Hc He Hz Hx0 Hxn. destruct (rph_prefix g0 off0 R H0) as (t & Ex).
  split; [exact Hc|]. split; [right; right; exact He|]. right. right. right.
  split; [exact He|]. split; [exact Hz|]. split; [exact Hxn|]. split; [rewrite Hx0; lia|].
  exists t. rewrite rpend_have0 by exact Hx0. exact Ex.
Qed.

(** gz_error (which keeps all but err and msg) on a live handle: the phase stays. *)
Lemma rph3_gkE : forall (g g' : G) off R, gkE g' = gkE g -> errok (g_err g') -> rph3 fd F x g off R -> rph3 fd F x g' off R.
Proof.
  intros g g' off R Ek He' (Hc & He & Hph).
  destruct (gkE_inv _ _ Ek) as (Ex' & Em' & Efd' & Esz' & Ew' & Ein' & Eo' & Eh' & Esk' & Es' & Eeof' & Ej' & Eag' & Edr').
  assert (Erp : rpend g' = rpend g) by (unfold rpend; rewrite Eo', Ex'; reflexivity).
  assert (Eia : in_avail g' = in_avail g) by (unfold in_avail; rewrite Ein', Es'; reflexivity).
  assert (Hb' : rbufs g -> rbufs g') by (unfold rbufs, src_off; rewrite Esz', Ein', Eo', Es', Ex'; intros H; exact H).
  split; [unfold rcommon; rewrite Em', Efd', Esk', Ew', Eag'; exact Hc|]. split; [exact He'|].
  destruct Hph as [Hfr | [Hend | Hgz]].
  - left. unfold rfresh in *. rewrite Esz', Eh', Es', Ex', Eeof', Ej', Edr'. exact Hfr.
  - right. left. destruct Hend as (Hb & Hh & Ha & Ho & (t & Ext) & Hz & Hj).
    split; [exact (Hb' Hb)|]. split; [rewrite Eh'; exact Hh|]. split; [rewrite Es'; exact Ha|]. split; [exact Ho|].
    split; [exists t; rewrite Erp; exact Ext|]. split; [rewrite Es'; exact Hz|]. rewrite Ej', Edr'. exact Hj.
  - right. right. destruct Hgz as (Hb & Hh & Hs & t & Ext).
    split; [exact (Hb' Hb)|]. split; [rewrite Eh'; exact Hh|]. split.
    + unfold rsess in *. rewrite Es', Eia, Erp. exact Hs.
    + exists t. rewrite Erp. exact Ext.
Qed.

(** gz_read's copy arm: [k] bytes from [out]'s pending ones.  (zlib 1.4: also in the fourth phase.) *)
Lemma rph_copy : forall (g : G) off R k v,
  rph g off R -> 0 < k <= x_have (g_x g) ->
  rph (set_pos v (set_have (x_have (g_x g) - k) (set_xnext (x_next (g_x g) + k) g))) off
      (R ++ lsub (b_data (g_out g)) (x_next (g_x g)) k).
Proof.
  intros g off R k v (Hc & He & Hph) Hk.
  set (g1 := set_pos v (set_have (x_have (g_x g) - k) (set_xnext (x_next (g_x g) + k) g))).
  assert (Hrp : forall (Hxn : 0 <= x_next (g_x g)),
            rpend g = lsub (b_data (g_out g)) (x_next (g_x g)) k ++ rpend g1).
  { intros Hxn. unfold rpend. unfold g1. cbn [g_x g_out set_pos set_have set_xnext set_x x_have x_next].
    rewrite lsub_split by lia. f_equal. lia. }
  split; [exact Hc|]. split; [exact He|].
  destruct Hph as [(_ & _ & _ & Hx0 & _) | [(Hb & Hh & Ha & Ho & (t & Ex) & Hz & Hj) | [(Hb & Hh & Hs & t & Ex) | Hd]]].
  - lia.
  - pose proof Hb as (Hsz & Hli & Hlo & Hsrc & Hso & Hsb & Hai & Hxn & Hxh).
    right. left. split; [| split; [exact Hh| split; [exact Ha| split; [exact Ho|]]]].
    + split; [exact Hsz|]. split; [exact Hli|]. split; [exact Hlo|]. split; [exact Hsrc|]. split; [exact Hso|].
      split; [exact Hsb|]. split; [exact Hai|]. cbn [g1 g_x set_pos set_have set_xnext set_x x_have x_next].
      split; lia.
    + split; [exists t; rewrite Ex, (Hrp Hxn), <- !app_assoc; reflexivity|]. split; [exact Hz| exact Hj].
  - pose proof Hb as (Hsz & Hli & Hlo & Hsrc & Hso & Hsb & Hai & Hxn & Hxh).
    right. right. left. split; [| split; [exact Hh| split]].
    + split; [exact Hsz|]. split; [exact Hli|]. split; [exact Hlo|]. split; [exact Hsrc|]. split; [exact Hso|].
      split; [exact Hsb|]. split; [exact Hai|]. cbn [g1 g_x set_pos set_have set_xnext set_x x_have x_next].
      split; lia.
    + destruct Hs as (HFn & q & j & ops & i & u & codes & outs & added & Hz & Hrun & Hok & Hops & Hia & Hfed & Hout).
      split; [exact HFn|]. exists q, j, ops, i, u, codes, outs, added.
      split; [exact Hz|]. split; [exact Hrun|]. split; [exact Hok|]. split; [exact Hops|]. split; [exact Hia|].
      split; [exact Hfed|]. rewrite <- Hout, (Hrp Hxn), <- !app_assoc. reflexivity.
    + exists t. rewrite Ex, (Hrp Hxn), <- !app_assoc. reflexivity.
  - destruct Hd as (Hem & Hz & Hxn & Hxh & t & Ex).
    right. right. right. split; [exact Hem|]. split; [exact Hz|].
    cbn [g1 g_x set_pos set_have set_xnext set_x x_have x_next].
    split; [lia|]. split; [lia|].
    exists t. rewrite Ex, (Hrp Hxn), <- !app_assoc. reflexivity.
Qed.

(** gz_decomp to [out] (gz_fetch's GZIP arm).  zlib 1.4 (s2, 2026-11-12): x.have / x.next are stored on every path
    and the result is 0 only at inflate's Z_OK or Z_STREAM_END; at 0 the handle is in a live phase, at -1 it is in
    a phase (the session intact, or the fourth phase after inflate's allocation failed), with what was produced
    pending in [out]. *)
Theorem gz_decomp_out : forall (g : G) (s0 : GSt) (off : Z) (R : list Z),
  rcommon fd g -> errok (g_err g) -> rgzip F x g off R -> x_have (g_x g) = 0 ->
  SALL (rst fd p F s0 off) (gz_decomp gops gfuel (set_nout 0 (set_aout (g_size g * 2) g)) false)
    (fun r s => exists off', rst fd p F s0 off' s /\
       ((snd r = 0 /\ rph3 fd F x (fst (fst r)) off' R) \/ (snd r = -1 /\ rph (fst (fst r)) off' R))).
Proof.
  intros g s0 off R Hc He (Hb & Hh & Hs & t & Ex) Hx0.
  pose proof Hb as (Hsz & Hli & Hlo & Hsrc & Hso & Hsb & Hai & Hxn & Hxh).
  set (ga := set_nout 0 (set_aout (g_size g * 2) g)).
  assert (Hrp0 : rpend g = []) by (unfold rpend; rewrite Hx0; reflexivity).
  assert (Hd : dinv fd F x false R (s_aout (g_strm ga)) ga off []).
  { split; [split; [exact Hc| split; [exact He| split; [exact Hb| exact Hh]]]|].
    split.
    - destruct Hs as (HFn & q & j & ops & i & u & codes & outs & added & Hz & Hrun & Hok & Hops & Hia & Hfed & Hout).
      split; [exact HFn|]. exists q, j, ops, i, u, codes, outs, added.
      split; [exact Hz|]. split; [exact Hrun|]. split; [exact Hok|]. split; [exact Hops|]. split; [exact Hia|].
      split; [exact Hfed|]. rewrite <- Hout, Hrp0. reflexivity.
    - split; [exists t; rewrite Ex, Hrp0; reflexivity|].
      cbn [ga g_strm set_nout set_aout set_strm s_aout s_nout dacct]. rewrite Hsz. unfold GZBUFSIZE.
      split; [lia| split; [reflexivity| lia]]. }
  unfold gz_decomp. cbv zeta. cbn [gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind.
  { exact (gz_decomp_loop_ok vsnprintf gfuel fd p F x R2 IS gfuel ga false [] s0 off R _ (s_aout (g_strm ga)) Z_OK Hd
             (or_introl eq_refl)). }
  intros [[g1 acc] rc]. unfold dpost. cbn [fst snd]. apply SALL_ex_pre. intros off'. cbv iota.
  (* the handle gz_decomp returns but for [how] / [junk]: x.have = what was produced, x.next = its start *)
  set (g3 := set_xnext (s_nout (g_strm (set_have (s_aout (g_strm ga) - s_aout (g_strm g1)) g1))
                        - (s_aout (g_strm ga) - s_aout (g_strm g1)))
               (set_have (s_aout (g_strm ga) - s_aout (g_strm g1)) g1)).
  assert (TAIL : forall (Hn0 : 0 <= s_nout (g_strm g1)) (Hna : s_nout (g_strm g1) + s_aout (g_strm g1) = 2 * GZBUFSIZE),
            rpend g3 = dprod false g1 [] /\ x_next (g_x g3) = 0 /\ x_have (g_x g3) = s_nout (g_strm g1)).
  { intros Hn0 Hna.
    assert (Ehave : s_aout (g_strm ga) - s_aout (g_strm g1) = s_nout (g_strm g1)).
    { cbn [ga g_strm set_nout set_aout set_strm s_aout]. rewrite Hsz. lia. }
    unfold rpend, dprod, g3. cbn [g_x g_out g_strm set_xnext set_have set_x x_next x_have s_nout].
    rewrite Ehave, Z.sub_diag. split; [reflexivity| split; reflexivity]. }
  apply SALL_hypC. intros [(Ho & Hrcl) | (Erc & Hdd)].
  - (* the session is intact *)
    destruct Ho as ((Hc1 & He1 & Hb1 & Hh1) & (t1 & Ex1) & Hao1 & (-> & Hn0 & Hna) & Hfin).
    pose proof Hb1 as (Hsz1 & Hli1 & Hlo1 & Hsrc1 & Hso1 & Hsb1 & Hai1 & Hxn1 & Hxh1).
    destruct (TAIL Hn0 Hna) as (Erp & Exn3 & Exh3).
    assert (Px : x = R ++ rpend g3 ++ t1) by (rewrite Erp; exact Ex1).
    assert (Hb3 : rbufs g3).
    { split; [exact Hsz1|]. split; [exact Hli1|]. split; [exact Hlo1|]. split; [exact Hsrc1|]. split; [exact Hso1|].
      split; [exact Hsb1|]. split; [exact Hai1|]. rewrite Exn3, Exh3. lia. }
    destruct (rc =? Z_STREAM_END) eqn:Ese; cbv iota.
    + (* the stream ended: LOOK, junk 0 *)
      try rewrite Ese in Hfin. destruct Hfin as (Ha1 & Ho1 & Hzf).
      apply SALL_ret. intros s Hs1. exists off'. split; [exact Hs1|]. left. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hc1|]. split; [exact He1|]. right. left.
      split; [exact Hb3|]. split; [reflexivity|]. split; [exact Ha1|]. split; [exact Ho1|].
      split; [exists t1; exact Px|].
      split; [exact Hzf| left; reflexivity].
    + (* the session goes on; 0 at Z_OK, else -1 *)
      try rewrite Ese in Hfin.
      assert (Hg3 : rgzip F x g3 off' R).
      { split; [exact Hb3|]. split; [exact Hh1|]. split.
        - unfold rsess. rewrite Erp. exact Hfin.
        - exists t1. exact Px. }
      destruct (rc =? Z_OK); cbv iota;
        (apply SALL_ret; intros s Hs1; exists off'; split; [exact Hs1|]; cbn [fst snd]).
      * left. split; [reflexivity|]. split; [exact Hc1|]. split; [exact He1|]. right. right. exact Hg3.
      * right. split; [reflexivity|]. split; [exact Hc1|]. split; [exact He1|]. right. right. left. exact Hg3.
  - (* inflate's allocation failed: err = Z_MEM_ERROR, what was produced is pending *)
    destruct Hdd as (Hc1 & He1 & Hz1 & (t1 & Ex1) & Hao1 & (-> & Hn0 & Hna) & Hxn1).
    destruct (TAIL Hn0 Hna) as (Erp & Exn3 & Exh3).
    assert (Px : x = R ++ rpend g3 ++ t1) by (rewrite Erp; exact Ex1).
    rewrite Erc. replace (Z_MEM_ERROR =? Z_STREAM_END) with false by reflexivity. cbv iota.
    replace (Z_MEM_ERROR =? Z_OK) with false by reflexivity. cbv iota.
    apply SALL_ret. intros s Hs1. exists off'. split; [exact Hs1|]. right. cbn [fst snd]. split; [reflexivity|].
    split; [exact Hc1|]. split; [right; right; exact He1|]. right. right. right.
    split; [exact He1|]. split; [exact Hz1|].
    split; [change (0 <= x_next (g_x g3)); rewrite Exn3; lia|].
    split; [change (0 <= x_have (g_x g3)); rewrite Exh3; exact Hn0|].
    exists t1. exact Px.
Qed.

(** gz_decomp to the caller's buffer (gz_read's large-len GZIP arm).  zlib 1.4 (s2, 2026-11-12): as [gz_decomp_out];
    x.have counts the bytes delivered on every path. *)
Theorem gz_decomp_user : forall (g : G) (s0 : GSt) (off : Z) (R : list Z) (k : Z),
  rcommon fd g -> errok (g_err g) -> rgzip F x g off R -> x_have (g_x g) = 0 -> 0 < k <= 2 ^ 31 ->
  SALL (rst fd p F s0 off) (gz_decomp gops gfuel (set_aout k g) true)
    (fun r s => exists off', rst fd p F s0 off' s
       /\ x_have (g_x (fst (fst r))) = zlen (snd (fst r)) /\ zlen (snd (fst r)) <= k
       /\ ((snd r = 0 /\ rph3 fd F x (set_have 0 (fst (fst r))) off' (R ++ snd (fst r)))
           \/ (snd r = -1 /\ rph (set_have 0 (fst (fst r))) off' (R ++ snd (fst r))))).
Proof.
  intros g s0 off R k Hc He (Hb & Hh & Hs & t & Ex) Hx0 Hk.
  assert (Hrp0 : rpend g = []) by (unfold rpend; rewrite Hx0; reflexivity).
  assert (Hd : dinv fd F x true R k (set_aout k g) off []).
  { split; [split; [exact Hc| split; [exact He| split; [exact Hb| exact Hh]]]|].
    split.
    - destruct Hs as (HFn & q & j & ops & i & u & codes & outs & added & Hz & Hrun & Hok & Hops & Hia & Hfed & Hout).
      split; [exact HFn|]. exists q, j, ops, i, u, codes, outs, added.
      split; [exact Hz|]. split; [exact Hrun|]. split; [exact Hok|]. split; [exact Hops|]. split; [exact Hia|].
      split; [exact Hfed|]. rewrite <- Hout, Hrp0. reflexivity.
    - split; [exists t; rewrite Ex, Hrp0; reflexivity|].
      cbn [g_strm set_aout set_strm s_aout dacct]. split; [exact Hk| change (zlen (@nil Z)) with 0; lia]. }
  unfold gz_decomp. cbv zeta. cbn [gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind.
  { exact (gz_decomp_loop_ok vsnprintf gfuel fd p F x R2 IS gfuel (set_aout k g) true [] s0 off R k
             (s_aout (g_strm (set_aout k g))) Z_OK Hd (or_introl eq_refl)). }
  intros [[g1 acc] rc]. unfold dpost. cbn [fst snd]. apply SALL_ex_pre. intros off'. cbv iota.
  change (s_aout (g_strm (set_aout k g))) with k.
  apply SALL_hypC. intros [(Ho & Hrcl) | (Erc & Hdd)].
  - (* the session is intact *)
    destruct Ho as ((Hc1 & He1 & Hb1 & Hh1) & (t1 & Ex1) & Hao1 & Hac1 & Hfin).
    cbn [dacct dprod] in Hac1, Ex1, Hfin.
    pose proof Hb1 as (Hsz1 & Hli1 & Hlo1 & Hsrc1 & Hso1 & Hsb1 & Hai1 & Hxn1 & Hxh1).
    assert (Hzacc : 0 <= zlen acc) by (unfold zlen; lia).
    assert (Hb3 : forall (v : Z) (h : G), h = set_have v g1 \/ h = set_how LOOK (set_junk 0 (set_have v g1)) ->
              rbufs (set_have 0 h)).
    { intros v h [-> | ->]; (split; [exact Hsz1|]; split; [exact Hli1|]; split; [exact Hlo1|]; split; [exact Hsrc1|];
        split; [exact Hso1|]; split; [exact Hsb1|]; split; [exact Hai1|]; split; [exact Hxn1| cbn; lia]). }
    destruct (rc =? Z_STREAM_END) eqn:Ese; cbv iota.
    + (* the stream ended *)
      try rewrite Ese in Hfin. destruct Hfin as (Ha1 & Ho1 & Hzf).
      apply SALL_ret. intros s Hs1. exists off'. split; [exact Hs1|]. cbn [fst snd].
      split; [cbn; lia|]. split; [lia|]. left. split; [reflexivity|].
      split; [exact Hc1|]. split; [exact He1|]. right. left.
      split; [exact (Hb3 (k - s_aout (g_strm g1)) _ (or_intror eq_refl))|]. split; [reflexivity|].
      split; [exact Ha1|]. split; [exact Ho1|].
      split; [exists t1; rewrite rpend_have0 by reflexivity; rewrite <- app_assoc; exact Ex1|].
      split; [exact Hzf| left; reflexivity].
    + (* the session goes on; 0 at Z_OK, else -1 *)
      try rewrite Ese in Hfin.
      assert (Hg3 : rgzip F x (set_have 0 (set_have (k - s_aout (g_strm g1)) g1)) off' (R ++ acc)).
      { split; [exact (Hb3 (k - s_aout (g_strm g1)) _ (or_introl eq_refl))|]. split; [exact Hh1|]. split.
        - destruct Hfin as (HFn & q & j & ops & i & u & codes & outs & added & Hz & Hrun & Hok & Hops & Hia & Hfed
                            & Hout).
          split; [exact HFn|]. exists q, j, ops, i, u, codes, outs, added.
          split; [exact Hz|]. split; [exact Hrun|]. split; [exact Hok|]. split; [exact Hops|]. split; [exact Hia|].
          split; [exact Hfed|]. rewrite rpend_have0 by reflexivity. rewrite app_nil_r. exact Hout.
        - exists t1. rewrite rpend_have0 by reflexivity. rewrite <- app_assoc. exact Ex1. }
      destruct (rc =? Z_OK); cbv iota;
        (apply SALL_ret; intros s Hs1; exists off'; split; [exact Hs1|]; cbn [fst snd];
         split; [cbn; lia|]; split; [lia|]).
      * left. split; [reflexivity|]. split; [exact Hc1|]. split; [exact He1|]. right. right. exact Hg3.
      * right. split; [reflexivity|]. split; [exact Hc1|]. split; [exact He1|]. right. right. left. exact Hg3.
  - (* inflate's allocation failed: the bytes delivered so far are kept *)
    destruct Hdd as (Hc1 & He1 & Hz1 & (t1 & Ex1) & Hao1 & Hac1 & Hxn1).
    cbn [dacct dprod] in Hac1, Ex1.
    assert (Hzacc : 0 <= zlen acc) by (unfold zlen; lia).
    rewrite Erc. replace (Z_MEM_ERROR =? Z_STREAM_END) with false by reflexivity. cbv iota.
    replace (Z_MEM_ERROR =? Z_OK) with false by reflexivity. cbv iota.
    apply SALL_ret. intros s Hs1. exists off'. split; [exact Hs1|]. cbn [fst snd].
    split; [cbn; lia|]. split; [lia|]. right. split; [reflexivity|].
    split; [exact Hc1|]. split; [right; right; exact He1|]. right. right. right.
    split; [exact He1|]. split; [exact Hz1|]. split; [exact Hxn1|]. split; [cbn; lia|].
    exists t1. rewrite rpend_have0 by reflexivity. rewrite <- app_assoc. exact Ex1.
Qed.

(** gz_fetch's loop, from a live phase with nothing pending.  zlib 1.4 (s2, 2026-11-12): at 0 the handle is in a
    live phase; at -1 it is in a phase (gz_look's failure: the fourth phase with nothing pending; gz_decomp's: see
    [gz_decomp_out]). *)
Theorem gz_fetch_loop_ok : forall (n : nat) (g : G) (s0 : GSt) (off : Z) (R : list Z),
  rph3 fd F x g off R -> x_have (g_x g) = 0 ->
  SALL (rst fd p F s0 off) (gz_fetch_loop gops gfuel n g)
    (fun r s => exists off', rst fd p F s0 off' s /\
       ((snd r = 0 /\ rph3 fd F x (fst r) off' R) \/ (snd r = -1 /\ rph (fst r) off' R))).
Proof.
  induction n as [|n IH]; intros g s0 off R Hph Hx0.
  { cbn [gz_fetch_loop]. apply SALL_unr. }
  cbn [gz_fetch_loop]. cbn [gbind gret gunr gr_opsMg gzopsMg].
  pose proof (rph3_rph fd F x g off R Hph) as Hph4.
  eapply SALL_bind with (Q := fun r s => exists off1, rst fd p F s0 off1 s /\
       ((snd (fst r) = -1 /\ snd r = true /\ rph (fst (fst r)) off1 R)
        \/ (snd (fst r) = 0 /\ rph3 fd F x (fst (fst r)) off1 R))).
  { pose proof Hph as (Hc & He & [Hfr | [Hend | Hgz]]).
    - pose proof Hfr as (_ & Hh & _). replace (g_how g =? LOOK) with true by (rewrite Hh; reflexivity). cbv iota.
      eapply SALL_bind; [exact (gz_look_fresh vsnprintf gfuel fd p F x FM g s0 off R Hc He Hfr)|].
      intros [ga ra]. unfold look_post. cbn [fst snd]. apply SALL_ex_pre. intros off1.
      apply SALL_hypC. intros [(-> & Hc' & He' & Hz' & Hx' & Hn') | (-> & Hph')].
      + cbn [Z.eqb]. cbv iota. apply SALL_ret. intros s Hs. exists off1. split; [exact Hs|]. left. cbn [fst snd].
        split; [reflexivity| split; [reflexivity|]].
        exact (rph_dead0 ga g off off1 R Hph4 Hc' He' Hz' Hx' Hn').
      + cbn [Z.eqb]. cbv iota. destruct (g_how ga =? LOOK); cbv iota;
          (apply SALL_ret; intros s Hs; exists off1; split; [exact Hs| right; cbn [fst snd]; split; [reflexivity| exact Hph']]).
    - pose proof Hend as (_ & Hh & _). replace (g_how g =? LOOK) with true by (rewrite Hh; reflexivity). cbv iota.
      eapply SALL_bind; [exact (gz_look_ended vsnprintf gfuel fd p F x g s0 off R Hc He Hend Hx0)|].
      intros [ga ra]. unfold look_post. cbn [fst snd]. apply SALL_ex_pre. intros off1.
      apply SALL_hypC. intros [(-> & Hc' & He' & Hz' & Hx' & Hn') | (-> & Hph')].
      + cbn [Z.eqb]. cbv iota. apply SALL_ret. intros s Hs. exists off1. split; [exact Hs|]. left. cbn [fst snd].
        split; [reflexivity| split; [reflexivity|]].
        exact (rph_dead0 ga g off off1 R Hph4 Hc' He' Hz' Hx' Hn').
      + cbn [Z.eqb]. cbv iota. destruct (g_how ga =? LOOK); cbv iota;
          (apply SALL_ret; intros s Hs; exists off1; split; [exact Hs| right; cbn [fst snd]; split; [reflexivity| exact Hph']]).
    - pose proof Hgz as (_ & Hh & _).
      replace (g_how g =? LOOK) with false by (rewrite Hh; reflexivity).
      replace (g_how g =? COPY) with false by (rewrite Hh; reflexivity).
      replace (g_how g =? GZIP) with true by (rewrite Hh; reflexivity).  (* 1.4: the GZIP test is explicit *)
      cbv iota zeta.
      eapply SALL_bind; [exact (gz_decomp_out g s0 off R Hc He Hgz Hx0)|].
      intros [[gb ob] rb]. cbv beta. cbn [fst snd]. apply SALL_ex_pre. intros off1.
      apply SALL_hypC. intros [(-> & Hph') | (-> & Hph')].
      + cbn [Z.eqb]. cbv iota. apply SALL_ret. intros s Hs. exists off1. split; [exact Hs|]. right.
        cbn [fst snd]. split; [reflexivity| exact Hph'].
      + cbn [Z.eqb]. cbv iota. apply SALL_ret. intros s Hs. exists off1. split; [exact Hs|]. left. cbn [fst snd].
        split; [reflexivity| split; [reflexivity| exact Hph']]. }
  intros [[g1 r1] dn]. cbv beta. cbn [fst snd]. apply SALL_ex_pre. intros off1.
  apply SALL_hypC. intros [(-> & -> & Hph1) | (-> & Hph1)].
  { cbv iota. apply SALL_ret. intros s Hs. exists off1. split; [exact Hs|]. right. cbn [fst snd].
    split; [reflexivity| exact Hph1]. }
  destruct dn; cbv iota.
  { apply SALL_ret. intros s Hs. exists off1. split; [exact Hs|]. left. cbn [fst snd]. split; [reflexivity| exact Hph1]. }
  destruct ((x_have (g_x g1) =? 0) && ((g_eof g1 =? 0) || negb (s_ain (g_strm g1) =? 0))) eqn:Ec; cbv iota.
  - apply andb_true_iff in Ec as [Ec _]. apply Z.eqb_eq in Ec. exact (IH g1 s0 off1 R Hph1 Ec).
  - apply SALL_ret. intros s Hs. exists off1. split; [exact Hs|]. left. cbn [fst snd]. split; [reflexivity| exact Hph1].
Qed.

(** gz_read's loop: [acc] is what this gzread returned so far.  zlib 1.4 (s2, 2026-11-12): the loop is entered from a
    live phase, or from any phase with output pending (after an error what is pending is delivered, then the loop
    stops); a failed fetch stops it only when it left no output; the handle it returns is in a phase. *)
Theorem gz_read_loop_ok : forall (n : nat) (g : G) (len : Z) (acc : list Z) (s0 : GSt) (off : Z) (R : list Z)
    (LEN : Z),
  (rph3 fd F x g off (R ++ acc) \/ (rph g off (R ++ acc) /\ x_have (g_x g) <> 0)) ->
  0 < len <= INT_MAX -> zlen acc + len <= LEN ->
  SALL (rst fd p F s0 off) (gz_read_loop gops gfuel n g len acc)
    (fun r s => exists off', rst fd p F s0 off' s /\ zlen (snd (fst r)) <= LEN
                             /\ rph (fst (fst r)) off' (R ++ snd (fst r))).
Proof.
  induction n as [|n IH]; intros g len acc s0 off R LEN Hin Hlen Hacc.
  { cbn [gz_read_loop]. apply SALL_unr. }
  cbn [gz_read_loop]. cbv zeta. cbn [gbind gret gunr gr_opsMg gzopsMg].
  assert (Hza : 0 <= zlen acc) by (unfold zlen; lia).
  assert (Hph : rph g off (R ++ acc))
    by (destruct Hin as [H | [H _]]; [exact (rph3_rph fd F x g off _ H)| exact H]).
  destruct (x_have (g_x g) =? 0) eqn:Eh; cbn [negb]; cbv iota.
  2:{ (* copy from [out] *)
    apply Z.eqb_neq in Eh.
    assert (Hxh : 0 <= x_have (g_x g)).
    { destruct Hph as (_ & _ & [(_ & _ & _ & E & _) | [((_ & _ & _ & _ & _ & _ & _ & _ & H) & _) |
                                 [((_ & _ & _ & _ & _ & _ & _ & _ & H) & _) | (_ & _ & _ & H & _)]]]); lia. }
    set (k1 := Z.min (Z.min len UINT_MAX) (x_have (g_x g))).
    assert (Hk1 : 0 < k1 <= x_have (g_x g) /\ k1 <= len) by (unfold k1, UINT_MAX; lia).
    pose proof (rph_copy g off (R ++ acc) k1 (x_pos (g_x g) + k1) Hph ltac:(lia)) as Hph1.
    rewrite <- app_assoc in Hph1.
    pose proof (zlen_lsub_le (b_data (g_out g)) (x_next (g_x g)) k1 ltac:(lia)) as Hbs.
    (* 1.4: stop after the copy when all is delivered or err is set *)
    match goal with |- SALL _ (if ?c then _ else _) _ => destruct c eqn:El end; cbv iota.
    - apply SALL_ret. intros s Hs. exists off. split; [exact Hs|]. cbn [fst snd].
      split; [rewrite zlen_app'; lia| exact Hph1].
    - apply orb_false_iff in El as [El Eerr]. apply Z.eqb_neq in El. apply negb_false_iff, Z.eqb_eq in Eerr.
      assert (Eg : g_err g = Z_OK) by exact Eerr.
      apply (IH _ (len - k1) (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) k1) s0 off R LEN); [| lia|].
      + left. apply (rph_live fd F x _ off _ Hph1). intros Hm.
        assert (Hm' : g_err g = Z_MEM_ERROR) by exact Hm.
        rewrite Eg in Hm'. unfold Z_OK, Z_MEM_ERROR in Hm'. lia.
      + rewrite zlen_app'. lia. }
  apply Z.eqb_eq in Eh.
  assert (Hph3 : rph3 fd F x g off (R ++ acc)) by (destruct Hin as [H | [_ H]]; [exact H| contradiction]).
  destruct (negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0)) eqn:Eeof; cbv iota.
  { (* at the end of the file: (1.4) "unexpected end of file" inside a member with no error yet *)
    eapply SALL_bind with (Q := fun g' s => rst fd p F s0 off s /\ rph3 fd F x g' off (R ++ acc)).
    - destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)); cbv iota.
      + eapply SALL_mono.
        { apply (SALL_gq_stable _ _ (fun g' _ => gkE g' = gkE g /\ (g_err g' = Z_BUF_ERROR \/ g_err g' = Z_MEM_ERROR)));
            [intros s s' Hq Hs; exact (rst_gq fd p F s0 off s s' Hq Hs)|].
          intros s1. apply gz_error_buf. }
        intros g' s (Hs & Ek & Ee'). split; [exact Hs|].
        exact (rph3_gkE g g' off (R ++ acc) Ek (errok_be _ Ee') Hph3).
      + apply SALL_ret. intros s Hs. split; [exact Hs| exact Hph3].
    - intros g'. cbv beta. apply SALL_hypC. intros Hph'. apply SALL_ret. intros s Hs. exists off.
      split; [exact Hs|]. cbn [fst snd]. split; [lia| exact (rph3_rph fd F x g' off _ Hph')]. }
  destruct ((g_how g =? LOOK) || (Z.min len UINT_MAX <? g_size g * 2)) eqn:Ef; cbv iota.
  { (* gz_fetch: (1.4) -1 at once after a serious error (again is 0) *)
    unfold gz_fetch. pose proof Hph3 as (Hc & He & _). pose proof Hc as (_ & _ & _ & _ & Hag).
    rewrite Hag. cbn [Z.eqb]. rewrite andb_true_r.
    destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Enok; cbv iota.
    - (* err = Z_MEM_ERROR: -1 with nothing pending: gz_read stops *)
      eapply SALL_bind with (Q := fun r s => r = (g, -1) /\ rst fd p F s0 off s).
      { apply SALL_ret. intros s Hs. split; [reflexivity| exact Hs]. }
      intros [g1 r1]. cbv beta iota. apply SALL_pure_l. intros E. injection E as -> ->.
      cbn [Z.eqb andb]. rewrite Eh. cbn [Z.eqb]. cbv iota.
      apply SALL_ret. intros s Hs. exists off. split; [exact Hs|]. cbn [fst snd]. split; [lia| exact Hph].
    - eapply SALL_bind; [exact (gz_fetch_loop_ok gfuel g s0 off (R ++ acc) Hph3 Eh)|].
      intros [g1 r1]. cbv beta. cbn [fst snd]. apply SALL_ex_pre. intros off1.
      apply SALL_hypC. intros [(-> & Hph1) | (-> & Hph1)].
      + cbn [Z.eqb andb]. cbv iota. exact (IH g1 len acc s0 off1 R LEN (or_introl Hph1) Hlen Hacc).
      + cbn [Z.eqb andb]. destruct (x_have (g_x g1) =? 0) eqn:Eh1; cbv iota.
        * apply SALL_ret. intros s Hs. exists off1. split; [exact Hs|]. cbn [fst snd]. split; [lia| exact Hph1].
        * apply Z.eqb_neq in Eh1. exact (IH g1 len acc s0 off1 R LEN (or_intror (conj Hph1 Eh1)) Hlen Hacc). }
  (* large len, GZIP: inflate into the caller's buffer *)
  pose proof Hph3 as (Hc & He & Hphs).
  assert (Hgz : rgzip F x g off (R ++ acc)).
  { destruct Hphs as [(_ & Hh & _) | [(_ & Hh & _) | Hg]]; [| | exact Hg];
      rewrite Hh in Ef; discriminate Ef. }
  pose proof Hgz as (_ & Hh & _).
  replace (g_how g =? COPY) with false by (rewrite Hh; reflexivity). cbv iota.
  eapply SALL_bind.
  { exact (gz_decomp_user g s0 off (R ++ acc) (Z.min len UINT_MAX) Hc He Hgz Eh
             ltac:(unfold UINT_MAX, INT_MAX in *; lia)). }
  intros [[g1 got] r1]. cbv beta. cbn [fst snd]. apply SALL_ex_pre. intros off1.
  apply SALL_hypC. intros (Ehv & Hgot & Hres). rewrite Ehv.
  assert (Hzg : 0 <= zlen got) by (unfold zlen; lia).
  destruct Hres as [(-> & Hph1) | (-> & Hph1)].
  - (* 0: go on unless all is delivered *)
    assert (Hph2 : rph3 fd F x (set_pos (x_pos (g_x g1) + zlen got) (set_have 0 g1)) off1 (R ++ acc ++ got))
      by (rewrite app_assoc; exact Hph1).
    cbn [Z.eqb]. rewrite orb_false_r.
    destruct (len - zlen got =? 0) eqn:El; cbv iota.
    + apply SALL_ret. intros s Hs. exists off1. split; [exact Hs|]. cbn [fst snd].
      split; [rewrite zlen_app'; unfold UINT_MAX in Hgot; lia| exact (rph3_rph fd F x _ off1 _ Hph2)].
    + apply Z.eqb_neq in El.
      apply (IH _ (len - zlen got) (acc ++ got) s0 off1 R LEN (or_introl Hph2)); [unfold UINT_MAX in Hgot; lia|].
      rewrite zlen_app'. unfold UINT_MAX in Hgot. lia.
  - (* -1: stop; what was delivered is kept *)
    assert (Hph2 : rph (set_pos (x_pos (g_x g1) + zlen got) (set_have 0 g1)) off1 (R ++ acc ++ got))
      by (rewrite app_assoc; exact Hph1).
    cbn [Z.eqb]. rewrite orb_true_r. cbv iota.
    apply SALL_ret. intros s Hs. exists off1. split; [exact Hs|]. cbn [fst snd].
    split; [rewrite zlen_app'; unfold UINT_MAX in Hgot; lia| exact Hph2].
Qed.

(** gzread(file, buf, len).  zlib 1.4 (s2, 2026-11-12): the statement is the 1.3.1 one ([rph] now has its fourth
    phase).  The entry test passes a handle with a serious error while output is pending; read_unstall is the
    identity (again is 0); the stall arm is never taken. *)
Theorem gzread_ok : forall (g : G) (s0 : GSt) (off : Z) (R : list Z) (len : Z),
  rph g off R -> 0 < len <= INT_MAX ->
  SALL (rst fd p F s0 off) (gzread gops gfuel (Some g) len)
    (fun r s => exists off' g', rst fd p F s0 off' s /\ fst (fst r) = Some g' /\
       ((snd (fst r) = -1 /\ rcommon fd g' /\ g_err g' = Z_MEM_ERROR /\ rzok g')
        \/ (snd (fst r) = zlen (snd r) /\ zlen (snd r) <= len /\ rph g' off' (R ++ snd r)))).
Proof.
  intros g s0 off R len Hph Hlen.
  pose proof Hph as (Hc & He & _). pose proof Hc as (Hm & Hfd & Hsk & Hw & Hag).
  unfold gzread. cbn [gbind gret gunr gr_opsMg gzopsMg].
  destruct (not_reading g) eqn:Enr; cbv iota.
  { apply SALL_ret. intros s Hs. exists off, g. split; [exact Hs|]. split; [reflexivity|]. left. cbn [fst snd].
    split; [reflexivity| split; [exact Hc| split; [| exact (rph_rzok fd F x g off R Hph)]]].
    unfold not_reading, read_blocked in Enr. rewrite Hm in Enr.
    destruct He as [E|[E|E]]; [rewrite E in Enr; discriminate Enr| rewrite E in Enr; discriminate Enr| exact E]. }
  replace (len >? INT_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT_MAX in *; lia).
  (* read_unstall: again is 0 *)
  unfold read_unstall. rewrite Hag. cbn [Z.eqb negb gbind gret gunr gr_opsMg gzopsMg]. cbv iota.
  eapply SALL_bind with (Q := fun g0 s => g0 = g /\ rst fd p F s0 off s).
  { apply SALL_ret. intros s Hs. split; [reflexivity| exact Hs]. }
  intros g0. cbv beta. apply SALL_pure_l. intros ->. cbv iota.
  unfold gz_read. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
  unfold gz_skip_pending. rewrite Hsk. cbn [Z.eqb negb gbind gret gunr gr_opsMg gzopsMg]. cbv iota.
  eapply SALL_bind with (Q := fun r s => exists off', rst fd p F s0 off' s /\ zlen (snd r) <= len
                                          /\ rph (fst r) off' (R ++ snd r)).
  { eapply SALL_bind with (Q := fun r s => r = (g, 0) /\ rst fd p F s0 off s).
    { apply SALL_ret. intros s Hs. split; [reflexivity| exact Hs]. }
    intros [g0 r0]. cbv beta. apply SALL_pure_l. intros E. injection E as -> ->. cbn [Z.eqb]. cbv iota.
    eapply SALL_bind.
    { apply (gz_read_loop_ok gfuel g len [] s0 off R len); [| exact Hlen| change (zlen (@nil Z)) with 0; lia].
      rewrite app_nil_r.
      destruct (x_have (g_x g) =? 0) eqn:Eh0.
      - (* nothing pending: the entry test passed, so err is not serious: a live phase *)
        left. apply (rph_live fd F x g off R Hph). intros Hmem.
        unfold not_reading, read_blocked in Enr. rewrite Hm, Hmem, Hag, Eh0 in Enr. discriminate Enr.
      - right. split; [exact Hph| apply Z.eqb_neq; exact Eh0]. }
    intros [[g2 got] lft]. cbv beta. cbn [fst snd]. apply SALL_ex_pre. intros off1.
    apply SALL_hypC. intros (Hgot & Hph2).
    apply SALL_ret. intros s Hs. exists off1. split; [exact Hs|]. cbn [fst snd]. split; [exact Hgot|].
    destruct (negb (lft =? 0) && negb (g_eof g2 =? 0)); [exact (rph_past g2 off1 _ 1 Hph2)| exact Hph2]. }
  intros [g1 got]. cbv beta iota zeta. cbn [fst snd]. apply SALL_ex_pre. intros off1.
  apply SALL_hypC. intros (Hgot & Hph1).
  pose proof (rph_rcommon g1 off1 _ Hph1) as (_ & _ & _ & _ & Hag1).
  destruct ((zlen got =? 0) && negb ((g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR))) eqn:Ek; cbv iota.
  - apply andb_true_iff in Ek as [Ez Eok]. apply negb_true_iff in Eok.
    assert (He1 : g_err g1 = Z_MEM_ERROR).
    { destruct (rph_errok g1 off1 _ Hph1) as [E|[E|E]]; [rewrite E in Eok; discriminate Eok|
        rewrite E in Eok; discriminate Eok| exact E]. }
    apply SALL_ret. intros s Hs. exists off1, g1. split; [exact Hs|]. split; [reflexivity|]. left. cbn [fst snd].
    split; [reflexivity| split; [exact (rph_rcommon g1 off1 _ Hph1)| split; [exact He1|
      exact (rph_rzok fd F x g1 off1 _ Hph1)]]].
  - (* 1.4: the stall arm needs again <> 0; it is 0 *)
    rewrite Hag1. cbn [Z.eqb negb]. rewrite andb_false_r. cbv iota.
    apply SALL_ret. intros s Hs. exists off1, g1. split; [exact Hs|]. split; [reflexivity|]. right. cbn [fst snd].
    split; [reflexivity| split; [exact Hgot| exact Hph1]].
Qed.

End RRead.
