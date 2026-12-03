(* SPDX-License-Identifier: MIT *)
(** * GzU.UPLook (UBSan image, zlib 1.4 port) — ported from GzR.PLook — gz_look's contract on the empty-file paths

    [GzReadContracts.gz_look_stmt] on gzio's image, from the segments of [GzR.RLook] and the callees'
    contracts: [GzCallees] (malloc, free, gfresh), [GzReadCallsG.iinit2_specS] (1.4: the stream 8-aligned, from
    [law_owned_align]), [GzReadCallsG.ireset_spec]
    (1.4: a 'G' handle's first look resets the stream), [GzContracts.gz_error_stmt] and gz_avail's own contract
    ([GzReadContracts.gz_avail_stmt], proved in [GzR.PAvail]).  Section hypotheses beyond [env_laws] as in
    [GzR.PAvail], plus [rd_frame]: a call that frames the client leaves the file behind the handle at its end
    (read, malloc and free do not touch it).
    1.4's gz_look tests direct and junk once the buffers exist ([pl_tst], from both the entry with size <> 0 and
    inflateInit2's Z_OK return): auto-detect (junk -1, direct not -1) reads with gz_avail and returns on the empty
    input; a later member (junk 0) waits with gz_avail at the second call site; a 'G' handle (direct -1, junk -1)
    resets the stream and goes to GZIP with junk 0 ([pl_reset_call], the handle [LookKit14.reset_of]). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiInit2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzReadCalls GzRFrame RAvail RLook PAvail
  GzReadCallsG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap UReadCalls UGiPcs URLook UPAvailKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma kit_disj_forall : forall W a n, Forall (fun jv => a + n <= fst jv \/ snd jv <= a) W -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n H; cbn; [exact I|].
  apply Forall_cons_iff in H. destruct H as [H1 H2]. cbn [fst snd] in H1. split; [lia| apply IH; exact H2].
Qed.

Section Kit.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Local Notation own := (owned dblocks iblocks).

Lemma kit_kx_owned : forall O sp Kx, owned_in addr O Kx -> kx_off addr O sp Kx.
Proof.
  intros O sp Kx H. unfold kx_off, owned_in in *. eapply Forall_impl; [| exact H].
  intros iv Hiv. left. constructor; [exact Hiv| constructor].
Qed.

(** The handle an inflateReset arm returns, from the handle [g] it starts with and the reset stream state [i]. *)
Definition reset_of (g : G) (i : IS) : G :=
  set_direct 0 (set_junk (if g_junk g =? -1 then 0 else 1) (set_how GZIP (set_z (ZInf i) g))).

Ltac kit_rec g :=
  destruct g as [gself [gxh gxn gxp] gmode gfd gpath gsize gwant [gip gid] [gop god] gdirect gjunk ghow gagain gstart
                 geof gpast glevel gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [reset_of set_z set_strm set_direct set_junk set_how g_self g_x g_mode g_fd g_path g_size g_want g_in g_out
       g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm
       s_src s_ain s_nout s_aout s_z b_ptr b_data x_have x_next x_pos] in *.

Lemma own_reset : forall (g : G) i i', s_z (g_strm g) = ZInf i -> iblocks i' = iblocks i ->
  own (Some (reset_of g i')) = own (Some g).
Proof.
  intros g i i' Hz Hb. cbn [owned]. unfold gz_allocs, gz_owned, z_allocs. kit_rec g. subst gz.
  rewrite Hb. reflexivity.
Qed.

Lemma ok_reset : forall (g : G) i, gz_ok g -> g_mode g = GZ_READ -> gz_ok (reset_of g i).
Proof.
  intros g i H Hm. unfold gz_ok, out_live, in_int in *. kit_rec g. subst gmode.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & Hag).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ (conj _ (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - unfold GZIP. lia.
  - intros [Hs _]. apply H23. split; [exact Hs| left; reflexivity].
Qed.

Lemma fields_reset : forall (g : G) i inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (reset_of g i) inp outp nxt start skip ni no GZIP eof past rst ao.
Proof.
  intros g i inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8) Hm.
  unfold out_live, comp_live in *. kit_rec g. subst gmode.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
  - exact F1.
  - intros [Hs _]. exact (F2 (conj Hs (or_introl eq_refl))).
  - intros [Hs _] Hh. exact (F3 (conj Hs (or_introl eq_refl)) Hh).
  - intros Hm. destruct (F4 Hm) as (E1 & _ & E3 & E4). exact (conj E1 (conj eq_refl (conj E3 E4))). - exact F5. - exact F6. - exact F7.
  - intros (_ & Hw & _). exfalso. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
  -
    intros Hw. exfalso. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
Qed.

(** The empty-read invariant after a 'G' handle's first look (junk -1 to 0). *)
Lemma er_reset : forall (g : G) i, gz_er (Some g) -> g_mode g = GZ_READ -> g_size g <> 0 -> g_junk g = -1 ->
  gz_er (Some (reset_of g i)).
Proof.
  intros g i H Hm Hs Hj g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  clear H. kit_rec g. subst gjunk. cbn [Z.eqb Pos.eqb].
  refine (conj (or_intror (conj eq_refl (conj eq_refl Hs))) (conj (or_intror (or_introl eq_refl)) (conj H3 (conj H4
         (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj _ (conj _ (conj H12 (conj H13 (conj (or_intror eq_refl)
         (conj _ _))))))))))))))).
  - intros E. exfalso. exact (Hs E).
  - intros _. exists i. reflexivity.
  - intros E. destruct (H15 E) as [E1 _]. exact (conj E1 eq_refl).
  - (* (R) slot 16: a reset handle has again 0 *)
    first [reflexivity | exact H16].
Qed.

(** What a handle owns besides its block and its stream's blocks. *)
Definition noz (g : G) : list (ptr * Z) :=
  (buf_allocs (g_in g) ++ buf_allocs (g_out g)) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g.

Lemma ivs_disjoint_app_sep : forall L1 L2, ivs_disjoint (L1 ++ L2) ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) L2) L1.
Proof.
  induction L1 as [|a L1 IH]; intros L2 H; [constructor|]. cbn [app ivs_disjoint] in H. destruct H as [Ha H].
  constructor; [| apply IH; exact H]. apply Forall_app in Ha. exact (proj2 Ha).
Qed.

(** Each of them misses the state block and every block of the stream. *)
Lemma noz_sep : forall g : G, g_size g <> 0 -> ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => (snd iv <= addr (g_self g) \/ addr (g_self g) + GZ_STATE_SIZE <= fst iv)
                    /\ Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr (z_allocs dblocks iblocks g)))
         (fp_of addr (noz g))
  /\ Forall (fun jv => addr (g_self g) + GZ_STATE_SIZE <= fst jv \/ snd jv <= addr (g_self g))
            (fp_of addr (z_allocs dblocks iblocks g)).
Proof.
  intros g Hs H. unfold gz_fp, gz_allocs, gz_owned in H.
  replace (g_size g =? 0) with false in H by (symmetry; apply Z.eqb_neq; exact Hs).
  assert (EL : fp_of addr ((buf_allocs (g_in g) ++ buf_allocs (g_out g))
                 ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                 :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
                 ++ z_allocs dblocks iblocks g)
               = fp_of addr (noz g) ++ fp_of addr (z_allocs dblocks iblocks g)).
  { unfold noz, fp_of, msg_allocs. rewrite <- map_app. f_equal. rewrite <- !app_assoc. reflexivity. }
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
           :: fp_of addr ((buf_allocs (g_in g) ++ buf_allocs (g_out g))
                 ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                 :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
                 ++ z_allocs dblocks iblocks g))) in H.
  rewrite EL in H. cbn [ivs_disjoint fst snd] in H. destruct H as [Hself H].
  pose proof (ivs_disjoint_app_sep _ _ H) as Hz. apply Forall_app in Hself. destruct Hself as [Hs1 Hs2].
  split; [|exact Hs2].
  rewrite Forall_forall in Hz, Hs1 |- *. intros iv Hiv. split; [| exact (Hz iv Hiv)].
  pose proof (Hs1 iv Hiv). cbv beta in *. lia.
Qed.

Lemma in_noz_in : forall (g : G) pi, b_ptr (g_in g) = Some pi ->
  In (addr pi, addr pi + zlen (b_data (g_in g))) (fp_of addr (noz g)).
Proof.
  intros g pi E. apply (in_fp addr (noz g) (pi, zlen (b_data (g_in g)))). unfold noz, buf_allocs. rewrite E.
  left. reflexivity.
Qed.

Lemma in_noz_out : forall (g : G) po, b_ptr (g_out g) = Some po ->
  In (addr po, addr po + zlen (b_data (g_out g))) (fp_of addr (noz g)).
Proof.
  intros g po E. apply (in_fp addr (noz g) (po, zlen (b_data (g_out g)))). unfold noz. apply in_or_app. left.
  apply in_or_app. right. unfold buf_allocs. rewrite E. left. reflexivity.
Qed.

Lemma in_noz_path : forall g : G,
  In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) (fp_of addr (noz g)).
Proof.
  intros g. apply (in_fp addr (noz g) (fst (g_path g), zlen (snd (g_path g)) + 1)). unfold noz.
  apply in_or_app. right. left. reflexivity.
Qed.

Lemma in_noz_msg : forall (g : G) p bs, g_msg g = Some (p, bs) ->
  In (addr p, addr p + (zlen bs + 1)) (fp_of addr (noz g)).
Proof.
  intros g p bs E. apply (in_fp addr (noz g) (p, zlen bs + 1)). unfold noz, msg_allocs. rewrite E.
  apply in_or_app. right. right. left. reflexivity.
Qed.

(** A callee that keeps the handle's arrays (besides its stream's blocks) keeps [gz_mem]. *)
Lemma gz_mem_keeps_noz : forall (m m' : mem) (g : G) inp outp ni nxt start skip no how eof past rst ao K,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  g_size g <> 0 -> (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps usegs K m m' -> (forall iv, In iv (fp_of addr (noz g)) -> In iv K) ->
  gz_mem usegs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros m m' g inp outp ni nxt start skip no how eof past rst ao K Hf (Hin & Hout & Huser & Hpath & Hmsg) Hs Hsrc HK HKi.
  destruct Hf as (Fi & Fo & _).
  assert (T : forall p n bs, In (addr p, addr p + n) (fp_of addr (noz g)) -> n = Z.of_nat (length bs) ->
                u8arr usegs m (addr p) (gz_bytes bs) -> u8arr usegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hi En Hu. eapply u8arr_agree; [exact Hu|].
    eapply keeps_agree_iv; [exact HK| apply HKi; exact Hi| lia|]. unfold gz_bytes. rewrite length_map. lia. }
  split; [|split; [|split; [|split]]].
  - intros _. destruct (Fi Hs) as (p & Ep & ->).
    apply (T p (zlen (b_data (g_in g)))); [exact (in_noz_in g p Ep)| unfold zlen; reflexivity| exact (Hin Hs)].
  - intros Hol. destruct (Fo Hol) as (p & Ep & ->).
    apply (T p (zlen (b_data (g_out g)))); [exact (in_noz_out g p Ep)| unfold zlen; reflexivity| exact (Hout Hol)].
  - intros Ha. specialize (Huser Ha). destruct (Hsrc Ha) as (off & Es). rewrite Es in Huser |- *. exact Huser.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1));
      [exact (in_noz_path g)| rewrite <- zlen_app1; reflexivity| exact Hpath].
  - intros p bs Em.
    apply (T p (zlen bs + 1)); [exact (in_noz_msg g p bs Em)| rewrite <- zlen_app1; reflexivity| exact (Hmsg p bs Em)].
Qed.

(* ------------------------------------------------------------------------- *)
(* The relation after head writes                                            *)
(* ------------------------------------------------------------------------- *)

Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

(** [GzRFrame.gz_rel_hz] for a read handle whose pending input may stay ([s_ain] and [s_src] as [g]'s) and whose
    direct flag and stream may change (the stream's state at [g'] given before the writes, its blocks [g]'s). *)
Lemma rel_hd : forall m m' (g g' : G) nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
                      nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0,
  gz_fields addr g inp outp nxt0 start0 skip0 ni no0 how0 eof0 past0 rst0 ao0 ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g' ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch (hz_iv addr g) m m' -> wmono usegs m m' ->
  rw_cells usegs m' (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  rw_cells usegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no ao to p1 p2) ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao ->
  (s_ain (g_strm g') = 0 \/ (s_ain (g_strm g') = s_ain (g_strm g) /\ s_src (g_strm g') = s_src (g_strm g))) ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> z_allocs dblocks iblocks g' = z_allocs dblocks iblocks g ->
  g_size g' = g_size g -> g_mode g' = GZ_READ -> g_mode g = GZ_READ ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g'.
Proof.
  intros m m' g g' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0
         Hf Hmem Hz Hdisj Hrng Hmu Hwm Hhead' Hzs' Hf' Hain Eself Ein Eout Epath Emsg Ez Esize Emode' Emode.
  assert (Efp : gz_fp addr dblocks iblocks g' = gz_fp addr dblocks iblocks g).
  { unfold gz_fp, gz_allocs, gz_owned. rewrite Eself, Ein, Eout, Epath, Emsg, Ez, Esize. reflexivity. }
  assert (Eol : out_live g' -> out_live g).
  { unfold out_live. intros [Hs _]. split; [rewrite <- Esize; exact Hs| left; exact Emode]. }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split; [exact Hzs'|].
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. rewrite Esize in Hs. rewrite Ein. destruct (Hfi Hs) as (p & Ep & ->).
      apply (u8arr_owned_hz usegs addr dblocks iblocks g m m' p (zlen (b_data (g_in g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_in g)))).
        apply in_owned_in; [exact Hs| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hin. exact Hs.
    - intros Hol. apply Eol in Hol. rewrite Eout. destruct (Hfo Hol) as (p & Ep & ->).
      apply (u8arr_owned_hz usegs addr dblocks iblocks g m m' p (zlen (b_data (g_out g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_out g)))).
        apply in_owned_out; [exact (proj1 Hol)| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hout. exact Hol.
    - destruct Hain as [E0|[Ea Es]].
      + rewrite E0. intros Hc. exfalso. apply Hc. reflexivity.
      + intros Ha'. rewrite Es. rewrite Ea in Ha' |- *. specialize (Huser Ha').
        destruct (s_src (g_strm g)) as [off|bs off]; [rewrite Ein; exact Huser|].
        destruct Huser as (ua & Eni & Hb & Hsep & Hua & Hub & Ho & Hob).
        exists ua. split; [exact Eni|]. split; [| split; [rewrite Efp; exact Hsep| tauto]].
        pose proof (proj1 (Forall_forall _ _) Hsep _ (in_gzfp_self addr dblocks iblocks g)) as Hs0.
        cbn [fst snd] in Hs0.
        eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold hz_iv. cbn [disjoint_from].
        unfold gz_bytes, zlen, GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *. rewrite length_map. split; [lia| exact I].
    - rewrite Epath.
      apply (u8arr_owned_hz usegs addr dblocks iblocks g m m' (fst (g_path g)) (zlen (snd (g_path g)) + 1));
        try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (fst (g_path g), zlen (snd (g_path g)) + 1)).
        apply in_owned_path.
      + rewrite <- zlen_app1. reflexivity.
    - intros p bs Em. rewrite Emsg in Em.
      apply (u8arr_owned_hz usegs addr dblocks iblocks g m m' p (zlen bs + 1)); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em).
      + rewrite <- zlen_app1. reflexivity.
      + apply (Hmsg p bs Em). }
  split.
  { unfold gz_zstate in Hz |- *.
    assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from (hz_iv addr g) (fst iv) (snd iv - fst iv)) (fp_of addr l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. apply (owned_sep_hz addr dblocks iblocks g iv Hdisj).
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g')) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
      unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia|exact I].
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| |].
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. rewrite <- Ez. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| |].
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. rewrite <- Ez. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp. split; assumption.
Qed.

End Kit.

(** gz_look's frame back to stack. *)
Lemma pl_frame_stk : forall m lo sp j r1 r2 r3,
  stk usegs m lo (sp + -32) -> rw_cells usegs m (sp + -32) [CB 8 j; C8 r1; C8 r2; C8 r3] -> lo <= sp + -32 ->
  stk usegs m (sp - 32) sp.
Proof.
  intros m lo sp j r1 r2 r3 H1 H2 H3. pose proof (stk_release usegs m lo _ _ H1 H2 H3) as S.
  cbn [cells_size csize Nat.add] in S. replace (sp + -32 + Z.of_nat 32) with sp in S by lia.
  destruct (stk_split usegs m lo (sp - 32) sp S ltac:(destruct S as (S0 & S1 & _); lia)) as [_ S2]. exact S2.
Qed.

Definition GZC_INFLATERESET_U : Z := 0x19b68.
Section Look.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable init2_stack : Z.
Hypothesis Hsl : 64 <= stack_of FGz_look.
Hypothesis Hsm : 32 + cstack_of CMalloc <= stack_of FGz_look.
Hypothesis Hsf : 32 + cstack_of CFree <= stack_of FGz_look.
Hypothesis Hsi : 32 + init2_stack <= stack_of FGz_look.
Hypothesis Hsa : 32 + stack_of FGz_avail <= stack_of FGz_look.
Hypothesis Hse : 32 + stack_of FGz_error <= stack_of FGz_look.
Variable reset_stack : Z.
Hypothesis Hsr : 32 + reset_stack <= stack_of FGz_look.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x3fae0 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis MALLOC : malloc_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis FREE : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis FREE0 : free_null_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis FRESH : gfresh_spec usegs gops addr.
(** inflateInit2 at its S form (GzReadCallsG.iinit2_specS, the stream 8-aligned), as
    this file takes it: at 1.4 the instance's inflateInit2 is IRealS's, which stores the whole inflate state
    and needs the stream aligned.  gz_look discharges the alignment from
    [law_owned_align] (gz_state is 16-aligned, [pl_A16]) and the stream's offset in it. *)
Hypothesis INIT2 : iinit2_spec usegs gops init2_stack addr zri i_tin i_tout iblocks env frame.
Hypothesis AVAIL :
  gz_avail_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Hypothesis ERR : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.
Definition ireset_spec_u : Prop :=
  forall (O : list (ptr * Z)) (S ni ai no ao : Z) (i : IS) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx ->
  owned_in addr (O ++ iblocks i) [(S, S + ZSTREAM_SIZE)] -> 0 < S ->
  (* strm is 8-aligned (inflateStateCheck's alignment trap at 0x19b5c), and the state's
     blocks are positive and apart from the stream (as GzReadCalls.iend_spec). *)
  S mod 8 = 0 ->
  Forall (fun iv => S + ZSTREAM_SIZE <= fst iv \/ snd iv <= S) (fp_of addr (iblocks i)) ->
  Forall (fun iv => 0 < fst iv) (fp_of addr (iblocks i)) ->
  call_contract usegs env frame GZC_INFLATERESET_U reset_stack (O ++ iblocks i) (gret gops (gi_reset gops i)) [] Kx (fun _ => O ++ iblocks i)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells usegs m S (zs_head ni ai (i_tin i) no ao (i_tout i) p1 p2) /\ zri m S i /\ a0 = wz S
       /\ kx_off addr (O ++ iblocks i) sp Kx)
    (fun i' _ m' a0' =>
       a0' = gzw Z_OK /\ iblocks i' = iblocks i
       /\ (exists p1' p2', rw_cells usegs m' S (zs_head ni ai (i_tin i') no ao (i_tout i') p1' p2'))
       /\ zri m' S i').

Hypothesis IRESET : ireset_spec_u.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rres := (rd_res usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rpos := (rd_pos usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Lemma pl_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pl_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma pl_call_ret : forall {X} (a : X) s Q ms, implM usegs (gret gops a) s Q ms -> evt usegs (Q a s) ms.
Proof. intros X a s Q ms H. rewrite gret_mret in H. exact H. Qed.

(** [gbind (gret a) k] is [k a] (stated with [k] abstract, so the conversion is cheap). *)
Lemma pl_gbind_gret : forall {A B} (a : A) (k : A -> @M St B) s Q ms,
  implM usegs (gbind gops (gret gops a) k) s Q ms -> implM usegs (k a) s Q ms.
Proof. intros A B a k s Q ms H. rewrite gbind_mbind, gret_mret in H. exact H. Qed.

(** gz_look once the buffers exist, auto-detect (direct <> -1, junk <> 0): gz_avail, then return what it
    returned on an empty input. *)
Lemma pl_model_avail : forall (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_size g <> 0 -> g_direct g <> -1 -> g_junk g <> 0 ->
  implM usegs (gz_avail gops gfuel g) s
    (fun z s' ms' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ evt usegs (Q z s') ms') ms ->
  implM usegs (gz_look gops gfuel g) s Q ms.
Proof.
  intros g s Q ms Hnz Hd Hj H. unfold gz_look.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  replace (g_direct g =? -1) with false by (symmetry; apply Z.eqb_neq; exact Hd).
  replace (g_junk g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hj). cbn [orb]. cbv beta iota.
  apply pl_implM_gbind'.
  eapply implM_mono; [exact H|]. intros [ga ra] s' ms' (Hr & Ha & Hev). cbn [fst snd] in Hr, Ha, Hev.
  cbv beta iota. destruct Hr as [Er|Er]; subst ra.
  - replace (0 =? -1) with false by reflexivity. cbv beta iota. rewrite Ha.
    replace (0 =? 0) with true by reflexivity. cbn [orb]. cbv beta iota.
    apply pl_implM_gret. exact Hev.
  - replace (-1 =? -1) with true by reflexivity. cbv beta iota.
    apply pl_implM_gret. exact Hev.
Qed.

(** ... a later member (junk = 0), no input pending: gz_avail at the second site, then return what it returned on
    an empty input. *)
Lemma pl_model_avail2 : forall (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_size g <> 0 -> g_junk g = 0 -> s_ain (g_strm g) = 0 ->
  implM usegs (gz_avail gops gfuel g) s
    (fun z s' ms' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ evt usegs (Q z s') ms') ms ->
  implM usegs (gz_look gops gfuel g) s Q ms.
Proof.
  intros g s Q ms Hnz Hj Eain H. unfold gz_look.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  rewrite Hj, Eain. replace (0 =? 0) with true by reflexivity. rewrite orb_true_r. cbn [andb]. cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gbind'.
  eapply implM_mono; [exact H|]. intros [ga ra] s' ms' (Hr & Ha & Hev). cbn [fst snd] in Hr, Ha, Hev.
  cbv beta iota. destruct Hr as [Er|Er]; subst ra.
  - replace (0 =? -1) with false by reflexivity. cbv beta iota. rewrite Ha.
    replace (0 =? 0) with true by reflexivity. cbv beta iota.
    apply pl_implM_gret. apply evt_done. cbv beta iota. apply pl_implM_gret. exact Hev.
  - replace (-1 =? -1) with true by reflexivity. cbv beta iota.
    apply pl_implM_gret. apply evt_done. cbv beta iota. apply pl_implM_gret. exact Hev.
Qed.

(** ... a 'G' handle's first look (direct = -1, junk = -1): the stream reset, GZIP, junk 0. *)
Lemma pl_model_reset : forall (g : G) (i : IS) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_size g <> 0 -> g_direct g = -1 -> g_junk g = -1 -> s_z (g_strm g) = ZInf i ->
  evt usegs (Q (reset_of g (gi_reset gops i), 0) s) ms ->
  implM usegs (gz_look gops gfuel g) s Q ms.
Proof.
  intros g i s Q ms Hnz Hd Hj Hz H. unfold gz_look.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  replace (g_direct g =? -1) with true by (symmetry; apply Z.eqb_eq; exact Hd). cbn [orb]. cbv beta iota.
  replace (g_junk g =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite Hj; discriminate). cbn [andb].
  cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gret. apply evt_done. cbv beta iota.
  rewrite Hz. apply pl_implM_gret. exact H.
Qed.

(** The pointer malloc returned, as C sees it. *)
Definition pl_pa (r : option ptr) : Z := match r with Some p => addr p | None => 0 end.

(** The handle once both buffers are allocated: [in], [out], [size = want], [avail_in = 0], [next_in = NULL]. *)
Definition pl_gb (g : G) (i o : ptr) (inb outb : list Z) : G :=
  set_src (SrcIn 0) (set_ain 0 (set_size (g_want g) (set_out (mkBuf (Some o) outb) (set_in (mkBuf (Some i) inb) g)))).

(** What is left to show of gz_look with [size = 0] once both mallocs returned [pi] and [po]. *)
Definition pl_zcont (g : G) (pi po : option ptr) (s2 : St) (Q : G * Z -> St -> machine_state -> Prop)
    (ms2 : machine_state) : Prop :=
  match pi, po with
  | Some i, Some o =>
      implM usegs (gfresh gops i (g_want g)) s2 (fun inb s3 ms3 =>
        implM usegs (gfresh gops o (g_want g * 2)) s3 (fun outb s4 ms4 =>
          implM usegs (gi_init2 gops) s4 (fun ri s5 ms5 =>
            match ri with
            | inl is => implM usegs (gz_look gops gfuel (set_z (ZInf is) (pl_gb g i o inb outb))) s5 Q ms5
            | inr _ =>
                implM usegs (gfree gops (Some o)) s5 (fun _ s6 ms6 =>
                  implM usegs (gfree gops (Some i)) s6 (fun _ s7 ms7 =>
                    implM usegs (gz_error gops (set_size 0 (pl_gb g i o inb outb)) Z_MEM_ERROR (Some msg_out_of_memory)) s7
                      (fun g' s' ms' => evt usegs (Q (g', -1) s') ms') ms7) ms6) ms5
            end) ms4) ms3) ms2
  | _, _ =>
      implM usegs (gfree gops po) s2 (fun _ s6 ms6 =>
        implM usegs (gfree gops pi) s6 (fun _ s7 ms7 =>
          implM usegs (gz_error gops g Z_MEM_ERROR (Some msg_out_of_memory)) s7
            (fun g' s' ms' => evt usegs (Q (g', -1) s') ms') ms7) ms6) ms2
  end.

Ltac pl_fail_tac H2 :=
  let u := fresh "u" in let s6 := fresh "s6" in let ms6 := fresh "ms6" in let H6 := fresh "H6" in
  let u' := fresh "u'" in let s7 := fresh "s7" in let ms7 := fresh "ms7" in let H7 := fresh "H7" in
  let g' := fresh "g'" in let s' := fresh "s'" in let ms' := fresh "ms'" in let Hev := fresh "Hev" in
  apply pl_implM_gbind'; eapply implM_mono; [exact H2|]; intros u s6 ms6 H6; cbv beta;
  apply pl_implM_gbind'; eapply implM_mono; [exact H6|]; intros u' s7 ms7 H7; cbv beta;
  apply pl_implM_gbind'; eapply implM_mono; [exact H7|]; intros g' s' ms' Hev; cbv beta;
  apply pl_implM_gret; apply evt_done; cbv beta iota;
  replace (-1 =? -1) with true by reflexivity; cbv beta iota; apply pl_implM_gret; exact Hev.

(** gz_look with [size = 0]: malloc twice, then [pl_zcont]. *)
Lemma pl_model_z : forall (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_size g = 0 -> 0 < g_want g ->
  implM usegs (gmalloc gops (g_want g)) s (fun pi s1 ms1 =>
    implM usegs (gmalloc gops (g_want g * 2)) s1 (fun po s2 ms2 => pl_zcont g pi po s2 Q ms2) ms1) ms ->
  implM usegs (gz_look gops gfuel g) s Q ms.
Proof.
  intros g s Q ms Hsz Hw H. unfold gz_look. rewrite Hsz. change (0 =? 0) with true. cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gbind'.
  eapply implM_mono; [exact H|]. intros pi s1 ms1 H1. cbv beta.
  apply pl_implM_gbind'. eapply implM_mono; [exact H1|]. intros po s2 ms2 H2. cbv beta.
  unfold pl_zcont in H2.
  destruct pi as [i|]; destruct po as [o|]; cbv beta iota in H2 |- *.
  - apply pl_implM_gbind'. eapply implM_mono; [exact H2|]. intros inb s3 ms3 H3. cbv beta zeta.
    apply pl_implM_gbind'. eapply implM_mono; [exact H3|]. intros outb s4 ms4 H4. cbv beta zeta.
    apply pl_implM_gbind'. eapply implM_mono; [exact H4|]. intros ri s5 ms5 H5. cbv beta.
    destruct ri as [is|e]; cbv beta iota in H5 |- *.
    + apply pl_implM_gret. apply evt_done. cbv beta iota.
      unfold gz_look in H5. replace (g_size (set_z (ZInf is) (pl_gb g i o inb outb)) =? 0) with false in H5
        by (symmetry; apply Z.eqb_neq; cbn; lia).
      cbv beta iota in H5. apply pl_gbind_gret in H5. cbv beta iota in H5. unfold pl_gb in H5. exact H5.
    + pl_fail_tac H5.
  - pl_fail_tac H2.
  - pl_fail_tac H2.
  - pl_fail_tac H2.
Qed.

(** With no buffers, the in / out pointers in the head are free. *)
Lemma pl_fields_nobuf : forall (g0 : G) inp outp inp' outp' nxt start skip ni no how eof past rst ao,
  gz_fields addr g0 inp outp nxt start skip ni no how eof past rst ao -> g_size g0 = 0 -> s_ain (g_strm g0) = 0 ->
  gz_fields addr g0 inp' outp' nxt start skip ni no how eof past rst ao.
Proof.
  intros g0 inp outp inp' outp' nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9) Hs
    Ha.
  refine (conj _ (conj _ (conj _ (conj F4 (conj F5 (conj F6 (conj _ (conj _ _)))))))).
  - intros H. contradiction.
  - intros [H _]. contradiction.
  - intros [H _]. contradiction.
  - intros H. contradiction.
  - intros [H _]. contradiction.
  - (* at size 0 only the size-0 half speaks, and it names no buffer *)
    intros Hw. split; [intros H; contradiction| exact (proj2 (F9 Hw))].
Qed.

(** A fresh block: writable, its bytes. *)
Definition pl_blk (m : mem) (p : ptr) (n : Z) (bs : list byte) : Prop :=
  wr_at usegs m (addr p) n /\ bytes_at usegs m (addr p) bs.

Lemma pl_blk_munch : forall m m' p n bs W, pl_blk m p n bs -> munch W m m' -> wmono usegs m m' ->
  Z.of_nat (length bs) = n -> disjoint_from W (addr p) n -> pl_blk m' p n bs.
Proof.
  intros m m' p n bs W [Hw Hb] Hmu Hwm Hl D. split; [eapply wr_at_transport; [exact Hw| exact Hwm]|].
  eapply bytes_at_transport; [exact Hb| exact Hmu|]. rewrite Hl. exact D.
Qed.

Lemma pl_blk_keeps : forall m m' p n bs K, pl_blk m p n bs -> keeps usegs K m m' -> In (addr p, addr p + n) K ->
  Z.of_nat (length bs) = n -> pl_blk m' p n bs.
Proof.
  intros m m' p n bs K [Hw Hb] HK Hin Hl. split.
  - eapply wr_at_agree; [exact Hw|]. eapply keeps_agree_iv; [exact HK| exact Hin| lia| lia].
  - eapply bytes_at_agree; [exact Hb|]. eapply keeps_agree_iv; [exact HK| exact Hin| lia| lia].
Qed.

(** The model's bytes for a block: what memory holds there. *)
Lemma pl_gz_bytes_of : forall bs : list byte, gz_bytes (map (fun b => bv_unsigned b) bs) = bs.
Proof.
  intros bs. unfold gz_bytes. rewrite map_map. rewrite <- (map_id bs) at 2. apply map_ext. intros b.
  apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. apply Z.mod_small. apply bv_unsigned_in_range.
Qed.

Lemma pl_u8_blk : forall m p n bs, pl_blk m p n bs -> Z.of_nat (length bs) = n ->
  u8arr usegs m (addr p) (gz_bytes (map (fun b => bv_unsigned b) bs)).
Proof. intros m p n bs [Hw Hb] Hl. rewrite pl_gz_bytes_of. split; [exact Hb| rewrite Hl; exact Hw]. Qed.

Lemma pl_bytes_range : forall bs : list byte, Forall (fun c => 0 <= c < 256) (map (fun b => bv_unsigned b) bs).
Proof.
  intros bs. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as H. unfold bv_modulus in H. cbn in H. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The handles gz_look builds, on an explicit record (cheap conversions)     *)
(* ------------------------------------------------------------------------- *)

Ltac pl_rec g :=
  destruct g as [gself gx gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast glevel
                 gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [pl_gb set_z set_size set_src set_ain set_out set_in set_strm g_self g_x g_mode g_fd g_path g_size g_want g_in
       g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg
       g_strm s_src s_ain s_nout s_aout s_z b_ptr b_data] in *.

Lemma pl_gen_ok_g0 : forall (g : G) i o inb outb, gz_ok g -> g_size g = 0 -> gz_ok (set_size 0 (pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb H Hs. unfold gz_ok, out_live in *. pl_rec g. subst gsize.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj _ (conj H20 (conj H21
         (conj _ (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - intros Hc. exfalso. apply Hc. reflexivity.
  - intros [Hc _]. exfalso. apply Hc. reflexivity.
Qed.

Lemma pl_gen_er_g0 : forall (g : G) i o inb outb, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some g) -> g_mode g = GZ_READ -> g_size g = 0 ->
  x_have (g_x g) = 0 -> gz_er (Some (set_size 0 (pl_gb g i o inb outb))).
Proof.
  intros g i o inb outb Hob H Hm Hs Hh g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _ & H14 & H15).
  pose proof (H10 Hs) as Ezn. clear H. pl_rec g. subst gsize gz.
  refine (conj H1 (conj H2 (conj eq_refl (conj H4 (conj _ (conj (or_introl eq_refl) (conj H7 (conj H8 (conj H9
         (conj (fun _ => eq_refl) (conj _ (conj H12 (conj Hob (conj H14 H15)))))))))))))).
  - intros Hc. exfalso. exact (Hc Hh).
  - intros Hc. exfalso. apply Hc. reflexivity.
Qed.

Lemma pl_gen_ok_g1 : forall (g : G) i o inb outb is, gz_ok g -> g_size g = 0 -> g_mode g = GZ_READ ->
  0 < g_want g < 2 ^ 30 -> zlen inb = g_want g -> zlen outb = g_want g * 2 ->
  gz_ok (set_z (ZInf is) (pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb is H Hs Hm Hw Hi Ho. unfold gz_ok, out_live in *. pl_rec g. subst gsize.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  refine (conj H1 (conj _ (conj H3 (conj H4 (conj H5 (conj _ (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj _ (conj _ (conj _
         (conj _ (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - intros _. rewrite Hm, Z.eqb_refl. cbv iota. lia.
  - intros _. rewrite Hm, Z.eqb_refl. cbv iota. lia.
Qed.

Lemma pl_gen_er_g1 : forall (g : G) i o inb outb is, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some g) -> g_mode g = GZ_READ -> x_have (g_x g) = 0 ->
  gz_er (Some (set_z (ZInf is) (pl_gb g i o inb outb))).
Proof.
  intros g i o inb outb is Hob H Hm Hh g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _ & H14 & H15).
  clear H. pl_rec g.
  refine (conj _ (conj H2 (conj eq_refl (conj H4 (conj _ (conj (or_intror eq_refl) (conj H7 (conj H8 (conj H9
         (conj _ (conj _ (conj H12 (conj Hob (conj H14 H15)))))))))))))).
  - destruct H1 as [E|(E1 & E2 & _)]; [left; exact E| right; split; [exact E1| split; [exact E2| lia]]].
  - intros Hc. exfalso. exact (Hc Hh).
  - intros Hc. exfalso. lia.
  - intros _. exists is. reflexivity.
Qed.

(** At gz_error's entry on the inflateInit2-failure arm: the handle with size 0 again. *)
Lemma pl_gen_rel_g0 : forall (g : G) i o inb outb m A nxt inp outp start skip ni no ti to how eof past rst ao
    (pad0 pad1 p1 p2 : list byte) pin pout (j' : list byte),
  g_size g = 0 -> s_z (g_strm g) = ZNone ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  u8arr usegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  (forall p bs, g_msg g = Some (p, bs) -> u8arr usegs m (addr p) (gz_bytes (bs ++ [0]))) ->
  rw_cells usegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) 0
                        (g_want g) pin pout (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip
                        (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j'] ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A (set_size 0 (pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb m A nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 pin pout j'
         Hs Hz Hf Hd Hr Hp Hm GH ZS ZZ.
  pl_rec g. subst gsize gz.
  exists nxt, pin, pout, start, skip, 0, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact GH|]. split; [exact ZS|].
  split.
  { destruct Hf as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
    - intros H. exfalso. apply H. reflexivity.
    - intros [H _]. exfalso. apply H. reflexivity.
    - intros [H _]. exfalso. apply H. reflexivity. - exact F4. - exact F5. - exact F6.
    - intros H. exfalso. apply H. reflexivity.
    - intros [H _]. exfalso. apply H. reflexivity.
    - (* size 0, and pl_gb sets next_in = NULL (SrcIn 0) and avail_in = 0 *)
      intros Hw. split; [intros H; exfalso; apply H; reflexivity| intros _; split; reflexivity]. }
  split.
  { split; [intros H; exfalso; apply H; reflexivity|]. split; [intros [H _]; exfalso; apply H; reflexivity|].
    split; [intros H; exfalso; apply H; reflexivity|]. split; [exact Hp| exact Hm]. }
  split; [exists j'; exact ZZ|].
  split; [exact Hd| exact Hr].
Qed.

(** At gz_avail's call after inflateInit2 succeeded: the handle with both buffers and the inflate state. *)
Lemma pl_gen_rel_g1 : forall (g : G) i o bsi bso is m A nxt inp outp start skip ni no how eof past rst ao
    (pad0 pad1 p1' p2' : list byte),
  g_size g = 0 -> g_mode g = GZ_READ -> x_have (g_x g) = 0 ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  rw_cells usegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                        (g_want g) (g_want g) (addr i) (addr o) (g_direct g) how start eof past (g_level g)
                        (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + GZ_OFF_STRM) is -> i_tin is = 0 -> i_tout is = 0 ->
  u8arr usegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  (forall p bs, g_msg g = Some (p, bs) -> u8arr usegs m (addr p) (gz_bytes (bs ++ [0]))) ->
  pl_blk m i (g_want g) bsi -> pl_blk m o (g_want g * 2) bso ->
  ivs_disjoint (gz_fp addr dblocks iblocks
                  (set_z (ZInf is) (pl_gb g i o (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63)
    (gz_fp addr dblocks iblocks
       (set_z (ZInf is) (pl_gb g i o (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A
    (set_z (ZInf is) (pl_gb g i o (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso))).
Proof.
  intros g i o bsi bso is m A nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2'
         Hs Hmd Hh Hf Hli Hlo GH ZS Hz Hti Hto Hp Hm [Hwi Hbi] [Hwo Hbo] Hd Hr.
  pl_rec g. subst gsize.
  exists nxt, (addr i), (addr o), start, skip, 0, no, 0, 0, how, eof, past, rst, ao, pad0, pad1, p1', p2'.
  split; [exact GH|]. split; [exact ZS|].
  split.
  { destruct Hf as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
    - intros _. exists i. split; reflexivity.
    - intros _. exists o. split; reflexivity.
    - intros _ H. exfalso. exact (H Hmd Hh). - exact F4. - exact F5. - exact F6.
    - intros H. exfalso. apply H. reflexivity.
    - intros (_ & Hw & _). exfalso. cbn [g_mode] in Hw. rewrite Hmd in Hw. unfold GZ_READ, GZ_WRITE in Hw.
      discriminate Hw.
    - (* a read handle *)
      intros Hw. exfalso. cbn [g_mode] in Hw. rewrite Hmd in Hw. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw. }
  split.
  { split.
    - intros _. exact (pl_u8_blk m i _ bsi (conj Hwi Hbi) Hli).
    - split.
      + intros _. exact (pl_u8_blk m o _ bso (conj Hwo Hbo) Hlo).
      + split; [intros H; exfalso; apply H; reflexivity|]. split; [exact Hp| exact Hm]. }
  split; [split; [exact Hz| split; symmetry; assumption]|].
  split; [exact Hd| exact Hr].
Qed.

(* ------------------------------------------------------------------------- *)
(* Allocation lists                                                          *)
(* ------------------------------------------------------------------------- *)

Lemma pl_forall_perm : forall {T} (P : T -> Prop) l l', Permutation l l' -> Forall P l -> Forall P l'.
Proof.
  intros T P l l' Hp H. rewrite Forall_forall in H |- *. intros x Hx. apply H.
  eapply Permutation_in; [apply Permutation_sym; exact Hp| exact Hx].
Qed.

Lemma pl_disj_perm : forall l l', Permutation l l' -> ivs_disjoint l -> ivs_disjoint l'.
Proof.
  intros l l' Hp. induction Hp as [| x l l' Hp IH | x y l | l l' l'' H1 IH1 H2 IH2]; cbn [ivs_disjoint].
  - tauto.
  - intros [Hx Hl]. split; [eapply pl_forall_perm; [exact Hp| exact Hx]| exact (IH Hl)].
  - intros [Hy [Hx Hl]]. inversion Hy as [|y' l0 Hyx Hyl]; subst. cbv beta in Hyx.
    split; [constructor; [cbv beta; lia| exact Hx]|]. split; [exact Hyl| exact Hl].
  - intros H. exact (IH2 (IH1 H)).
Qed.

Lemma pl_disj_app : forall l1 l2, ivs_disjoint l1 -> ivs_disjoint l2 ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) l1) l2 -> ivs_disjoint (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 H1 H2 H12; cbn [app ivs_disjoint] in *; [exact H2|].
  destruct H1 as [Ha H1]. split.
  - apply Forall_app. split; [exact Ha|]. rewrite Forall_forall in H12 |- *. intros b Hb. specialize (H12 b Hb).
    inversion H12 as [|? ? Hba _]; subst. cbv beta in Hba |- *. lia.
  - apply IH; [exact H1| exact H2|]. eapply Forall_impl; [|exact H12]. intros b Hb. inversion Hb; subst. assumption.
Qed.

Lemma pl_rw_cells_app : forall m A cs1 cs2,
  rw_cells usegs m A cs1 -> rw_cells usegs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells usegs m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)].
  pose proof (cells_bytes_length cs1 W1) as L1.
  unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split; [split; [split; assumption|] |].
  - split; [exact B1|]. rewrite L1. exact B2.
  - split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

Lemma pl_cells_recast : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

(** The z_stream's private 64 bytes as gz_look writes them (zalloc, zfree, opaque among them). *)
Lemma pl_split64 : forall m a j, rw_cells usegs m a [CB 64 j] ->
  exists zm zst za zf zo zr, rw_cells usegs m a [C8 zm; C8 zst; C8 za; C8 zf; C8 zo; CB 24 zr].
Proof.
  intros m a j H. pose proof H as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hl _].
  exists (le_bytes_to_word (firstn 8 j)), (le_bytes_to_word (firstn 8 (skipn 8 j))),
         (le_bytes_to_word (firstn 8 (skipn 16 j))), (le_bytes_to_word (firstn 8 (skipn 24 j))),
         (le_bytes_to_word (firstn 8 (skipn 32 j))), (skipn 40 j).
  eapply pl_cells_recast; [exact H| |].
  - cbn [cells_wf cell_wf]. repeat split. rewrite length_skipn. lia.
  - cbn [cells_bytes cbytes]. rewrite !le8_le_bytes_to_word by (rewrite length_firstn, ?length_skipn; lia).
    rewrite !app_nil_r.
    replace (skipn 40 j) with (skipn 8 (skipn 32 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    replace (skipn 32 j) with (skipn 8 (skipn 24 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    replace (skipn 24 j) with (skipn 8 (skipn 16 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    replace (skipn 16 j) with (skipn 8 (skipn 8 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    apply firstn_skipn.
Qed.

(** A handle with no buffers and no stream state owns its block, its path and its message. *)
Lemma pl_perm_allocs : forall g : G, g_size g = 0 -> s_z (g_strm g) = ZNone ->
  Permutation (gz_allocs dblocks iblocks g)
              ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]).
Proof.
  intros g Hs Hz. unfold gz_allocs, gz_owned, z_allocs. rewrite Hs, Hz.
  change (0 =? 0) with true. cbv beta iota. cbn [app]. rewrite app_nil_r.
  apply perm_skip. apply Permutation_cons_append.
Qed.

Lemma pl_fp_nobuf : forall g : G, g_size g = 0 -> s_z (g_strm g) = ZNone ->
  gz_fp addr dblocks iblocks g =
  (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
  :: (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) :: fp_of addr (msg_allocs g).
Proof.
  intros g Hs Hz. unfold gz_fp, gz_allocs, gz_owned, z_allocs. rewrite Hs, Hz.
  change (0 =? 0) with true. cbv beta iota. cbn [app]. rewrite app_nil_r. reflexivity.
Qed.

(** The footprint of a handle whose message was replaced (gz_error), from the old one's. *)
Lemma pl_fp_msg : forall (g0 g2 : G),
  g_size g0 = 0 -> s_z (g_strm g0) = ZNone -> g_size g2 = 0 -> s_z (g_strm g2) = ZNone ->
  g_self g2 = g_self g0 -> g_path g2 = g_path g0 ->
  ivs_disjoint (gz_fp addr dblocks iblocks g0) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g0) ->
  (forall p bs, g_msg g2 = Some (p, bs) -> 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
      /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                ((addr (g_self g0), addr (g_self g0) + GZ_STATE_SIZE)
                 :: fp_of addr [(fst (g_path g0), zlen (snd (g_path g0)) + 1)])) ->
  ivs_disjoint (gz_fp addr dblocks iblocks g2)
  /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g2).
Proof.
  intros g0 g2 Hs0 Hz0 Hs2 Hz2 Eself Epath Hd Hr Hm.
  rewrite (pl_fp_nobuf g0 Hs0 Hz0) in Hd, Hr. rewrite (pl_fp_nobuf g2 Hs2 Hz2). rewrite Eself, Epath.
  cbn [ivs_disjoint] in Hd. destruct Hd as [HdA _]. inversion HdA as [|? ? HAP _]; subst. cbv beta in HAP.
  cbn [fst snd] in HAP.
  inversion Hr as [|? ? HrA Hr1]; subst. inversion Hr1 as [|? ? HrP _]; subst. cbn [fst snd] in HrA, HrP.
  unfold msg_allocs in Hm |- *. destruct (g_msg g2) as [[p bs]|] eqn:Em.
  - destruct (Hm p bs eq_refl) as (Hp0 & Hp1 & Hpf). cbn [fp_of map fst snd] in Hpf.
    inversion Hpf as [|? ? Hpa Hpf']; subst. inversion Hpf' as [|? ? Hpp _]; subst. cbv beta in Hpa, Hpp.
    cbn [fst snd] in Hpa, Hpp.
    cbn [fp_of map ivs_disjoint fst snd]. split.
    + split; [repeat (apply Forall_cons; [cbv beta; cbn [fst snd]; lia|]); apply Forall_nil|].
      split; [repeat (apply Forall_cons; [cbv beta; cbn [fst snd]; lia|]); apply Forall_nil|].
      split; [apply Forall_nil| exact I].
    + repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
  - cbn [fp_of map ivs_disjoint fst snd]. split.
    + split; [repeat (apply Forall_cons; [cbv beta; cbn [fst snd]; lia|]); apply Forall_nil|].
      split; [apply Forall_nil| exact I].
    + repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
Qed.

(** 1.4: the string at 0x10427 is "1.4" ([GzDeflCalls.zlib_version14]). *)
Lemma pl_zver_cstr : forall m, mem_inv usegs m -> cstr usegs m A_ZVERSION_GZ zlib_version14.
Proof.
  intros m Hmi. split.
  - unfold A_ZVERSION_GZ. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold zlib_version14. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

Lemma pl_oom_ro : ro_bytes usegs A_MSG_OOM (gz_bytes (msg_out_of_memory ++ [0])).
Proof. unfold A_MSG_OOM. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma pl_oom_cstr : forall m, mem_inv usegs m -> cstr usegs m A_MSG_OOM msg_out_of_memory.
Proof.
  intros m Hmi. split.
  - unfold A_MSG_OOM. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold msg_out_of_memory. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

(** What gz_error(state, Z_MEM_ERROR, msg) leaves of a read handle with x.have = 0. *)
Lemma pl_er_err : forall (g0 : G) have' err' msg', gz_er (Some g0) -> g_mode g0 = GZ_READ -> err' = Z_MEM_ERROR ->
  have' = 0 -> msg_ok (set_msg msg' (set_err err' (set_have have' g0))) ->
  gz_er (Some (set_msg msg' (set_err err' (set_have have' g0)))).
Proof.
  intros g0 h e ms H Hm -> -> Hmo g1 E _. injection E as <-.
  destruct (H g0 eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15
                                 & H16).
  (* (R) slot 16: gz_error keeps [again] *)
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj _ (conj H10 (conj H11
         (conj Hmo (conj H13 (conj H14 (conj _ H16))))))))))))))).
  - intros Hc. exfalso. apply Hc. reflexivity.
  - right; left; reflexivity.
  - intros Hc. exfalso. cbn in Hc. unfold Z_MEM_ERROR, Z_BUF_ERROR in Hc. discriminate Hc.
Qed.

Lemma pl_ok_err : forall (g0 : G) have' err' msg', gz_ok g0 -> have' = 0 -> err' = Z_MEM_ERROR ->
  gz_ok (set_msg msg' (set_err err' (set_have have' g0))).
Proof.
  intros g0 h e ms (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                    H19 & H20 & H21 & H22 & H23 & H24 & H25) -> ->.
  refine (conj _ (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj _ (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 H25)))))))))))))))))))))))); cbn; try unfold in_int; try unfold Z_MEM_ERROR; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The paths, for one call of gz_look                                        *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g : G).
Local Notation A := (addr (g_self g)).
Hypothesis HenvE : env c sE mE (own (Some g)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_look.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x3fae0 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HgfE : gzh sE mE A (Some g).
Hypothesis Hmode : g_mode g = GZ_READ.
Hypothesis Her : gz_er (Some g).
Hypothesis Hrok : rd_ok rd_eof (Some g) sE.
Hypothesis Hhave : x_have (g_x g) = 0.

Local Notation Q := (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo [] []
                       (fun r : G * Z => own (Some (fst r))) (rpos g A)).

Lemma pl_laws : env_laws usegs addr env frame client.
Proof. exact LAWS. Qed.

(** gz_state is 16-aligned (zlib 1.4: inflateInit2's S form needs the stream 8-aligned). *)
Lemma pl_A16 : A mod 16 = 0.
Proof. pose proof (Halign _ _ _ _ _ _ _ HenvE) as H. exact (Forall_inv H). Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof pl_laws as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma pl_sp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32.
Proof. rewrite unsigned_lit; lia. Qed.

Lemma pl_sp_mod : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0.
Proof.
  rewrite pl_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
  replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

Lemma pl_hA : 0 < A /\ A + GZ_STATE_SIZE < 2 ^ 63.
Proof. pose proof HgfE as H0. destruct H0 as [_ Hok]. destruct (Hok g eq_refl) as [_ H]. exact H. Qed.

(** The gz_error(state, Z_MEM_ERROR, "out of memory") call of the failure arms, and gz_look's -1. *)
Lemma pl_err_call : forall (g0 : G) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g0)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g0 ->
  g_self g0 = g_self g -> gz_ok g0 -> g_mode g0 = GZ_READ -> gz_er (Some g0) -> x_have (g_x g0) = 0 ->
  g_size g0 = 0 -> rd_ok rd_eof (Some g0) s -> same_pos g g0 -> frm0 fc ->
  implM usegs (gz_error gops g0 Z_MEM_ERROR (Some msg_out_of_memory)) s (fun g' s' ms' => evt usegs (Q (g', -1) s') ms')
    (MS (mkR (wz PC_GLK_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz A) (wz (-4)) (wz A_MSG_OOM) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_ERROR_FN) fc None m (seg_rom usegs)).
Proof.
  intros g0 s m F fc t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hrel Hself Hok0 Hm0 Her0 Hhv0 Hsz0 Hrok0 Hpos0 Hfc.
  laws. destruct pl_hA as [HA0 HA63].
  assert (EA : addr (g_self g0) = A) by (rewrite Hself; reflexivity).
  destruct (Her0 g0 eq_refl Hm0) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok0 & _).
  pose proof (Hz0 Hsz0) as Ezn.
  pose proof Hok0 as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Hag).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Eain in Hzs. unfold gz_zstate in Hz. rewrite Ezn in Hz. destruct Hz as [jz Hz].
  pose proof Hmem as (_ & _ & _ & Hpm & Hmsgm).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof (Lperm _ _ _ _ _ _ _ _ (pl_perm_allocs g0 Hsz0 Ezn) Henv) as Henv'.
  (* the path block lies outside the state block, a message is a block in range *)
  assert (HOr : Forall (fun iv => addr (g_self g0) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g0))
                       (fp_of addr [(fst (g_path g0), zlen (snd (g_path g0)) + 1)])).
  { pose proof Hdisj as D. rewrite (pl_fp_nobuf g0 Hsz0 Ezn) in D. cbn [ivs_disjoint] in D. destruct D as [DA _].
    inversion DA as [|? ? Hp _]; subst. cbv beta in Hp. cbn [fst snd] in Hp.
    cbn [fp_of map fst snd]. apply Forall_cons; [cbv beta; cbn [fst snd]; lia| apply Forall_nil]. }
  assert (Hmr : forall p bs, g_msg g0 = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite (pl_fp_nobuf g0 Hsz0 Ezn) in R. unfold msg_allocs in R.
    rewrite E in R. cbn [fp_of map fst snd] in R.
    inversion R as [|? ? _ R1]; subst. inversion R1 as [|? ? _ R2]; subst. inversion R2 as [|? ? Hm _]; subst.
    cbv beta in Hm. cbn [fst snd] in Hm. unfold zlen in Hm. lia. }
  pose proof (ERR g0 Z_MEM_ERROR (Some msg_out_of_memory) A_MSG_OOM [(fst (g_path g0), zlen (snd (g_path g0)) + 1)]
                nxt inp outp start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_MEM_ERROR; lia) Ok18
                ltac:(rewrite EA; exact HA0) ltac:(rewrite EA; exact HA63) Ok25 (or_introl eq_refl) HOr Hmok0 Hmr)
    as EC.
  cbv zeta in EC. unfold call_contract in EC.
  eapply implM_mono.
  { change (wz GZ_ERROR_FN) with (wz (gzio_pc_u FGz_error)).
    eapply EC; [exact Henv'| | rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc].
    cbv beta iota. rewrite EA.
    split; [exact Hhead|]. split; [exact (conj (proj1 Hpm) Ok24)|]. split; [reflexivity|].
    split; [rewrite pa_gzw_wz; reflexivity|].
    split; [exact (pl_oom_cstr m MI)|]. split; [exact pl_oom_ro|]. split; [vm_compute; discriminate|].
    split; [reflexivity| intros E; exfalso; exact (E eq_refl)]. }
  intros g' s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & GH2 & Hmsg2).
  cbv beta.
  rewrite ret_pc_even by (unfold PC_GLK_ERR; lia).
  assert (FRE : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x <
                  bv_unsigned sp + -32 + Z.of_nat (cells_size [CB 8 j; C8 s1; C8 s0; C8 ra]) -> m2 x = m x).
  { intros x Hx. eapply Labove; [exact Hfr2| rewrite pl_sp'; lia| exact I]. }
  pose proof (pa_rw_cells_eq usegs m m2 _ _ FR FRE) as FR2.
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite pl_sp' in STK2.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  eapply evt_mono.
  { eapply glk_after_error with (A := A) (lo := lo) (j := j); first [exact FR2 | exact STK2 | exact MI2 | lia]. }
  intros ms3 H3. unfold glk_ret in H3.
  destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                  -> & MU30 & WM3 & MI3 & STK3 & _).
  assert (MU3 : munch [(lo, bv_unsigned sp)] m2 m3) by (eapply munch_weaken; [|exact MU30]; intros x _; exact I).
  destruct Herr' as (have' & err' & msg' & Eg' & Eerr' & Ehave'). subst g'.
  assert (Eh : have' = 0) by (destruct Ehave' as [Eh| Eh]; [exact Eh| rewrite Eh; exact Hhv0]).
  assert (Ee : err' = Z_MEM_ERROR) by (destruct Eerr' as [Ee| Ee]; exact Ee).
  subst have' err'.
  assert (Hsz2 : g_size (set_msg msg' (set_err Z_MEM_ERROR (set_have 0 g0))) = 0) by exact Hsz0.
  assert (Ezn2 : s_z (g_strm (set_msg msg' (set_err Z_MEM_ERROR (set_have 0 g0)))) = ZNone) by exact Ezn.
  assert (Eain2 : s_ain (g_strm (set_msg msg' (set_err Z_MEM_ERROR (set_have 0 g0)))) = 0) by exact Eain.
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  (* env: the frame pops, then nothing written outside the free stack *)
  pose proof (pl_frame_stk m2 lo (bv_unsigned sp) j s1 s0 ra STK2 FR2 ltac:(lia)) as STKt.
  pose proof (Lpop c s' m2 _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv2 HenvE ltac:(rewrite pl_sp'; lia)
                ltac:(rewrite pl_sp'; exact STKt)) as Henv4.
  pose proof (Lperm _ _ _ _ _ _ _ _ (Permutation_sym (pl_perm_allocs _ Hsz2 Ezn2)) Henv4) as Henv5.
  assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some (set_msg msg' (set_err Z_MEM_ERROR
                   (set_have 0 g0)))))) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c s' m2 m3 _ sp tp lo Henv5 MU3' WM3 MI3) as [Henv6 Hfr6].
  split; [exact Henv6|].
  pose proof (Lmono c s s' m m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite pl_sp'; lia) (fun x H => H))
    as Fr2.
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) Hfr6)|].
  split; [apply keeps_nil|].
  (* the result: -1, the handle as gz_error left it *)
  rewrite EA in Hk2, GH2.
  destruct (pl_fp_msg g0 (set_msg msg' (set_err Z_MEM_ERROR (set_have 0 g0))) Hsz0 Ezn Hsz2 Ezn2 eq_refl eq_refl
              Hdisj Hrng (fun p bs E => proj2 (Hmsg2 p bs E))) as [Hdisj2 Hrng2].
  unfold rd_pos. split; [|split].
  2: { cbn [fst]. destruct Hpos0 as (P1 & P2 & P3 & _ & P5). refine (conj P1 (conj P2 (conj P3 (conj _ P5)))).
       rewrite Hhave. reflexivity. }
  2: { unfold look_res. cbn [fst snd]. split; [intros E; discriminate E|].
       intros _. split; intros Hc; cbn in Hc; discriminate Hc. }
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [right; reflexivity|]. split; [exact Hm0|].
  split; [|split; [exact (pl_er_err g0 0 Z_MEM_ERROR msg' Her0 Hm0 eq_refl eq_refl Hmo')|]].
  2: { intros g1 E _. injection E as <-. eapply rd_frame; [exact Hfr2| exact (Hrok0 g0 eq_refl Hm0)]. }
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| | exact Eain| exact MU3| exact WM3|].
  2: { pose proof (law_below _ _ _ _ _ _ _ Henv5) as Hb.
       change (Forall (fun iv => snd iv <= lo) (gz_fp addr dblocks iblocks (set_msg msg' (set_err Z_MEM_ERROR
                 (set_have 0 g0))))) in Hb.
       eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
       split; [lia| exact I]. }
  split; [split; [rewrite <- EA; reflexivity|]|].
  2: { intros g1 E. injection E as <-. exact (conj (pl_ok_err g0 0 Z_MEM_ERROR msg' Hok0 eq_refl eq_refl) (conj HA0 HA63)). }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact GH2|].
  split.
  { rewrite Eain2. eapply pa_keeps_cells; [exact Hzs| exact Hk2| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. lia. }
  split.
  { destruct Hfields as (F1 & F2' & F3 & F4 & F5 & F6 & F7 & F8).
    refine (conj F1 (conj F2' (conj _ (conj F4 (conj F5 (conj F6 (conj F7 F8))))))).
    intros [Hs _]. exfalso. apply Hs. exact Hsz0. }
  split.
  { split; [intros Hs; exfalso; apply Hs; exact Hsz0|].
    split; [intros [Hs _]; exfalso; apply Hs; exact Hsz0|].
    split; [intros Ha; exfalso; apply Ha; exact Eain|].
    split.
    - change (u8arr usegs m2 (addr (fst (g_path g0))) (gz_bytes (snd (g_path g0) ++ [0]))).
      eapply u8arr_agree; [exact Hpm|].
      eapply keeps_agree_iv; [exact Hk2| right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
    - intros p bs E. exact (proj1 (Hmsg2 p bs E)). }
  split.
  { unfold gz_zstate. rewrite Ezn2. exists jz.
    eapply pa_keeps_cells; [exact Hz| exact Hk2| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
    cbn [cells_size csize]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia. }
  split; [exact Hdisj2| exact Hrng2].
Qed.

Lemma pl_sub_nil : forall O, sub_fp [] (fp_of addr O).
Proof. intros O x _. exact I. Qed.

(** A write inside what the gz layer owns, between calls (gz_look's frame pushed). *)
Lemma pl_own_step : forall s m m1 O W, env c s m O (wz (bv_unsigned sp + -32)) tp lo ->
  munch W m m1 -> wmono usegs m m1 -> mem_inv usegs m1 -> sub_fp W (fp_of addr O) ->
  env c s m1 O (wz (bv_unsigned sp + -32)) tp lo /\ frame c s s m m1 sp [].
Proof.
  intros s m m1 O W Henv MU WM MI HW. laws.
  assert (MU' : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -32))) :: fp_of addr O) m m1).
  { eapply munch_weaken; [|exact MU]. intros x Hx. apply HW. destruct Hx as [_ Hx]. exact Hx. }
  destruct (Lown c s m m1 _ _ tp lo Henv MU' WM MI) as [Henv1 Hfr1]. split; [exact Henv1|].
  exact (Lmono c s s m m1 sp (wz (bv_unsigned sp + -32)) [] [] Hfr1 ltac:(rewrite pl_sp'; lia) (fun x H => H)).
Qed.

(** The gz_avail call (at the first call site, or at the second when [two]), and gz_look's return with its result. *)
Lemma pl_avail_call : forall (two : bool) (g1 : G) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g1)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) ->
  g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 -> same_pos g g1 ->
  frm0 fc ->
  implM usegs (gz_avail gops gfuel g1) s
    (fun z s' ms' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ evt usegs (Q z s') ms')
    (MS (mkR (wz (if two then PC_GLK_AVAIL2 else PC_GLK_AVAIL)) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A)
             (wz (A + 136)) (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom usegs)).
Proof.
  intros two g1 s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc.
  laws.
  pose proof (AVAIL g1 A Hsz1) as AV. unfold gz_contract, call_contract in AV.
  eapply implM_mono.
  { change (wz GZ_AVAIL) with (wz (gzio_pc_u FGz_avail)).
    eapply AV; [exact Henv| | rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc].
    cbv beta. unfold rd_live. exact (conj (conj Hgf eq_refl) (conj Hm1 (conj Her1 Hrok1))). }
  intros [ga ra'] s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres). destruct Hres as [Hres [Hposa Hlra]].
  destruct Hres as (Ec0 & Hr & Hmga & Hgfa & Hera & Hroka). cbn [fst snd] in Ec0, Hr, Hmga, Hgfa, Hera, Hroka.
  destruct (Hera ga eq_refl Hmga) as (_ & _ & Eaina & _).
  split; [exact Hr|]. split; [exact Eaina|].
  rewrite ret_pc_even by (destruct two; unfold PC_GLK_AVAIL, PC_GLK_AVAIL2; lia). subst c0. rewrite pa_gzw_wz.
  (* what the caller knew, across gz_avail *)
  assert (FRE : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x <
                  bv_unsigned sp + -32 + Z.of_nat (cells_size [CB 8 j; C8 s1; C8 s0; C8 ra]) -> m2 x = m x).
  { intros x Hx. eapply Labove; [exact Hfr2| rewrite pl_sp'; lia| exact I]. }
  pose proof (pa_rw_cells_eq usegs m m2 _ _ FR FRE) as FR2.
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite pl_sp' in STK2.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  pose proof Hgfa as Hgfa0. destruct Hgfa as [[Hfa Hrela] Hoka].
  destruct Hrela as (nx & ip & op & st & sk & ni & no & ti & to & hw & eo & pa & rs & ao & q0 & q1 & p1 & p2 &
                     Hh & Hzs & _).
  rewrite Eaina in Hzs.
  eapply evt_mono.
  { destruct two;
      [ eapply glk_after_avail2 with (A := A) (lo := lo) (r := ra') (ni := ni) (ti := ti) (no := no) (ao := ao)
          (to := to) (zp1 := p1) (zp2 := p2) (j := j)
      | eapply glk_after_avail with (A := A) (lo := lo) (r := ra') (ni := ni) (ti := ti) (no := no) (ao := ao)
          (to := to) (zp1 := p1) (zp2 := p2) (j := j)];
      first [exact FR2 | exact STK2 | exact Hzs | exact MI2 | exact Hr | lia]. }
  intros ms3 H3. unfold glk_ret in H3.
  destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                  -> & MU30 & WM3 & MI3 & STK3 & _).
  assert (MU3 : munch [(lo, bv_unsigned sp)] m2 m3) by (eapply munch_weaken; [|exact MU30]; intros x _; exact I).
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  (* env: the frame pops, then nothing written outside the free stack *)
  pose proof (pl_frame_stk m2 lo (bv_unsigned sp) j s1 s0 ra STK2 FR2 ltac:(lia)) as STKt.
  pose proof (Lpop c s' m2 _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv2 HenvE ltac:(rewrite pl_sp'; lia)
                ltac:(rewrite pl_sp'; exact STKt)) as Henv4.
  assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some ga))) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c s' m2 m3 _ sp tp lo Henv4 MU3' WM3 MI3) as [Henv5 Hfr5].
  split; [exact Henv5|].
  pose proof (Lmono c s s' m m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite pl_sp'; lia) (fun x H => H))
    as Fr2.
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) Hfr5)|].
  split; [apply keeps_nil|].
  unfold rd_pos. split; [|split; [cbn [fst] in Hposa |- *; exact (same_pos_trans g g1 ga Hpos1 Hposa)| exact Hlra]].
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [exact Hr|]. split; [exact Hmga|].
  split; [|split; [exact Hera| exact Hroka]].
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgfa0| exact Eaina| exact MU3| exact WM3|].
  pose proof (law_below _ _ _ _ _ _ _ Henv2) as Hb.
  change (Forall (fun iv => snd iv <= lo) (gz_fp addr dblocks iblocks ga)) in Hb.
  eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
  split; [lia| exact I].
Qed.

(** gz_look's return with [r] from inside its frame at [m]: the frame popped, the writes since [m] the handle's own. *)
Lemma pl_ret : forall (g2 g' : G) (s : St) (m m3 : mem) (j : list byte) (W : list (Z * Z)) (r : Z)
    (w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 : word) (F : bvmap 5 word) (fc : bv 32),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g2)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  munch W m m3 -> wmono usegs m m3 -> mem_inv usegs m3 -> sub_fp W (fp_of addr (own (Some g2))) ->
  own (Some g') = own (Some g2) ->
  rpos g A (g', r) s m3 (wz r) ->
  frm0 fc ->
  Q (g', r) s (MS (mkR ra sp gp tp w0 w1 w2 s0 s1 (wz r) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6)
                  F (ret_pc ra) fc None m3 (seg_rom usegs)).
Proof.
  intros g2 g' s m m3 j W r w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F fc FR Henv Hfr MU WM MI HW Eown Hpos Hfc.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (pl_frame_stk m lo (bv_unsigned sp) j s1 s0 ra STK FR ltac:(lia)) as STKt.
  pose proof (Lpop c s m _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv HenvE ltac:(rewrite pl_sp'; lia)
                ltac:(rewrite pl_sp'; exact STKt)) as Henv4.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g2))) m m3).
  { eapply munch_weaken; [|exact MU]. intros x Hx. apply HW. destruct Hx as [_ Hx]. exact Hx. }
  destruct (Lown c s m m3 _ sp tp lo Henv4 MU' WM MI) as [Henv5 Hfr5].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eown; exact Henv5|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr5)|].
  split; [apply keeps_nil| exact Hpos].
Qed.

(** The 'G' arm (direct = -1, junk = -1), from inflateReset's call: the stream reset, then direct = 0, junk = 0,
    how = GZIP and gz_look's 0. *)
Lemma pl_reset_call : forall (g1 : G) (i : IS) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g1)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) ->
  g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> same_pos g g1 -> g_size g1 <> 0 ->
  g_direct g1 = -1 -> g_junk g1 = -1 -> s_z (g_strm g1) = ZInf i -> frm0 fc ->
  evt usegs (Q (reset_of g1 (gi_reset gops i), 0) s)
    (MS (mkR (wz PC_GLK_GRESET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz (A + 136))
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GLK_IRESET) fc None m (seg_rom usegs)).
Proof.
  intros g1 i s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm1 Her1 Hrok1 Hpos1 Hsz1 Hd1 Hj1
         Hz1 Hfc.
  laws.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g1 eq_refl) as [Hgok [HA0 HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain & _).
  rewrite Eain in Hzs.
  unfold gz_zstate in Hz. rewrite Hz1 in Hz. destruct Hz as (Hzri & Eti & Eto). subst ti to.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  (* inflateReset(&strm) *)
  pose (O := (g_self g1, GZ_STATE_SIZE) :: noz g1).
  assert (Eown : own (Some g1) = O ++ iblocks i).
  { cbn [owned]. unfold gz_allocs, gz_owned, z_allocs, O, noz, msg_allocs. rewrite Hz1.
    replace (g_size g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz1).
    cbn [app]. f_equal. rewrite <- !app_assoc. reflexivity. }
  destruct (noz_sep addr dblocks iblocks g1 Hsz1 Hdisj) as [Hnz Hzs_self].
  unfold z_allocs in Hnz, Hzs_self. rewrite Hz1 in Hnz, Hzs_self. rewrite <- Hfile in Hnz, Hzs_self.
  set (Kx := (A, A + GZ_OFF_STRM) :: fp_of addr (noz g1)).
  assert (Hdk : disj_all ((A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx).
  { unfold disj_all, Kx. constructor.
    - cbn [disjoint_from fst snd]. split; [unfold GZ_OFF_STRM; lia|].
      apply kit_disj_forall. eapply Forall_impl; [|exact Hzs_self]. intros [x y] H. cbn [fst snd] in H |- *.
      unfold GZ_STATE_SIZE, GZ_OFF_STRM in *. lia.
    - eapply Forall_impl; [|exact Hnz]. intros [x y] [H1 H2]. cbn [fst snd disjoint_from] in H1, H2 |- *.
      split; [unfold GZ_STATE_SIZE, ZSTREAM_SIZE, GZ_OFF_STRM in *; lia|].
      apply kit_disj_forall. eapply Forall_impl; [|exact H2]. intros [x' y'] H. cbn [fst snd] in H |- *. lia. }
  assert (Hoi : owned_in addr (O ++ iblocks i) [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)]).
  { constructor; [|constructor]. exists A, (A + GZ_STATE_SIZE).
    split; [| cbn [fst snd]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE, GZ_OFF_STRM; lia].
    unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity. }
  assert (Hkx : kx_off addr (O ++ iblocks i) (wz (bv_unsigned sp + -32)) Kx).
  { apply kit_kx_owned. unfold Kx. constructor.
    - exists A, (A + GZ_STATE_SIZE). split; [| cbn [fst snd]; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
      unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity.
    - apply Forall_forall. intros iv Hiv. exists (fst iv), (snd iv). split; [| lia].
      unfold O. cbn [app]. right. unfold fp_of in Hiv |- *. rewrite map_app. apply in_or_app. left. destruct iv; exact Hiv. }
  (* ireset_spec_u's three 1.4 UBSan premises *)
  assert (Hal8 : (A + GZ_OFF_STRM) mod 8 = 0) by (pose proof pl_A16; unfold GZ_OFF_STRM; lia).
  assert (Hsep3 : Forall (fun iv => A + GZ_OFF_STRM + ZSTREAM_SIZE <= fst iv \/ snd iv <= A + GZ_OFF_STRM)
                    (fp_of addr (iblocks i))).
  { eapply Forall_impl; [|exact Hzs_self]. intros [x y] H. cbn [fst snd] in H |- *.
    unfold GZ_STATE_SIZE, ZSTREAM_SIZE, GZ_OFF_STRM in *. lia. }
  assert (Hpos3 : Forall (fun iv => 0 < fst iv) (fp_of addr (iblocks i))).
  { assert (Hr : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (O ++ iblocks i))).
    { rewrite <- Eown. exact Hrng. }
    unfold fp_of in Hr. rewrite map_app in Hr. apply Forall_app in Hr. destruct Hr as [_ Hr].
    eapply Forall_impl; [|exact Hr]. intros iv [H _]. exact H. }
  pose proof (IRESET O (A + GZ_OFF_STRM) ni 0 no ao i p1 p2 Kx Hdk Hoi ltac:(unfold GZ_OFF_STRM; lia) Hal8 Hsep3 Hpos3)
    as IC.
  unfold call_contract in IC.
  eapply evt_cut.
  { apply (pl_call_ret (gi_reset gops i)).
    change (wz GLK_IRESET) with (wz GZC_INFLATERESET_U).
    eapply IC; [rewrite <- Eown; exact Henv| | rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc].
    cbv beta. split; [exact Hzs|]. split; [exact Hzri|]. split; [unfold GZ_OFF_STRM; reflexivity| exact Hkx]. }
  intros ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  destruct Hres as (Ec0 & Hib & [p1' [p2' Hzs2]] & Hzri2).
  rewrite ret_pc_even by (unfold PC_GLK_GRESET; lia).
  cbv beta in Henv2. rewrite <- Eown in Henv2.
  assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
  { eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr2| rewrite pl_sp'; lia| exact I]. }
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite pl_sp' in STK2.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (GH2 : rw_cells usegs m2 A
             (gz_head (x_have (g_x g1)) nxt (x_pos (g_x g1)) (g_mode g1) (g_fd g1) (addr (fst (g_path g1)))
                (g_size g1) (g_want g1) inp outp (g_direct g1) how start eof past (g_level g1) (g_strategy g1) rst skip
                (g_seek g1) (g_err g1) (msg_addr addr g1) (pad0_14 g1 pad0) pad1)).
  { eapply pa_keeps_cells; [exact Hhead| exact Hk2| left; reflexivity| lia|].
    rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  pose proof (glk_hd_of g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 GH2) as GG2.
  rewrite Hd1, Hj1 in GG2.
  (* direct = 0, junk = 0, how = GZIP; the return *)
  eapply evt_mono.
  { eapply glk_after_reset with (A := A) (lo := lo) (j := j);
      first [exact FR2 | exact STK2 | exact GG2 | exact MI2 | lia]. }
  intros ms3 Hret. unfold glk_ret in Hret.
  destruct Hret as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                    -> & MU3 & WM3 & MI3 & _ & GH3).
  cbn [Z.eqb Pos.eqb] in GH3.
  set (g' := reset_of g1 (gi_reset gops i)).
  eapply pl_ret with (g2 := g1) (W := [(A, A + GZ_OFF_STRM)]);
    [exact FR2| exact Henv2| | exact MU3| exact WM3| exact MI3| | exact (own_reset dblocks iblocks g1 i _ Hz1 Hib)| |
     exact Hfc2].
  { pose proof (Lmono c s s m m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite pl_sp'; lia) (fun x H => H))
      as Fr2.
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2). }
  { intros x Hx. cbn [outside]. split; [|exact I].
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g1)) as H. rewrite <- Hfile in H.
    unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia. }
  unfold rd_pos, rd_res, rd_after. cbn [fst snd].
  split; [|split].
  2: { exact Hpos1. }
  2: { unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz1| intros E; discriminate E]. }
  split; [rewrite pa_gzw_wz; reflexivity|].
  split; [left; reflexivity|]. split; [exact Hm1|].
  split; [|split].
  2: { exact (er_reset g1 (gi_reset gops i) Her1 Hm1 Hsz1 Hj1). }
  2: { intros g0 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok1 g1 eq_refl Hm1)). }
  split; [split; [exact Hfile|]|].
  2: { intros g0 E. injection E as <-. exact (conj (ok_reset g1 (gi_reset gops i) Hgok Hm1) (conj HA0 HA63)). }
  rewrite Hfile.
  assert (Hmem2 : gz_mem usegs addr dblocks iblocks m2 g1 inp outp ni).
  { eapply gz_mem_keeps_noz; [exact Hfields| exact Hmem| exact Hsz1| | exact Hk2|].
    - intros Ha. exfalso. exact (Ha Eain).
    - intros iv Hiv. unfold Kx. right. exact Hiv. }
  eapply (rel_hd addr dblocks iblocks zrd zri d_tin d_tout i_tin i_tout zrd_frame zri_frame m2 m3 g1 g' nxt inp outp
            start skip ni no (i_tin (gi_reset gops i)) (i_tout (gi_reset gops i)) GZIP eof past rst ao pad0 pad1 p1' p2');
    [exact Hfields| exact Hmem2| | exact Hdisj| exact Hrng| | exact WM3| | | | | reflexivity| reflexivity| reflexivity
    | reflexivity| reflexivity| | reflexivity| exact Hm1| exact Hm1].
  - unfold gz_zstate, g', reset_of. cbn [set_direct set_junk set_how set_z set_strm g_strm s_z].
    rewrite <- Hfile. exact (conj Hzri2 (conj eq_refl eq_refl)).
  - eapply munch_weaken; [|exact MU3]. intros x Hx. unfold hz_iv in Hx. rewrite <- Hfile in Hx.
    cbn [outside] in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I].
  - rewrite <- Hfile. apply (glk_hd_to g'); [exact Hm1| exact L16|].
    replace (g_junk g') with 0 by (unfold g', reset_of; cbn [set_direct set_junk g_junk]; rewrite Hj1; reflexivity).
    exact GH3.
  - rewrite <- Hfile. change (s_ain (g_strm g')) with (s_ain (g_strm g1)). rewrite Eain.
    eapply rw_cells_transport; [exact Hzs2| exact MU3| exact WM3|].
    rewrite zs_head_size. cbn [disjoint_from]. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
  - exact (fields_reset addr g1 (gi_reset gops i) inp outp nxt start skip ni no how eof past rst ao Hfields Hm1).
  - right. split; reflexivity.
  - unfold z_allocs, g', reset_of. cbn [set_direct set_junk set_how set_z set_strm g_strm s_z]. rewrite Hz1. exact Hib.
Qed.

(** At the direct / junk test (frame pushed, the buffers and the inflate state allocated): the three arms. *)
Lemma pl_tst : forall (g1 : G) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g1)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) ->
  g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 -> same_pos g g1 ->
  frm0 fc ->
  implM usegs (gz_look gops gfuel g1) s Q
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_TST) fc None m (seg_rom usegs)).
Proof.
  intros g1 s m F fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc.
  laws.
  destruct (Her1 g1 eq_refl Hm1) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok &
                                     Hob & Hjk & Hbuf).
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Eain in Hzs.
  pose proof (glk_hd_of g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 Hhead) as GH.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  assert (Hdi : - 2 ^ 31 <= g_direct g1 < 2 ^ 31) by (destruct Edir as [E|[E|E]]; rewrite E; lia).
  assert (Hfar : Forall (fun iv => disjoint_from [] (fst iv) (snd iv - fst iv)) (gz_fp addr dblocks iblocks g1))
    by (apply Forall_forall; intros iv _; exact I).
  destruct Hjk as [Ej|Ej].
  - destruct (Z.eq_dec (g_direct g1) (-1)) as [Ed|Ed].
    + (* a 'G' handle's first look: inflateReset *)
      destruct (Hz1 Hsz1) as [i Ei].
      apply (pl_model_reset g1 i s Q _ Hsz1 Ed Ej Ei).
      rewrite Ed, Ej in GH.
      eapply evt_cut.
      { eapply glk_tst_reset with (A := A) (lo := lo) (j := j);
          first [exact FR | exact STK | exact GH | exact MI | lia]. }
      intros ms1 Hat. unfold glk_at in Hat.
      destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                       -> & Ha0 & [j1 FR1] & STK1 & _ & MU1 & WM1 & MI1).
      subst b0.
      destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
      eapply pl_reset_call; [exact FR1| exact Henv1| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)| | exact Hm1| exact Her1|
                             exact Hrok1| exact Hpos1| exact Hsz1| exact Ed| exact Ej| exact Ei| exact Hfc].
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1| exact Hfar].
    + (* auto-detect at the start: gz_avail *)
      apply (pl_model_avail g1 s Q _ Hsz1 Ed ltac:(lia)).
      eapply implM_evt.
      { eapply glk_tst_avail with (A := A) (lo := lo) (j := j);
          first [exact FR | exact STK | exact GH | exact MI | exact Ed | lia]. }
      intros ms1 Hat. unfold glk_at in Hat.
      destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                       -> & Ha0 & [j1 FR1] & STK1 & _ & MU1 & WM1 & MI1).
      subst b0.
      destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
      eapply (pl_avail_call false); [exact FR1| exact Henv1| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)| | exact Hm1|
                                     exact Her1| exact Hrok1| exact Hsz1| exact Hpos1| exact Hfc].
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1| exact Hfar].
  - (* a later member: wait for input with gz_avail, the second site *)
    apply (pl_model_avail2 g1 s Q _ Hsz1 Ej Eain).
    rewrite Ej in GH.
    eapply implM_evt.
    { eapply glk_tst_avail2 with (A := A) (lo := lo) (j := j) (ni := ni) (ti := ti) (no := no) (ao := ao) (to := to)
        (zp1 := p1) (zp2 := p2);
        first [exact FR | exact STK | exact GH | exact Hzs | exact MI | lia]. }
    intros ms1 Hat. unfold glk_at in Hat.
    destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                     -> & Ha0 & [j1 FR1] & STK1 & _ & MU1 & WM1 & MI1).
    subst b0.
    destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
    eapply (pl_avail_call true); [exact FR1| exact Henv1| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)| | exact Hm1|
                                  exact Her1| exact Hrok1| exact Hsz1| exact Hpos1| exact Hfc].
    eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1| exact Hfar].
Qed.

(** size <> 0: the frame, then the test. *)
Lemma pl_nz : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  g_size g <> 0 -> frm0 fc ->
  implM usegs (gz_look gops gfuel g) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_LOOK) fc None mE (seg_rom usegs)).
Proof.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hnz Hfc. laws.
  destruct (Her g eq_refl Hmode) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof HgfE as Hgf0. pose proof HgfE as Hgf1. destruct Hgf1 as [[_ Hrel] Hok].
  destruct (Hok g eq_refl) as [Hgok [Hnz0 Hhi]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmode Hhead) as GH.
  assert (Hsz30 : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; [contradiction| lia]).
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  eapply implM_evt.
  { eapply glk_nz_to_tst with (A := A) (lo := lo); first [exact pl_A16 | exact GH | exact STK | exact MI | lia]. }
  intros ms1 Hat. unfold glk_tst in Hat.
  destruct Hat as (ra' & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & [j FR] & STK1 & GH1 & MU1 & WM1 & MI1).
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) mE m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -32)) tp lo HenvE ltac:(rewrite pl_sp'; lia) MU1' WM1 MI1)
    as Henv1.
  pose proof (Lloc c sE mE m1 sp [] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
  eapply pl_tst; [exact FR| exact Henv1| exact Fr1| | exact Hmode| exact Her| exact Hrok| exact Hnz|
                  exact (same_pos_refl g)| exact Hfc].
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1|].
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hb.
  eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
  split; [lia| exact I].
Qed.

(* ------------------------------------------------------------------------- *)
(* size = 0: what the handle is at the entry                                 *)
(* ------------------------------------------------------------------------- *)

Variables (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 jz : list byte).
Local Notation hd size inp' outp' :=
  (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) size (g_want g) inp' outp'
           (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
           (pad0_14 g pad0) pad1).
Hypothesis Hhead : rw_cells usegs mE A (hd (g_size g) inp outp).
Hypothesis Hzs : rw_cells usegs mE (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2).
Hypothesis Hfields : gz_fields addr g inp outp nxt start skip ni no how eof past rst ao.
Hypothesis Hpath : u8arr usegs mE (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])).
Hypothesis Hmsg : forall p bs, g_msg g = Some (p, bs) -> u8arr usegs mE (addr p) (gz_bytes (bs ++ [0])).
Hypothesis Hzz : rw_cells usegs mE (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz].
Hypothesis Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g).
Hypothesis Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).
Hypothesis Hsz0 : g_size g = 0.

(** The head as [RLook]'s segments take it ([RLook.glk_hd]: junk and again as word cells), and back. *)
Local Notation ghd size inp' outp' :=
  (glk_hd (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) size (g_want g) inp' outp'
          (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g) (g_strategy g) rst skip (g_err g)
          (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1).

Lemma pl_pad0_len : (16 <= length pad0)%nat.
Proof. eapply head_cells_pad0_len. exact Hhead. Qed.

Lemma pl_hd_of : forall m size inp' outp', rw_cells usegs m A (hd size inp' outp') -> rw_cells usegs m A (ghd size inp' outp').
Proof. intros m size inp' outp' H. exact (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmode H). Qed.

Lemma pl_hd_to : forall m size inp' outp', rw_cells usegs m A (ghd size inp' outp') -> rw_cells usegs m A (hd size inp' outp').
Proof. intros m size inp' outp' H. exact (glk_hd_to g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmode pl_pad0_len H). Qed.

Lemma pl_er_parts : g_how g = LOOK /\ s_ain (g_strm g) = 0 /\ 0 < g_want g < 2 ^ 30 /\ 0 <= g_fd g
                    /\ s_z (g_strm g) = ZNone.
Proof.
  destruct (Her g eq_refl Hmode) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  destruct Ehow as [Ehow|(_ & _ & Hc)]; [|exfalso; exact (Hc Hsz0)].
  exact (conj Ehow (conj Eain (conj Hwant (conj Hfd (Hz0 Hsz0))))).
Qed.

Lemma pl_gok : gz_ok g.
Proof. pose proof HgfE as H0. destruct H0 as [_ Hok]. exact (proj1 (Hok g eq_refl)). Qed.

Lemma pl_fp_split : gz_fp addr dblocks iblocks g = (A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g).
Proof. reflexivity. Qed.

(** What the handle owns besides its block lies below the stack and outside the block. *)
Lemma pl_owned_out : Forall (fun iv => snd iv <= lo /\ (A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A))
                            (fp_of addr (gz_owned dblocks iblocks g)).
Proof.
  pose proof Hdisj as H. rewrite pl_fp_split in H. cbn [ivs_disjoint fst snd] in H. destruct H as [H _].
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (Forall (fun iv => snd iv <= lo) ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))) in Hb.
  inversion Hb as [|? ? _ Hb']; subst. rewrite Forall_forall in H, Hb' |- *. intros iv Hiv.
  pose proof (H iv Hiv). pose proof (Hb' iv Hiv). cbv beta in *. lia.
Qed.

(** The path and the message, unchanged. *)
Definition pl_pm (m : mem) : Prop :=
  u8arr usegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))
  /\ (forall p bs, g_msg g = Some (p, bs) -> u8arr usegs m (addr p) (gz_bytes (bs ++ [0]))).

Lemma pl_pm_keeps : forall m m' K, pl_pm m -> keeps usegs K m m' ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> In iv K) -> pl_pm m'.
Proof.
  intros m m' K [Hp Hm] HK HKi.
  assert (T : forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) ->
                n = Z.of_nat (length bs) -> u8arr usegs m (addr p) (gz_bytes bs) -> u8arr usegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hin En Hu. eapply u8arr_agree; [exact Hu|].
    eapply keeps_agree_iv; [exact HK| apply HKi; exact Hin| lia|]. unfold gz_bytes. rewrite length_map. lia. }
  split.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity| exact Hp].
    apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
  - intros p bs E. apply (T p (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity| exact (Hm p bs E)].
    apply (in_fp addr _ (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs E).
Qed.

Lemma pl_pm_munch : forall m m' W, pl_pm m -> munch W m m' -> wmono usegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) -> pl_pm m'.
Proof.
  intros m m' W [Hp Hm] Hmu Hwm HW. rewrite Forall_forall in HW.
  assert (T : forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) ->
                n = Z.of_nat (length bs) -> u8arr usegs m (addr p) (gz_bytes bs) -> u8arr usegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hin En [Hb Hw]. pose proof (HW _ Hin) as D. cbn [fst snd] in D. split.
    - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map.
      replace (Z.of_nat (length bs)) with (addr p + n - addr p) by lia. exact D.
    - eapply wr_at_transport; [exact Hw| exact Hwm]. }
  split.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity| exact Hp].
    apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
  - intros p bs E. apply (T p (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity| exact (Hm p bs E)].
    apply (in_fp addr _ (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs E).
Qed.

(** The allocations along the way: the entry's, then [in], then [out]. *)
Definition pl_O1 (rin : option ptr) : list (ptr * Z) :=
  match rin with Some p => (p, g_want g) :: own (Some g) | None => own (Some g) end.
Definition pl_O2 (rin rout : option ptr) : list (ptr * Z) :=
  match rout with Some p => (p, g_want g * 2) :: pl_O1 rin | None => pl_O1 rin end.

Lemma pl_sub_O1 : forall rin iv, In iv (gz_fp addr dblocks iblocks g) -> In iv (fp_of addr (pl_O1 rin)).
Proof. intros rin iv H. destruct rin as [pi|]; unfold pl_O1; [right; exact H| exact H]. Qed.

Lemma pl_sub_O2 : forall rin rout iv, In iv (gz_fp addr dblocks iblocks g) -> In iv (fp_of addr (pl_O2 rin rout)).
Proof.
  intros rin rout iv H. destruct rout as [po|]; unfold pl_O2; [right|]; apply pl_sub_O1; exact H.
Qed.

Lemma pl_sub_sb : forall O k, In (A, A + GZ_STATE_SIZE) (fp_of addr O) -> 0 <= k <= GZ_STATE_SIZE ->
  sub_fp [(A, A + k)] (fp_of addr O).
Proof.
  intros O k Hin Hk x Hx. cbn [outside]. split; [|exact I]. pose proof (outside_in _ _ _ _ Hx Hin). lia.
Qed.

(** After a callee returns to gz_look: its frame, the stack, cells in the state block and the path / message. *)
Lemma pl_after_call : forall s s' m m' O' K j,
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  frame c s s' m m' (wz (bv_unsigned sp + -32)) [] -> keeps usegs K m m' ->
  (forall iv, In iv (gz_fp addr dblocks iblocks g) -> In iv K) ->
  env c s' m' O' (wz (bv_unsigned sp + -32)) tp lo ->
  rw_cells usegs m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]
  /\ stk usegs m' lo (bv_unsigned sp + -32) /\ mem_inv usegs m'
  /\ (forall a cs, rw_cells usegs m a cs -> A <= a -> a + Z.of_nat (cells_size cs) <= A + GZ_STATE_SIZE ->
        rw_cells usegs m' a cs)
  /\ (pl_pm m -> pl_pm m').
Proof.
  intros s s' m m' O' K j FR Hfr HK HKi Henv. laws.
  split.
  { eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr| rewrite pl_sp'; lia| exact I]. }
  split.
  { pose proof (Lstk _ _ _ _ _ _ _ Henv) as S. rewrite pl_sp' in S.
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in S by lia. exact S. }
  split; [exact (Lmi _ _ _ _ _ _ _ Henv)|].
  split.
  - intros a cs Hc H1 H2. eapply pa_keeps_cells; [exact Hc| exact HK| apply HKi; apply in_gzfp_self| exact H1| exact H2].
  - intros Hp. eapply pl_pm_keeps; [exact Hp| exact HK|]. intros iv Hiv. apply HKi. apply in_gzfp_owned. exact Hiv.
Qed.

(** At gz_error's entry on a failure arm: the handle at [A] is [g] (no buffers), its head as the arm left it. *)
Lemma pl_rel_nobuf : forall m pin pout ni' j',
  rw_cells usegs m A (hd 0 pin pout) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni' 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j'] ->
  pl_pm m ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g.
Proof.
  intros m pin pout ni' j' GH ZS ZZ [Hp Hm].
  destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn).
  exists nxt, pin, pout, start, skip, ni', no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [rewrite Hsz0; exact GH|].
  split; [rewrite Eain; exact ZS|].
  split.
  { pose proof (pl_fields_nobuf g inp outp pin pout nxt start skip ni no how eof past rst ao Hfields Hsz0 Eain) as F.
    destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj F8 _)))))))).
    - intros H. contradiction.
    - (* size 0, so only the size-0 half, which names no next_in *)
      intros Hw. split; [intros H; contradiction| exact (proj2 (F9 Hw))]. }
  split.
  { split; [intros H; contradiction|]. split; [intros [H _]; contradiction|].
    split; [intros H; contradiction|]. split; [exact Hp| exact Hm]. }
  split; [unfold gz_zstate; rewrite Ezn; exists j'; exact ZZ|].
  split; [exact Hdisj| exact Hrng].
Qed.

(** The allocation-failure arm, from free(out) on (gz_error's call: [pl_err_call]). *)
Lemma pl_af_err : forall (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte) (pin pout : Z),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells usegs m A (hd 0 pin pout) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz] ->
  pl_pm m -> frm0 fc ->
  implM usegs (gz_error gops g Z_MEM_ERROR (Some msg_out_of_memory)) s
    (fun g' s' ms' => evt usegs (Q (g', -1) s') ms')
    (MS (mkR (wz PC_GLK_FIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_FIN) fc None m (seg_rom usegs)).
Proof.
  intros s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j pin pout FR Henv Hfr Hrd GH ZS ZZ PM Hfc. laws.
  destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply glk_fail_to_error with (A := A) (lo := lo) (size := 0) (pin := pin) (pout := pout) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & (Ha0 & Ha1 & Ha2) & [j1 FR1] & STK1 & GH1 & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0 b1 b2.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
  assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| exact I]. }
  assert (ZZ1 : rw_cells usegs m1 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZZ| exact MU1| exact WM1| exact I]. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. apply Forall_forall. intros iv _. exact I. }
  destruct pl_er_parts as (_ & _ & _ & _ & _).
  eapply pl_err_call; [exact FR1| exact Henv1| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)|
                       exact (pl_rel_nobuf m1 pin pout ni jz GH1 ZS1 ZZ1 PM1)| reflexivity| exact pl_gok| exact Hmode|
                       exact Her| exact Hhave| exact Hsz0| | exact (same_pos_refl g)| exact Hfc].
  intros g1 E _. injection E as <-. exact Hrd.
Qed.

(** ... from free(in) on. *)
Lemma pl_af_free_in : forall (rin : option ptr) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte) (pout : Z),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O1 rin) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells usegs m A (hd 0 (pl_pa rin) pout) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz] ->
  pl_pm m -> frm0 fc ->
  implM usegs (gfree gops rin) s (fun _ s7 ms7 =>
      implM usegs (gz_error gops g Z_MEM_ERROR (Some msg_out_of_memory)) s7
        (fun g' s' ms' => evt usegs (Q (g', -1) s') ms') ms7)
    (MS (mkR (wz PC_GLK_FOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_FOUT) fc None m (seg_rom usegs)).
Proof.
  intros rin s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j pout FR Henv Hfr Hrd GH ZS ZZ PM Hfc. laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply glk_fail_to_free_in with (A := A) (lo := lo) (size := 0) (pin := pl_pa rin) (pout := pout) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & Ha0 & [j1 FR1] & STK1 & GH1 & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
  assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| exact I]. }
  assert (ZZ1 : rw_cells usegs m1 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZZ| exact MU1| exact WM1| exact I]. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. apply Forall_forall. intros iv _. exact I. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1) as Hfr01.
  assert (Kin : forall iv, In iv (gz_fp addr dblocks iblocks g) -> In iv (fp_of addr ([] ++ own (Some g)))).
  { intros iv H. exact H. }
  destruct rin as [pi|]; [pose proof (FREE [] (own (Some g)) pi (g_want g)) as FC|
                          pose proof (FREE0 (own (Some g))) as FC];
    unfold call_contract in FC;
    (eapply implM_mono;
     [ change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree));
       eapply FC; [exact Henv1| cbv beta; reflexivity| rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc]|]);
    intros u s7' ms7 Hpost; unfold gz_post in Hpost;
    destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F7 & fc7 & m7 &
                       -> & Hfc7 & Henv7 & Hfr7 & Hk7 & _);
    cbv beta; rewrite ret_pc_even by (unfold PC_GLK_FIN; lia);
    destruct (pl_after_call s s7' m1 m7 _ _ j1 FR1 Hfr7 Hk7 Kin Henv7) as (FR7 & STK7 & MI7 & Hcells & Hpm);
    (eapply pl_af_err;
     [ exact FR7| exact Henv7|
       exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr01
                (Lmono c s s7' m1 m7 sp (wz (bv_unsigned sp + -32)) [] [] Hfr7 ltac:(rewrite pl_sp'; lia) (fun x H => H)))|
       exact (rd_frame c s s7' m1 m7 _ [] (g_fd g) Hfr7 Hrd)|
       apply Hcells; [exact GH1| lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia]|
       apply Hcells; [exact ZS1| unfold GZ_OFF_STRM; lia| rewrite zs_head_size; unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE; lia]|
       apply Hcells; [exact ZZ1| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia| cbn [cells_size csize];
                      unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE; lia]|
       exact (Hpm PM1)| exact Hfc7]).
Qed.

(** The allocation-failure arm: in or out NULL; free(out), free(in), gz_error, -1. *)
Lemma pl_alloc_fail : forall (rin rout : option ptr) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  (rin = None \/ rout = None) ->
  (forall p, rin = Some p -> 0 < addr p < 2 ^ 63) -> (forall p, rout = Some p -> 0 < addr p < 2 ^ 63) ->
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O2 rin rout) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells usegs m A (hd 0 (pl_pa rin) outp) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz] ->
  pl_pm m -> frm0 fc ->
  implM usegs (gfree gops rout) s (fun _ s6 ms6 =>
      implM usegs (gfree gops rin) s6 (fun _ s7 ms7 =>
        implM usegs (gz_error gops g Z_MEM_ERROR (Some msg_out_of_memory)) s7
          (fun g' s' ms' => evt usegs (Q (g', -1) s') ms') ms7) ms6)
    (MS (mkR (wz PC_GLK_MOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz (pl_pa rout)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MOUT) fc None m (seg_rom usegs)).
Proof.
  intros rin rout s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j Hnull Hrin Hrout FR Henv Hfr Hrd GH ZS ZZ PM Hfc.
  laws. destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn). destruct pl_hA as [HA0 HA63].
  assert (Hpin : 0 <= pl_pa rin < 2 ^ 64)
    by (destruct rin as [p|]; cbn [pl_pa]; [specialize (Hrin p eq_refl); lia| lia]).
  assert (Hpout : 0 <= pl_pa rout < 2 ^ 64)
    by (destruct rout as [p|]; cbn [pl_pa]; [specialize (Hrout p eq_refl); lia| lia]).
  assert (Hn : pl_pa rin = 0 \/ pl_pa rout = 0) by (destruct Hnull as [-> | ->]; [left| right]; reflexivity).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply glk_fail_to_free_out with (A := A) (lo := lo) (pin := pl_pa rin) (pout := pl_pa rout) (outp := outp) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact MI | exact Hn | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & Ha0 & [j1 FR1] & STK1 & GH1 & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0.
  pose proof (pl_sub_O2 rin rout _ (in_gzfp_self addr dblocks iblocks g)) as HinA.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_sb _ GZ_OFF_STRM HinA ltac:(unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia)))
    as [Henv1 Hfr1].
  assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1|]. rewrite zs_head_size. cbn [disjoint_from].
    split; [lia| exact I]. }
  assert (ZZ1 : rw_cells usegs m1 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZZ| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize].
    unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I]. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. eapply Forall_impl; [|exact pl_owned_out].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE, GZ_OFF_STRM in *.
    split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1) as Hfr01.
  assert (Kin : forall iv, In iv (gz_fp addr dblocks iblocks g) -> In iv (fp_of addr ([] ++ pl_O1 rin))).
  { intros iv H. exact (pl_sub_O1 rin iv H). }
  destruct rout as [po|]; [pose proof (FREE [] (pl_O1 rin) po (g_want g * 2)) as FC|
                           pose proof (FREE0 (pl_O1 rin)) as FC];
    unfold call_contract in FC;
    (eapply implM_mono;
     [ change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree));
       eapply FC; [exact Henv1| cbv beta; reflexivity| rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc]|]);
    intros u s6' ms6 Hpost; unfold gz_post in Hpost;
    destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F6 & fc6 & m6 &
                       -> & Hfc6 & Henv6 & Hfr6 & Hk6 & _);
    cbv beta; rewrite ret_pc_even by (unfold PC_GLK_FOUT; lia);
    destruct (pl_after_call s s6' m1 m6 _ _ j1 FR1 Hfr6 Hk6 Kin Henv6) as (FR6 & STK6 & MI6 & Hcells & Hpm);
    (eapply pl_af_free_in;
     [ exact FR6| exact Henv6|
       exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr01
                (Lmono c s s6' m1 m6 sp (wz (bv_unsigned sp + -32)) [] [] Hfr6 ltac:(rewrite pl_sp'; lia) (fun x H => H)))|
       exact (rd_frame c s s6' m1 m6 _ [] (g_fd g) Hfr6 Hrd)|
       apply Hcells; [exact GH1| lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia]|
       apply Hcells; [exact ZS1| unfold GZ_OFF_STRM; lia| rewrite zs_head_size; unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE; lia]|
       apply Hcells; [exact ZZ1| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia| cbn [cells_size csize];
                      unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE; lia]|
       exact (Hpm PM1)| exact Hfc6]).
Qed.

(* ------------------------------------------------------------------------- *)
(* size = 0, both buffers allocated                                          *)
(* ------------------------------------------------------------------------- *)

(** inflateInit2 failed: the handle gets size 0 back, its buffers freed. *)
Lemma pl_ok_g0 : forall i o inb outb, gz_ok (set_size 0 (pl_gb g i o inb outb)).
Proof. intros i o inb outb. exact (pl_gen_ok_g0 g i o inb outb pl_gok Hsz0). Qed.

Lemma pl_er_g0 : forall i o inb outb, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some (set_size 0 (pl_gb g i o inb outb))).
Proof. intros i o inb outb Hob. exact (pl_gen_er_g0 g i o inb outb Hob Her Hmode Hsz0 Hhave). Qed.

Lemma pl_rel_g0 : forall i o inb outb m pin pout j',
  rw_cells usegs m A (hd 0 pin pout) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j'] -> pl_pm m ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A (set_size 0 (pl_gb g i o inb outb)).
Proof.
  intros i o inb outb m pin pout j' GH ZS ZZ [Hp Hm].
  destruct pl_er_parts as (_ & _ & _ & _ & Ezn).
  exact (pl_gen_rel_g0 g i o inb outb m A nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
           pin pout j' Hsz0 Ezn Hfields Hdisj Hrng Hp Hm GH ZS ZZ).
Qed.

Ltac pl_cells Hc H :=
  apply Hc; [exact H| try unfold GZ_OFF_STRM; try unfold ZSTREAM_PUB; lia|
             first [rewrite gz_head_size| rewrite zs_head_size| cbn [cells_size csize]];
             try unfold GZ_OFF_STRM; try unfold ZSTREAM_PUB; try unfold GZ_STATE_SIZE; lia].

(** The inflateInit2-failure arm: free(out), free(in), size = 0, gz_error, -1. *)
Lemma pl_init_fail : forall (pi po : ptr) (inb outb : list Z) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j j' : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O2 (Some pi) (Some po)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells usegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j'] ->
  pl_pm m -> Forall (fun c => 0 <= c < 256) outb -> frm0 fc ->
  implM usegs (gfree gops (Some po)) s (fun _ s6 ms6 =>
      implM usegs (gfree gops (Some pi)) s6 (fun _ s7 ms7 =>
        implM usegs (gz_error gops (set_size 0 (pl_gb g pi po inb outb)) Z_MEM_ERROR (Some msg_out_of_memory)) s7
          (fun g' s' ms' => evt usegs (Q (g', -1) s') ms') ms7) ms6)
    (MS (mkR (wz PC_GLK_INIT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz (-4)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_INIT) fc None m (seg_rom usegs)).
Proof.
  intros pi po inb outb s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j j' FR Henv Hfr Hrd GH ZS ZZ PM Hob Hfc.
  laws. destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn). destruct pl_hA as [HA0 HA63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  (* free(out) *)
  eapply implM_evt.
  { eapply glk_init_fail_to_free_out with (A := A) (lo := lo) (r := -4) (pin := addr pi) (pout := addr po) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & Ha0 & [j1 FR1] & STK1 & GH1 & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
  assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| exact I]. }
  assert (ZZ1 : rw_cells usegs m1 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']).
  { eapply rw_cells_transport; [exact ZZ| exact MU1| exact WM1| exact I]. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. apply Forall_forall. intros iv _. exact I. }
  pose proof (FREE [] ((pi, g_want g) :: own (Some g)) po (g_want g * 2)) as FC. unfold call_contract in FC.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact Henv1| cbv beta; reflexivity| rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc]. }
  intros u st6 ms6 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F6 & fc6 & m6 &
                     -> & Hfc6 & Henv6 & Hfr6 & Hk6 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GLK_IOUT; lia).
  destruct (pl_after_call s st6 m1 m6 _ _ j1 FR1 Hfr6 Hk6 (fun iv H => pl_sub_O1 (Some pi) iv H) Henv6)
    as (FR6 & STK6 & MI6 & Hc6 & Hpm6).
  assert (GH6 : rw_cells usegs m6 A (hd (g_want g) (addr pi) (addr po))) by pl_cells Hc6 GH1.
  assert (ZS6 : rw_cells usegs m6 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)) by pl_cells Hc6 ZS1.
  assert (ZZ6 : rw_cells usegs m6 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']) by pl_cells Hc6 ZZ1.
  pose proof (Hpm6 PM1) as PM6.
  pose proof (rd_frame c s st6 m1 m6 _ [] (g_fd g) Hfr6 Hrd) as Hrd6.
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)
                (Lmono c s st6 m1 m6 sp (wz (bv_unsigned sp + -32)) [] [] Hfr6 ltac:(rewrite pl_sp'; lia)
                       (fun x H => H))) as Hfr06.
  (* free(in) *)
  eapply implM_evt.
  { eapply glk_init_fail_to_free_in with (A := A) (lo := lo) (pin := addr pi) (pout := addr po) (j := j1)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR6 | exact STK6 | exact (pl_hd_of _ _ _ _ GH6) | exact MI6 | lia]. }
  intros ms2 Hat. unfold glk_at in Hat.
  destruct Hat as (w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 &
                   -> & Hd0 & [j2 FR2] & STK2 & GH2 & MU2 & WM2 & MI2).
  apply pl_hd_to in GH2.
  subst d0.
  destruct (pl_own_step st6 m6 m2 _ _ Henv6 MU2 WM2 MI2 (pl_sub_nil _)) as [Henv2 Hfr2].
  assert (ZS2 : rw_cells usegs m2 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS6| exact MU2| exact WM2| exact I]. }
  assert (ZZ2 : rw_cells usegs m2 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']).
  { eapply rw_cells_transport; [exact ZZ6| exact MU2| exact WM2| exact I]. }
  assert (PM2 : pl_pm m2).
  { eapply pl_pm_munch; [exact PM6| exact MU2| exact WM2|]. apply Forall_forall. intros iv _. exact I. }
  pose proof (FREE [] (own (Some g)) pi (g_want g)) as FC2. unfold call_contract in FC2.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree)).
    eapply FC2; [exact Henv2| cbv beta; reflexivity| rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc6]. }
  intros u' st7 ms7 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (x0 & x1 & x2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & x3 & x4 & x5 & x6 & F7 & fc7 & m7 &
                     -> & Hfc7 & Henv7 & Hfr7 & Hk7 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GLK_IIN; lia).
  destruct (pl_after_call st6 st7 m2 m7 _ _ j2 FR2 Hfr7 Hk7 (fun iv H => H) Henv7) as (FR7 & STK7 & MI7 & Hc7 & Hpm7).
  assert (GH7 : rw_cells usegs m7 A (hd (g_want g) (addr pi) (addr po))) by pl_cells Hc7 GH2.
  assert (ZS7 : rw_cells usegs m7 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)) by pl_cells Hc7 ZS2.
  assert (ZZ7 : rw_cells usegs m7 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']) by pl_cells Hc7 ZZ2.
  pose proof (Hpm7 PM2) as PM7.
  pose proof (rd_frame c st6 st7 m2 m7 _ [] (g_fd g) Hfr7 Hrd6) as Hrd7.
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr06 Hfr2)
                (Lmono c st6 st7 m2 m7 sp (wz (bv_unsigned sp + -32)) [] [] Hfr7 ltac:(rewrite pl_sp'; lia)
                       (fun x H => H))) as Hfr07.
  (* size = 0, gz_error *)
  eapply implM_evt.
  { eapply glk_init_fail_to_error with (A := A) (lo := lo) (pin := addr pi) (pout := addr po) (j := j2)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR7 | exact STK7 | exact (pl_hd_of _ _ _ _ GH7) | exact MI7 | lia]. }
  intros ms3 Hat. unfold glk_at in Hat.
  destruct Hat as (y0 & y1 & y2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & y3 & y4 & y5 & y6 & m3 &
                   -> & (Hf0 & Hf1 & Hf2) & [j3 FR3] & STK3 & GH3 & MU3 & WM3 & MI3).
  apply pl_hd_to in GH3.
  subst f0 f1 f2.
  destruct (pl_own_step st7 m7 m3 _ _ Henv7 MU3 WM3 MI3
              (pl_sub_sb _ GZ_OFF_STRM (in_gzfp_self addr dblocks iblocks g) ltac:(unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia)))
    as [Henv3 Hfr3].
  assert (ZS3 : rw_cells usegs m3 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS7| exact MU3| exact WM3|]. rewrite zs_head_size. cbn [disjoint_from].
    split; [lia| exact I]. }
  assert (ZZ3 : rw_cells usegs m3 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']).
  { eapply rw_cells_transport; [exact ZZ7| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
    unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I]. }
  assert (PM3 : pl_pm m3).
  { eapply pl_pm_munch; [exact PM7| exact MU3| exact WM3|]. eapply Forall_impl; [|exact pl_owned_out].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE, GZ_OFF_STRM in *.
    split; [lia| exact I]. }
  assert (E0 : s_z (g_strm (set_size 0 (pl_gb g pi po inb outb))) = ZNone) by exact Ezn.
  pose proof (Lperm _ _ _ _ _ _ _ _
                (perm_trans (pl_perm_allocs g Hsz0 Ezn)
                            (Permutation_sym (pl_perm_allocs (set_size 0 (pl_gb g pi po inb outb)) eq_refl E0)))
                Henv3) as Henv3'.
  eapply pl_err_call; [exact FR3| exact Henv3'| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr07 Hfr3)|
                       exact (pl_rel_g0 pi po inb outb m3 (addr pi) (addr po) j' GH3 ZS3 ZZ3 PM3)| reflexivity|
                       exact (pl_ok_g0 pi po inb outb)| exact Hmode| exact (pl_er_g0 pi po inb outb Hob)| exact Hhave|
                       reflexivity| | exact (same_pos_refl g)| exact Hfc7].
  intros g1 E _. injection E as <-. exact Hrd7.
Qed.

(** Both buffers and the inflate state allocated: the handle gz_avail gets. *)
Lemma pl_perm_g1 : forall pi po inb outb i, zlen inb = g_want g -> zlen outb = g_want g * 2 ->
  Permutation (pl_O2 (Some pi) (Some po) ++ iblocks i)
              (gz_allocs dblocks iblocks (set_z (ZInf i) (pl_gb g pi po inb outb))).
Proof.
  intros pi po inb outb i Hi Ho. destruct pl_er_parts as (_ & _ & Hw & _ & Ezn).
  unfold pl_O2, pl_O1, owned, gz_allocs, gz_owned, z_allocs, buf_allocs, pl_gb.
  cbn [g_size g_in g_out b_ptr b_data g_strm s_z g_self g_path g_msg set_z set_src set_ain set_size set_out set_in
       set_strm].
  rewrite Hsz0, Ezn. replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  change (0 =? 0) with true. cbv beta iota. cbn [app]. rewrite Hi, Ho, app_nil_r.
  eapply perm_trans; [apply perm_swap|]. eapply perm_trans; [apply perm_skip; apply perm_swap|]. apply perm_swap.
Qed.

Lemma pl_ok_g1 : forall pi po inb outb i, zlen inb = g_want g -> zlen outb = g_want g * 2 ->
  gz_ok (set_z (ZInf i) (pl_gb g pi po inb outb)).
Proof.
  intros pi po inb outb i Hi Ho. destruct pl_er_parts as (_ & _ & Hw & _ & _).
  exact (pl_gen_ok_g1 g pi po inb outb i pl_gok Hsz0 Hmode Hw Hi Ho).
Qed.

Lemma pl_er_g1 : forall pi po inb outb i, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some (set_z (ZInf i) (pl_gb g pi po inb outb))).
Proof. intros pi po inb outb i Hob. exact (pl_gen_er_g1 g pi po inb outb i Hob Her Hmode Hhave). Qed.

Lemma pl_rel_g1 : forall pi po bsi bso i m p1' p2',
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  rw_cells usegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + GZ_OFF_STRM) i -> i_tin i = 0 -> i_tout i = 0 ->
  pl_pm m -> pl_blk m pi (g_want g) bsi -> pl_blk m po (g_want g * 2) bso ->
  ivs_disjoint (gz_fp addr dblocks iblocks
                  (set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63)
    (gz_fp addr dblocks iblocks
       (set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A
    (set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso))).
Proof.
  intros pi po bsi bso i m p1' p2' Hli Hlo GH ZS Hz Hti Hto [Hp Hm] Bi Bo Hd Hr.
  exact (pl_gen_rel_g1 g pi po bsi bso i m A nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2'
           Hsz0 Hmode Hhave Hfields Hli Hlo GH ZS Hz Hti Hto Hp Hm Bi Bo Hd Hr).
Qed.

(** inflateInit2 succeeded: to the direct / junk test with the new handle ([pl_tst]). *)
Lemma pl_init_ok : forall (pi po : ptr) (bsi bso : list byte) (i : IS) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j p1' p2' : list byte),
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O2 (Some pi) (Some po) ++ iblocks i) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells usegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + GZ_OFF_STRM) i -> i_tin i = 0 -> i_tout i = 0 ->
  pl_pm m -> pl_blk m pi (g_want g) bsi -> pl_blk m po (g_want g * 2) bso ->
  ivs_disjoint (fp_of addr (pl_O2 (Some pi) (Some po) ++ iblocks i)) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (pl_O2 (Some pi) (Some po) ++ iblocks i)) ->
  frm0 fc ->
  implM usegs (gz_look gops gfuel
                 (set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) s Q
    (MS (mkR (wz PC_GLK_INIT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_INIT) fc None m (seg_rom usegs)).
Proof.
  intros pi po bsi bso i s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j p1' p2' Hli Hlo FR Henv Hfr Hrd GH ZS Hz
         Hti Hto PM Bi Bo Hd Hr Hfc.
  laws. destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn). destruct pl_hA as [HA0 HA63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply glk_after_init_ok with (A := A) (lo := lo) (j := j); first [exact FR | exact STK | exact MI | lia]. }
  intros ms1 Hat. unfold glk_tst in Hat.
  destruct Hat as (ra' & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & [j1 FR1] & STK1 & _ & MU1 & WM1 & MI1).
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
  set (g1 := set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso))).
  assert (Hli' : zlen (map (fun b => bv_unsigned b) bsi) = g_want g) by (unfold zlen; rewrite length_map; exact Hli).
  assert (Hlo' : zlen (map (fun b => bv_unsigned b) bso) = g_want g * 2) by (unfold zlen; rewrite length_map; exact Hlo).
  pose proof (pl_perm_g1 pi po _ _ i Hli' Hlo') as P1.
  pose proof (Lperm _ _ _ _ _ _ _ _ P1 Henv1) as Henv1'.
  assert (GH1 : rw_cells usegs m1 A (hd (g_want g) (addr pi) (addr po))).
  { eapply rw_cells_transport; [exact GH| exact MU1| exact WM1| exact I]. }
  assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2')).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| exact I]. }
  assert (Hz1 : zri m1 (A + GZ_OFF_STRM) i).
  { eapply zri_frame; [exact Hz| exact MU1| exact WM1| exact I|]. apply Forall_forall. intros iv _. exact I. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. apply Forall_forall. intros iv _. exact I. }
  assert (Bi1 : pl_blk m1 pi (g_want g) bsi).
  { eapply pl_blk_munch; [exact Bi| exact MU1| exact WM1| exact Hli| exact I]. }
  assert (Bo1 : pl_blk m1 po (g_want g * 2) bso).
  { eapply pl_blk_munch; [exact Bo| exact MU1| exact WM1| exact Hlo| exact I]. }
  pose proof (Permutation_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) P1) as P2.
  assert (Hd1 : ivs_disjoint (gz_fp addr dblocks iblocks g1)) by exact (pl_disj_perm _ _ P2 Hd).
  assert (Hr1 : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g1))
    by exact (pl_forall_perm _ _ _ P2 Hr).
  eapply pl_tst; [exact FR1| exact Henv1'| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)| | exact Hmode|
                  exact (pl_er_g1 pi po _ _ i (pl_bytes_range bso))| | unfold g1; cbn; lia| exact (same_pos_refl g)|
                  exact Hfc].
  - split; [split; [reflexivity| exact (pl_rel_g1 pi po bsi bso i m1 p1' p2' Hli Hlo GH1 ZS1 Hz1 Hti Hto PM1 Bi1 Bo1 Hd1 Hr1)]|].
    intros g2 E. injection E as <-. exact (conj (pl_ok_g1 pi po _ _ i Hli' Hlo') (conj HA0 HA63)).
  - intros g2 E _. injection E as <-. exact Hrd.
Qed.

(** Both mallocs succeeded: the model learns the buffers' bytes, gz_look sets up the stream, inflateInit2. *)
Lemma pl_both : forall (pi po : ptr) (bsi bso : list byte) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  0 < addr pi -> addr pi + g_want g < 2 ^ 63 -> 0 < addr po -> addr po + g_want g * 2 < 2 ^ 63 ->
  Forall (fun iv => addr pi + g_want g <= fst iv \/ snd iv <= addr pi) (fp_of addr (own (Some g))) ->
  Forall (fun iv => addr po + g_want g * 2 <= fst iv \/ snd iv <= addr po) (fp_of addr (pl_O1 (Some pi))) ->
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O2 (Some pi) (Some po)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells usegs m A (hd 0 (addr pi) outp) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz] ->
  pl_pm m -> pl_blk m pi (g_want g) bsi -> pl_blk m po (g_want g * 2) bso -> frm0 fc ->
  pl_zcont g (Some pi) (Some po) s Q
    (MS (mkR (wz PC_GLK_MOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz (addr po)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MOUT) fc None m (seg_rom usegs)).
Proof.
  intros pi po bsi bso s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j Hli Hlo Hpi0 Hpi1 Hpo0 Hpo1 Dpi Dpo
         FR Henv Hfr Hrd GH ZS ZZ PM Bi Bo Hfc.
  laws. destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn). destruct pl_hA as [HA0 HA63].
  unfold pl_zcont. cbv beta iota.
  (* the model learns the bytes of both buffers *)
  apply (FRESH pi (g_want g) s _ _ (map (fun b => bv_unsigned b) bsi)).
  { cbn [ms_mem]. rewrite pl_gz_bytes_of. exact (proj2 Bi). }
  { unfold zlen. rewrite length_map. exact Hli. }
  { apply pl_bytes_range. }
  cbv beta.
  apply (FRESH po (g_want g * 2) s _ _ (map (fun b => bv_unsigned b) bso)).
  { cbn [ms_mem]. rewrite pl_gz_bytes_of. exact (proj2 Bo). }
  { unfold zlen. rewrite length_map. exact Hlo. }
  { apply pl_bytes_range. }
  cbv beta.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  destruct (pl_split64 m _ jz ZZ) as (zm & zst & za & zf & zo & zr & ZQ).
  replace (A + GZ_OFF_STRM + ZSTREAM_PUB) with (A + 184) in ZQ by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia).
  (* out, size, zalloc / zfree / opaque, next_in, avail_in: then inflateInit2_ *)
  eapply implM_evt.
  { eapply glk_after_malloc_out with (A := A) (lo := lo) (pin := addr pi) (pout := addr po) (outp := outp) (ni := ni)
      (ai := 0) (zm := zm) (zst := zst) (za := za) (zf := zf) (zo := zo) (zr := zr) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1)
      (ti := ti) (no := no) (ao := ao) (to := to) (zp1 := p1) (zp2 := p2);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact ZS | exact ZQ | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & (Ha0 & Ha1 & Ha2 & Ha3) & [j1 FR1] & STK1 & (GH1 & ZS1 & ZQ1) & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0 b1 b2 b3.
  pose proof (pl_sub_O2 (Some pi) (Some po) _ (in_gzfp_self addr dblocks iblocks g)) as HinA.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_sb _ GZ_STATE_SIZE HinA ltac:(unfold GZ_STATE_SIZE; lia)))
    as [Henv1 Hfr1].
  (* what the state-block writes leave alone *)
  assert (Dpi' : addr pi + g_want g <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { rewrite Forall_forall in Dpi. pose proof (Dpi _ (in_gzfp_self addr dblocks iblocks g)) as H. cbn [fst snd] in H. lia. }
  assert (Dpo' : addr po + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr po).
  { rewrite Forall_forall in Dpo. pose proof (Dpo _ (pl_sub_O1 (Some pi) _ (in_gzfp_self addr dblocks iblocks g))) as H.
    cbn [fst snd] in H. lia. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. eapply Forall_impl; [|exact pl_owned_out].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (Bi1 : pl_blk m1 pi (g_want g) bsi).
  { eapply pl_blk_munch; [exact Bi| exact MU1| exact WM1| exact Hli|]. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (Bo1 : pl_blk m1 po (g_want g * 2) bso).
  { eapply pl_blk_munch; [exact Bo| exact MU1| exact WM1| exact Hlo|]. cbn [disjoint_from]. split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1) as Hfr01.
  (* inflateInit2_: it keeps the head, the buffers and what the handle owns *)
  set (Kx := (A, A + GZ_OFF_STRM) :: fp_of addr ((po, g_want g * 2) :: (pi, g_want g) :: gz_owned dblocks iblocks g)).
  assert (HKx : disj_all [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)] Kx).
  { unfold disj_all, Kx. apply Forall_cons; [cbn [fst snd disjoint_from]; split; [left; lia| exact I]|].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *;
                        split; [lia| exact I]|].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *;
                        split; [lia| exact I]|].
    eapply Forall_impl; [|exact pl_owned_out]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *. split; [lia| exact I]. }
  (* the stream lies in the handle's block, and every kept interval is owned *)
  assert (HOS : owned_in addr (pl_O2 (Some pi) (Some po)) [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)]).
  { apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
    split; [exact (pl_sub_O2 _ _ _ (in_gzfp_self addr dblocks iblocks g))|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  assert (HKO : forall sp', kx_off addr (pl_O2 (Some pi) (Some po)) sp' Kx).
  { intros sp'. unfold kx_off, Kx. apply Forall_cons.
    - left. apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
      split; [exact (pl_sub_O2 _ _ _ (in_gzfp_self addr dblocks iblocks g))|].
      cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros [x y] Hxy. left. apply Forall_cons; [| apply Forall_nil]. exists x, y.
      split; [| cbn [fst snd]; lia].
      cbn [fp_of map fst snd] in Hxy. destruct Hxy as [E|[E|Hxy]].
      + rewrite <- E. unfold pl_O2, pl_O1. cbn [fp_of map fst snd]. left. reflexivity.
      + rewrite <- E. unfold pl_O2, pl_O1. cbn [fp_of map fst snd]. right. left. reflexivity.
      + apply pl_sub_O2. rewrite pl_fp_split. right. exact Hxy. }
  pose proof (INIT2 (pl_O2 (Some pi) (Some po)) (A + GZ_OFF_STRM) 0 0 ti no ao to p1 p2 zm zst zr Kx HKx HOS
                    ltac:(pose proof pl_hA; unfold GZ_OFF_STRM; lia)
                    ltac:(pose proof pl_A16; unfold GZ_OFF_STRM; lia))
    as IC.
  unfold call_contract in IC.
  assert (ZP1 : rw_cells usegs m1 (A + GZ_OFF_STRM)
                  (zs_head 0 0 ti no ao to p1 p2 ++ [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr])).
  { apply pl_rw_cells_app; [exact ZS1|]. rewrite zs_head_size.
    replace (A + GZ_OFF_STRM + Z.of_nat (Z.to_nat ZSTREAM_PUB)) with (A + 184) by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia).
    exact ZQ1. }
  eapply implM_mono.
  { change (wz GI_INFLATEINIT2_) with (wz GZC_INFLATEINIT2_).
    eapply IC; [exact Henv1| | rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc].
    cbv beta. split; [exact ZP1|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact (HKO _)]. }
  intros ri st5 ms5 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F5 & fc5 & m5 &
                     -> & Hfc5 & Henv5 & Hfr5 & Hk5 & Hres).
  cbv beta. rewrite ret_pc_even by (unfold PC_GLK_INIT; lia).
  (* across inflateInit2_ *)
  assert (FR5 : rw_cells usegs m5 (bv_unsigned sp + -32) [CB 8 j1; C8 s1; C8 s0; C8 ra]).
  { eapply pa_rw_cells_eq; [exact FR1|]. intros x Hx. eapply Labove; [exact Hfr5| rewrite pl_sp'; lia| exact I]. }
  assert (GH5 : rw_cells usegs m5 A (hd (g_want g) (addr pi) (addr po))).
  { eapply pa_keeps_cells; [exact GH1| exact Hk5| left; reflexivity| lia|]. rewrite gz_head_size.
    unfold GZ_OFF_STRM. lia. }
  assert (PM5 : pl_pm m5).
  { eapply pl_pm_keeps; [exact PM1| exact Hk5|]. intros iv Hiv. unfold Kx. right. right. right. exact Hiv. }
  assert (Bi5 : pl_blk m5 pi (g_want g) bsi).
  { eapply pl_blk_keeps; [exact Bi1| exact Hk5| unfold Kx; right; right; left; reflexivity| exact Hli]. }
  assert (Bo5 : pl_blk m5 po (g_want g * 2) bso).
  { eapply pl_blk_keeps; [exact Bo1| exact Hk5| unfold Kx; right; left; reflexivity| exact Hlo]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr01
                (Lmono c s st5 m1 m5 sp (wz (bv_unsigned sp + -32)) [] [] Hfr5 ltac:(rewrite pl_sp'; lia)
                       (fun x H => H))) as Hfr05.
  pose proof (rd_frame c s st5 m1 m5 _ [] (g_fd g) Hfr5 Hrd) as Hrd5.
  destruct ri as [i|rc].
  - (* Z_OK: gz_avail *)
    destruct Hres as (Ec0 & Hti & Hto & (p1' & p2' & ZS5) & Hz5 & Hdi & Hri & Hxi). subst c0.
    rewrite pa_gzw_wz.
    eapply pl_init_ok; [exact Hli| exact Hlo| exact FR5| exact Henv5| exact Hfr05| exact Hrd5| exact GH5| exact ZS5|
                        exact Hz5| exact Hti| exact Hto| exact PM5| exact Bi5| exact Bo5| | | exact Hfc5].
    + unfold fp_of. rewrite map_app. apply pl_disj_app; [| exact Hdi| exact Hxi].
      exact (conj Dpo (conj Dpi Hdisj)).
    + unfold fp_of. rewrite map_app. apply Forall_app. split; [| exact Hri].
      apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia|]. exact Hrng.
  - (* Z_MEM_ERROR: free both, gz_error *)
    destruct Hres as (Ec0 & Erc & ZS5 & [j' ZZ5]). subst c0 rc. rewrite pa_gzw_wz.
    eapply pl_init_fail; [exact FR5| exact Henv5| exact Hfr05| exact Hrd5| exact GH5| exact ZS5| exact ZZ5| exact PM5|
                          exact (pl_bytes_range bso)| exact Hfc5].
Qed.

(** size = 0: malloc(want), malloc(want << 1), then [pl_both] or the allocation-failure arm. *)
Lemma pl_z : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  frm0 fc ->
  implM usegs (gz_look gops gfuel g) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_LOOK) fc None mE (seg_rom usegs)).
Proof.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hfc. laws.
  destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn). destruct pl_hA as [HA0 HA63].
  apply pl_model_z; [exact Hsz0| lia|].
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof Hhead as GH0. rewrite Hsz0 in GH0.
  (* the entry: frame, then malloc(want) *)
  eapply implM_evt.
  { eapply glk_to_malloc_in with (A := A) (lo := lo) (inp := inp) (outp := outp)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact pl_A16 | exact STK | exact (pl_hd_of _ _ _ _ GH0) | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & Ha0 & [j1 FR1] & STK1 & GH1 & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0.
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) mE m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -32)) tp lo HenvE ltac:(rewrite pl_sp'; lia) MU1' WM1 MI1)
    as Henv1.
  pose proof (Lloc c sE mE m1 sp [] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
  assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact Hzs| exact MU1| exact WM1|]. rewrite zs_head_size. cbn [disjoint_from].
    unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I]. }
  assert (ZZ1 : rw_cells usegs m1 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz]).
  { eapply rw_cells_transport; [exact Hzz| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize].
    unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I]. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact (conj Hpath Hmsg)| exact MU1| exact WM1|]. eapply Forall_impl; [|exact pl_owned_out].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. split; [lia| exact I]. }
  pose proof (MALLOC (own (Some g)) (g_want g) ltac:(lia)) as MC. unfold call_contract in MC.
  eapply implM_mono.
  { change (wz GI_MALLOC) with (wz (gzio_callee_pc_u CMalloc)).
    eapply MC; [exact Henv1| cbv beta; reflexivity| rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc]. }
  intros rin s1' ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres1).
  cbv beta. rewrite ret_pc_even by (unfold PC_GLK_MIN; lia).
  destruct (pl_after_call sE s1' m1 m2 _ _ j1 FR1 Hfr2 Hk2 (fun iv H => H) Henv2) as (FR2 & STK2 & MI2 & Hc2 & Hpm2).
  assert (GH2 : rw_cells usegs m2 A (hd 0 inp outp)) by pl_cells Hc2 GH1.
  assert (ZS2 : rw_cells usegs m2 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)) by pl_cells Hc2 ZS1.
  assert (ZZ2 : rw_cells usegs m2 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz]) by pl_cells Hc2 ZZ1.
  pose proof (Hpm2 PM1) as PM2.
  assert (Ec0 : c0 = wz (pl_pa rin)) by (destruct rin as [p|]; [exact (proj1 Hres1)| exact Hres1]). subst c0.
  assert (Hrin : forall p, rin = Some p -> 0 < addr p < 2 ^ 63).
  { intros p ->. destruct Hres1 as (_ & H1 & H2 & _). lia. }
  assert (Hpin : 0 <= pl_pa rin < 2 ^ 64) by (destruct rin as [p|]; cbn [pl_pa]; [specialize (Hrin p eq_refl); lia| lia]).
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Fr1
                (Lmono c sE s1' m1 m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite pl_sp'; lia)
                       (fun x H => H))) as Hfr02.
  pose proof (rd_frame c sE s1' m1 m2 _ [] (g_fd g) Hfr2 (Hrok g eq_refl Hmode)) as Hrd2.
  (* in = the result; malloc(want << 1) *)
  eapply implM_evt.
  { eapply glk_after_malloc_in with (A := A) (lo := lo) (pin := pl_pa rin) (inp := inp) (outp := outp) (j := j1)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR2 | exact STK2 | exact (pl_hd_of _ _ _ _ GH2) | exact MI2 | lia]. }
  intros ms3 Hat. unfold glk_at in Hat.
  destruct Hat as (w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                   -> & Hd0 & [j3 FR3] & STK3 & GH3 & MU3 & WM3 & MI3).
  apply pl_hd_to in GH3.
  subst d0.
  destruct (pl_own_step s1' m2 m3 _ _ Henv2 MU3 WM3 MI3
              (pl_sub_sb _ GZ_OFF_STRM (pl_sub_O1 rin _ (in_gzfp_self addr dblocks iblocks g))
                 ltac:(unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia))) as [Henv3 Hfr3].
  assert (ZS3 : rw_cells usegs m3 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS2| exact MU3| exact WM3|]. rewrite zs_head_size. cbn [disjoint_from].
    split; [lia| exact I]. }
  assert (ZZ3 : rw_cells usegs m3 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZZ2| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
    unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I]. }
  assert (PM3 : pl_pm m3).
  { eapply pl_pm_munch; [exact PM2| exact MU3| exact WM3|]. eapply Forall_impl; [|exact pl_owned_out].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE, GZ_OFF_STRM in *.
    split; [lia| exact I]. }
  (* the in block, for both outcomes of the second malloc *)
  assert (Bin3 : forall pi, rin = Some pi -> exists bsi, Z.of_nat (length bsi) = g_want g /\ pl_blk m3 pi (g_want g) bsi
                   /\ addr pi + g_want g < 2 ^ 63
                   /\ Forall (fun iv => addr pi + g_want g <= fst iv \/ snd iv <= addr pi) (fp_of addr (own (Some g)))).
  { intros pi ->. destruct Hres1 as (_ & H1 & H2 & Hw & (bsi & Hl & Hb) & Hd).
    exists bsi. split; [exact Hl|]. split; [|split; [exact H2| exact Hd]].
    eapply pl_blk_munch; [split; [exact Hw| exact Hb]| exact MU3| exact WM3| exact Hl|].
    rewrite Forall_forall in Hd. pose proof (Hd _ (in_gzfp_self addr dblocks iblocks g)) as H. cbn [fst snd] in H.
    cbn [disjoint_from]. unfold GZ_STATE_SIZE, GZ_OFF_STRM in *. split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr02 Hfr3) as Hfr03.
  pose proof (MALLOC (pl_O1 rin) (g_want g * 2) ltac:(lia)) as MC2. unfold call_contract in MC2.
  eapply implM_mono.
  { change (wz GI_MALLOC) with (wz (gzio_callee_pc_u CMalloc)).
    eapply MC2; [exact Henv3| cbv beta; f_equal; lia| rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc2]. }
  intros rout s2' ms4 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (x0 & x1 & x2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & x3 & x4 & x5 & x6 & F4 & fc4 & m4 &
                     -> & Hfc4 & Henv4 & Hfr4 & Hk4 & Hres2).
  cbv beta. rewrite ret_pc_even by (unfold PC_GLK_MOUT; lia).
  destruct (pl_after_call s1' s2' m3 m4 _ _ j3 FR3 Hfr4 Hk4 (fun iv H => pl_sub_O1 rin iv H) Henv4)
    as (FR4 & STK4 & MI4 & Hc4 & Hpm4).
  assert (GH4 : rw_cells usegs m4 A (hd 0 (pl_pa rin) outp)) by pl_cells Hc4 GH3.
  assert (ZS4 : rw_cells usegs m4 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)) by pl_cells Hc4 ZS3.
  assert (ZZ4 : rw_cells usegs m4 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz]) by pl_cells Hc4 ZZ3.
  pose proof (Hpm4 PM3) as PM4.
  assert (Ee0 : e0 = wz (pl_pa rout)) by (destruct rout as [p|]; [exact (proj1 Hres2)| exact Hres2]). subst e0.
  assert (Hrout : forall p, rout = Some p -> 0 < addr p < 2 ^ 63).
  { intros p ->. destruct Hres2 as (_ & H1 & H2 & _). lia. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr03
                (Lmono c s1' s2' m3 m4 sp (wz (bv_unsigned sp + -32)) [] [] Hfr4 ltac:(rewrite pl_sp'; lia)
                       (fun x H => H))) as Hfr04.
  pose proof (rd_frame c s1' s2' m3 m4 _ [] (g_fd g) Hfr4 Hrd2) as Hrd4.
  destruct rin as [pi|]; destruct rout as [po|].
  - (* both allocated *)
    destruct (Bin3 pi eq_refl) as (bsi & Hli & Bi3 & Hpi1 & Dpi).
    destruct Hres2 as (_ & Hpo0 & Hpo1 & Hwo & (bso & Hlo & Hbo) & Dpo).
    eapply pl_both; [exact Hli| exact Hlo| exact (proj1 (Hrin pi eq_refl))| exact Hpi1| exact Hpo0| exact Hpo1|
                     exact Dpi| exact Dpo| exact FR4| exact Henv4| exact Hfr04| exact Hrd4| exact GH4| exact ZS4|
                     exact ZZ4| exact PM4| | split; [exact Hwo| exact Hbo]| exact Hfc4].
    eapply pl_blk_keeps; [exact Bi3| exact Hk4| | exact Hli].
    left. reflexivity.
  - unfold pl_zcont. cbv beta iota.
    eapply pl_alloc_fail; [right; reflexivity| exact Hrin| exact Hrout| exact FR4| exact Henv4| exact Hfr04| exact Hrd4|
                           exact GH4| exact ZS4| exact ZZ4| exact PM4| exact Hfc4].
  - unfold pl_zcont. cbv beta iota.
    eapply pl_alloc_fail; [left; reflexivity| exact Hrin| exact Hrout| exact FR4| exact Henv4| exact Hfr04| exact Hrd4|
                           exact GH4| exact ZS4| exact ZZ4| exact PM4| exact Hfc4].
  - unfold pl_zcont. cbv beta iota.
    eapply pl_alloc_fail; [left; reflexivity| exact Hrin| exact Hrout| exact FR4| exact Henv4| exact Hfr04| exact Hrd4|
                           exact GH4| exact ZS4| exact ZZ4| exact PM4| exact Hfc4].
Qed.

End Paths.

(* ------------------------------------------------------------------------- *)
(* gz_look                                                                   *)
(* ------------------------------------------------------------------------- *)

Theorem gz_look_ok :
  gz_look_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof using ERR AVAIL INIT2 FRESH FREE0 FREE MALLOC IRESET Hsr reset_stack rd_frame zri_frame zrd_frame law_below law_img LAWS client Halign Hse Hsa Hsi Hsf Hsm Hsl init2_stack cstack_of gbind_mbind gret_mret.
  unfold gz_look_stmt, gz_contract, call_contract. intros g file Hhave.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Hmode & Her & Hrok).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. subst file. subst a0.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (owned dblocks iblocks (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  change (wz (gzio_pc_u FGz_look)) with (wz GZ_LOOK).
  destruct (Z.eq_dec (g_size g) 0) as [Hz0|Hnz0].
  - destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    destruct (Her g eq_refl Hmode) as (_ & _ & Eain & _ & _ & _ & _ & _ & _ & Hzn & _).
    rewrite Eain in Hzs. unfold gz_zstate in Hz. rewrite (Hzn Hz0) in Hz. destruct Hz as [jz Hz].
    destruct Hmem as (_ & _ & _ & Hpath & Hmsg).
    eapply pl_z; eassumption.
  - eapply pl_nz; eassumption.
Qed.

End Look.
