(** * MgU.GzR.LookKit14 — what gz_look's inflateReset arms need at zlib 1.4 (       , 2026-11-07)

    MgU copy (      , 2026-11-12): the plain 1.4 GzR/LookKit14 of union u6 over [usegs] (minigzip's UBSan image MU),
    its GzR imports the MgU copies; nothing else changed. A NEW text of the UBSan package (the plain kit is over
    the plain image's segments; MgU.GzR.PLookGArm and PLookG take this one).

    Shared by [GzR.PLook] (the empty file) and, when it is ported, [GzR.PLookGArm] (a file of any content):
    - [reset_of]: the handle an inflateReset arm returns (gzread.c 1.4 l.135-139 / l.161-165 with junk = -1): direct 0,
      junk (junk != -1), how GZIP, the stream's state the reset one; its blocks ([own_reset]), [gz_ok] ([ok_reset])
      and [gz_fields] ([fields_reset]);
    - [noz]: what a live handle owns besides its block and its stream's blocks, apart from both ([noz_sep]), and
      [gz_mem] across a callee that keeps it ([gz_mem_keeps_noz]);
    - [rel_hd]: [GzRel.gz_rel] after writes into the head and the z_stream's public part;
    - [kit_disj_forall] / [kit_kx_owned]: [GzP.GzComp]'s two list helpers, copied (GzComp is not in this cone).
    [rel_hd], [noz] and its lemmas are [GzR.PLookGArm]'s (1.3.1,         2026-11-02), moved here unchanged. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzFrame GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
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
  refine (conj F1 (conj _ (conj _ (conj _ (conj F5 (conj F6 (conj F7 (conj _ _)))))))).
  - intros [Hs _]. exact (F2 (conj Hs (or_introl eq_refl))).
  - intros [Hs _] Hh. exact (F3 (conj Hs (or_introl eq_refl)) Hh).
  - intros Hm. destruct (F4 Hm) as (E1 & _ & E3 & E4). exact (conj E1 (conj eq_refl (conj E3 E4))).
  - intros (_ & Hw & _). exfalso. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
  - (* P1 (gzrel-nx-cand1): a read handle's next_in is not pinned *)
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
