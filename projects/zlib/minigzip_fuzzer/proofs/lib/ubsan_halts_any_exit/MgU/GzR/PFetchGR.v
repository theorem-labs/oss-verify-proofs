(** * GzR.PFetchGR — the handles gz_fetch's walk leaves, against memory (HNE-3 R4;        , 2026-11-02)

    - [pfr_gzf_away]: a handle survives writes that miss everything it owns, with input pending in [in];
    - [pfr_rel]: the handle after writes to its head, its z_stream's public part and [out] only, the rest kept
      ([kr_of]): gz_fetch's GZIP set-up (next_out / avail_out) and COPY arm (x.have, x.next, eof, [out]);
    - [gerro_rel], [gerro_perm], [gerro_ok], [gerro_er]: the handle after the COPY arm's failed read ([MgU.GzR.PFetchGM.gerro]:
      gz_error's error and message, x.have 0, [out] holding what was read), [MgU.GzR.PAvailG.gerr_rel] with [out] for [in]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PAvail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContractsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PAvailG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PFetchGM.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzComp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section RelG.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable segs : list Segment.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps segs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps segs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.

Local Notation gzh := (gzf (St:=St) segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation grel := (gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** A handle survives writes that miss everything it owns (input pending in [in] only). *)
Lemma pfr_gzf_away : forall (s : St) (m m' : mem) file (g : G) W,
  gzh s m file (Some g) -> (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  munch W m m' -> wmono segs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gz_fp addr dblocks iblocks g) ->
  gzh s m' file (Some g).
Proof.
  intros s m m' file g W [[Hfile Hrel] Hok] Hsrc MU WM HD. split; [split; [exact Hfile|]| exact Hok].
  eapply (gz_rel_away_src segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame);
    [exact Hrel| exact Hfile| exact Hsrc| exact MU| exact WM| exact HD].
Qed.

(** What gz_fetch's head, z_stream-head and [out] writes leave of a handle: the stream's private half, [in], the path,
    the message, the stream's blocks. *)
Definition kr_of (g : G) : list (Z * Z) :=
  (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE)
  :: fp_of addr (buf_allocs (g_in g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g
                 ++ z_allocs dblocks iblocks g).

Lemma kr_of_owned : forall (g : G) iv, g_size g <> 0 -> In iv (tl (kr_of g)) -> In iv (fp_of addr (gz_owned dblocks iblocks g)).
Proof.
  intros g iv Hs Hiv. cbn [kr_of tl] in Hiv. unfold fp_of in Hiv |- *. apply in_map_iff in Hiv.
  destruct Hiv as (pn & <- & Hpn). apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))).
  unfold gz_owned. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
  apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; apply in_or_app; left; exact Hpn|].
  apply in_or_app. right. destruct Hpn as [<-|Hpn]; [left; reflexivity| right].
  unfold msg_allocs in Hpn. exact Hpn.
Qed.

(** The handle [g'] after writes to the head, the z_stream's public part and [out] only (the rest of [g] kept). *)
Lemma pfr_rel : forall (m m' : mem) (g g' : G) nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0
                       nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  gz_fields addr g inp outp nxt0 start0 skip0 ni no0 how0 eof0 past0 rst0 ao0 ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps segs (kr_of g) m m' ->
  (out_live g' -> u8arr segs m' outp (gz_bytes (b_data (g_out g')))) ->
  rw_cells segs m' (addr (g_self g)) (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  rw_cells segs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no ao to p1 p2) ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao ->
  g_self g' = g_self g -> g_in g' = g_in g -> b_ptr (g_out g') = b_ptr (g_out g) ->
  zlen (b_data (g_out g')) = zlen (b_data (g_out g)) -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) -> s_ain (g_strm g') = s_ain (g_strm g) ->
  s_src (g_strm g') = s_src (g_strm g) -> g_size g' = g_size g -> gz_live g' = gz_live g ->
  grel m' (addr (g_self g)) g'.
Proof.
  intros m m' g g' nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0 nxt inp outp start skip ni no ti to how eof past rst
         ao pad0 pad1 p1 p2 Hf Hmem Hz Hdisj Hrng Hsrc KP Hout' Hhead' Hzs' Hf' Eself Ein Eop Eol Epath Emsg Ez Eain Esrc
         Esize Elive.
  assert (Efp : gz_fp addr dblocks iblocks g' = gz_fp addr dblocks iblocks g).
  { unfold gz_fp, gz_allocs, gz_owned, z_allocs, buf_allocs. rewrite Eself, Ein, Eop, Eol, Epath, Emsg, Ez, Esize.
    reflexivity. }
  assert (Hkr : forall iv, In iv (tl (kr_of g)) -> In iv (kr_of g)) by (intros iv H; right; exact H).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split; [exact Hzs'|].
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. rewrite Esize in Hs. rewrite Ein. destruct (Hfi Hs) as (p & Ep & ->).
      assert (KI : In (addr p, addr p + zlen (b_data (g_in g))) (kr_of g)).
      { right. unfold fp_of. rewrite map_app. apply in_or_app. left. unfold buf_allocs. rewrite Ep. left. reflexivity. }
      apply (GzCall.u8arr_agree segs m m' _ _ (Hin Hs)).
      eapply keeps_agree_iv; [exact KP| exact KI| lia|]. unfold gz_bytes, zlen. rewrite length_map. lia.
    - exact Hout'.
    - rewrite Eain, Esrc. intros Ha. specialize (Huser Ha). destruct (Hsrc Ha) as (off & Eo). rewrite Eo in Huser |- *.
      rewrite Ein. exact Huser.
    - rewrite Epath.
      assert (KPa : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) (kr_of g)).
      { right. unfold fp_of. rewrite map_app. apply in_or_app. right. left. reflexivity. }
      apply (GzCall.u8arr_agree segs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact KP| exact KPa| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
    - intros p bs Em. rewrite Emsg in Em.
      assert (KM : In (addr p, addr p + (zlen bs + 1)) (kr_of g)).
      { right. unfold fp_of. rewrite map_app. apply in_or_app. right. right. rewrite map_app. apply in_or_app. left.
        unfold msg_allocs. rewrite Em. left. reflexivity. }
      apply (GzCall.u8arr_agree segs m m' _ _ (Hmsg p bs Em)).
      eapply keeps_agree_iv; [exact KP| exact KM| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate in Hz |- *. rewrite Ez.
    assert (Hz_keep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              keeps segs ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                           :: fp_of addr l) m m').
    { intros l Hl. eapply keeps_sub; [exact KP|]. apply not_outside_sub. constructor.
      - exists (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE).
        split; [left; reflexivity|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        right. unfold fp_of. rewrite map_app. apply in_or_app. right. right. rewrite map_app. apply in_or_app. right.
        apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))). apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. apply (GzCall.rw_cells_agree segs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact KP| left; reflexivity| lia|].
      change (Z.of_nat (cells_size [CB 64 j])) with 64. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption]. rewrite Elive.
      apply (zrd_keeps _ m m' _ d Hd). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      apply (zri_keeps m m' _ i Hi). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp. split; assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* The COPY arm's failed read                                                *)
(* ------------------------------------------------------------------------- *)

(** What the failed read's arm keeps from the loop's start: the stream's private half, [in], the path, the stream's
    blocks. *)
Definition kept_erro (g : G) : list (Z * Z) :=
  (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE)
  :: fp_of addr (buf_allocs (g_in g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g).

Lemma gerro_perm : forall (g : G) h e mg Do, g_size g <> 0 -> zlen Do = zlen (b_data (g_out g)) ->
  Permutation ((g_self g, GZ_STATE_SIZE) :: msg_allocs (gerro g h e mg Do) ++ own_err dblocks iblocks g)
              (own (Some (gerro g h e mg Do))).
Proof.
  intros g h e mg Do Hs HD. cbn [owned]. unfold gz_allocs, gz_owned, own_err, msg_allocs.
  change (g_size (gerro g h e mg Do)) with (g_size g). rewrite (proj2 (Z.eqb_neq _ 0) Hs).
  change (buf_allocs (g_out (gerro g h e mg Do))) with (buf_allocs (mkBuf (b_ptr (g_out g)) Do)).
  assert (EB : buf_allocs (mkBuf (b_ptr (g_out g)) Do) = buf_allocs (g_out g)).
  { unfold buf_allocs. cbn [b_ptr b_data]. destruct (b_ptr (g_out g)); [rewrite HD|]; reflexivity. }
  rewrite EB. apply perm_skip.
  eapply perm_trans; [apply Permutation_app_comm|].
  rewrite <- !app_assoc. cbn [app].
  apply Permutation_app_head. apply Permutation_app_head. apply perm_skip. apply Permutation_app_comm.
Qed.

Lemma gerro_ok : forall (g : G) e mg Do, gz_ok g -> (e = Z_ERRNO \/ e = Z_MEM_ERROR) ->
  zlen Do = zlen (b_data (g_out g)) -> gz_ok (gerro g 0 e mg Do).
Proof.
  intros g e mg Do (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                    H19 & H20 & H21 & H22 & H23 & H24 & H25) He HD.
  refine (conj _ (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj _ (conj H19 (conj H20 (conj H21
         (conj H22 (conj _ (conj H24 H25)))))))))))))))))))))))).
  - change (0 <= 0 < 2 ^ 31). lia.
  - change (in_int e). unfold in_int. destruct He as [-> | ->]; unfold Z_ERRNO, Z_MEM_ERROR; lia.
  - intros Hol. exact (eq_trans HD (H23 Hol)).
Qed.

Lemma gerro_er : forall (g : G) e mg Do, er_rd g -> g_mode g = GZ_READ ->
  (e = Z_ERRNO \/ e = Z_MEM_ERROR) -> msg_ok (gerro g 0 e mg Do) ->
  Forall (fun c => 0 <= c < 256) Do -> er_rd (gerro g 0 e mg Do).
Proof.
  intros g e mg Do H Hm He Hmo HDr _.
  (* 1.4: er_rd's junk clause and (s2's er_rd edition) [g_again g = 0], both the handle's own, come last *)
  destruct (H Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & _ & H13 & H14 & _ & _ & H17 & _ & HJA).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ (conj H9 (conj H10 (conj H11
         (conj _ (conj H13 (conj H14 (conj Hmo (conj HDr (conj H17 (conj _ HJA)))))))))))))))))).
  - change (0 <> 0 -> 0 <= x_next (g_x g) /\ x_next (g_x g) + 0 <= 2 * g_size g). intros Hn. contradiction.
  - change (e = Z_OK \/ e = Z_BUF_ERROR \/ e = Z_MEM_ERROR \/ e = Z_DATA_ERROR \/ e = Z_STREAM_ERROR \/ e = Z_ERRNO).
    destruct He as [-> | ->]; [right; right; right; right; right; reflexivity| right; right; left; reflexivity].
  - change (e = Z_BUF_ERROR -> g_eof g = 1 /\ s_ain (g_strm g) = 0 /\ g_how g = GZIP). intros E. exfalso.
    destruct He as [-> | ->]; unfold Z_ERRNO, Z_MEM_ERROR, Z_BUF_ERROR in E; lia.
Qed.

(** The handle after the failed read's arm: [out] holds [Do] and the z_stream's public part is as given (in memory at
    [m']), the stream's private half, [in], the path and the stream's blocks as at [m] ([kept_erro]), the head and the
    message gz_error's. *)
Lemma gerro_rel : forall (m m' : mem) (g : G) e mg Do nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1
                         p1 p2,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  rw_cells segs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  g_mode g = GZ_READ -> g_size g <> 0 ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps segs (kept_erro g) m m' -> u8arr segs m' outp (gz_bytes Do) -> zlen Do = zlen (b_data (g_out g)) ->
  rw_cells segs m' (addr (g_self g)) (head_cells addr (gerro g 0 e mg Do) nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, mg = Some (p, bs) ->
     u8arr segs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (own_err dblocks iblocks g))) ->
  grel m' (addr (g_self g)) (gerro g 0 e mg Do).
Proof.
  intros m m' g e mg Do nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hf Hmem Hz Hdisj Hrng Hzs Hm Hs Hsrc KP U HD Hhead Hmsg.
  pose proof Hf as (Hfi & Hfo & _).
  destruct (Hfi Hs) as (pi & Epi & Einp).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (Hfo Hol) as (po & Epo & Eoutp).
  subst inp outp.
  set (pre := [(addr (g_self g), addr (g_self g) + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
               (addr po, addr po + zlen (b_data (g_out g)));
               (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]).
  assert (Efp : gz_fp addr dblocks iblocks g = pre ++ fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g))
    by exact (gz_fp_rd addr dblocks iblocks g pi po Hs Epi Epo).
  assert (Efp' : gz_fp addr dblocks iblocks (gerro g 0 e mg Do)
                 = pre ++ fp_of addr (msg_allocs (gerro g 0 e mg Do)) ++ fp_of addr (z_allocs dblocks iblocks g)).
  { rewrite (gz_fp_rd addr dblocks iblocks (gerro g 0 e mg Do) pi po Hs Epi Epo).
    change (zlen (b_data (g_out (gerro g 0 e mg Do)))) with (zlen Do). rewrite HD. reflexivity. }
  assert (Eoe : fp_of addr (own_err dblocks iblocks g) = tl pre ++ fp_of addr (z_allocs dblocks iblocks g)).
  { unfold own_err, buf_allocs, fp_of. rewrite Epi, Epo. cbn [app map fst snd]. reflexivity. }
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply GzComp.ivs_disjoint_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply GzComp.ivs_disjoint_app in Drest. destruct Drest as (_ & Dz & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Rz].
  assert (Dxz : Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a)
                                        (fp_of addr (z_allocs dblocks iblocks g))) pre).
  { eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha). }
  assert (Hm' : forall q cs, mg = Some (q, cs) ->
            Forall (fun iv => addr q + zlen cs + 1 <= fst iv \/ snd iv <= addr q)
                   (pre ++ fp_of addr (z_allocs dblocks iblocks g))
            /\ 0 < addr q /\ addr q + zlen cs + 1 < 2 ^ 63).
  { intros q cs Em. destruct (Hmsg q cs Em) as (_ & Hq1 & Hq2 & Hq3). rewrite Eoe in Hq3.
    split; [| split; assumption]. unfold pre in Hq3 |- *. cbn [tl app] in Hq3 |- *. exact Hq3. }
  assert (KI : In (addr pi, addr pi + zlen (b_data (g_in g))) (kept_erro g)).
  { right. unfold buf_allocs. rewrite Epi. left. reflexivity. }
  assert (KPa : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) (kept_erro g)).
  { right. unfold fp_of. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  exists nxt, (addr pi), (addr po), start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|].
  split.
  { exact Hzs. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split.
    { intros Hol' Hhv. exfalso. apply (Hhv Hm). reflexivity. }
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg0).
    split.
    { intros _. apply (GzCall.u8arr_agree segs m m' _ _ (Hin Hs)).
      eapply keeps_agree_iv; [exact KP| exact KI| lia|]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split; [intros _; exact U|].
    split.
    { intros Ha. destruct (Hsrc Ha) as (off & Eoff). specialize (Huser Ha). rewrite Eoff in Huser.
      change (s_src (g_strm (gerro g 0 e mg Do))) with (s_src (g_strm g)). rewrite Eoff. cbv iota.
      exact Huser. }
    split.
    { apply (GzCall.u8arr_agree segs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact KP| exact KPa| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. exact (proj1 (Hmsg p bs Em)). }
  split.
  { unfold gz_zstate in Hz |- *.
    change (s_z (g_strm (gerro g 0 e mg Do))) with (s_z (g_strm g)).
    change (gz_live (gerro g 0 e mg Do)) with (gz_live g).
    assert (Hz_keep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              keeps segs ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                           :: fp_of addr l) m m').
    { intros l Hl. eapply keeps_sub; [exact KP|]. apply not_outside_sub. constructor.
      - exists (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        right. apply in_fp. apply in_or_app. right. right. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. apply (GzCall.rw_cells_agree segs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact KP| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      change (Z.of_nat (cells_size [CB 64 j])) with 64. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      apply (zrd_keeps _ m m' _ d Hd). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      apply (zri_keeps m m' _ i Hi). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp'. unfold msg_allocs. change (g_msg (gerro g 0 e mg Do)) with mg.
  split.
  - apply GzComp.ivs_disjoint_app. split; [exact Dpre|]. split.
    + apply GzComp.ivs_disjoint_app. split; [destruct mg as [[q cs]|]; cbn; [split; [constructor| exact I]| exact I]|].
      split; [exact Dz|].
      destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
      constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs' & _ & _).
      apply Forall_app in Hs'. destruct Hs' as [_ Hs']. eapply Forall_impl; [| exact Hs'].
      intros b Hb. cbn [fst snd] in Hb |- *. lia.
    + rewrite Forall_forall. intros a Ha. apply Forall_app. split.
      * destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
        constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs' & _ & _).
        rewrite Forall_forall in Hs'. specialize (Hs' a ltac:(apply in_or_app; left; exact Ha)). cbn [fst snd]. lia.
      * rewrite Forall_forall in Dxz. exact (Dxz a Ha).
  - apply Forall_app. split; [exact Rpre|]. apply Forall_app. split; [| exact Rz].
    destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
    constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (_ & Hq1 & Hq2). cbn [fst snd]. lia.
Qed.

(** [gerro_rel] with x.have [h] 0 or as it was (gz_error keeps it for Z_OK / Z_BUF_ERROR): gz_decomp's arms. *)
Lemma gerro_rel_h : forall (m m' : mem) (g : G) h e mg Do nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1
                         p1 p2,
  (h = 0 \/ h = x_have (g_x g)) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  rw_cells segs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  g_mode g = GZ_READ -> g_size g <> 0 ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps segs (kept_erro g) m m' -> u8arr segs m' outp (gz_bytes Do) -> zlen Do = zlen (b_data (g_out g)) ->
  rw_cells segs m' (addr (g_self g)) (head_cells addr (gerro g h e mg Do) nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, mg = Some (p, bs) ->
     u8arr segs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (own_err dblocks iblocks g))) ->
  grel m' (addr (g_self g)) (gerro g h e mg Do).
Proof.
  intros m m' g h e mg Do nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hh Hf Hmem Hz Hdisj Hrng Hzs Hm Hs Hsrc KP U HD Hhead Hmsg.
  pose proof Hf as (Hfi & Hfo & _).
  destruct (Hfi Hs) as (pi & Epi & Einp).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (Hfo Hol) as (po & Epo & Eoutp).
  subst inp outp.
  set (pre := [(addr (g_self g), addr (g_self g) + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
               (addr po, addr po + zlen (b_data (g_out g)));
               (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]).
  assert (Efp : gz_fp addr dblocks iblocks g = pre ++ fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g))
    by exact (gz_fp_rd addr dblocks iblocks g pi po Hs Epi Epo).
  assert (Efp' : gz_fp addr dblocks iblocks (gerro g h e mg Do)
                 = pre ++ fp_of addr (msg_allocs (gerro g h e mg Do)) ++ fp_of addr (z_allocs dblocks iblocks g)).
  { rewrite (gz_fp_rd addr dblocks iblocks (gerro g h e mg Do) pi po Hs Epi Epo).
    change (zlen (b_data (g_out (gerro g h e mg Do)))) with (zlen Do). rewrite HD. reflexivity. }
  assert (Eoe : fp_of addr (own_err dblocks iblocks g) = tl pre ++ fp_of addr (z_allocs dblocks iblocks g)).
  { unfold own_err, buf_allocs, fp_of. rewrite Epi, Epo. cbn [app map fst snd]. reflexivity. }
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply GzComp.ivs_disjoint_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply GzComp.ivs_disjoint_app in Drest. destruct Drest as (_ & Dz & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Rz].
  assert (Dxz : Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a)
                                        (fp_of addr (z_allocs dblocks iblocks g))) pre).
  { eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha). }
  assert (Hm' : forall q cs, mg = Some (q, cs) ->
            Forall (fun iv => addr q + zlen cs + 1 <= fst iv \/ snd iv <= addr q)
                   (pre ++ fp_of addr (z_allocs dblocks iblocks g))
            /\ 0 < addr q /\ addr q + zlen cs + 1 < 2 ^ 63).
  { intros q cs Em. destruct (Hmsg q cs Em) as (_ & Hq1 & Hq2 & Hq3). rewrite Eoe in Hq3.
    split; [| split; assumption]. unfold pre in Hq3 |- *. cbn [tl app] in Hq3 |- *. exact Hq3. }
  assert (KI : In (addr pi, addr pi + zlen (b_data (g_in g))) (kept_erro g)).
  { right. unfold buf_allocs. rewrite Epi. left. reflexivity. }
  assert (KPa : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) (kept_erro g)).
  { right. unfold fp_of. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  exists nxt, (addr pi), (addr po), start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|].
  split.
  { exact Hzs. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split.
    { intros Hol' Hhv. destruct Hh as [Eh|Eh]; [exfalso; apply (Hhv Hm); exact Eh|].
      apply Hf3; [exact Hol'|]. intros Hmr. rewrite <- Eh. exact (Hhv Hmr). }
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg0).
    split.
    { intros _. apply (GzCall.u8arr_agree segs m m' _ _ (Hin Hs)).
      eapply keeps_agree_iv; [exact KP| exact KI| lia|]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split; [intros _; exact U|].
    split.
    { intros Ha. destruct (Hsrc Ha) as (off & Eoff). specialize (Huser Ha). rewrite Eoff in Huser.
      change (s_src (g_strm (gerro g h e mg Do))) with (s_src (g_strm g)). rewrite Eoff. cbv iota.
      exact Huser. }
    split.
    { apply (GzCall.u8arr_agree segs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact KP| exact KPa| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. exact (proj1 (Hmsg p bs Em)). }
  split.
  { unfold gz_zstate in Hz |- *.
    change (s_z (g_strm (gerro g h e mg Do))) with (s_z (g_strm g)).
    change (gz_live (gerro g h e mg Do)) with (gz_live g).
    assert (Hz_keep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              keeps segs ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                           :: fp_of addr l) m m').
    { intros l Hl. eapply keeps_sub; [exact KP|]. apply not_outside_sub. constructor.
      - exists (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        right. apply in_fp. apply in_or_app. right. right. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. apply (GzCall.rw_cells_agree segs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact KP| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      change (Z.of_nat (cells_size [CB 64 j])) with 64. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      apply (zrd_keeps _ m m' _ d Hd). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      apply (zri_keeps m m' _ i Hi). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp'. unfold msg_allocs. change (g_msg (gerro g h e mg Do)) with mg.
  split.
  - apply GzComp.ivs_disjoint_app. split; [exact Dpre|]. split.
    + apply GzComp.ivs_disjoint_app. split; [destruct mg as [[q cs]|]; cbn; [split; [constructor| exact I]| exact I]|].
      split; [exact Dz|].
      destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
      constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs' & _ & _).
      apply Forall_app in Hs'. destruct Hs' as [_ Hs']. eapply Forall_impl; [| exact Hs'].
      intros b Hb. cbn [fst snd] in Hb |- *. lia.
    + rewrite Forall_forall. intros a Ha. apply Forall_app. split.
      * destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
        constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs' & _ & _).
        rewrite Forall_forall in Hs'. specialize (Hs' a ltac:(apply in_or_app; left; exact Ha)). cbn [fst snd]. lia.
      * rewrite Forall_forall in Dxz. exact (Dxz a Ha).
  - apply Forall_app. split; [exact Rpre|]. apply Forall_app. split; [| exact Rz].
    destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
    constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (_ & Hq1 & Hq2). cbn [fst snd]. lia.
Qed.

(** [er_rd] after a gz_error with any code gz_decomp passes ([Z_BUF_ERROR] only at the end of the input, how at GZIP),
    x.have 0 or as it was, [out] holding [Do]. *)
Lemma gerro_er_h : forall (g : G) h e mg Do, er_rd g -> g_mode g = GZ_READ ->
  (e = Z_BUF_ERROR \/ e = Z_MEM_ERROR \/ e = Z_DATA_ERROR \/ e = Z_STREAM_ERROR \/ e = Z_ERRNO) ->
  (e = Z_BUF_ERROR -> g_eof g = 1 /\ s_ain (g_strm g) = 0 /\ g_how g = GZIP) ->
  (h = 0 \/ h = x_have (g_x g)) -> msg_ok (gerro g h e mg Do) ->
  Forall (fun c => 0 <= c < 256) Do -> er_rd (gerro g h e mg Do).
Proof.
  intros g h e mg Do H Hm He Hb Hh Hmo HDr _.
  (* 1.4: er_rd's junk clause and [g_again g = 0], both the handle's own, come last *)
  destruct (H Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & _ & H13 & H14 & _ & _ & H17 & _ & HJA).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ (conj H9 (conj H10 (conj H11
         (conj _ (conj H13 (conj H14 (conj Hmo (conj HDr (conj H17 (conj _ HJA)))))))))))))))))).
  - change (h <> 0 -> 0 <= x_next (g_x g) /\ x_next (g_x g) + h <= 2 * g_size g). intros Hn.
    destruct Hh as [Eh|Eh]; [contradiction| subst h; exact (H8 Hn)].
  - change (e = Z_OK \/ e = Z_BUF_ERROR \/ e = Z_MEM_ERROR \/ e = Z_DATA_ERROR \/ e = Z_STREAM_ERROR \/ e = Z_ERRNO).
    right. exact He.
  - change (e = Z_BUF_ERROR -> g_eof g = 1 /\ s_ain (g_strm g) = 0 /\ g_how g = GZIP). exact Hb.
Qed.

End RelG.
