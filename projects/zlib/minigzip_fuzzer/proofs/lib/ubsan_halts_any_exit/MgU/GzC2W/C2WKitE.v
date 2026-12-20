(** * GzC2W.C2WKitE — what the write API's E proofs share (HNE-3     ,         2026-11-03)

    [api_ofG_w]: a writing handle with the API invariant is [api_okG] again; [wfin_rel]: a failed write's handle
    (at [GzR.GzWriteApiE.wfin]) has its head cells and fields' ranges, whatever its stream; [wfin_frame]: writes that
    miss every allocation of such a handle keep it (GzC3.PGzPrintf's [gzf_frame_src], at gzf's and at gzf_e's
    stream relation). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws
  GzContractsE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzStale.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzC3 Require Import PGzPrintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Open Scope Z_scope.

(** A writing handle with the API invariant is [api_okG] again from what an internal call gives back. *)
Lemma api_ofG_w : forall {ptr DS IS : Type} (g : gzst ptr DS IS),
  g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> src_ok g -> room_ok g ->
  (s_ain (g_strm g) <> 0 -> in_off g = 0) -> src_in g -> size_want g -> api_okG (Some g).
Proof.
  intros ptr DS IS g Hm Hfr Hmsg Hout Hsrc Hroom Hflat Hsi Hsw g' E. injection E as <-.
  split; [exact Hsrc|]. split.
  - intros _. split; [exact Hfr|]. split; [exact Hroom|]. split; [exact Hsi|].
    split; [exact Hmsg| split; [exact Hout| split; [exact Hflat | exact Hsw]]].
  - intros Hr. exfalso. rewrite Hm in Hr. unfold GZ_WRITE, GZ_READ in Hr. discriminate.
Qed.

Section KitE.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).

Local Notation wfin' := (wfin usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** A failed write's handle: its head cells (at any stream relation) and its fields' ranges. *)
Lemma wfin_rel : forall (s : St) (m : mem) (file : Z) (g : G), wfin' s m file (Some g) ->
  (file = addr (g_self g)
   /\ gz_rel usegs addr (fun _ _ _ _ => True) zri d_tin d_tout i_tin i_tout dblocks iblocks m file g)
  /\ (gz_ok g /\ 0 < file /\ file + GZ_STATE_SIZE < 2 ^ 63).
Proof.
  intros s m file g [[[Hfile Hrel] Hok]| [[[Hfile Hrel] Hok] Hz]].
  - split; [split; [exact Hfile| eapply gz_rel_zrd_mono; [| exact Hrel]; intros; exact I]| exact (Hok g eq_refl)].
  - (*       gzf_e is at gz_rel_e; nothing pending, so not stale *)
    destruct (Hz g eq_refl) as [Ha0 _].
    pose proof (GzStale.gz_rel_e_long _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel (GzStale.in_short_ain0 g Ha0)) as Hrel'.
    split; [split; [exact Hfile| eapply gz_rel_zrd_mono; [| exact Hrel']; intros; exact I]| exact (Hok g eq_refl)].
Qed.

Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

(** Writes that miss every allocation of a failed write's handle (its pending input in [in]) keep it. *)
Lemma wfin_frame : forall (s : St) m m' W file (f : option G),
  wfin' s m file f -> (forall g, f = Some g -> src_ok g) -> munch W m m' -> wmono usegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (owned dblocks iblocks f)) ->
  wfin' s m' file f.
Proof.
  intros s m m' W file f [Hf| [Hfe Hfin]] Hsrc MU WM Hd.
  - left. exact (gzf_frame_src addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
                   s m m' W file f Hf Hsrc MU WM Hd).
  - right. split; [| exact Hfin].
    (*       gzf_e is at gz_rel_e; nothing is pending here, so the handle is not stale and gzf's transport applies *)
    destruct f as [g|]; [| exact Hfe].
    destruct (Hfin g eq_refl) as [Ha0 _].
    destruct Hfe as [[Hfile Hrel] Hok].
    pose proof (gzf_frame_src addr (fun _ m0 S d => exists b, zrd b m0 S d) zri d_tin d_tout i_tin i_tout dblocks iblocks
             (fun b W0 m0 m0' S d Hb MU0 WM0 D1 D2 =>
                match Hb with ex_intro _ b' H => ex_intro _ b' (Hzrd_frame b' W0 m0 m0' S d H MU0 WM0 D1 D2) end)
             Hzri_frame s m m' W file (Some g)
             (conj (conj Hfile (GzStale.gz_rel_e_long _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel (GzStale.in_short_ain0 g Ha0))) Hok)
             Hsrc MU WM Hd) as [[Hfile' Hrel'] Hok'].
    split; [| exact Hok']. split; [exact Hfile'| exact (GzStale.gz_rel_to_e _ _ _ _ _ _ _ _ _ _ _ _ _ Hrel')].
Qed.

(**      (g-residue): writes that miss every allocation of a stale handle (its caller's buffer forgotten:
    [GzStale.gz_mem_e]'s user clause is vacuous) keep it at [gzf_e]. *)
Lemma gzfe_frame_s : forall (s : St) m m' W file (f : option G),
  gzf_e usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f ->
  (forall g, f = Some g -> in_short g = true) -> munch W m m' -> wmono usegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (owned dblocks iblocks f)) ->
  gzf_e usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m' file f.
Proof.
  intros s m m' W file f [Hrel Hok] Hshf MU WM Hd. split; [|exact Hok].
  destruct f as [g|]; [|exact Hrel]. cbn [GzStale.gzf_rel_e] in Hrel |- *.
  destruct Hrel as [Hfile Hg]. split; [exact Hfile|].
  pose proof (Hshf g eq_refl) as Hsh.
  destruct Hg as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 & p1 & p2 &
                  Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  cbn [owned gz_allocs fp_of map] in Hd. apply Forall_cons_iff in Hd. destruct Hd as [Hd0 Hdo]. cbn [fst snd] in Hd0.
  rewrite <- Hfile in Hd0. unfold GZ_STATE_SIZE in Hd0.
  change (map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) (gz_owned dblocks iblocks g))
    with (fp_of addr (gz_owned dblocks iblocks g)) in Hdo.
  assert (Hdo' : forall p n, In (p, n) (gz_owned dblocks iblocks g) -> 0 <= n -> disjoint_from W (addr p) n).
  { intros p n Hin Hn. rewrite Forall_forall in Hdo. specialize (Hdo _ (fp_in_c3 addr _ _ _ Hin)). cbn [fst snd] in Hdo.
    replace (addr p + n - addr p) with n in Hdo by lia. exact Hdo. }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [eapply rw_cells_transport; [exact Hhead | exact MU | exact WM |];
          eapply disj_sub_c3; [exact Hd0 | lia | | lia]; rewrite gz_head_size; cbn; lia|].
  split; [eapply rw_cells_transport; [exact Hzs | exact MU | exact WM |];
          eapply disj_sub_c3; [exact Hd0 | unfold GZ_OFF_STRM; lia | | lia]; rewrite zs_head_size;
          unfold GZ_OFF_STRM, ZSTREAM_PUB; cbn; lia|].
  split; [exact Hfields|].
  destruct Hfields as (Fin & Fout & _ & _ & _ & _ & _ & _).
  destruct Hmem as (Min & Mout & Musr & Mpath & Mmsg).
  split.
  { split; [| split; [| split; [| split]]].
    - intros Hs. specialize (Min Hs). destruct (Fin Hs) as (p & Ep & ->).
      eapply u8arr_transport; [exact Min | exact MU | exact WM |].
      unfold gz_bytes. rewrite length_map. apply Hdo'; [| unfold zlen; lia].
      unfold gz_owned. apply in_or_app. left. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
      apply in_or_app. left. unfold buf_allocs. rewrite Ep. left. reflexivity.
    - intros Hl. specialize (Mout Hl). destruct (Fout Hl) as (p & Ep & ->). destruct Hl as [Hs _].
      eapply u8arr_transport; [exact Mout | exact MU | exact WM |].
      unfold gz_bytes. rewrite length_map. apply Hdo'; [| unfold zlen; lia].
      unfold gz_owned. apply in_or_app. left. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
      apply in_or_app. right. unfold buf_allocs. rewrite Ep. left. reflexivity.
    - intros _ Hl. rewrite Hsh in Hl. discriminate Hl.
    - eapply u8arr_transport; [exact Mpath | exact MU | exact WM |].
      unfold gz_bytes. rewrite length_map, length_app. cbn [length]. apply Hdo'; [| lia].
      unfold gz_owned. apply in_or_app. right. replace (Z.of_nat (length (snd (g_path g)) + 1))
        with (zlen (snd (g_path g)) + 1) by (unfold zlen; lia). left. reflexivity.
    - intros p bs Em. specialize (Mmsg p bs Em).
      eapply u8arr_transport; [exact Mmsg | exact MU | exact WM |].
      unfold gz_bytes. rewrite length_map, length_app. cbn [length]. apply Hdo'; [| lia].
      unfold gz_owned. apply in_or_app. right. right. apply in_or_app. left. rewrite Em.
      replace (Z.of_nat (length bs + 1)) with (zlen bs + 1) by (unfold zlen; lia). left. reflexivity. }
  split.
  { unfold gz_zstate in Hz |- *.
    assert (Hzd : forall l, (forall pn, In pn l -> In pn (gz_owned dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv.
      destruct Hiv as ([p n] & <- & Hin). specialize (Hl _ Hin). cbn [fst snd].
      rewrite Forall_forall in Hdo. exact (Hdo _ (fp_in_c3 addr _ _ _ Hl)). }
    assert (Hpriv : disjoint_from W (file + GZ_OFF_STRM + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB))
      by (eapply disj_sub_c3; [exact Hd0 | unfold GZ_OFF_STRM, ZSTREAM_PUB; lia | unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE; lia
                              | unfold ZSTREAM_PUB, ZSTREAM_SIZE; lia]).
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj | exact MU | exact WM |].
      cbn. eapply disj_sub_c3; [exact Hpriv | lia | unfold ZSTREAM_SIZE, ZSTREAM_PUB; lia | lia].
    - destruct Hz as ((bz & Hzd') & Eti & Eto). split; [|split; assumption]. exists bz.
      eapply Hzrd_frame; [exact Hzd' | exact MU | exact WM | exact Hpriv |]. apply Hzd.
      intros pn Hin. unfold gz_owned. apply in_or_app. right. right. apply in_or_app. right.
      unfold z_allocs. rewrite Ez. exact Hin.
    - destruct Hz as (Hzi & Eti & Eto). split; [|split; assumption].
      eapply Hzri_frame; [exact Hzi | exact MU | exact WM | exact Hpriv |]. apply Hzd.
      intros pn Hin. unfold gz_owned. apply in_or_app. right. right. apply in_or_app. right.
      unfold z_allocs. rewrite Ez. exact Hin. }
  split; [exact Hdisj | exact Hrng].
Qed.

End KitE.
