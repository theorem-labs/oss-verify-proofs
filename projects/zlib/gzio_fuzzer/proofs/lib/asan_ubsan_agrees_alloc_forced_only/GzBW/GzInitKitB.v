(* SPDX-License-Identifier: MIT *)
(** * GzBW.GzInitKitB — gz_init's handle relations on gzio's ASan image (gz_init_okA)

    GzP/GzInit's model-level lemmas, word for word with the image [psegs] read as [bsegs] (the relation [gz_rel] is
    generic in the image): the handles gz_init returns, for a direct write ([init_direct_rel]), a compressing write
    ([init_ok_rel]) and a failure ([init_fail_rel], gz_error's result on a handle whose buffer pointers C left set),
    and what each owns. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Cells Step Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
Import ListNotations.
Open Scope Z_scope.

(** Closes interval-list facts (disjointness, ranges) element by element. *)
Ltac fa_solve :=
  repeat match goal with
  | |- _ /\ _ => split
  | |- True => exact I
  | |- Forall _ [] => apply Forall_nil
  | |- Forall _ (_ :: _) => apply Forall_cons; [cbn [fst snd]; lia|]
  end.

Section InitKit.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Hypothesis Hzrd_weak : zrd_weak_law zrd.

(** [gb] is [g] but for the buffer fields (gz_init stores the pointers before setting [size]). *)
Definition same_but_bufs (gb g : G) : Prop :=
  g_self gb = g_self g /\ g_x gb = g_x g /\ g_mode gb = g_mode g /\ g_fd gb = g_fd g /\ g_path gb = g_path g
  /\ g_size gb = g_size g /\ g_want gb = g_want g /\ g_direct gb = g_direct g /\ g_how gb = g_how g
  /\ g_start gb = g_start g /\ g_eof gb = g_eof g /\ g_past gb = g_past g /\ g_level gb = g_level g
  /\ g_strategy gb = g_strategy g /\ g_reset gb = g_reset g /\ g_skip gb = g_skip g /\ g_seek gb = g_seek g
  /\ g_err gb = g_err g /\ g_msg gb = g_msg g /\ g_strm gb = g_strm g
  (* 1.4: the head's pad0 carries junk and again ([GzRel.pad0_14]) *)
  /\ g_junk gb = g_junk g /\ g_again gb = g_again g.


(** gz_init's failure arms end in gz_error on a handle with no buffers yet ([size] = 0, no stream
    state): the handle gz_error returns is related again, from what held at entry, what memory holds
    now of the z_stream and the path, and gz_error's post. *)
Lemma init_fail_rel : forall m' g gb g' err nxt inp outp start skip ni no ti to how eof past rst ao
                             pad0 pad1 p1 p2 inp' outp',
  let A := addr (g_self g) in
  rw_cells bsegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  (exists j, rw_cells bsegs m' (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j]) ->
  u8arr bsegs m' (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  gz_ok g -> g_size g = 0 -> s_ain (g_strm g) = 0 -> s_z (g_strm g) = ZNone -> g_mode g = GZ_WRITE ->
  same_but_bufs gb g -> err_result gb err g' -> in_int err ->
  rw_cells bsegs m' A (head_cells addr g' nxt inp' outp' start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr bsegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((A, A + GZ_STATE_SIZE) :: fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)])) ->
  gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A g' /\ gz_ok g'.
Proof.
  intros m' g gb g' err nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 inp' outp' A
         Hzs Hz Hpath Hf Hdisj Hrng Hok Hs0 Hain Hz0 Hmode Hsb Her Herr Hhead' Hmsg'. subst A.
  destruct Her as (h' & e' & mg' & -> & He & Hh).
  destruct Hsb as (Eself & Ex & Emode & Efd & Epath & Esize & Ewant & Edirect & Ehow & Estart & Eeof & Epast &
                   Elevel & Estrat & Ereset & Eskip & Eseek & Eerr & Emsg & Estrm & Ejunk & Eagain).
  split.
  - exists nxt, inp', outp', start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
    split; [exact Hhead'|].
    cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how
         g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm g_again x_have x_next x_pos].
    rewrite ?Eself, ?Ex, ?Emode, ?Efd, ?Epath, ?Esize, ?Ewant, ?Edirect, ?Estrm.
    split; [exact Hzs|].
    split.
    { unfold gz_fields, out_live, comp_live. cbn [set_msg set_err set_have set_x g_size g_mode g_x g_start g_how g_eof g_past g_reset
        g_skip g_seek g_strm g_in g_out g_direct]. rewrite ?Esize, ?Emode, ?Estrm, ?Ex, ?Edirect. rewrite ?Hs0, ?Hmode, ?Hain.
      destruct Hf as (_ & _ & _ & _ & Hrst & Hskp & _ & _ & Hpin). rewrite Hmode in Hrst.
      split; [intros H; exfalso; apply H; reflexivity|].
      split; [intros [H _]; exfalso; apply H; reflexivity|].
      split; [intros [H _]; exfalso; apply H; reflexivity|].
      split; [intros H; exfalso; unfold GZ_WRITE, GZ_READ in H; discriminate|].
      split; [intros H; rewrite Ereset, Epast; exact (Hrst H)|].
      split; [rewrite Eskip; exact Hskp|].
      split; [intros H; exfalso; apply H; reflexivity|].
      split; [intros [H _]; exfalso; apply H; reflexivity|].
      intros _. split; [intros H; exfalso; apply H; reflexivity|].
      intros _. destruct (proj2 (Hpin Hmode) Hs0) as [Hp1 Hp2].
      split; first [exact Hp1 | exact Hp2 | reflexivity | assumption]. }
    split.
    { unfold gz_mem, out_live. cbn [set_msg set_err set_have set_x g_size g_mode g_direct g_strm g_path g_msg g_in g_out].
      rewrite ?Esize, ?Emode, ?Estrm, ?Edirect, ?Epath, ?Emsg. rewrite ?Hs0, ?Hain.
      split; [intros H; exfalso; apply H; reflexivity|].
      split; [intros [H _]; exfalso; apply H; reflexivity|].
      split; [intros H; exfalso; apply H; reflexivity|].
      split; [exact Hpath|].
      intros p bs Em. exact (proj1 (Hmsg' p bs Em)). }
    split.
    { unfold gz_zstate. cbn [set_msg set_err set_have set_x g_strm]. rewrite ?Estrm. rewrite Hz0. exact Hz. }
    unfold gz_fp, gz_allocs, gz_owned, z_allocs, fp_of in Hdisj, Hrng |- *.
    cbn [set_msg set_err set_have set_x g_self g_size g_strm g_path g_msg] in *.
    rewrite ?Eself, ?Esize, ?Estrm, ?Epath in *. rewrite Hs0, Hz0 in *.
    destruct (g_msg g) as [[q cs]|]; destruct mg' as [[p bs]|];
      [ pose proof (Hmsg' p bs eq_refl) as (_ & Hp1 & Hp2 & Hp3) | |
        pose proof (Hmsg' p bs eq_refl) as (_ & Hp1 & Hp2 & Hp3) | ];
      unfold fp_of in *; cbn [map app fst snd ivs_disjoint Z.eqb] in *;
      repeat match goal with
             | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
             | H : _ /\ _ |- _ => destruct H
             end;
      unfold GZ_STATE_SIZE in *; cbn [fst snd] in *;
      fa_solve.
  - pose proof Hok as (Hhave & Hnext & Hpos & Hmd & Hfd & Hsz & Hwnt & Hdir & Hhw & Hst & Heo & Hpa & Hlv & Hstr &
                       Hrs & Hsk & Hsk2 & Her2 & Hai & Hno & Hao & Hil & Hol & Hpt & Hpl & ?Hag).
    unfold gz_ok, out_live in *.
    cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how
         g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm g_again x_have x_next x_pos].
    rewrite ?Ex, ?Emode, ?Efd, ?Epath, ?Esize, ?Ewant, ?Edirect, ?Ehow, ?Estart, ?Eeof, ?Epast, ?Elevel,
            ?Estrat, ?Ereset, ?Eskip, ?Eseek, ?Estrm.
    unfold in_int in *.
    destruct He as [He|He]; destruct Hh as [Hh|Hh]; subst e' h'; unfold Z_MEM_ERROR in *; rewrite ?Ex;
      repeat split; try lia; try assumption;
      try (intros H; exfalso; apply H; exact Hs0); try (intros [H _]; exfalso; apply H; exact Hs0).

Qed.

(** With no buffers and no stream state, a handle owns its state block, its path, its message. *)
Lemma owned_size0 : forall g, g_size g = 0 -> s_z (g_strm g) = ZNone ->
  owned dblocks iblocks (Some g)
  = (g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g.
Proof.
  intros g Hs Hz. unfold owned, gz_allocs, gz_owned, z_allocs. rewrite Hs, Hz. cbn [Z.eqb app].
  unfold msg_allocs. rewrite app_nil_r. reflexivity.
Qed.

(** [in] counts once [size] is set ([out] still unset). *)
Lemma gz_owned_in : forall g pi bs w, g_size g = 0 -> b_ptr (g_out g) = None -> w <> 0 ->
  gz_owned dblocks iblocks (set_size w (set_in {| b_ptr := Some pi; b_data := bs |} g))
  = (pi, zlen bs) :: gz_owned dblocks iblocks g.
Proof.
  intros g pi bs w Hs Ho Hw. unfold gz_owned, buf_allocs, z_allocs.
  cbn [set_size set_in g_size g_in g_out g_path g_msg g_strm b_ptr b_data]. rewrite Hs, Ho.
  rewrite (proj2 (Z.eqb_neq w 0) Hw). reflexivity.
Qed.

(** The handle gz_init returns for a direct write: [in] allocated, [size] = [want], no [out], no
    stream state. *)
Lemma init_direct_rel : forall m' g pi bsm nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  gz_ok g -> g_size g = 0 -> s_ain (g_strm g) = 0 -> s_z (g_strm g) = ZNone -> g_mode g = GZ_WRITE ->
  b_ptr (g_out g) = None -> g_direct g <> 0 ->
  Z.of_nat (length bsm) = g_want g * 2 -> 0 < addr pi -> addr pi + g_want g * 2 < 2 ^ 63 ->
  Forall (fun iv => addr pi + g_want g * 2 <= fst iv \/ snd iv <= addr pi) (gz_fp addr dblocks iblocks g) ->
  rw_cells bsegs m' (addr (g_self g))
    (head_cells addr (set_size (g_want g) g) nxt (addr pi) outp start skip how eof past rst pad0 pad1) ->
  rw_cells bsegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  (exists j, rw_cells bsegs m' (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j]) ->
  u8arr bsegs m' (addr pi) bsm ->
  u8arr bsegs m' (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  (forall p bs, g_msg g = Some (p, bs) -> u8arr bsegs m' (addr p) (gz_bytes (bs ++ [0]))) ->
  ni = 0 ->
  gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g))
    (set_size (g_want g) (set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsm |} g))
  /\ gz_ok (set_size (g_want g) (set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsm |} g)).
Proof.
  intros m' g pi bsm nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hf Hdisj Hrng Hok Hs0 Hain Hz0 Hmode Hout0 Hd Hlen Hp1 Hp2 Hsep Hhead Hzs Hz Hin Hpath Hmsg Hni0.
  assert (Hzl : zlen (map bv_unsigned bsm) = g_want g * 2) by (unfold zlen; rewrite length_map; lia).
  pose proof Hok as (Hhave & Hnext & Hpos & Hmd & Hfd & Hsz & Hwnt & Hdir & Hhw & Hst & Heo & Hpa & Hlv & Hstr &
                     Hrs & Hsk & Hsk2 & Her2 & Hai & Hno & Hao & Hil & Hol & Hpt & Hpl & ?Hag).
  split.
  - exists nxt, (addr pi), outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
    split; [exact Hhead|]. split; [exact Hzs|].
    split.
    { unfold gz_fields, out_live, comp_live.
      cbn [set_size set_in g_size g_in g_out g_mode g_direct g_x g_strm g_reset g_seek g_skip b_ptr].
      destruct Hf as (_ & _ & _ & _ & Hrst & Hskp & _ & _ & Hpin).
      split; [intros _; exists pi; split; reflexivity|].
      split; [intros [_ [H|H]]; [rewrite Hmode in H; unfold GZ_WRITE, GZ_READ in H; discriminate| exact (False_ind _ (Hd H))]|].
      split; [intros [_ [H|H]]; [rewrite Hmode in H; unfold GZ_WRITE, GZ_READ in H; discriminate| exact (False_ind _ (Hd H))]|].
      split; [intros H; rewrite Hmode in H; unfold GZ_WRITE, GZ_READ in H; discriminate|].
      split; [exact Hrst|].
      split; [exact Hskp|].
      split; [intros H; exfalso; apply H; exact Hain|].
      split; [intros (_ & _ & H); exfalso; exact (Hd H)|].
      intros _. split.
      - intros _. destruct (proj2 (Hpin Hmode) Hs0) as [Es Ea]. rewrite Es. right.
        split; [exact Hni0|]. split; [reflexivity| exact Ea].
      - intros Hw0. exfalso. lia. }
    split.
    { unfold gz_mem, out_live. cbn [set_size set_in g_size g_in g_out g_mode g_direct g_strm g_path g_msg b_data].
      split; [intros _; rewrite gz_bytes_unsigned; exact Hin|].
      split; [intros [_ [H|H]]; [rewrite Hmode in H; unfold GZ_WRITE, GZ_READ in H; discriminate| exact (False_ind _ (Hd H))]|].
      split; [intros H; exfalso; apply H; exact Hain|].
      split; [exact Hpath| exact Hmsg]. }
    split.
    { unfold gz_zstate. cbn [set_size set_in g_strm]. rewrite Hz0. exact Hz. }
    unfold gz_fp, gz_allocs. rewrite gz_owned_in by (assumption || lia). rewrite Hzl.
    cbn [set_size set_in g_self].
    unfold gz_fp, gz_allocs in Hdisj, Hrng, Hsep. unfold gz_owned, z_allocs in *. rewrite Hs0, Hz0 in *.
    clear Hhead Hzs Hz Hin Hpath Hmsg Hf Hok.
    destruct (g_msg g) as [[q cs]|];
      unfold fp_of in *; cbn [map app fst snd ivs_disjoint Z.eqb] in *;
      repeat match goal with
             | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
             | H : _ /\ _ |- _ => destruct H
             end;
      unfold GZ_STATE_SIZE in *; cbn [fst snd] in *;
      fa_solve.
  - unfold gz_ok, out_live in *.
    cbn [set_size set_in g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_start g_eof g_past
         g_level g_strategy g_reset g_skip g_seek g_err g_strm b_data g_again].
    rewrite Hs0 in Hnext, Hno, Hao. rewrite Hzl, Hmode. unfold in_int in *.
    repeat split; try lia; try assumption.
    all: try (intros _; cbn; lia).
    all: intros [_ [H|H]]; [unfold GZ_WRITE, GZ_READ in H; discriminate| exact (False_ind _ (Hd H))].
Qed.

(** The handle gz_init returns for a compressing write. *)
Definition init_ok_handle (g : G) (pi : ptr) (bi : list Z) (po : ptr) (bo : list Z) (d : DS) : G :=
  let g1 := set_size (g_want g) (set_z (ZDef d) (set_out (mkBuf (Some po) bo) (set_in (mkBuf (Some pi) bi) g))) in
  set_xnext 0 (set_nout 0 (set_aout (g_size g1) g1)).

Lemma gz_owned_ok : forall g pi bi po bo d, g_want g <> 0 ->
  gz_owned dblocks iblocks (init_ok_handle g pi bi po bo d)
  = (pi, zlen bi) :: (po, zlen bo) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g ++ dblocks d.
Proof.
  intros g pi bi po bo d Hw. unfold init_ok_handle, gz_owned, buf_allocs, z_allocs, msg_allocs.
  cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_size g_in g_out g_path g_msg
       g_strm g_x b_ptr b_data s_z s_src s_ain s_nout s_aout].
  rewrite (proj2 (Z.eqb_neq _ 0) Hw). reflexivity.
Qed.

Lemma init_ok_rel : forall m' g pi bsm po bso d nxt inp outp start skip ni no how eof past rst ao
                           pad0 pad1 p1' p2',
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  gz_ok g -> g_size g = 0 -> s_ain (g_strm g) = 0 -> s_z (g_strm g) = ZNone -> g_mode g = GZ_WRITE ->
  g_direct g = 0 ->
  Z.of_nat (length bsm) = g_want g * 2 -> 0 < addr pi -> addr pi + g_want g * 2 < 2 ^ 63 ->
  Forall (fun iv => addr pi + g_want g * 2 <= fst iv \/ snd iv <= addr pi) (gz_fp addr dblocks iblocks g) ->
  Z.of_nat (length bso) = g_want g -> 0 < addr po -> addr po + g_want g < 2 ^ 63 ->
  Forall (fun iv => addr po + g_want g <= fst iv \/ snd iv <= addr po)
         (fp_of addr ((pi, g_want g * 2) :: owned dblocks iblocks (Some g))) ->
  ivs_disjoint (fp_of addr (dblocks d)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (dblocks d)) ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv)
                      (fp_of addr ((po, g_want g) :: (pi, g_want g * 2) :: owned dblocks iblocks (Some g))))
         (fp_of addr (dblocks d)) ->
  d_tin d = 0 -> d_tout d = 0 ->
  rw_cells bsegs m' (addr (g_self g))
    (head_cells addr (set_size (g_want g) g) (addr po) (addr pi) (addr po) start skip how eof past rst pad0 pad1) ->
  rw_cells bsegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head 0 (s_ain (g_strm g)) 0 (addr po) (g_want g) 0 p1' p2') ->
  zrd true m' (addr (g_self g) + GZ_OFF_STRM) d ->
  u8arr bsegs m' (addr pi) bsm -> u8arr bsegs m' (addr po) bso ->
  u8arr bsegs m' (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  (forall p bs, g_msg g = Some (p, bs) -> u8arr bsegs m' (addr p) (gz_bytes (bs ++ [0]))) ->
  gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g))
    (init_ok_handle g pi (map bv_unsigned bsm) po (map bv_unsigned bso) d)
  /\ gz_ok (init_ok_handle g pi (map bv_unsigned bsm) po (map bv_unsigned bso) d).
Proof.
  intros m' g pi bsm po bso d nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2'
         Hf Hdisj Hrng Hok Hs0 Hain Hz0 Hmode Hd0 Hlen Hp1 Hp2 Hsep Hlo Ho1 Ho2 Hosep Hdd Hdr Hdf Htin Htout
         Hhead Hzs Hzrd Hin Hout Hpath Hmsg.
  assert (Hzl : zlen (map bv_unsigned bsm) = g_want g * 2) by (unfold zlen; rewrite length_map; lia).
  assert (Hzo : zlen (map bv_unsigned bso) = g_want g) by (unfold zlen; rewrite length_map; lia).
  pose proof Hok as (Hhave & Hnext & Hpos & Hmd & Hfd & Hsz & Hwnt & Hdir & Hhw & Hst & Heo & Hpa & Hlv & Hstr &
                     Hrs & Hsk & Hsk2 & Her2 & Hai & Hno & Hao & Hil & Hol & Hpt & Hpl & ?Hag).
  (* the footprint: the state block, [in], [out], the path, the message, the stream's blocks *)
  assert (Hfp : gz_fp addr dblocks iblocks (init_ok_handle g pi (map bv_unsigned bsm) po (map bv_unsigned bso) d)
                = ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: (addr pi, addr pi + g_want g * 2)
                   :: (addr po, addr po + g_want g)
                   :: fp_of addr ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g))
                  ++ fp_of addr (dblocks d)).
  { unfold gz_fp, gz_allocs. rewrite gz_owned_ok by lia. rewrite Hzl, Hzo. unfold fp_of. cbn [map].
    rewrite map_app. reflexivity. }
  assert (HL1 : ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: (addr pi, addr pi + g_want g * 2)
                   :: (addr po, addr po + g_want g)
                   :: fp_of addr ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g))
                /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63)
                     ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: (addr pi, addr pi + g_want g * 2)
                      :: (addr po, addr po + g_want g)
                      :: fp_of addr ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g))).
  { clear Hhead Hzs Hzrd Hin Hout Hpath Hmsg Hf Hok Hdd Hdr Hdf Hfp.
    rewrite (owned_size0 g Hs0 Hz0) in Hosep.
    unfold gz_fp, gz_allocs, gz_owned, z_allocs in Hdisj, Hrng, Hsep. rewrite Hs0, Hz0 in Hdisj, Hrng, Hsep.
    unfold msg_allocs in *.
    destruct (g_msg g) as [[q cs]|];
      unfold fp_of in *; cbn [map app fst snd ivs_disjoint Z.eqb] in *;
      repeat match goal with
             | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
             | H : _ /\ _ |- _ => destruct H
             end;
      unfold GZ_STATE_SIZE in *; cbn [fst snd] in *;
      fa_solve. }
  destruct HL1 as [HL1d HL1r].
  assert (Hdisj' : ivs_disjoint (gz_fp addr dblocks iblocks
                                   (init_ok_handle g pi (map bv_unsigned bsm) po (map bv_unsigned bso) d))).
  { rewrite Hfp. apply ivs_disjoint_app; [exact HL1d| exact Hdd|].
    refine (Forall_impl _ _ Hdf). intros jv Hjv. apply Forall_forall. intros iv Hiv. rewrite Forall_forall in Hjv.
    assert (Hiv' : In iv (fp_of addr ((po, g_want g) :: (pi, g_want g * 2) :: owned dblocks iblocks (Some g)))).
    { rewrite (owned_size0 g Hs0 Hz0). cbn [fp_of map fst snd] in Hiv |- *.
      destruct Hiv as [E|[E|[E|E]]].
      - right; right; left. exact E.
      - right; left. exact E.
      - left. exact E.
      - right; right; right. exact E. }
    specialize (Hjv iv Hiv'). lia. }
  assert (Hrng' : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63)
                    (gz_fp addr dblocks iblocks (init_ok_handle g pi (map bv_unsigned bsm) po (map bv_unsigned bso) d))).
  { rewrite Hfp. apply Forall_app. split; [exact HL1r| exact Hdr]. }
  split.
  - exists (addr po), (addr pi), (addr po), start, skip, 0, (addr po), 0, 0, how, eof, past, rst, (g_want g),
           pad0, pad1, p1', p2'.
    split; [exact Hhead|]. split; [exact Hzs|].
    split.
    { unfold gz_fields, out_live, comp_live, init_ok_handle.
      cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_size g_in g_out g_mode g_direct
           g_x g_strm g_reset g_seek g_skip b_ptr x_have x_next x_pos s_ain s_src s_nout s_aout s_z].
      destruct Hf as (_ & _ & _ & _ & Hrst & Hskp & _ & _ & Hpin).
      split; [intros _; exists pi; split; reflexivity|].
      split; [intros _; exists po; split; reflexivity|].
      split; [intros _ _; lia|].
      split; [intros H; rewrite Hmode in H; unfold GZ_WRITE, GZ_READ in H; discriminate|].
      split; [exact Hrst|].
      split; [exact Hskp|].
      split; [intros H; exfalso; apply H; exact Hain|].
      split; [intros _; split; lia|].
      intros _. split.
      - intros _. destruct (proj2 (Hpin Hmode) Hs0) as [Es Ea]. rewrite Es. right.
        split; [reflexivity|]. split; [reflexivity| exact Ea].
      - intros Hw0. exfalso. lia. }
    split.
    { unfold gz_mem, out_live, init_ok_handle.
      cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_size g_in g_out g_mode g_direct
           g_strm g_path g_msg b_data s_ain s_src].
      split; [intros _; rewrite gz_bytes_unsigned; exact Hin|].
      split; [intros _; rewrite gz_bytes_unsigned; exact Hout|].
      split; [intros H; exfalso; apply H; exact Hain|].
      split; [exact Hpath| exact Hmsg]. }
    split.
    { unfold gz_zstate, init_ok_handle.
      cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_strm s_z g_reset].
      split; [match goal with |- zrd ?b _ _ _ => destruct b; [exact Hzrd| exact (Hzrd_weak _ _ _ Hzrd)] end|].
      split; [rewrite Htin; reflexivity| rewrite Htout; reflexivity]. }
    split; [exact Hdisj'| exact Hrng'].
  - unfold init_ok_handle, gz_ok, out_live in *.
    cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_x g_mode g_fd g_path g_size g_want
         g_in g_out g_direct g_how g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm b_data
         x_have x_next x_pos s_ain s_nout s_aout s_src s_z g_again].
    rewrite Hzl, Hzo. unfold in_int in *.
    repeat split; try lia; try assumption.
    all: intros _; rewrite Hmode; cbn; lia.
Qed.

End InitKit.
