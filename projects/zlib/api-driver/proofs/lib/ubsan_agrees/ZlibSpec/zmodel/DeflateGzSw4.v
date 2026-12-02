(*              GZH_BLIND chunk 4 (generated; see DeflateGzSw0) *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab DeflateLz DeflateBlk Deflate DeflateGz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3.
Local Open Scope Z_scope.

Lemma gzsw_deflate_extra_state : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_extra_state gzh (set_gzhead s g) = gzP g (deflate_extra_state gzh s).
Proof. intros; cbv beta iota delta [deflate_extra_state]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_extra_state : gzsw.
Lemma gzsw_deflate_gzip_header : forall (s : deflate_state) (g : Z),
  deflate_gzip_header (set_gzhead s g) = gzP g (deflate_gzip_header s).
Proof. intros; cbv beta iota delta [deflate_gzip_header]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_gzip_header : gzsw.
(* MANUAL (zd/gzsw/gen/manual.v): deflate_gzip_header_g *)
(** deflate_gzip_header_g READS gzhead (the Z_NULL test). Its copy with the test as a parameter z (made by
                          counted substitutions on DeflateGz.v's text) is blind *)
Definition deflate_gzip_header_gz (z : bool) (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  if z then deflate_gzip_header s
  else
    let s := set_strm s (cset_adler (ds_strm s) crc32_init) in
    let s := put_byte s 31 in
    let s := put_byte s 139 in
    let s := put_byte s 8 in
    let s := put_byte s ((if negb (gzh_text gzh =? 0) then 1 else 0)
                         + (if negb (gzh_hcrc gzh =? 0) then 2 else 0)
                         + (match gzh_extra gzh with Some _ => 4 | None => 0 end)
                         + (match gzh_name gzh with Some _ => 8 | None => 0 end)
                         + (match gzh_comment gzh with Some _ => 16 | None => 0 end)) in
    let s := put_byte s (Z.land (gzh_time gzh) 255) in
    let s := put_byte s (Z.land (Z.shiftr (gzh_time gzh) 8) 255) in
    let s := put_byte s (Z.land (Z.shiftr (gzh_time gzh) 16) 255) in
    let s := put_byte s (Z.land (Z.shiftr (gzh_time gzh) 24) 255) in
    let s := put_byte s (if Z.eqb (ds_level s) 9 then 2
                         else if Z.leb Z_HUFFMAN_ONLY (ds_strategy s) || Z.ltb (ds_level s) 2 then 4
                         else 0) in
    let s := put_byte s (Z.land (gzh_os gzh) 255) in
    let s := match gzh_extra gzh with
             | Some _ =>
                 let s := put_byte s (Z.land (gzh_extra_len gzh) 255) in
                 put_byte s (Z.land (Z.shiftr (gzh_extra_len gzh) 8) 255)
             | None => s
             end in
    let s := if negb (gzh_hcrc gzh =? 0) then crc_pending s 0 else s in
    let s := set_gzindex s 0 in
    (set_status s EXTRA_STATE, None).
(* the premise's two forms *)
Lemma gzsw_zero_eqb : forall a b : Z, (a = 0 <-> b = 0) -> (a =? 0) = (b =? 0).
Proof. intros a b H. apply Bool.eq_iff_eq_true. rewrite !Z.eqb_eq. exact H. Qed.
Lemma gzsw_ds_gzhead_set : forall s g, ds_gzhead (set_gzhead s g) = g.
Proof. reflexivity. Qed.
Lemma gzsw_gz_same : forall s, set_gzhead s (ds_gzhead s) = s.
Proof. intros []; reflexivity. Qed.
Lemma gzsw_deflate_gzip_header_gz : forall (z : bool) (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_gzip_header_gz z gzh (set_gzhead s g) = gzP g (deflate_gzip_header_gz z gzh s).
Proof. intros z gzh s g; cbv beta iota delta [deflate_gzip_header_gz]; destruct z; [ apply gzsw_deflate_gzip_header | gzsolve3 g ]. Qed.
#[export] Hint Rewrite gzsw_deflate_gzip_header_gz : gzsw.
(** A: the model's header through the copy, unconditionally (the rewrite rule the walk uses) *)
Lemma gzsw_gzhdr_gz : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_gzip_header_g gzh (set_gzhead s g) = gzP g (deflate_gzip_header_gz (g =? 0) gzh s).
Proof. intros gzh s g; cbv beta iota delta [deflate_gzip_header_g deflate_gzip_header_gz]; rewrite gzsw_ds_gzhead_set; destruct (g =? 0); [ apply gzsw_deflate_gzip_header | gzsolve3 g ]. Qed.
#[export] Hint Rewrite gzsw_gzhdr_gz : gzsw.
(** the ruling's form for the header (                   ): when the two gzheads agree on zero *)
Lemma gzsw_deflate_gzip_header_g : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  (g = 0 <-> ds_gzhead s = 0) ->
  deflate_gzip_header_g gzh (set_gzhead s g) = gzP g (deflate_gzip_header_g gzh s).
Proof. intros gzh s g Hz; rewrite gzsw_gzhdr_gz; rewrite <- (gzsw_gz_same s) at 2; rewrite gzsw_gzhdr_gz, <- (gzsw_zero_eqb g (ds_gzhead s) Hz); reflexivity. Qed.

Lemma gzsw_need_room : forall (s : deflate_state) (g : Z),
  need_room (set_gzhead s g) = gzP g (need_room s).
Proof. intros; cbv beta iota delta [need_room]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_need_room : gzsw.
Lemma gzsw_deflate_hcrc_state : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_hcrc_state gzh (set_gzhead s g) = gzP g (deflate_hcrc_state gzh s).
Proof. intros; cbv beta iota delta [deflate_hcrc_state]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_hcrc_state : gzsw.
Lemma gzsw_deflate_name_state : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_name_state gzh (set_gzhead s g) = gzP g (deflate_name_state gzh s).
Proof. intros; cbv beta iota delta [deflate_name_state]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_name_state : gzsw.
Lemma gzsw_putShortMSB : forall (s : deflate_state) (b : Z) (g : Z),
  putShortMSB (set_gzhead s g) b = set_gzhead (putShortMSB s b) g.
Proof. intros; cbv beta iota delta [putShortMSB]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_putShortMSB : gzsw.
Lemma gzsw_deflate_trailer : forall (s : deflate_state) (g : Z),
  deflate_trailer (set_gzhead s g) = gzP g (deflate_trailer s).
Proof. intros; cbv beta iota delta [deflate_trailer]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_trailer : gzsw.
Lemma gzsw_deflate_zlib_header : forall (s : deflate_state) (g : Z),
  deflate_zlib_header (set_gzhead s g) = gzP g (deflate_zlib_header s).
Proof. intros; cbv beta iota delta [deflate_zlib_header]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_zlib_header : gzsw.
Lemma gzsw_err_return : forall (s : deflate_state) (err : Z) (g : Z),
  err_return (set_gzhead s g) err = gzP g (err_return s err).
Proof. intros; cbv beta iota delta [err_return]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_err_return : gzsw.
(* MANUAL (zd/gzsw/gen/manual.v): deflate_core_g *)
(** deflate_core_g reads gzhead only through deflate_gzip_header_g: its copy calls the header's copy *)
Definition deflate_core_gz (z : bool) (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
  if deflateStateCheck s || Z.ltb Z_BLOCK flush || Z.ltb flush 0 then (s, Z_STREAM_ERROR)
  else if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb flush Z_FINISH) then err_return s Z_STREAM_ERROR
  else if Z.eqb (cs_avail_out (ds_strm s)) 0 then err_return s Z_BUF_ERROR
  else
    let old_flush := ds_last_flush s in
    let s := set_last_flush s flush in
    let '(s, r) :=
      if negb (Z.eqb (ds_pending s) 0) then
        let s := flush_pending s in
        if Z.eqb (cs_avail_out (ds_strm s)) 0 then (set_last_flush s (-1), Some Z_OK) else (s, None)
      else if Z.eqb (cs_avail_in (ds_strm s)) 0 && Z.leb (RANK flush) (RANK old_flush)
              && negb (Z.eqb flush Z_FINISH)
      then let '(s, rc) := err_return s Z_BUF_ERROR in (s, Some rc)
      else (s, None) in
    match r with Some rc => (s, rc) | None =>
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then err_return s Z_BUF_ERROR
    else
    let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
    let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_gz z gzh s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_extra_state gzh s in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_name_state gzh s in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_comment_state gzh s in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_hcrc_state gzh s in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := deflate_blocks s flush in
    match r with Some rc => (s, rc) | None =>
    if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
    else if Z.leb (ds_wrap s) 0 then (s, Z_STREAM_END)
    else deflate_trailer s
    end end end end end end end end.
Lemma gzsw_deflate_core_gz : forall (z : bool) (gzh : gz_header) (s : deflate_state) (flush : Z) (g : Z),
  deflate_core_gz z gzh (set_gzhead s g) flush = gzP g (deflate_core_gz z gzh s flush).
Proof. intros; cbv beta iota delta [deflate_core_gz]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_deflate_core_gz : gzsw.
(** B: the model's deflate_core_g through the copy, unconditionally (the walk pairs the two bodies; A at the
    header step) *)
Lemma gzsw_core_gz : forall (gzh : gz_header) (s : deflate_state) (flush : Z) (g : Z),
  deflate_core_g gzh (set_gzhead s g) flush = gzP g (deflate_core_gz (g =? 0) gzh s flush).
Proof. intros; cbv beta iota delta [deflate_core_g deflate_core_gz]; gzsolve3 g. Qed.
(** C = GZH_BLIND (                           (A)): deflate_core_g commutes with set_gzhead when the two
    gzheads agree on zero *)
Lemma gzsw_deflate_core_g : forall (gzh : gz_header) (s : deflate_state) (flush : Z) (g : Z),
  (g = 0 <-> ds_gzhead s = 0) ->
  deflate_core_g gzh (set_gzhead s g) flush = gzP g (deflate_core_g gzh s flush).
Proof. intros gzh s flush g Hz; rewrite gzsw_core_gz; rewrite <- (gzsw_gz_same s) at 2; rewrite gzsw_core_gz, <- (gzsw_zero_eqb g (ds_gzhead s) Hz); reflexivity. Qed.
(** the driver's deflate() (deflate_gm: the call's stream fields first), the same premise *)
Lemma gzsw_deflate_gm : forall (gzh : gz_header) (s : deflate_state) (zc : ZCall) (flush : Z) (g : Z),
  (g = 0 <-> ds_gzhead s = 0) ->
  deflate_gm gzh (set_gzhead s g) zc flush = gzP g (deflate_gm gzh s zc flush).
Proof. intros gzh s zc flush g Hz; cbv beta iota zeta delta [deflate_gm]; rewrite gzsw_set_strm; rewrite (gzsw_deflate_core_g gzh (set_strm s (cstrm_of_call zc)) flush g Hz); destruct (deflate_core_g gzh (set_strm s (cstrm_of_call zc)) flush); reflexivity. Qed.
(** GZH_BLIND (                           (A)), in the ruling's words *)
Theorem gzh_blind_core : forall (gzh : gz_header) (s : deflate_state) (flush : Z) (g : Z),
  (g = 0 <-> ds_gzhead s = 0) ->
  deflate_core_g gzh (set_gzhead s g) flush
  = (set_gzhead (fst (deflate_core_g gzh s flush)) g, snd (deflate_core_g gzh s flush)).
Proof. intros gzh s flush g Hz; exact (gzsw_deflate_core_g gzh s flush g Hz). Qed.
Theorem gzh_blind_gm : forall (gzh : gz_header) (s : deflate_state) (zc : ZCall) (flush : Z) (g : Z),
  (g = 0 <-> ds_gzhead s = 0) ->
  deflate_gm gzh (set_gzhead s g) zc flush
  = (set_gzhead (fst (deflate_gm gzh s zc flush)) g, snd (deflate_gm gzh s zc flush)).
Proof. intros gzh s zc flush g Hz; exact (gzsw_deflate_gm gzh s zc flush g Hz). Qed.
