(*              GZH_BLIND chunk 4 (generated; see DeflateGzSw0) *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab DeflateLz DeflateBlk Deflate DeflateGz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3.
Local Open Scope Z_scope.

(*                        (               , P2 base speed; proof-only): a LOCAL copy of DeflateGzSw0's walk
   (gzpush0 .. gzsolve3, its l.330-435, verbatim but for the names and the rewrite database), whose rewrites use
   gzsw4loc: the 30 rules of DeflateGzSw0-3 the walked bodies name (                    ) and this file's lemmas
   as they are proved, against the 253 of gzsw. Each let of a walk ran several autorewrite passes over all 253
   rules (deflate_core_gz 16.4 s, deflate_trailer 8.4 s cold); the gzsw rules this file exports are unchanged *)
Local Ltac gzpush0_4 :=
  repeat progress (autorewrite with gzsw4loc; cbv beta iota; repeat rewrite gzsw_if; repeat rewrite gzsw_ifp).
Local Ltac gzpairs_4 :=
  repeat (match goal with
          | |- context [fst ?p] => lazymatch p with (_, _) => fail | gzP _ _ => fail | ?h _ => destruct p | _ => fail end
          | |- context [snd ?p] => lazymatch p with (_, _) => fail | gzP _ _ => fail | ?h _ => destruct p | _ => fail end
          | |- context [gzP _ ?p] => lazymatch p with (_, _) => fail | gzP _ _ => fail | ?h _ => destruct p | _ => fail end
          end; autorewrite with gzsw4loc; cbv beta iota).
Local Ltac gzvars_4 :=
  repeat match goal with
  | |- context [match ?t with TL => _ | TD => _ | TB => _ end] => is_var t; destruct t
  | x : option _ |- _ => destruct x
  | x : block_state |- _ => destruct x
  | x : loop_out |- _ => destruct x
  | x : rb_dst |- _ => destruct x
  | x : bool |- _ => destruct x
  | x : _ * _ |- _ => destruct x
  | x : _ + _ |- _ => destruct x
  end.
Local Ltac gzsums_4 :=
  repeat match goal with
  | |- context [extra_loop ?a ?b ?c ?d ?e] =>
      lazymatch c with set_gzhead _ _ => fail | _ => destruct (extra_loop a b c d e) as [[[? ?] ?] | ?] end
  | |- context [str_loop ?a ?b ?c ?d ?e] =>
      lazymatch d with set_gzhead _ _ => fail | _ => destruct (str_loop a b c d e) as [[? ?] | ?] end
  end.
Local Ltac gzifs_4 := repeat match goal with |- context [if ?c then _ else _] => destruct c end.
Local Ltac gzlet_4 g :=
  match goal with
  | |- (let x := ?v in _) = ?R =>
      match R with
      | context [let y := ?v0 in _] =>
          let E := fresh "E" in
          first [ assert (E : v = set_gzhead v0 g) by (gzsolve3_4 g)
                | assert (E : v = gzP g v0) by (gzsolve3_4 g)
                | assert (E : v = v0) by (gzsolve3_4 g) ];
          try rewrite E; clear E;
          match goal with
          | |- (let x := ?v1 in @?b x) = ?R1 =>
              match R1 with
              | context C [let y := v0 in @?b0 y] =>
                  let R2 := context C [b0 v0] in
                  let R3 := eval cbv beta in R2 in
                  let L := eval cbv beta in (b v1) in
                  change (L = R3)
              end
          end;
          let w := fresh "w" in generalize v0; intro w
      end
  end
with gzmatch_4 g :=
  match goal with
  | |- (match ?e with (_, _) => _ end) = ?R =>
      match R with
      | context [match ?e0 with (_, _) => _ end] =>
          first [ let E := fresh "E" in assert (E : e = gzP g e0) by (gzsolve3_4 g); try rewrite E; clear E;
                  let a := fresh "a" in let b := fresh "b" in destruct e0 as [a b]
                | let E := fresh "E" in assert (E : e = e0) by (gzsolve3_4 g); try rewrite E; clear E;
                  let a := fresh "a" in let b := fresh "b" in destruct e0 as [a b]
                | 
                  lazymatch e0 with ?h _ => idtac | _ => fail end;
                  let ee := fresh "ee" in let E := fresh "E" in
                  remember e as ee eqn:E; autorewrite with gzsw4loc in E; cbv beta iota in E; subst ee;
                  lazymatch goal with |- (match ?e1 with (_, _) => _ end) = _ =>
                    lazymatch e1 with context [e0] => idtac | _ => fail end end;
                  destruct e0 ];
          autorewrite with gzsw4loc; cbv beta iota
      end
  end
with gzif2_4 g :=
  match goal with
  | |- (if ?c then _ else _) = ?R =>
      match R with
      | context [if ?c0 then _ else _] =>
          let E := fresh "E" in assert (E : c = c0) by (gzsolve3_4 g); try rewrite E; clear E;
          destruct c0; cbv beta iota
      end
  end
with gzwalk_4 g :=
  repeat progress (first [ gzlet_4 g | gzmatch_4 g | gzif2_4 g | progress gzvars_4 | (gzpush0_4; gzpairs_4; gzsums_4) ])
with gzsolve3_4 g :=
  gzwalk_4 g;
  first [ reflexivity
        | cbv beta iota zeta delta [gzP]; gzpush0_4; gzpairs_4; gzvars_4; gzpush0_4; cbn [fst snd]; reflexivity
        | gzifs_4; cbv beta iota zeta delta [gzP]; gzpush0_4; gzpairs_4; gzvars_4; gzpush0_4; cbn [fst snd]; reflexivity ].
#[local] Hint Rewrite gzsw_ds_status gzsw_set_status gzsw_ds_pending_buf_size gzsw_ds_pending gzsw_set_pending gzsw_ds_wrap gzsw_set_wrap gzsw_ds_gzindex gzsw_set_gzindex gzsw_ds_last_flush gzsw_set_last_flush gzsw_ds_w_bits gzsw_ds_strstart gzsw_ds_level gzsw_ds_strategy gzsw_ds_strm gzsw_set_strm @gzsw_gzP_pair @gzsw_fst_pair @gzsw_snd_pair gzsw_deflateStateCheck gzsw_put_byte gzsw_flush_pending gzsw_deflate_blocks gzsw_crc_pending gzsw_hcrc_update gzsw_str_loop gzsw_deflate_comment_state gzsw_copy_extra gzsw_extra_loop : gzsw4loc.

Lemma gzsw_deflate_extra_state : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_extra_state gzh (set_gzhead s g) = gzP g (deflate_extra_state gzh s).
Proof. intros; cbv beta iota delta [deflate_extra_state]; gzsolve3_4 g. Qed.
#[export] Hint Rewrite gzsw_deflate_extra_state : gzsw.
#[local] Hint Rewrite gzsw_deflate_extra_state : gzsw4loc.
Lemma gzsw_deflate_gzip_header : forall (s : deflate_state) (g : Z),
  deflate_gzip_header (set_gzhead s g) = gzP g (deflate_gzip_header s).
Proof. intros; cbv beta iota delta [deflate_gzip_header]; gzsolve3_4 g. Qed.
#[export] Hint Rewrite gzsw_deflate_gzip_header : gzsw.
#[local] Hint Rewrite gzsw_deflate_gzip_header : gzsw4loc.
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
Proof. intros z gzh s g; cbv beta iota delta [deflate_gzip_header_gz]; destruct z; [ apply gzsw_deflate_gzip_header | gzsolve3_4 g ]. Qed.
#[export] Hint Rewrite gzsw_deflate_gzip_header_gz : gzsw.
#[local] Hint Rewrite gzsw_deflate_gzip_header_gz : gzsw4loc.
(** A: the model's header through the copy, unconditionally (the rewrite rule the walk uses) *)
Lemma gzsw_gzhdr_gz : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_gzip_header_g gzh (set_gzhead s g) = gzP g (deflate_gzip_header_gz (g =? 0) gzh s).
Proof. intros gzh s g; cbv beta iota delta [deflate_gzip_header_g deflate_gzip_header_gz]; rewrite gzsw_ds_gzhead_set; destruct (g =? 0); [ apply gzsw_deflate_gzip_header | gzsolve3_4 g ]. Qed.
#[export] Hint Rewrite gzsw_gzhdr_gz : gzsw.
#[local] Hint Rewrite gzsw_gzhdr_gz : gzsw4loc.
(** the ruling's form for the header (                   ): when the two gzheads agree on zero *)
Lemma gzsw_deflate_gzip_header_g : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  (g = 0 <-> ds_gzhead s = 0) ->
  deflate_gzip_header_g gzh (set_gzhead s g) = gzP g (deflate_gzip_header_g gzh s).
Proof. intros gzh s g Hz; rewrite gzsw_gzhdr_gz; rewrite <- (gzsw_gz_same s) at 2; rewrite gzsw_gzhdr_gz, <- (gzsw_zero_eqb g (ds_gzhead s) Hz); reflexivity. Qed.

Lemma gzsw_need_room : forall (s : deflate_state) (g : Z),
  need_room (set_gzhead s g) = gzP g (need_room s).
Proof. intros; cbv beta iota delta [need_room]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_need_room : gzsw.
#[local] Hint Rewrite gzsw_need_room : gzsw4loc.
Lemma gzsw_deflate_hcrc_state : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_hcrc_state gzh (set_gzhead s g) = gzP g (deflate_hcrc_state gzh s).
Proof. intros; cbv beta iota delta [deflate_hcrc_state]; gzsolve3_4 g. Qed.
#[export] Hint Rewrite gzsw_deflate_hcrc_state : gzsw.
#[local] Hint Rewrite gzsw_deflate_hcrc_state : gzsw4loc.
Lemma gzsw_deflate_name_state : forall (gzh : gz_header) (s : deflate_state) (g : Z),
  deflate_name_state gzh (set_gzhead s g) = gzP g (deflate_name_state gzh s).
Proof. intros; cbv beta iota delta [deflate_name_state]; gzsolve3_4 g. Qed.
#[export] Hint Rewrite gzsw_deflate_name_state : gzsw.
#[local] Hint Rewrite gzsw_deflate_name_state : gzsw4loc.
Lemma gzsw_putShortMSB : forall (s : deflate_state) (b : Z) (g : Z),
  putShortMSB (set_gzhead s g) b = set_gzhead (putShortMSB s b) g.
Proof. intros; cbv beta iota delta [putShortMSB]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_putShortMSB : gzsw.
#[local] Hint Rewrite gzsw_putShortMSB : gzsw4loc.
(*              deflate_trailer through one stage (gzsw4_t1: the wrap-dependent bytes, its first two lets, a stretch of
   Deflate.v's text): the rest is a short walk (the whole-body walk was 8.4 s cold, 2.4 s on gzsw4loc alone). The
   stage's own walk in sentences: the st let, the wrap test, then each branch (the 2-branch's ten lets cut after
   five), the steps the one-sentence walk took *)
Local Definition gzsw4_t1 (s : deflate_state) : deflate_state :=
  let st := ds_strm s in
    if Z.eqb (ds_wrap s) 2 then
      let a := cs_adler st in let t := cs_total_in st in
      let s := put_byte s (Z.land a 255) in
      let s := put_byte s (Z.land (Z.shiftr a 8) 255) in
      let s := put_byte s (Z.land (Z.shiftr a 16) 255) in
      let s := put_byte s (Z.land (Z.shiftr a 24) 255) in
      let s := put_byte s (Z.land t 255) in
      let s := put_byte s (Z.land (Z.shiftr t 8) 255) in
      let s := put_byte s (Z.land (Z.shiftr t 16) 255) in
      put_byte s (Z.land (Z.shiftr t 24) 255)
    else
      let a := cs_adler st in
      let s := putShortMSB s (wrap32 (Z.shiftr a 16)) in
      putShortMSB s (Z.land a 65535).
Local Definition gzsw4_tr (s : deflate_state) : deflate_state * Z :=
  let s := gzsw4_t1 s in
  let s := flush_pending s in
  let s := if Z.ltb 0 (ds_wrap s) then set_wrap s (- ds_wrap s) else s in
  (s, if negb (Z.eqb (ds_pending s) 0) then Z_OK else Z_STREAM_END).
Local Lemma gzsw4_t1_gz : forall s g, gzsw4_t1 (set_gzhead s g) = set_gzhead (gzsw4_t1 s) g.
Proof.
  intros s g; cbv beta iota delta [gzsw4_t1].
  gzlet_4 g.
  gzif2_4 g.
  - do 5 gzlet_4 g.
    gzsolve3_4 g.
  - gzsolve3_4 g.
Qed.
#[local] Hint Rewrite gzsw4_t1_gz : gzsw4loc.
Lemma gzsw_deflate_trailer : forall (s : deflate_state) (g : Z),
  deflate_trailer (set_gzhead s g) = gzP g (deflate_trailer s).
Proof.
  intros s g. change (gzsw4_tr (set_gzhead s g) = gzP g (gzsw4_tr s)).
  cbv beta iota delta [gzsw4_tr]; gzsolve3_4 g.
Qed.
#[export] Hint Rewrite gzsw_deflate_trailer : gzsw.
#[local] Hint Rewrite gzsw_deflate_trailer : gzsw4loc.
Lemma gzsw_deflate_zlib_header : forall (s : deflate_state) (g : Z),
  deflate_zlib_header (set_gzhead s g) = gzP g (deflate_zlib_header s).
Proof. intros; cbv beta iota delta [deflate_zlib_header]; gzsolve3_4 g. Qed.
#[export] Hint Rewrite gzsw_deflate_zlib_header : gzsw.
#[local] Hint Rewrite gzsw_deflate_zlib_header : gzsw4loc.
Lemma gzsw_err_return : forall (s : deflate_state) (err : Z) (g : Z),
  err_return (set_gzhead s g) err = gzP g (err_return s err).
Proof. intros; cbv beta iota delta [err_return]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_err_return : gzsw.
#[local] Hint Rewrite gzsw_err_return : gzsw4loc.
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
(*                        (P2 base speed; proof-only;         's DeflateGzSw2 stage method): the walk over
   deflate_core_gz's whole body in ONE gzsolve3 was 16.4 s cold (3.4 s on gzsw4loc alone; gzsw_core_gz's paired walk
   8.8 s). The body in stages: gzsw4_c0 .. gzsw4_c7, each the stretch of the text after one
   "match r with Some rc => (s, rc) | None =>", with the next stage named (gzsw4_g0 .. gzsw4_g2: deflate_core_g's
   head, whose header step is deflate_gzip_header_g); each stage's lemma is a gzsw4loc rule for the next walk *)
Local Definition gzsw4_c7 (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_blocks s flush in
    match r with Some rc => (s, rc) | None =>
    if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
    else if Z.leb (ds_wrap s) 0 then (s, Z_STREAM_END)
    else deflate_trailer s
    end.
Local Definition gzsw4_c6 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_hcrc_state gzh s in
    match r with Some rc => (s, rc) | None => gzsw4_c7 s flush end.
Local Definition gzsw4_c5 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_comment_state gzh s in
    match r with Some rc => (s, rc) | None => gzsw4_c6 gzh s flush end.
Local Definition gzsw4_c4 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_name_state gzh s in
    match r with Some rc => (s, rc) | None => gzsw4_c5 gzh s flush end.
Local Definition gzsw4_c3 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_extra_state gzh s in
    match r with Some rc => (s, rc) | None => gzsw4_c4 gzh s flush end.
Local Definition gzsw4_c2 (z : bool) (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_gz z gzh s else (s, None) in
    match r with Some rc => (s, rc) | None => gzsw4_c3 gzh s flush end.
Local Definition gzsw4_c1 (z : bool) (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then err_return s Z_BUF_ERROR
    else
    let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
    let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
    match r with Some rc => (s, rc) | None => gzsw4_c2 z gzh s flush end.
Local Definition gzsw4_c0 (z : bool) (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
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
    match r with Some rc => (s, rc) | None => gzsw4_c1 z gzh s flush end.
Local Definition gzsw4_g2 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None) in
    match r with Some rc => (s, rc) | None => gzsw4_c3 gzh s flush end.
Local Definition gzsw4_g1 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then err_return s Z_BUF_ERROR
    else
    let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
    let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
    match r with Some rc => (s, rc) | None => gzsw4_g2 gzh s flush end.
Local Definition gzsw4_g0 (gzh : gz_header) (s : deflate_state) (flush : Z) : deflate_state * Z :=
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
    match r with Some rc => (s, rc) | None => gzsw4_g1 gzh s flush end.
Local Lemma gzsw4_c7_gz : forall s flush g, gzsw4_c7 (set_gzhead s g) flush = gzP g (gzsw4_c7 s flush).
Proof. intros; cbv beta iota delta [gzsw4_c7]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_c7_gz : gzsw4loc.
Local Lemma gzsw4_c6_gz : forall gzh s flush g, gzsw4_c6 gzh (set_gzhead s g) flush = gzP g (gzsw4_c6 gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_c6]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_c6_gz : gzsw4loc.
Local Lemma gzsw4_c5_gz : forall gzh s flush g, gzsw4_c5 gzh (set_gzhead s g) flush = gzP g (gzsw4_c5 gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_c5]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_c5_gz : gzsw4loc.
Local Lemma gzsw4_c4_gz : forall gzh s flush g, gzsw4_c4 gzh (set_gzhead s g) flush = gzP g (gzsw4_c4 gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_c4]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_c4_gz : gzsw4loc.
Local Lemma gzsw4_c3_gz : forall gzh s flush g, gzsw4_c3 gzh (set_gzhead s g) flush = gzP g (gzsw4_c3 gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_c3]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_c3_gz : gzsw4loc.
Local Lemma gzsw4_c2_gz : forall z gzh s flush g, gzsw4_c2 z gzh (set_gzhead s g) flush = gzP g (gzsw4_c2 z gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_c2]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_c2_gz : gzsw4loc.
Local Lemma gzsw4_c1_gz : forall z gzh s flush g, gzsw4_c1 z gzh (set_gzhead s g) flush = gzP g (gzsw4_c1 z gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_c1]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_c1_gz : gzsw4loc.
Local Lemma gzsw4_c0_gz : forall z gzh s flush g, gzsw4_c0 z gzh (set_gzhead s g) flush = gzP g (gzsw4_c0 z gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_c0]; gzsolve3_4 g. Qed.
Lemma gzsw_deflate_core_gz : forall (z : bool) (gzh : gz_header) (s : deflate_state) (flush : Z) (g : Z),
  deflate_core_gz z gzh (set_gzhead s g) flush = gzP g (deflate_core_gz z gzh s flush).
Proof.
  intros z gzh s flush g.
  change (gzsw4_c0 z gzh (set_gzhead s g) flush = gzP g (gzsw4_c0 z gzh s flush)). apply gzsw4_c0_gz.
Qed.
#[export] Hint Rewrite gzsw_deflate_core_gz : gzsw.
(** B: the model's deflate_core_g through the copy, unconditionally (the walk pairs the two bodies; A at the
    header step) *)
(*              B by the stages (deflate_core_g's head gzsw4_g0 .. g2 against gzsw4_c0 .. c2 at z = (g =? 0); the
   header step pairs through gzsw_gzhdr_gz, A, as the whole-body walk did) *)
Local Lemma gzsw4_g2_gz : forall gzh s flush g,
  gzsw4_g2 gzh (set_gzhead s g) flush = gzP g (gzsw4_c2 (g =? 0) gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_g2 gzsw4_c2]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_g2_gz : gzsw4loc.
Local Lemma gzsw4_g1_gz : forall gzh s flush g,
  gzsw4_g1 gzh (set_gzhead s g) flush = gzP g (gzsw4_c1 (g =? 0) gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_g1 gzsw4_c1]; gzsolve3_4 g. Qed.
#[local] Hint Rewrite gzsw4_g1_gz : gzsw4loc.
Local Lemma gzsw4_g0_gz : forall gzh s flush g,
  gzsw4_g0 gzh (set_gzhead s g) flush = gzP g (gzsw4_c0 (g =? 0) gzh s flush).
Proof. intros; cbv beta iota delta [gzsw4_g0 gzsw4_c0]; gzsolve3_4 g. Qed.
Lemma gzsw_core_gz : forall (gzh : gz_header) (s : deflate_state) (flush : Z) (g : Z),
  deflate_core_g gzh (set_gzhead s g) flush = gzP g (deflate_core_gz (g =? 0) gzh s flush).
Proof.
  intros gzh s flush g.
  change (gzsw4_g0 gzh (set_gzhead s g) flush = gzP g (gzsw4_c0 (g =? 0) gzh s flush)). apply gzsw4_g0_gz.
Qed.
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
