(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ASan deflate() G6,          ): the model side of the chain over        's stage entries
   (D6A/DeflStgA). DeflateGz.deflate_core_g is a chain of C stages, and each entry's stage function here is the
   model's own stage (DeflateGz / Deflate), composed with the trivial stages the code jumps over:
   - [res_at g X]: what deflate_core_g returns from entry g on, at the state X there;
   - [front_g]: deflate()'s front (the entry checks, the pending flush, the RANK and FINISH-with-input errors), and
     [nx_front] its three exits; [core_g_chain]: deflate_core_g = the front, then res_at at its exit;
   - the stage cases ([stg_*], each with its next entry), and per case [*_res]: res_at at the entry = the stage, then
     res_at at the next entry. The case conditions (status, wrap, the record) are the ones the code tests.
   Image-free. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Chain.
Variables (gzh : gz_header) (flush : Z).

(** a stage's result, then the rest from the state it leaves *)
Definition ret_k (r : deflate_state * option Z) (k : deflate_state -> deflate_state * Z) : deflate_state * Z :=
  match r with (s, Some rc) => (s, rc) | (s, None) => k s end.

(** * What deflate_core_g returns from each C stage on *)
Definition res_trl (X : deflate_state) : deflate_state * Z :=
  if negb (Z.eqb flush Z_FINISH) then (X, Z_OK)
  else if Z.leb (ds_wrap X) 0 then (X, Z_STREAM_END)
  else deflate_trailer X.
Definition res_blk (X : deflate_state) : deflate_state * Z := ret_k (deflate_blocks X flush) res_trl.
Definition res_hcrc (X : deflate_state) : deflate_state * Z := ret_k (deflate_hcrc_state gzh X) res_blk.
Definition res_com (X : deflate_state) : deflate_state * Z := ret_k (deflate_comment_state gzh X) res_hcrc.
Definition res_name (X : deflate_state) : deflate_state * Z := ret_k (deflate_name_state gzh X) res_com.
Definition res_ex (X : deflate_state) : deflate_state * Z := ret_k (deflate_extra_state gzh X) res_name.
Definition res_gz (X : deflate_state) : deflate_state * Z :=
  ret_k (if Z.eqb (ds_status X) GZIP_STATE then deflate_gzip_header_g gzh X else (X, None)) res_ex.
Definition res_init (X : deflate_state) : deflate_state * Z :=
  let X := if Z.eqb (ds_status X) INIT_STATE && Z.eqb (ds_wrap X) 0 then set_status X BUSY_STATE else X in
  ret_k (if Z.eqb (ds_status X) INIT_STATE then deflate_zlib_header X else (X, None)) res_gz.

(** at each stage entry (D_HT stands where the C code tests NAME_STATE) *)
Definition res_at (g : dstgA) : deflate_state -> deflate_state * Z :=
  match g with
  | D_INIT => res_init
  | D_GZ => res_gz
  | D_EX | D_EXB => res_ex
  | D_HT | D_NAME => res_name
  | D_COM => res_com
  | D_HCRC => res_hcrc
  | D_BLK | D_BLKF => res_blk
  | D_TRL => res_trl
  end.

(** * The front *)
Definition front_g (s : deflate_state) : deflate_state * option Z :=
  if deflateStateCheck s || Z.ltb Z_BLOCK flush || Z.ltb flush 0 then (s, Some Z_STREAM_ERROR)
  else if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb flush Z_FINISH)
  then let '(s, rc) := err_return s Z_STREAM_ERROR in (s, Some rc)
  else if Z.eqb (cs_avail_out (ds_strm s)) 0 then let '(s, rc) := err_return s Z_BUF_ERROR in (s, Some rc)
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
    match r with Some rc => (s, Some rc) | None =>
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then let '(s, rc) := err_return s Z_BUF_ERROR in (s, Some rc)
    else (s, None)
    end.

(** the front's exits: status 42 to INIT, 666 (no input left) to the block test's FINISH-state entry, else GZIP *)
Definition nx_front (X : deflate_state) : dstgA :=
  if Z.eqb (ds_status X) INIT_STATE then D_INIT else if Z.eqb (ds_status X) FINISH_STATE then D_BLKF else D_GZ.

(** D_HT's exits: the 103 / 91 / 73 tests, else the block part *)
Definition nx_ht (X : deflate_state) : dstgA :=
  if Z.eqb (ds_status X) HCRC_STATE then D_HCRC
  else if Z.eqb (ds_status X) COMMENT_STATE then D_COM
  else if Z.eqb (ds_status X) NAME_STATE then D_NAME
  else D_BLK.

(** * The stage functions; each case's entry, condition and next entry in brackets *)
(* [D_GZ, status <> 57 -> D_EX], [D_EX, status <> 69 -> D_HT], [D_EX, status 69 -> D_EXB], [D_HT, nx_ht]: the tests
   only *)
Definition stg_id (X : deflate_state) : deflate_state * option Z := (X, None).
(* [D_INIT, status 42 and wrap 0 -> D_BLK]: a raw stream skips the header *)
Definition stg_init0 (X : deflate_state) : deflate_state * option Z := (set_status X BUSY_STATE, None).
(* [D_INIT, status 42 and wrap <> 0 -> D_GZ]: the zlib header *)
Definition stg_init1 (X : deflate_state) : deflate_state * option Z := deflate_zlib_header X.
(* [D_GZ, status 57, gzhead = 0 -> D_EX] and [D_GZ, status 57, a record -> D_EXB]: the gzip header *)
Definition stg_gz (X : deflate_state) : deflate_state * option Z := deflate_gzip_header_g gzh X.
(* [D_EXB, status 69 -> D_NAME], [D_NAME, status 73 -> D_COM], [D_COM, status 91 -> D_HCRC], [D_HCRC, status 103 ->
   D_BLK] *)
Definition stg_ex (X : deflate_state) : deflate_state * option Z := deflate_extra_state gzh X.
Definition stg_name (X : deflate_state) : deflate_state * option Z := deflate_name_state gzh X.
Definition stg_com (X : deflate_state) : deflate_state * option Z := deflate_comment_state gzh X.
Definition stg_hcrc (X : deflate_state) : deflate_state * option Z := deflate_hcrc_state gzh X.
(* [D_BLK -> D_TRL], [D_BLKF, status 666 and avail_in 0 -> D_TRL]: the block part *)
Definition stg_blk (X : deflate_state) : deflate_state * option Z := deflate_blocks X flush.
(* r2 (              ): the code's block stage. With no input, no lookahead and flush = Z_NO_FLUSH the block test
   returns Z_OK straight to the epilogue (the trailer's `flush != Z_FINISH` folded in) *)
Definition stg_blkA (X : deflate_state) : deflate_state * option Z :=
  if negb (RefDeflateHdr5.blocks_cond X flush) && (flush =? Z_NO_FLUSH) then (X, Some Z_OK) else deflate_blocks X flush.
(* [D_TRL]: the FINISH and wrap tests and the trailer; always returns *)
Definition stg_trl (X : deflate_state) : deflate_state * option Z := let '(s, rc) := res_trl X in (s, Some rc).

(** * The model facts the chain uses *)
Lemma xo_extra : forall s, ds_status s <> EXTRA_STATE -> deflate_extra_state gzh s = (s, None).
Proof using . intros s H. unfold deflate_extra_state. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.
Lemma xo_name : forall s, ds_status s <> NAME_STATE -> deflate_name_state gzh s = (s, None).
Proof using . intros s H. unfold deflate_name_state. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.
Lemma xo_comment : forall s, ds_status s <> COMMENT_STATE -> deflate_comment_state gzh s = (s, None).
Proof using . intros s H. unfold deflate_comment_state. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.
Lemma xo_hcrc : forall s, ds_status s <> HCRC_STATE -> deflate_hcrc_state gzh s = (s, None).
Proof using . intros s H. unfold deflate_hcrc_state. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Lemma ret_k_id : forall X k, ret_k (stg_id X) k = k X.
Proof using . reflexivity. Qed.

(* the status each header stage leaves when it does not return *)
Local Ltac loop_cases E :=
  first [ lazymatch type of E with context [str_loop ?a ?b ?c ?d ?e] =>
            destruct (str_loop a b c d e) as [[s1 b1]|s1] end
        | lazymatch type of E with context [extra_loop ?a ?b ?c ?d ?e] =>
            destruct (extra_loop a b c d e) as [[[s1 b1] l1]|s1] end ];
  [injection E as <-; apply DeflateSetters.status_set_status | discriminate E].

Lemma st_ex : forall X X', stg_ex X = (X', None) -> ds_status X = EXTRA_STATE -> ds_status X' = NAME_STATE.
Proof using .
  intros X X' E Es. unfold stg_ex, deflate_extra_state in E. rewrite Es, Z.eqb_refl in E. cbn [negb] in E.
  destruct (gzh_extra gzh) as [l|]; [cbv zeta in E; loop_cases E | injection E as <-; apply DeflateSetters.status_set_status].
Qed.

Lemma st_name : forall X X', stg_name X = (X', None) -> ds_status X = NAME_STATE -> ds_status X' = COMMENT_STATE.
Proof using .
  intros X X' E Es. unfold stg_name, deflate_name_state in E. rewrite Es, Z.eqb_refl in E. cbn [negb] in E.
  destruct (gzh_name gzh) as [l|]; [cbv zeta in E; loop_cases E | injection E as <-; apply DeflateSetters.status_set_status].
Qed.

Lemma st_com : forall X X', stg_com X = (X', None) -> ds_status X = COMMENT_STATE -> ds_status X' = HCRC_STATE.
Proof using .
  intros X X' E Es. unfold stg_com, deflate_comment_state in E. rewrite Es, Z.eqb_refl in E. cbn [negb] in E.
  destruct (gzh_comment gzh) as [l|]; [cbv zeta in E; loop_cases E | injection E as <-; apply DeflateSetters.status_set_status].
Qed.

(* with a record, the gzip header ends at EXTRA_STATE *)
Lemma gzh_rec_ex : forall X, ds_gzhead X <> 0 -> exists s', deflate_gzip_header_g gzh X = (set_status s' EXTRA_STATE, None).
Proof using .
  intros X G0. unfold deflate_gzip_header_g. rewrite (proj2 (Z.eqb_neq _ _) G0). cbv zeta. eexists. reflexivity.
Qed.

Lemma st_gzr : forall X X', stg_gz X = (X', None) -> ds_gzhead X <> 0 -> ds_status X' = EXTRA_STATE.
Proof using .
  intros X X' E G0. destruct (gzh_rec_ex X G0) as (s' & Eg). unfold stg_gz in E. rewrite Eg in E.
  injection E as <-. apply DeflateSetters.status_set_status.
Qed.

(* past the header states: res_hcrc / res_com / res_name / res_gz are the block part *)
Lemma res_hcrc_blk : forall X, ds_status X <> HCRC_STATE -> res_hcrc X = res_blk X.
Proof using . intros X H. unfold res_hcrc. rewrite (xo_hcrc X H). reflexivity. Qed.
Lemma res_com_blk : forall X, ds_status X <> COMMENT_STATE -> ds_status X <> HCRC_STATE -> res_com X = res_blk X.
Proof using . intros X H1 H2. unfold res_com. rewrite (xo_comment X H1). exact (res_hcrc_blk X H2). Qed.
Lemma res_name_blk : forall X, ds_status X <> NAME_STATE -> ds_status X <> COMMENT_STATE -> ds_status X <> HCRC_STATE ->
  res_name X = res_blk X.
Proof using . intros X H1 H2 H3. unfold res_name. rewrite (xo_name X H1). exact (res_com_blk X H2 H3). Qed.
Lemma res_gz_blk : forall X, ds_status X <> GZIP_STATE -> ds_status X <> EXTRA_STATE -> ds_status X <> NAME_STATE ->
  ds_status X <> COMMENT_STATE -> ds_status X <> HCRC_STATE -> res_gz X = res_blk X.
Proof using .
  intros X H0 H1 H2 H3 H4. unfold res_gz. rewrite (proj2 (Z.eqb_neq _ _) H0). cbn [ret_k].
  unfold res_ex. rewrite (xo_extra X H1). exact (res_name_blk X H2 H3 H4).
Qed.

(** * deflate_core_g = the front, then res_at at its exit *)
Lemma core_g_front : forall s, deflate_core_g gzh s flush = ret_k (front_g s) res_init.
Proof using .
  intros s. unfold deflate_core_g, front_g.
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)); [reflexivity|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)); [reflexivity|].
  destruct (cs_avail_out (ds_strm s) =? 0); [reflexivity|].
  cbv zeta.
  lazymatch goal with |- (match ?e with (_, _) => _ end) = _ => destruct e as [s1 [rc|]] end; [reflexivity|].
  cbv iota.
  destruct ((ds_status s1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s1) =? 0)); reflexivity.
Qed.

Lemma res_init_exit : forall X, res_init X = res_at (nx_front X) X.
Proof using .
  intros X. unfold nx_front.
  destruct (Z.eqb_spec (ds_status X) INIT_STATE) as [E42|N42]; [reflexivity|].
  assert (R : res_init X = res_gz X).
  { unfold res_init. rewrite (proj2 (Z.eqb_neq _ _) N42). cbn [andb]. rewrite (proj2 (Z.eqb_neq _ _) N42). reflexivity. }
  rewrite R.
  destruct (Z.eqb_spec (ds_status X) FINISH_STATE) as [E6|N6]; [|reflexivity].
  cbn [res_at]. apply res_gz_blk; rewrite E6; unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, FINISH_STATE; lia.
Qed.

Theorem core_g_chain : forall s, deflate_core_g gzh s flush = ret_k (front_g s) (fun X => res_at (nx_front X) X).
Proof using .
  intros s. rewrite core_g_front. destruct (front_g s) as [X [rc|]]; [reflexivity|]. cbn [ret_k]. apply res_init_exit.
Qed.

(* the front leaves status 666 only with no input *)
Lemma front_g_fin : forall s X, front_g s = (X, None) -> ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0.
Proof using .
  intros s X. unfold front_g.
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)); [discriminate|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)); [discriminate|].
  destruct (cs_avail_out (ds_strm s) =? 0); [discriminate|].
  cbv zeta.
  lazymatch goal with |- (match ?e with (_, _) => _ end) = _ -> _ => destruct e as [s1 [rc|]] end; [discriminate|].
  cbv iota.
  destruct (Z.eqb_spec (ds_status s1) FINISH_STATE) as [E|E]; cbn [andb];
    [destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A|A]; cbn [negb]; [|discriminate]|];
    intros H; injection H as <-; [intros _; exact A | intros F; exfalso; exact (E F)].
Qed.

(** * Each stage case: res_at at the entry = the stage, then res_at at the next entry *)
Lemma init0_res : forall X, ds_status X = INIT_STATE -> ds_wrap X = 0 ->
  res_at D_INIT X = ret_k (stg_init0 X) (res_at D_BLK).
Proof using .
  intros X E42 W0. cbn [res_at]. unfold res_init, stg_init0. rewrite E42, W0. cbn [Z.eqb Pos.eqb andb ret_k].
  replace (ds_status (set_status X BUSY_STATE) =? INIT_STATE) with false by reflexivity. cbn [ret_k].
  apply res_gz_blk; cbv; discriminate.
Qed.

Lemma init1_res : forall X, ds_status X = INIT_STATE -> ds_wrap X <> 0 ->
  res_at D_INIT X = ret_k (stg_init1 X) (res_at D_GZ).
Proof using .
  intros X E42 W0. cbn [res_at]. unfold res_init, stg_init1.
  rewrite (proj2 (Z.eqb_neq _ _) W0), andb_false_r. rewrite E42. reflexivity.
Qed.

Lemma gz0_res : forall X, ds_status X <> GZIP_STATE -> res_at D_GZ X = ret_k (stg_id X) (res_at D_EX).
Proof using . intros X H. cbn [res_at]. unfold res_gz. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Lemma gz_res : forall X, ds_status X = GZIP_STATE -> res_at D_GZ X = ret_k (stg_gz X) (res_at D_EX).
Proof using . intros X H. cbn [res_at]. unfold res_gz, stg_gz. rewrite H, Z.eqb_refl. reflexivity. Qed.

(* the record path goes on in EXTRA's body (D_EXB), where res_at is res_ex too *)
Lemma gzr_res : forall X, ds_status X = GZIP_STATE -> res_at D_GZ X = ret_k (stg_gz X) (res_at D_EXB).
Proof using . intros X H. cbn [res_at]. unfold res_gz, stg_gz. rewrite H, Z.eqb_refl. reflexivity. Qed.

Lemma ex0_res : forall X, ds_status X <> EXTRA_STATE -> res_at D_EX X = ret_k (stg_id X) (res_at D_HT).
Proof using . intros X H. cbn [res_at]. unfold res_ex. rewrite (xo_extra X H). reflexivity. Qed.

(* D_EX at status 69: the test, into the body *)
Lemma ext_res : forall X, res_at D_EX X = ret_k (stg_id X) (res_at D_EXB).
Proof using . reflexivity. Qed.

Lemma exb_res : forall X, res_at D_EXB X = ret_k (stg_ex X) (res_at D_NAME).
Proof using . reflexivity. Qed.

Lemma ht_res : forall X, res_at D_HT X = ret_k (stg_id X) (fun X' => res_at (nx_ht X') X').
Proof using .
  intros X. cbn [res_at ret_k stg_id]. unfold nx_ht.
  destruct (Z.eqb_spec (ds_status X) HCRC_STATE) as [E|N1].
  - cbn [res_at]. unfold res_name. rewrite xo_name by (rewrite E; cbv; discriminate). cbn [ret_k].
    unfold res_com. rewrite xo_comment by (rewrite E; cbv; discriminate). reflexivity.
  - destruct (Z.eqb_spec (ds_status X) COMMENT_STATE) as [E|N2].
    + cbn [res_at]. unfold res_name. rewrite xo_name by (rewrite E; cbv; discriminate). reflexivity.
    + destruct (Z.eqb_spec (ds_status X) NAME_STATE) as [E|N3]; [reflexivity|].
      cbn [res_at]. exact (res_name_blk X N3 N2 N1).
Qed.

Lemma name_res : forall X, res_at D_NAME X = ret_k (stg_name X) (res_at D_COM).
Proof using . reflexivity. Qed.
Lemma com_res : forall X, res_at D_COM X = ret_k (stg_com X) (res_at D_HCRC).
Proof using . reflexivity. Qed.
Lemma hcrc_res : forall X, res_at D_HCRC X = ret_k (stg_hcrc X) (res_at D_BLK).
Proof using . reflexivity. Qed.
Lemma blk_res0 : forall X, res_at D_BLK X = ret_k (stg_blk X) (res_at D_TRL).
Proof using . reflexivity. Qed.
Lemma stg_blkA_res : forall X, ret_k (stg_blk X) res_trl = ret_k (stg_blkA X) res_trl.
Proof using .
  intros X. unfold stg_blkA, stg_blk.
  destruct (negb (RefDeflateHdr5.blocks_cond X flush) && (flush =? Z_NO_FLUSH)) eqn:E; [|reflexivity].
  apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E2.
  unfold RefDeflateHdr5.blocks_cond in E1. apply negb_true_iff in E1. unfold deflate_blocks. rewrite E1.
  cbn [ret_k]. unfold res_trl. rewrite E2. reflexivity.
Qed.
Lemma stg_blkA_none : forall X X', stg_blkA X = (X', None) -> deflate_blocks X flush = (X', None).
Proof using . intros X X' E. unfold stg_blkA in E. destruct (_ && _); [discriminate E | exact E]. Qed.
Lemma blk_res : forall X, res_at D_BLK X = ret_k (stg_blkA X) (res_at D_TRL).
Proof using . intros X. rewrite blk_res0. exact (stg_blkA_res X). Qed.
Lemma blkf_res : forall X, res_at D_BLKF X = ret_k (stg_blkA X) (res_at D_TRL).
Proof using . intros X. cbn [res_at]. exact (stg_blkA_res X). Qed.
Lemma trl_res : forall X, res_at D_TRL X = ret_k (stg_trl X) (res_at D_TRL).
Proof using . intros X. cbn [res_at]. unfold stg_trl. destruct (res_trl X) as [s rc]. reflexivity. Qed.

End Chain.
