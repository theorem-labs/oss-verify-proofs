(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState GzHeader DeflateGz Api14 DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition ZW_NO_FLUSH : Z := 0.
Definition ZW_FINISH : Z := 4.
Definition ZW_STREAM_END : Z := 1.
Definition ZW_ERRNO : Z := -1.
Definition ZW_STREAM_ERROR : Z := -2.
Definition ZW_DATA_ERROR : Z := -3.

Definition EAGAIN_W : Z := 11.

Definition WMAX : Z := 1073741824.
Definition UINT_MAX : Z := 4294967295.

Definition MSG_OOM : list Z :=
  [111; 117; 116; 32; 111; 102; 32; 109; 101; 109; 111; 114; 121].

Definition MSG_CORRUPT : list Z :=
  [105; 110; 116; 101; 114; 110; 97; 108; 32; 101; 114; 114; 111; 114; 58; 32; 100; 101; 102; 108; 97; 116; 101; 32;
   115; 116; 114; 101; 97; 109; 32; 99; 111; 114; 114; 117; 112; 116].

Definition MSG_INTLEN : list Z :=
  [114; 101; 113; 117; 101; 115; 116; 101; 100; 32; 108; 101; 110; 103; 116; 104; 32; 100; 111; 101; 115; 32; 110;
   111; 116; 32; 102; 105; 116; 32; 105; 110; 32; 105; 110; 116].

Definition zfirst (n : Z) (l : list Z) : list Z := firstn (Z.to_nat n) l.
Definition zskip (n : Z) (l : list Z) : list Z := skipn (Z.to_nat n) l.
Definition zlen (l : list Z) : Z := Z.of_nat (length l).

Definition splice (l : list Z) (off : Z) (src : list Z) : list Z := zfirst off l ++ src ++ zskip (off + zlen src) l.

Definition fresh_bytes (f : Z -> Z) (n : Z) : list Z := map (fun i => init_u8 f 0 (Z.of_nat i)) (seq 0 (Z.to_nat n)).
Definition buf_bytes (o : option (N * list Z)) : list Z := match o with Some (_, s) => s | None => [] end.
Definition buf_set (o : option (N * list Z)) (s : list Z) : option (N * list Z) :=
  match o with Some (b, _) => Some (b, s) | None => None end.
Definition ptr_add (p : gzptr) (k : Z) : gzptr := match p with GpBuf q => GpBuf (q + k) | GpAt a => GpAt (a + k) end.
Definition ptr_off (p : gzptr) : Z := match p with GpBuf q => q | GpAt _ => 0 end.

Definition in_src (g : gzst) (ext : list Z) : list Z :=
  match gz_next_in g with
  | GpBuf q => zfirst (gz_avail_in g) (zskip q (buf_bytes (gz_in g)))
  | GpAt _ => zfirst (gz_avail_in g) ext
  end.

Definition in_adv (g : gzst) (ext : list Z) (k : Z) : gzst * list Z :=
  (gz_set_avail_in (gz_avail_in g - k) (gz_set_next_in (ptr_add (gz_next_in g) k) g),
   match gz_next_in g with GpAt _ => zskip k ext | GpBuf _ => ext end).

Definition defl_step (g : gzst) (ext : list Z) (flush : Z) : gzst * list Z * Z * Z :=
  match gz_strm g with
  | GzDef z ds =>
      let '(ds', zr) := DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g ext) (gz_avail_out g) z) flush in
      let o := zr_output zr in
      let no := ptr_off (gz_next_out g) in
      let '(g1, ext1) := in_adv g ext (zr_consumed zr) in
      let g2 := gz_set_strm (GzDef (zr_strm zr) ds')
                  (gz_set_out (buf_set (gz_out g1) (splice (buf_bytes (gz_out g1)) no o))
                     (gz_set_next_out (GpBuf (no + zlen o)) (gz_set_avail_out (gz_avail_out g1 - zlen o) g1))) in
      (g2, ext1, zr_rc zr, zlen o)
  | _ => (g, ext, ZW_STREAM_ERROR, 0)
  end.

Definition reset_strm (g : gzst) : gzst :=
  match gz_strm g with
  | GzDef z ds =>
      let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in gz_set_strm (GzDef (zr_strm zr) ds') g
  | _ => g
  end.

Inductive cout := CoOk | CoWrite (ret : Z) | CoCorrupt.
Definition dfuel (g : gzst) : nat := Z.to_nat (2 * gz_avail_in g + 1048576).

Section GzWriteModel.
  Local Open Scope sm_scope.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  Variable gzerr_m : gzst -> Z -> option (list Z) -> SM G gzst.
  Variable strerror_m : Z -> list Z.

  Definition write0 (g : gzst) (bs : list Z) : SM G (Z * gzst) :=
    do _ <- ZHooksS.gh_set_errno hk 0 ;
    do r <- ZHooksS.gh_write hk (gz_fd g) bs ;
    sret (r, gz_set_again 0 g).

  Fixpoint wr_direct (fuel : nat) (g : gzst) (ext : list Z) : SM G (bool * gzst * list Z) :=
    match fuel with
    | O => sret (true, g, ext)
    | S f =>
        if gz_avail_in g =? 0 then sret (true, g, ext)
        else
          do rg <- write0 g (zfirst (Z.min (gz_avail_in g) WMAX) (in_src g ext)) ;
          let '(r, g) := rg in
          if r <? 0 then sret (false, g, ext)
          else let '(g, ext) := in_adv g ext r in wr_direct f g ext
    end.

  Fixpoint wr_out (fuel : nat) (g : gzst) : SM G (bool * gzst) :=
    match fuel with
    | O => sret (true, g)
    | S f =>
        let nx := gz_next g in
        let no := ptr_off (gz_next_out g) in
        if nx <? no then
          do rg <- write0 g (zfirst (Z.min (no - nx) WMAX) (zskip nx (buf_bytes (gz_out g)))) ;
          let '(r, g) := rg in
          if r <? 0 then sret (false, g) else wr_out f (gz_set_next (nx + r) g)
        else sret (true, g)
    end.

  Fixpoint dloop (fuel : nat) (g : gzst) (ext : list Z) (flush ret : Z) : SM G (cout * gzst * list Z) :=
    match fuel with
    | O => sret (CoOk, g, ext)
    | S f =>
        let need := (gz_avail_out g =? 0)
                    || (negb (flush =? ZW_NO_FLUSH) && (negb (flush =? ZW_FINISH) || (ret =? ZW_STREAM_END))) in
        do og <- (if need then wr_out (S (Z.to_nat (ptr_off (gz_next_out g) - gz_next g))) g else sret (true, g)) ;
        let '(ok, g) := og in
        if negb ok then sret (CoWrite ret, g, ext)
        else
          let g := if gz_avail_out g =? 0
                   then gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_size g) g)) else g in
          let '(g, ext, rc, made) := defl_step g ext flush in
          if rc =? ZW_STREAM_ERROR then sret (CoCorrupt, g, ext)
          else if made =? 0 then sret (CoOk, g, ext)
          else dloop f g ext flush rc
    end.

  Definition werr (g : gzst) : SM G gzst :=
    do e <- ZHooksS.gh_errno hk ;
    gzerr_m (if e =? EAGAIN_W then gz_set_again 1 g else g) ZW_ERRNO (Some (strerror_m e)).

  Definition gz_init_m (g : gzst) : SM G (Z * gzst) :=
    let nin := Z.land (2 * gz_want g) UINT_MAX in
    do ri <- ZHooksS.gh_malloc hk nin ;
    match ri with
    | None => do g1 <- gzerr_m g Z_MEM_ERROR (Some MSG_OOM) ; sret (-1, g1)
    | Some (bi, fi) =>
        let ib := (bi, fresh_bytes fi nin) in
        if negb (gz_direct g =? 0) then
          sret (0, gz_set_size (gz_want g) (gz_set_next_in (GpAt 0) (gz_set_in (Some ib) g)))
        else

          do ro <- ZHooksS.gh_malloc hk (Z.land (gz_want g) UINT_MAX) ;
          match ro with
          | None =>
              do _ <- ZHooksS.gh_free hk bi ;
              do g1 <- gzerr_m g Z_MEM_ERROR (Some MSG_OOM) ; sret (-1, g1)
          | Some (bo, fo) =>
              let ob := (bo, fresh_bytes fo (gz_want g)) in
              do rd <- Api14.deflateInit2_14_m (ZHooksS.gh_z hk) (mkZCall [] 0 zstrm0) (gz_level g) 8 31 8 (gz_strategy g) ;
              let '(od, zr) := rd in
              match od with
              | Some ds =>
                  if zr_rc zr =? Z_OK then
                    sret (0, gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_want g)
                               (gz_set_size (gz_want g) (gz_set_next_in (GpAt 0)
                                  (gz_set_strm (GzDef (zr_strm zr) ds) (gz_set_out (Some ob) (gz_set_in (Some ib) g))))))))
                  else
                    do _ <- ZHooksS.gh_free hk bo ; do _ <- ZHooksS.gh_free hk bi ;
                    do g1 <- gzerr_m g Z_MEM_ERROR (Some MSG_OOM) ; sret (-1, g1)
              | None =>
                  do _ <- ZHooksS.gh_free hk bo ; do _ <- ZHooksS.gh_free hk bi ;
                  do g1 <- gzerr_m g Z_MEM_ERROR (Some MSG_OOM) ; sret (-1, g1)
              end
          end
    end.

  Definition gz_comp_tail (g : gzst) (ext : list Z) (flush : Z) : SM G (Z * gzst * list Z) :=
    if negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? ZW_NO_FLUSH) then sret (0, g, ext)
    else
      let g := if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g) in
      do cg <- dloop (dfuel g) g ext flush Z_OK ;
      let '(co, g, ext) := cg in
      match co with
      | CoOk => sret (0, if flush =? ZW_FINISH then gz_set_reset 1 g else g, ext)
      | CoWrite ret =>
          do e <- ZHooksS.gh_errno hk ;
          let g := if e =? EAGAIN_W then gz_set_again 1 g else g in
          let g := if flush =? ZW_FINISH then (if ret =? ZW_STREAM_END then gz_set_reset 1 g else gz_set_finish 1 g)
                   else g in
          do g <- gzerr_m g ZW_ERRNO (Some (strerror_m e)) ;
          sret (-1, g, ext)
      | CoCorrupt => do g <- gzerr_m g ZW_STREAM_ERROR (Some MSG_CORRUPT) ; sret (-1, g, ext)
      end.

  Definition gz_comp_x (g : gzst) (ext : list Z) (flush : Z) : SM G (Z * gzst * list Z) :=
    do rg <- (if gz_size g =? 0 then gz_init_m g else sret (0, g)) ;
    let '(r0, g) := rg in
    if r0 =? -1 then sret (-1, g, ext)
    else if negb (gz_direct g =? 0) then
      do og <- wr_direct (S (Z.to_nat (gz_avail_in g))) g ext ;
      let '(ok, g, ext) := og in
      if ok then sret (0, g, ext) else (do g <- werr g ; sret (-1, g, ext))
    else if gz_finish g =? 0 then gz_comp_tail g ext flush
    else
      let g := gz_set_finish 0 g in
      if (gz_avail_in g =? 0) && (flush =? ZW_FINISH) then gz_comp_tail g ext flush
      else
        do rf <- gz_comp_tail (gz_set_avail_in 0 g) [] ZW_FINISH ;
        let '(r1, g1, _) := rf in
        let g := gz_set_avail_in (gz_avail_in g) g1 in
        if r1 =? -1 then sret (-1, g, ext) else gz_comp_tail g ext flush.

  Definition gz_comp_m (g : gzst) (flush : Z) : SM G (Z * gzst) :=
    do rg <- gz_comp_x g [] flush ; let '(r, g, _) := rg in sret (r, g).

  Fixpoint zero_loop (fuel : nat) (first : bool) (g : gzst) : SM G (Z * gzst) :=
    match fuel with
    | O => sret (0, g)
    | S f =>
        let n := if gz_skip g <? gz_size g then gz_skip g else gz_size g in
        let g := if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0 (repeat 0 (Z.to_nat n)))) g
                 else g in
        do rg <- gz_comp_m (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g)) ZW_NO_FLUSH ;
        let '(r, g) := rg in
        let k := n - gz_avail_in g in
        let g := gz_set_skip (gz_skip g - k) (gz_set_pos (SysState.s64 (gz_pos g + k)) g) in
        if r =? -1 then sret (-1, gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g))
        else if gz_skip g =? 0 then sret (0, g)
        else zero_loop f false g
    end.

  Definition gz_zero_m (g : gzst) : SM G (Z * gzst) :=
    do rg <- (if gz_size g =? 0 then gz_init_m g else sret (0, g)) ;
    let '(r0, g) := rg in
    if r0 =? -1 then sret (-1, g)
    else
      do rg <- (if gz_avail_in g =? 0 then sret (0, g) else gz_comp_m g ZW_NO_FLUSH) ;
      let '(r1, g) := rg in
      if r1 =? -1 then sret (-1, g) else zero_loop (S (Z.to_nat (gz_skip g))) true g.

  Fixpoint wbuf_loop (fuel : nat) (g : gzst) (src : list Z) (len put : Z) : SM G (Z * gzst) :=
    match fuel with
    | O => sret (put, g)
    | S f =>
        let g := if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g in
        let have := ptr_off (gz_next_in g) + gz_avail_in g in
        let copy := Z.min ((gz_size g - have) mod (UINT_MAX + 1)) len in
        let g := gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) have (zfirst copy src))) g in
        let g := gz_set_pos (SysState.s64 (gz_pos g + copy)) (gz_set_avail_in (gz_avail_in g + copy) g) in
        let src := zskip copy src in
        let len := len - copy in
        if len =? 0 then sret (put, g)
        else
          do rg <- gz_comp_m g ZW_NO_FLUSH ;
          let '(r, g) := rg in
          if r =? -1 then sret (if gz_again g =? 0 then 0 else put - len, g) else wbuf_loop f g src len put
    end.

  Fixpoint wdir_loop (fuel : nat) (g : gzst) (src : list Z) (len put : Z) : SM G (Z * gzst) :=
    match fuel with

    | O => sret (put, gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g))
    | S f =>
        let n := Z.min UINT_MAX len in
        do rg <- gz_comp_x (gz_set_avail_in n g) src ZW_NO_FLUSH ;
        let '(r, g, src) := rg in
        let k := n - gz_avail_in g in
        let g := gz_set_pos (SysState.s64 (gz_pos g + k)) g in
        let len := len - k in
        if r =? -1 then sret (if gz_again g =? 0 then 0 else put - len, gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g))
        else if len =? 0 then sret (put, gz_set_next_in (GpBuf 0) g)
        else wdir_loop f g src len put
    end.

  Definition gz_write_m (g : gzst) (a : Z) (src : list Z) (len : Z) : SM G (Z * gzst) :=
    if len =? 0 then sret (0, g)
    else
      do rg <- (if gz_size g =? 0 then gz_init_m g else sret (0, g)) ;
      let '(r0, g) := rg in
      if r0 =? -1 then sret (0, g)
      else
        do rg <- (if gz_skip g =? 0 then sret (0, g) else gz_zero_m g) ;
        let '(r1, g) := rg in
        if r1 =? -1 then sret (0, g)
        else if len <? gz_size g then wbuf_loop (S (S (Z.to_nat (2 * len)))) g src len len
        else
          do rg <- (if gz_avail_in g =? 0 then sret (0, g) else gz_comp_m g ZW_NO_FLUSH) ;
          let '(r2, g) := rg in
          if r2 =? -1 then sret (0, g)
          else wdir_loop (S (Z.to_nat len)) (gz_set_next_in (GpAt a) g) src len len.

  Definition gzwrite_m (g : gzst) (a : Z) (src : list Z) (len : Z) : SM G (Z * gzst) :=
    if negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0)) then sret (0, g)
    else
      do g <- gzerr_m g Z_OK None ;
      if 2147483648 <=? len then (do g <- gzerr_m g ZW_DATA_ERROR (Some MSG_INTLEN) ; sret (0, g))
      else gz_write_m g a src len.
End GzWriteModel.

Definition byte_list (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.
Definition gz_wok (g : gzst) : Prop :=
  gz_mode g = GZ_WRITE

  /\ 8 <= gz_want g /\ 2 * gz_want g <= 8388640
  /\ (gz_direct g = 0 \/ gz_direct g = 1)
  /\ 0 <= gz_skip g
  /\ (gz_again g = 0 \/ gz_again g = 1) /\ (gz_reset g = 0 \/ gz_reset g = 1) /\ (gz_finish g = 0 \/ gz_finish g = 1)

  /\ (gz_size g = 0 -> gz_in g = None /\ gz_out g = None /\ gz_strm g = GzNoStrm /\ gz_avail_in g = 0)
  /\ (gz_size g <> 0 ->
        gz_size g = gz_want g
        /\ (exists b bs, gz_in g = Some (b, bs) /\ zlen bs = 2 * gz_want g /\ byte_list bs)
        /\ ((gz_avail_in g = 0
             /\ (gz_next_in g = GpAt 0 \/ exists q, gz_next_in g = GpBuf q /\ 0 <= q <= 2 * gz_want g))

            \/ (exists q, gz_next_in g = GpBuf q /\ 0 <= q /\ 0 < gz_avail_in g /\ q + gz_avail_in g <= gz_size g))
        /\ (gz_direct g = 1 -> gz_out g = None /\ gz_strm g = GzNoStrm)
        /\ (gz_direct g = 0 ->
              exists b os z ds q,
                gz_out g = Some (b, os) /\ zlen os = gz_want g /\ byte_list os
                /\ gz_strm g = GzDef z ds
                /\ DeflateState.ds_gzhead ds = 0
                /\ DeflateState.ds_w_size ds = 32768 /\ DeflateState.ds_lit_bufsize ds = 16384
                /\ DeflateHdrpDef.HDRP GzHeader.gz_header_zero ds
                /\ gz_next_out g = GpBuf q /\ 0 <= gz_next g /\ gz_next g <= q /\ q <= gz_size g
                /\ gz_avail_out g = gz_size g - q)).

Definition gz_comp_in_bytes_stmt : Prop :=
  forall (G : Type) (hk : ZHooksS.gzhooks G) (gzerr : gzst -> Z -> option (list Z) -> SM G gzst) (strerr : Z -> list Z)
         (g : gzst) (flush : Z) (s : G) (r : Z) (g' : gzst) (s' : G),
    (forall g0 e msg s0 g1 s1, gzerr g0 e msg s0 = MRet (g1, s1) -> gz_in g1 = gz_in g0) ->
    gz_size g <> 0 ->
    gz_comp_m hk gzerr strerr g flush s = MRet ((r, g'), s') ->
    gz_in g' = gz_in g.

Definition gz_write_one_stmt : Prop :=
  forall (G : Type) (hk : ZHooksS.gzhooks G) (gzerr : gzst -> Z -> option (list Z) -> SM G gzst) (strerr : Z -> list Z)
         (g : gzst) (a b : Z) (s : G),
    gz_skip g = 0 -> 1 < gz_size g -> gz_u32 (gz_size g) ->
    let ni := if gz_avail_in g =? 0 then GpBuf 0 else gz_next_in g in
    let have := ptr_off ni + gz_avail_in g in
    0 <= have -> have < gz_size g ->
    gz_write_m hk gzerr strerr g a [b] 1 s =
      MRet ((1, gz_set_pos (SysState.s64 (gz_pos g + 1)) (gz_set_avail_in (gz_avail_in g + 1)
                  (gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) have [b])) (gz_set_next_in ni g)))), s).

Lemma gz_want_mask_id : forall g, gz_ranges g -> Z.land (gz_want g) UINT_MAX = gz_want g.
Proof.
  intros g R. destruct R as (_ & _ & _ & _ & _ & W & _). unfold gz_u32 in W.
  change UINT_MAX with (Z.ones 32). rewrite Z.land_ones by (compute; discriminate). apply Z.mod_small. exact W.
Qed.
