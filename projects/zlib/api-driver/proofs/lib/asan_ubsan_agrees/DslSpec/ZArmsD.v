(* [comment removed for export]










 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Trees DeflateLz Deflate
     DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.
Import -(notations) ZIface DeflateState Trees DeflateLz Deflate DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc
     DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZHooksD DslZlibD.   (* LAST: their names win *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

(* ===================================================================== *)
(** ** VARIANT (            ,           ): driver patch 14's two helpers (dsl.c, appended after line 1885)
    [dslp_deflate_bad strm flush]: deflate(strm, flush), with the stream's avail_in / avail_out, would reach the
    compressor while the window is in a state only a finished stream makes safe (deflate.c's own early returns
    first); [dslp_params_flush strm level strategy]: deflateParams would run its own flush.  Pure functions of the
    state, the header record its [gzhead] names (as DeflateGz's [gzh]) and the call's counts. *)
(* ===================================================================== *)
(** deflate.c's RANK is Deflate.RANK; [dslp_bit_bytes]: the bytes bi_flush moves out of the bit buffer *)
Definition dslp_bit_bytes (bits : Z) : Z := if 16 <=? bits then 2 else if 8 <=? bits then 1 else 0.

(** the window states of kinds D / E / F *)
Definition dslp_window_bad (s : deflate_state) : bool :=
  if ds_level s =? 0 then ds_block_start s <? 0
  else (ds_high_water s <? ds_strstart s + ds_lookahead s)
       || ((4 <=? ds_level s) && negb (ds_strategy s =? Z_HUFFMAN_ONLY) && negb (ds_strategy s =? Z_RLE)
           && negb (ds_match_available s =? 0) && (ds_strstart s =? 0)).

(** the gzip header bytes deflate() still has to write from status [st] (unsigned long arithmetic) *)
Definition dslp_gz_left (gzh : gz_header) (s : deflate_state) (st : Z) : Z :=
  let n := if st =? GZIP_STATE then (if ds_gzhead s =? 0 then 10 else 10 + (if is_some (gzh_extra gzh) then 2 else 0)) else 0 in
  if ds_gzhead s =? 0 then n
  else
    let n := if ((st =? GZIP_STATE) || (st =? EXTRA_STATE)) && is_some (gzh_extra gzh)
             then wrap64 (n + wrap64 (Z.land (gzh_extra_len gzh) 65535 - (if st =? EXTRA_STATE then ds_gzindex s else 0)))
             else n in
    let n := if negb (st =? COMMENT_STATE) && negb (st =? HCRC_STATE) && is_some (gzh_name gzh)
             then wrap64 (n + Z.of_nat (zstrlen (skipn (Z.to_nat (if st =? NAME_STATE then ds_gzindex s else 0)) (gz_str (gzh_name gzh)))) + 1)
             else n in
    let n := if negb (st =? HCRC_STATE) && is_some (gzh_comment gzh)
             then wrap64 (n + Z.of_nat (zstrlen (skipn (Z.to_nat (if st =? COMMENT_STATE then ds_gzindex s else 0)) (gz_str (gzh_comment gzh)))) + 1)
             else n in
    if negb (gzh_hcrc gzh =? 0) then wrap64 (n + 2) else n.

Definition dslp_deflate_bad (gzh : gz_header) (s : deflate_state) (avail_in avail_out flush : Z) : bool :=
  if negb (dslp_window_bad s) then false
  else if (flush <? 0) || (Z_BLOCK <? flush) || (avail_out =? 0) then false
  else if (ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH) then false
  else
    let pend := negb (ds_pending s =? 0) in
    let need0 := wrap64 (ds_pending s + dslp_bit_bytes (ds_bi_valid s)) in
    if pend && (avail_out <=? need0) then false
    else if negb pend && (avail_in =? 0) && (RANK flush <=? RANK (ds_last_flush s)) && negb (flush =? Z_FINISH) then false
    else if (ds_status s =? FINISH_STATE) && negb (avail_in =? 0) then false
    else
      let out := if pend then avail_out - need0 else avail_out in
      let bits := if pend then (if 16 <=? ds_bi_valid s then 0 else if 8 <=? ds_bi_valid s then ds_bi_valid s - 8 else ds_bi_valid s)
                  else ds_bi_valid s in
      let st := if (ds_status s =? INIT_STATE) && (ds_wrap s =? 0) then BUSY_STATE else ds_status s in
      let need := if st =? INIT_STATE then 2 + (if negb (ds_strstart s =? 0) then 4 else 0)
                  else if (st =? GZIP_STATE) || (st =? EXTRA_STATE) || (st =? NAME_STATE) || (st =? COMMENT_STATE) || (st =? HCRC_STATE)
                  then dslp_gz_left gzh s st
                  else if pend then need0 else 0 in
      let hdr := negb (st =? BUSY_STATE) && negb (st =? FINISH_STATE) in
      if hdr && (out <? wrap64 (need + dslp_bit_bytes bits)) then false
      else
        let st := if hdr then BUSY_STATE else st in
        negb (avail_in =? 0) || negb (ds_lookahead s =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (st =? FINISH_STATE)).

(** deflate.c's compressor class of a level: stored / fast / slow *)
Definition dslp_func_class (level : Z) : Z := if level =? 0 then 0 else if level <=? 3 then 1 else 2.

Definition dslp_params_flush (s : deflate_state) (level strategy : Z) : bool :=
  let nl := if level =? Z_DEFAULT_COMPRESSION then 6 else level in
  if (nl <? 0) || (9 <? nl) || (strategy <? 0) || (Z_FIXED <? strategy) || (ds_last_flush s =? (-2)) then false
  else negb (strategy =? ds_strategy s) || negb (dslp_func_class (ds_level s) =? dslp_func_class nl).

(** VARIANT (set 17, driver patch D2;                   ,          ; fit:             ): [dslp_params_d2 s level
    strategy]: deflateParams would skip its own flush (last_flush = -2) although the switch needs one (the strategy or the
    compressor class changes) while the window holds data (strstart <> block_start or lookahead <> 0), for the arguments
    deflateParams accepts (dsl.c's dslp_params_d2) *)
Definition dslp_params_d2 (s : deflate_state) (level strategy : Z) : bool :=
  let nl := if level =? Z_DEFAULT_COMPRESSION then 6 else level in
  if (nl <? 0) || (9 <? nl) || (strategy <? 0) || (Z_FIXED <? strategy) || negb (ds_last_flush s =? (-2)) then false
  else if (strategy =? ds_strategy s) && (dslp_func_class (ds_level s) =? dslp_func_class nl) then false
  else negb (ds_strstart s =? ds_block_start s) || negb (ds_lookahead s =? 0).

(** VARIANT (set 18, driver patch C1, the narrow check at deflateParams):
    [dslp_params_c1 s level strategy]: for the arguments deflateParams accepts, the call switches to level 0
    from a nonzero level while symbols are pending (sym_next <> 0) and the window is empty (strstart = block_start,
    lookahead = 0), read before deflateParams' own flush. Z_DEFAULT_COMPRESSION reads as 6, as in D2 (dsl.c's
    dslp_params_c1) *)
Definition dslp_params_c1 (s : deflate_state) (level strategy : Z) : bool :=
  let nl := if level =? Z_DEFAULT_COMPRESSION then 6 else level in
  if (nl <? 0) || (9 <? nl) || (strategy <? 0) || (Z_FIXED <? strategy) then false
  else (nl =? 0) && negb (ds_level s =? 0) && negb (ds_sym_next s =? 0)
       && (ds_strstart s =? ds_block_start s) && (ds_lookahead s =? 0).

(** what "C1 does not refuse" says at a valid switch to level 0 with an empty window: the source level is 0 or the
    sym buffer is empty *)
Lemma c1_false_sym : forall s level strategy,
  dslp_params_c1 s level strategy = false -> 0 <= strategy <= Z_FIXED ->
  (if level =? Z_DEFAULT_COMPRESSION then 6 else level) = 0 ->
  ds_strstart s = ds_block_start s -> ds_lookahead s = 0 ->
  ds_level s = 0 \/ ds_sym_next s = 0.
Proof.
  intros s level strategy C ST L0 SB LA. unfold dslp_params_c1 in C. rewrite L0 in C.
  unfold Z_FIXED in *.
  replace ((0 <? 0) || (9 <? 0) || (strategy <? 0) || (4 <? strategy))%bool with false in C
    by (symmetry; repeat rewrite Bool.orb_false_iff; repeat split; apply Z.ltb_ge; lia).
  rewrite (proj2 (Z.eqb_eq _ _) SB), (proj2 (Z.eqb_eq _ _) LA) in C. cbn [Z.eqb andb] in C.
  rewrite !Bool.andb_true_r in C.
  destruct (Z.eqb_spec (ds_level s) 0) as [E|E]; [left; exact E|].
  destruct (Z.eqb_spec (ds_sym_next s) 0) as [E'|E']; [right; exact E'|]. discriminate C.
Qed.

Section ArmsD.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation dsl_zalloc := (DslPrimD.dsl_zalloc dmalloc).
  #[local] Abbreviation dsl_dup := (DslPrimD.dsl_dup dmalloc).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation report := (zreport (ptr:=ptr) get_so set_so).
  #[local] Abbreviation zliftD := (ZHooksD.zliftD (T:=zt) (H:=zobj) dmalloc dfree).
  Let iv := ivar_16.

  (* ----------------------------------------------------------------------- *)
  (** ** The two destructors (dsl_kill's arms): deflateEnd / inflateEnd under the logging hooks (frees only, no tick) *)
  (* ----------------------------------------------------------------------- *)
  Definition zkillD_def (z : zstrm) (ds : deflate_state) : ZMD unit :=
    _ <- zliftD req_fa G0 (fun hk => deflateEnd_m hk ds (mkZCall [] 0 z)) ;; ret tt.
  Definition zkillD_inf (z : zstrm) (st : inflate_state) : ZMD unit :=
    _ <- zliftD req_fa G0 (fun hk => inflateEnd_m hk st (mkZCall [] 0 z)) ;; ret tt.
  #[local] Abbreviation KILLD := (z_killD zkillD_def zkillD_inf).

  (* ----------------------------------------------------------------------- *)
  (** ** mz's shared arm helpers (DslZlib 348-517), same names + D                *)
  (* ----------------------------------------------------------------------- *)
  Definition rc_okZ (rc : Z) : Z := if rc =? Z_OK then DSL_OK else DSL_LIBERR.

  (** [stage_bytes(V, dst, cap, kind)] *)
  Definition stageD (cap : N) (kind : Z) : ZMD (list Z) :=
    pick <- dsl_choice 3 ;;
    r <- (if ((pick =? 0)%N && negb (kind =? 0))%bool then
            g <- dsl_hget Lz kind ;;
            match g with
            | Some (_, e) =>
                match h_p e with
                | Some o => let hn := h_n e in
                            let hn := if Z.of_N cap <? hn then Z.of_N cap else hn in
                            ret (Some (zfirstn hn (zobj_bytes o)))
                | None => ret None
                end
            | None => ret None
            end
          else ret None) ;;
    match r with
    | Some bs => ret bs
    | None =>
        if (pick =? 1)%N then dsl_take Lz cap
        else (n <- dsl_bounded Lz cap ;;
              if (n =? 0)%N then ret [] else dsl_fill n)
    end.

  (** [keep(V, kind, p, n)] *)
  Definition keepD (kind : Z) (p : list Z) : ZMD unit :=
    match p with
    | [] => ret tt
    | _ =>
        let p' := ltakeN KEEP_MAX p in
        q <- dsl_dup Lz p' 0 ;;
        match q with
        | Some bs => _ <- dsl_hput Lz KILLD kind (Some (obj_of_kind kind bs)) (Z.of_N (lengthN bs)) ;; ret tt
        | None => ret tt
        end
    end.

  (* ----------------------------------------------------------------------- *)
  (** ** OP_CHECKSUM 26 (DslZlib.op_checksum): NULL check (sc_in); stage(SC_IN, K_RAW); bounded(n); 14 pure checksum calls; 3 lines *)
  (* ----------------------------------------------------------------------- *)
  Definition opD_checksum : ZMD Z :=
    t <- tget ;;
    if negb (zt_in_ok t) then ret DSL_SKIP
    else
      inb <- stageD SC_IN K_RAW ;;
      let n := lengthN inb in
      ct <- dsl_bounded Lz n ;;
      let cut := Z.of_N ct in
      let nz := Z.of_N n in
      let p1 := zfirstn cut inb in
      let p2 := zskipn cut inb in
      let a := adler32_m (adler32_m 0 None) (Some inb) in
      let az := adler32_m (adler32_m 0 None) (Some inb) in
      let c := crc32_m (crc32_m 0 None) (Some inb) in
      let cz := crc32_m (crc32_m 0 None) (Some inb) in
      let a1 := adler32_m (adler32_m 0 None) (Some p1) in
      let a2 := adler32_m (adler32_m 0 None) (Some p2) in
      let c1 := crc32_m (crc32_m 0 None) (Some p1) in
      let c2 := crc32_m (crc32_m 0 None) (Some p2) in
      let ac := adler32_combine_m a1 a2 (nz - cut) in
      let cc := crc32_combine_m c1 c2 (nz - cut) in
      let gen := crc32_combine_gen_m (nz - cut) in
      let cg := crc32_combine_op_m c1 c2 gen in
      let agree := ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool in
      note (s"checksum n=" ++ udecZ nz ++ s" cut=" ++ udecZ cut ++ s" adler=" ++ hex8 a ++ s" crc=" ++ hex8 c
            ++ s" agree=" ++ sdecZ (if agree then 1 else 0) ++ nl) ;;;
      note (s"  adler_z=" ++ hex8 az ++ s" a1=" ++ hex8 a1 ++ s" a2=" ++ hex8 a2 ++ s" comb=" ++ hex8 ac ++ nl) ;;;
      note (s"  crc_z=" ++ hex8 cz ++ s" c1=" ++ hex8 c1 ++ s" c2=" ++ hex8 c2 ++ s" comb=" ++ hex8 cc
            ++ s" gen=" ++ hex8 gen ++ s" op=" ++ hex8 cg ++ nl) ;;;
      ret DSL_OK.

  (* ----------------------------------------------------------------------- *)
  (** ** OP_COMPRESS 1 (DslZlib.op_compress): compress2 / compress through zcalloc =            (ticks, no header)      *)
  (* ----------------------------------------------------------------------- *)
  Definition opD_compress : ZMD Z :=
    t <- tget ;;
    if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP
    else
      inb <- stageD SC_IN K_RAW ;;
      let in_n := zlength inb in
      let bound := compressBound_m in_n in
      let bound := if Z.of_N SC_OUT <? bound then Z.of_N SC_OUT else bound in
      f1 <- dsl_flag ;;
      dlen <- (if f1 then ret bound else (b <- dsl_bounded Lz SC_OUT ;; ret (Z.of_N b))) ;;
      lv <- dsl_choice 11 ;;
      f2 <- dsl_flag ;;
      let level := if f2 then -1 + Z.of_N lv else Z_DEFAULT_COMPRESSION in
      r <- zliftD req_zc G0 (fun hk => if f2 then compress2_m hk dlen inb (-1 + Z.of_N lv) else compress_m hk dlen inb) ;;
      let '(rc, out, dlen') := r in
      note (s"compress lvl=" ++ sdecZ level ++ s" in=" ++ udecZ in_n ++ nl) ;;;
      (if ((rc =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool then
         report (s"  out") rc out ;;; keepD K_ZBUF out
       else note (s"  rc=" ++ sdecZ rc ++ s" dlen=" ++ udecZ dlen' ++ nl)) ;;;
      ret (rc_okZ rc).

  (* ----------------------------------------------------------------------- *)
  (** ** OP_UNCOMPRESS 2 (DslZlib.op_uncompress): uncompress2 / uncompress through zcalloc                            *)
  (* ----------------------------------------------------------------------- *)
  Definition opD_uncompress : ZMD Z :=
    t <- tget ;;
    if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP
    else
      inb <- stageD SC_IN K_ZBUF ;;
      let in_n := zlength inb in
      dl <- dsl_bounded Lz SC_OUT ;;
      let dlen := Z.of_N dl in
      two <- dsl_flag ;;
      r <- zliftD req_zc G0 (fun hk => uncompress2_hm iv hk dlen inb in_n) ;;
      let '(rc, out, dlen', slen') := r in
      let used := if two then slen' else in_n in
      note (s"uncompress two=" ++ sdecZ (if two then 1 else 0) ++ s" in=" ++ udecZ in_n
            ++ s" used=" ++ udecZ used ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
      (if ((rc =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool then
         report (s"  out") rc out ;;; keepD K_RAW out
       else ret tt) ;;;
      ret (rc_okZ rc).
End ArmsD.

(* [comment removed for export] *)
Definition opD_checksumP : MD PState bptr zt zobj Z := opD_checksum ps_so set_so_ps.
Definition opD_compressP : MD PState bptr zt zobj Z := opD_compress raw_malloc raw_free ps_so set_so_ps.
Definition opD_uncompressP : MD PState bptr zt zobj Z := opD_uncompress raw_malloc raw_free ps_so set_so_ps.
Definition zkillD_defP : zstrm -> deflate_state -> MD PState bptr zt zobj unit := zkillD_def raw_malloc raw_free.
Definition zkillD_infP : zstrm -> inflate_state -> MD PState bptr zt zobj unit := zkillD_inf raw_malloc raw_free.
