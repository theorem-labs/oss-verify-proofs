(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Trees DeflateLz Deflate
     DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.
Import -(notations) ZIface DeflateState Trees DeflateLz Deflate DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc
     DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.    
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

Section ArmsGen.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation dsl_zalloc := (DslPrimD.dsl_zalloc dmalloc).
  #[local] Abbreviation dsl_dup := (DslPrimD.dsl_dup dmalloc).
  #[local] Abbreviation dsl_buf := (DslPrimD.dsl_buf dmalloc).
  #[local] Abbreviation dsl_cstr := (DslPrimD.dsl_cstr dmalloc).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation report := (zreport (ptr:=ptr) get_so set_so).
  #[local] Abbreviation zliftD := (ZHooksD.zliftD (T:=zt) (H:=zobj) dmalloc dfree).
  #[local] Abbreviation KILLD := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).
   
  #[local] Abbreviation zliftZC := (ZHooksS.zliftZC dmalloc dfree).
  #[local] Abbreviation zget := (@tget St ptr zt zobj).
  #[local] Abbreviation zput := (@tput St ptr zt zobj).
  #[local] Abbreviation stage := (stageD (St:=St) (ptr:=ptr)).
  #[local] Abbreviation keep := (keepD dmalloc dfree).
  #[local] Abbreviation new_stream := (dsl_zalloc Lz SIZEOF_z_stream).
  #[local] Abbreviation refuse := (refuseD (ptr:=ptr) get_so set_so).    
  Let iv := ivar_16.
   
  Definition hstore (slot : N) (kind : Z) (p : zobj) (n : Z) : ZMD unit :=
    modify (fun d : dstate ptr zt zobj => sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some p; h_n := n |})).

   
  Definition hd_get (id : Z) : ZMD gz_header := t <- zget ;; ret (hd_lookup (zt_heads t) id).
  Definition hd_put (id : Z) (h : gz_header) : ZMD unit :=
    t <- zget ;; zput (zt_set_heads t (hd_update (zt_heads t) id h)).
  Definition hd_new (h : gz_header) : ZMD Z :=
    t <- zget ;; let '(id, t') := zt_new_head t h in zput t' ;;; ret id.
  Definition ib_put (id : Z) (b : ibufs) : ZMD unit :=
    t <- zget ;; zput (zt_set_ibufs t (ib_update (zt_ibufs t) id b)).
   
  Definition hd_put_sync (id : Z) (h : gz_header) : ZMD unit :=
    if id =? 0 then ret tt
    else hd_put id h ;;; t <- zget ;; zput (zt_set_ibufs t (ib_update (zt_ibufs t) id (ib_sync (ib_lookup (zt_ibufs t) id) h))).

  

  Definition report_ihdr (what : list Z) : ZMD unit :=
    t <- zget ;;
    if zt_ihdr t =? 0 then ret tt
    else
      let h := hd_lookup (zt_heads t) (zt_ihdr t) in
      let b := ib_lookup (zt_ibufs t) (zt_ihdr t) in
      note (s"  " ++ what ++ s" done=" ++ sdecZ (gzh_done h) ++ s" text=" ++ sdecZ (gzh_text h)
            ++ s" time=" ++ udecZ (gzh_time h) ++ s" xf=" ++ sdecZ (gzh_xflags h) ++ s" os=" ++ sdecZ (gzh_os h)
            ++ s" xlen=" ++ udecZ (gzh_extra_len h) ++ s" hcrc=" ++ sdecZ (gzh_hcrc h) ++ nl) ;;;
      (match ib_extra b with Some bs => report (s"  hdr_extra") 0 bs | None => ret tt end) ;;;
      (match ib_name b with Some bs => report (s"  hdr_name") 0 bs | None => ret tt end) ;;;
      (match ib_comm b with Some bs => report (s"  hdr_comm") 0 bs | None => ret tt end).

   
  Definition note_msg (z : zstrm) : ZMD unit :=
    if zs_msg z =? MSG_NULL then note (s"  msg none" ++ nl)
    else report (s"  msg") 0 (zmsg (zs_msg z)).

   
  Definition note_counters (z : zstrm) : ZMD unit :=
    note (s"  tin=" ++ udecZ (zs_total_in z) ++ s" tout=" ++ udecZ (zs_total_out z)
          ++ s" adler=" ++ hex8 (zs_adler z) ++ s" dtype=" ++ sdecZ (zs_data_type z) ++ nl).






   
  Definition defh := (N * Z * zstrm * deflate_state)%type.
  Definition infh := (N * Z * zstrm * inflate_state)%type.

  Definition wb_of (base : Z) (wrap : N) : Z :=
    if (wrap =? 0)%N then base else if (wrap =? 1)%N then - base else base + 16.

  

  Definition want_def : ZMD (option defh) :=
    g <- dsl_hget Lz K_DEF ;;
    match g with
    | Some (slot, e) =>
        match h_p e with
        | Some (ZO_def z ds) => ret (Some (slot, h_n e, z, ds))
        | _ => ret None    
        end
    | None =>
        ok <- new_stream ;;
        if negb ok then ret None
        else
          lv <- dsl_choice 11 ;;
          bs <- dsl_choice 8 ;;
          wrap <- dsl_choice 3 ;;
          let level := -1 + Z.of_N lv in
          let base := 8 + Z.of_N bs in
          let base := if ((base =? 8) && negb (wrap =? 0)%N)%bool then 9 else base in
          let wb := wb_of base wrap in
          mlc <- dsl_choice 9 ;;
          stc <- dsl_choice 5 ;;
          let ml := 1 + Z.of_N mlc in
          let st := Z.of_N stc in
          r <- zliftD req_fa G0 (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st) ;;
          let '(os, zr) := r in
          note (s"want_def lvl=" ++ sdecZ level ++ s" wb=" ++ sdecZ wb ++ s" ml=" ++ sdecZ ml
                ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ (zr_rc zr) ++ nl) ;;;
          match os with
          | Some ds =>
              if zr_rc zr =? Z_OK then
                let n := wb + WB_BIAS in
                slot <- dsl_hput Lz KILLD K_DEF (Some (ZO_def (zr_strm zr) ds)) n ;;
                ret (Some (slot, n, zr_strm zr, ds))
              else ret None
          | None => ret None
          end
    end.

  Definition iwb_of (base : Z) (mode : N) : Z :=
    if (mode =? 0)%N then base else if (mode =? 1)%N then - base
    else if (mode =? 2)%N then base + 16 else if (mode =? 3)%N then base + 32 else 0.

  

  Definition want_inf : ZMD (option infh) :=
    g <- dsl_hget Lz K_INF ;;
    match g with
    | Some (slot, e) =>
        match h_p e with
        | Some (ZO_inf z st) => ret (Some (slot, h_n e, z, st))
        | _ => ret None
        end
    | None =>
        ok <- new_stream ;;
        if negb ok then ret None
        else
          bs <- dsl_choice 8 ;;
          md <- dsl_choice 5 ;;
          let wb := iwb_of (8 + Z.of_N bs) md in
          r <- zliftD req_fa G0 (fun hk => inflateInit2_m iv hk (mkZCall [] 0 zstrm0) wb) ;;
          let '(os, zr) := r in
          note (s"want_inf wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ (zr_rc zr) ++ nl) ;;;
          match os with
          | Some st =>
              if zr_rc zr =? Z_OK then
                let n := wb + WB_BIAS in
                slot <- dsl_hput Lz KILLD K_INF (Some (ZO_inf (zr_strm zr) st)) n ;;
                ret (Some (slot, n, zr_strm zr, st))
              else ret None
          | None => ret None
          end
    end.




 
 
 

   
  Definition op_info : ZMD Z :=
    ec <- dsl_choice 12 ;;
    let ecode := -8 + Z.of_N ec in
    sl <- dsl_u32 ;;
    let slen := Z.land sl 1048575 in
    note (s"info flags=" ++ hex8 zlibCompileFlags_m ++ s" cbound=" ++ udecZ (compressBound_m slen)
          ++ s" crctab=" ++ hex16 crctab_digest ++ nl) ;;;
    report (s"  version") 0 zlibVersion_m ;;;
    report (s"  zerror") ecode (zError_m ecode) ;;;
    ret (DSL_OK).

   
  Definition op_compress : ZMD Z :=
    t <- zget ;;
    if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP
    else
      inb <- stage SC_IN K_RAW ;;
      let in_n := zlength inb in
      let bound := compressBound_m in_n in
      let bound := if Z.of_N SC_OUT <? bound then Z.of_N SC_OUT else bound in
      f1 <- dsl_flag ;;
      dlen <- (if f1 then ret bound else (b <- dsl_bounded Lz SC_OUT ;; ret (Z.of_N b))) ;;
      lv <- dsl_choice 11 ;;
      f2 <- dsl_flag ;;
      let level := if f2 then -1 + Z.of_N lv else Z_DEFAULT_COMPRESSION in
      r <- zliftZC req_zc G0 (fun hk => if f2 then compress2_m hk dlen inb (-1 + Z.of_N lv) else compress_m hk dlen inb) ;;
      let '(rc, out, dlen') := r in
      note (s"compress lvl=" ++ sdecZ level ++ s" in=" ++ udecZ in_n ++ nl) ;;;
      (if ((rc =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool then
         report (s"  out") rc out ;;; keep K_ZBUF out
       else note (s"  rc=" ++ sdecZ rc ++ s" dlen=" ++ udecZ dlen' ++ nl)) ;;;
      ret (rc_okZ rc).

   
  Definition op_uncompress : ZMD Z :=
    t <- zget ;;
    if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP
    else
      inb <- stage SC_IN K_ZBUF ;;
      let in_n := zlength inb in
      dl <- dsl_bounded Lz SC_OUT ;;
      let dlen := Z.of_N dl in
      two <- dsl_flag ;;
      r <- zliftZC req_zc G0 (fun hk => uncompress2_hm iv hk dlen inb in_n) ;;
      let '(rc, out, dlen', slen') := r in
       
      let used := if two then slen' else in_n in
      note (s"uncompress two=" ++ sdecZ (if two then 1 else 0) ++ s" in=" ++ udecZ in_n
            ++ s" used=" ++ udecZ used ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
      (if ((rc =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool then
         report (s"  out") rc out ;;; keep K_RAW out
       else ret tt) ;;;
      ret (rc_okZ rc).

  

  Definition op_def_new : ZMD Z :=
    lv <- dsl_choice 12 ;; mlc <- dsl_choice 11 ;; stc <- dsl_choice 6 ;;
    bs <- dsl_choice 8 ;; wrap <- dsl_choice 3 ;;
    let level := -2 + Z.of_N lv in
    let ml := Z.of_N mlc in
    let st := Z.of_N stc in
    let wb0 := wb_of (8 + Z.of_N bs) wrap in
    plain <- dsl_flag ;;
    ok <- new_stream ;;
    if negb ok then ret DSL_SKIP
    else
      let wb := if plain then 15 else wb0 in
      r <- zliftD req_fa G0 (fun hk => if plain then deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY
                 else deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st) ;;
      let '(os, zr) := r in
      note (s"def_new lvl=" ++ sdecZ level ++ s" wb=" ++ sdecZ wb ++ s" ml=" ++ sdecZ ml ++ s" st=" ++ sdecZ st
            ++ s" plain=" ++ sdecZ (if plain then 1 else 0) ++ s" rc=" ++ sdecZ (zr_rc zr) ++ nl) ;;;
      match os with
      | Some ds =>
          if zr_rc zr =? Z_OK then
            _ <- dsl_hput Lz KILLD K_DEF (Some (ZO_def (zr_strm zr) ds)) (wb + WB_BIAS) ;; ret (DSL_OK)
          else (note_msg (zr_strm zr) ;;; ret (DSL_LIBERR))
      | None => note_msg (zr_strm zr) ;;; ret (DSL_LIBERR)
      end.

  

  Definition op_def_params : ZMD Z :=
    w <- want_def ;;
    lv <- dsl_choice 11 ;; stc <- dsl_choice 5 ;;
    let level := -1 + Z.of_N lv in
    let strategy := Z.of_N stc in
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        if negb (zt_out_ok t) then ret DSL_SKIP
        else
          let hn' := Z.lor hn DEF_USED in
          hstore slot K_DEF (ZO_def z ds) hn' ;;;
          oc <- dsl_bounded Lz SC_OUT ;;
          let out_cap := Z.of_N oc in
          if dslp_params_d2 ds level strategy then refuse else    
          gzh <- hd_get (ds_gzhead ds) ;;
          if dslp_params_flush ds level strategy && dslp_deflate_bad gzh ds 0 out_cap Z_BLOCK then refuse    
          else
          if dslp_params_c1 ds level strategy then refuse else    
          let '(ds', zr) := deflateParams_pm gzh ds (mkZCall [] out_cap z) level strategy in
          let rc := zr_rc zr in
          let '(_, pending, bits) := deflatePending14_m ds' in
          hstore slot K_DEF (ZO_def (zr_strm zr) ds') hn' ;;;
          note (s"def_params lvl=" ++ sdecZ level ++ s" st=" ++ sdecZ strategy ++ s" rc=" ++ sdecZ rc
                ++ s" pend=" ++ udecZ pending ++ s" bits=" ++ sdecZ bits ++ nl) ;;;
          (match zr_output zr with [] => ret tt | out => report (s"  out") rc out end) ;;;
          note_msg (zr_strm zr) ;;;
          ret (rc_okZ rc)
    end.
  

  Definition op_def_tune : ZMD Z :=
    w <- want_def ;;
    g <- dsl_bounded Lz TUNE_LEN_MAX ;; l <- dsl_bounded Lz TUNE_LEN_MAX ;; n <- dsl_bounded Lz TUNE_LEN_MAX ;;
    c <- dsl_choice TUNE_CHAIN_MAX ;;
    let good := Z.of_N g in let lazy := Z.of_N l in let nice := Z.of_N n in let chain := 1 + Z.of_N c in
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        let '(ds', rc) := deflateTune_m ds good lazy nice chain in
        hstore slot K_DEF (ZO_def z ds') hn ;;;
        note (s"def_tune g=" ++ sdecZ good ++ s" l=" ++ sdecZ lazy ++ s" n=" ++ sdecZ nice ++ s" c=" ++ sdecZ chain
              ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
        ret (rc_okZ rc)
    end.

   
  Definition op_def_setdict : ZMD Z :=
    w <- want_def ;;
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        if negb (zt_dict_ok t) then ret DSL_SKIP
        else
          d <- stage SC_DICT K_RAW ;;
          let '(ds', zr) := Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) d in
          hstore slot K_DEF (ZO_def (zr_strm zr) ds') hn ;;;
          note (s"def_setdict n=" ++ udecZ (zlength d) ++ s" rc=" ++ sdecZ (zr_rc zr)
                ++ s" adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ nl) ;;;
          ret (rc_okZ (zr_rc zr))
    end.

  

  Definition op_def_getdict : ZMD Z :=
    w <- want_def ;;
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        if negb (zt_dict_ok t) then ret DSL_SKIP
        else
          if dslp_win13 ds then refuse    
          else
          let '(rc, d) := deflateGetDictionary_m ds in
          note (s"def_getdict rc=" ++ sdecZ rc ++ s" n=" ++ udecZ (zlength d) ++ nl) ;;;
          (if ((rc =? Z_OK) && (zlength d <=? Z.of_N SC_DICT))%bool then report (s"  dict") rc d ;;; keep K_RAW d
           else ret tt) ;;;
          ret (rc_okZ rc)
    end.
  

  Definition op_def_header : ZMD Z :=
    w <- want_def ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        pre <- (if (negb (Z.land hn DEF_USED =? 0) && (15 <? WB_OF hn))%bool then
                  let '(dsr, zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
                  let rc := zr_rc zr in
                  let z' := zr_strm zr in
                  if rc =? Z_OK then
                    (let hn' := Z.land hn (Z.lnot DEF_USED) in
                     hstore slot K_DEF (ZO_def z' dsr) hn' ;;; ret (Some (dsr, z', hn', 1)))
                  else (hstore slot K_DEF (ZO_def z' dsr) hn ;;; ret None)
                else ret (Some (ds, z, hn, 0))) ;;
        match pre with
        | None => ret DSL_SKIP
        | Some (ds1, z1, hn1, rewound) =>
            ok <- dsl_zalloc Lz SIZEOF_gz_header ;;
            if negb ok then ret DSL_SKIP
            else
              text <- dsl_flag ;; time <- dsl_u32 ;; os <- dsl_choice 256 ;; xf <- dsl_choice 256 ;; hcrc <- dsl_flag ;;
              fe <- dsl_flag ;;
              ex <- (if fe then (lit <- dsl_take Lz 256 ;; dsl_dup Lz lit 0) else ret None) ;;
              fn <- dsl_flag ;;
              nm <- (if fn then dsl_cstr Lz 128 else ret None) ;;
              fc <- dsl_flag ;;
              cm <- (if fc then dsl_cstr Lz 128 else ret None) ;;
              let h := mkGZH (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os)
                             ex (match ex with Some l => zlength l | None => 0 end) 0
                             nm 0 cm 0 (if hcrc then 1 else 0) 0 in
              hid <- hd_new h ;;
              let '(ds2, rc) := deflateSetHeader_m ds1 hid in
              hstore slot K_DEF (ZO_def z1 ds2) hn1 ;;;
              note (s"def_header wb=" ++ sdecZ (WB_OF hn) ++ s" xlen=" ++ udecZ (gzh_extra_len h)
                    ++ s" name=" ++ sdecZ (match nm with Some _ => 1 | None => 0 end)
                    ++ s" comm=" ++ sdecZ (match cm with Some _ => 1 | None => 0 end)
                    ++ s" hcrc=" ++ sdecZ (gzh_hcrc h) ++ s" rw=" ++ sdecZ rewound ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
              ret (rc_okZ rc)
        end
    end.
  

  Definition op_def_prime : ZMD Z :=
    w <- want_def ;;
    b <- dsl_choice 18 ;; value <- dsl_u16 ;;
    let bits := Z.of_N b in
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        let '(_, pending0, _) := deflatePending14_m ds in
        let need_reset := (negb (Z.land hn DEF_USED =? 0) || negb (pending0 =? 0))%bool in
        let '(ds1, z1, hn1, rrc) :=
          (if need_reset then
             let '(dsr, zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
             (dsr, zr_strm zr, Z.land hn (Z.lnot DEF_USED), zr_rc zr)
           else (ds, z, hn, Z_OK)) in
        if negb (rrc =? Z_OK) then (hstore slot K_DEF (ZO_def z1 ds1) hn ;;; ret DSL_SKIP)
        else
          let '(ds2, rc) := Api14.deflatePrime14_m ds1 bits value in
          let '(_, pending, pbits) := deflatePending14_m ds2 in
          hstore slot K_DEF (ZO_def z1 ds2) hn1 ;;;
          note (s"def_prime bits=" ++ sdecZ bits ++ s" val=" ++ sdecZ value ++ s" rc=" ++ sdecZ rc
                ++ s" pend=" ++ udecZ pending ++ s" pbits=" ++ sdecZ pbits ++ nl) ;;;
          ret (rc_okZ rc)
    end.

   
  Definition def_flushes (i : N) : Z :=
    nthN i [Z_NO_FLUSH; Z_PARTIAL_FLUSH; Z_SYNC_FLUSH; Z_FULL_FLUSH; Z_FINISH; Z_BLOCK; Z_TREES] 0.

   
  Definition op_def_push : ZMD Z :=
    w <- want_def ;;
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP
        else
          inb <- stage SC_IN K_RAW ;;
          oc <- dsl_bounded Lz SC_OUT ;;
          fl <- dsl_choice 7 ;;
          let in_n := zlength inb in
          let out_cap := Z.of_N oc in
          let flush := def_flushes fl in
          gzh <- hd_get (ds_gzhead ds) ;;
          if dslp_deflate_bad gzh ds in_n out_cap flush then refuse    
          else
          let '(ds', zr) := deflate_gm gzh ds (mkZCall inb out_cap z) flush in
          let hn' := Z.lor hn DEF_USED in
          let produced := zr_output zr in
          let left := in_n - zr_consumed zr in
          let rc := zr_rc zr in
          hstore slot K_DEF (ZO_def (zr_strm zr) ds') hn' ;;;
          note (s"def_push wb=" ++ sdecZ (WB_OF hn) ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ in_n
                ++ s" cap=" ++ udecZ out_cap ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ nl) ;;;
          report (s"def_push") rc produced ;;;
          note_counters (zr_strm zr) ;;;
          note_msg (zr_strm zr) ;;;
          keep K_ZBUF produced ;;;
          ret ((if ((rc =? Z_OK) || (rc =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR))
    end.

   
  Definition op_def_query : ZMD Z :=
    w <- want_def ;;
    sl <- dsl_u32 ;;
    let slen := Z.land sl 1048575 in
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        let '(rc, pending, bits) := deflatePending14_m ds in
        gzh <- hd_get (ds_gzhead ds) ;;
        note (s"def_query wb=" ++ sdecZ (WB_OF hn) ++ s" len=" ++ udecZ slen ++ s" bound=" ++ udecZ (deflateBound_gm gzh ds slen)
              ++ s" cbound=" ++ udecZ (compressBound_m slen) ++ s" pend=" ++ udecZ pending ++ s" bits=" ++ sdecZ bits
              ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
        ret (rc_okZ rc)
    end.
  

  Definition op_def_copy : ZMD Z :=
    w <- want_def ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        ok <- new_stream ;;
        if negb ok then ret DSL_SKIP
        else
          r <- zliftD req_fa G0 (fun hk => Api14.deflateCopy14_m hk ds) ;;    
          let '(od, rc) := r in
          note (s"def_copy rc=" ++ sdecZ rc ++ nl) ;;;
          match od with
          | Some dd => if rc =? Z_OK
                       then (_ <- dsl_hput Lz KILLD K_DEF (Some (ZO_def z dd)) hn ;; ret (DSL_OK))
                       else ret (DSL_LIBERR)
          | None => ret (DSL_LIBERR)
          end
    end.

  

  Definition op_def_reset : ZMD Z :=
    w <- want_def ;;
    full <- dsl_flag ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        if negb full && negb (ds_lookahead ds =? 0) && negb (ds_lit_bufsize ds =? 0) then refuse    
        else
        let '(ds', zr) := (if full then Api14.deflateReset14_m ds (mkZCall [] 0 z) else Api14.deflateResetKeep14_m ds (mkZCall [] 0 z)) in
        let rc := zr_rc zr in
        let z' := zr_strm zr in
        let hn' := if rc =? Z_OK then Z.land hn (Z.lnot DEF_USED) else hn in
        hstore slot K_DEF (ZO_def z' ds') hn' ;;;
        note (s"def_reset full=" ++ sdecZ (if full then 1 else 0) ++ s" rc=" ++ sdecZ rc
              ++ s" adler=" ++ hex8 (zs_adler z') ++ nl) ;;;
        ret (rc_okZ rc)
    end.

  

  Definition op_inf_new : ZMD Z :=
    bs <- dsl_choice 8 ;; md <- dsl_choice 5 ;;
    let wb0 := iwb_of (8 + Z.of_N bs) md in
    plain <- dsl_flag ;;
    ok <- new_stream ;;
    if negb ok then ret DSL_SKIP
    else
      let wb := if plain then 15 else wb0 in
      r <- zliftD req_fa G0 (fun hk => inflateInit2_m iv hk (mkZCall [] 0 zstrm0) (if plain then DEF_WBITS else wb)) ;;
      let '(os, zr) := r in
      note (s"inf_new wb=" ++ sdecZ wb ++ s" plain=" ++ sdecZ (if plain then 1 else 0)
            ++ s" rc=" ++ sdecZ (zr_rc zr) ++ nl) ;;;
      match os with
      | Some st =>
          if zr_rc zr =? Z_OK then
            _ <- dsl_hput Lz KILLD K_INF (Some (ZO_inf (zr_strm zr) st)) (wb + WB_BIAS) ;; ret (DSL_OK)
          else (note_msg (zr_strm zr) ;;; ret (DSL_LIBERR))
      | None => note_msg (zr_strm zr) ;;; ret (DSL_LIBERR)
      end.

  

  Definition op_inf_reset : ZMD Z :=
    w <- want_inf ;;
    which <- dsl_choice 3 ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        let wb := WB_OF hn in
        r <- (if (which =? 0)%N then (x <- zliftD req_fa G0 (fun hk => InflateSync.inflateResetH_m hk st z) ;;
                                         let '(st', z', rc) := x in ret (st', z', rc, wb, hn))
              else if (which =? 1)%N then (let '(st', z', rc) := inflateResetKeep_m st z in ret (st', z', rc, wb, hn))
              else
                bs <- dsl_choice 8 ;; md <- dsl_choice 5 ;;
                let nwb := iwb_of (8 + Z.of_N bs) md in
                x <- zliftD req_fa G0 (fun hk => inflateReset2_m hk st z nwb) ;;
                let '(st', z', rc) := x in
                if rc =? Z_OK then ret (st', z', rc, nwb, nwb + WB_BIAS) else ret (st', z', rc, wb, hn)) ;;
        let '(st', z', rc, wb', hn') := r in
        hstore slot K_INF (ZO_inf z' st') hn' ;;;
        note (s"inf_reset which=" ++ udecN which ++ s" wb=" ++ sdecZ wb' ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
        ret (rc_okZ rc)
    end.

   
  Definition op_inf_setdict : ZMD Z :=
    w <- want_inf ;;
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        if negb (zt_dict_ok t) then ret DSL_SKIP
        else
          d <- stage SC_DICT K_RAW ;;
          r <- zliftD req_fa G0 (fun hk => inflateSetDictionary_m hk st (mkZCall [] 0 z) d) ;;
          let '(st', zr) := r in
          hstore slot K_INF (ZO_inf (zr_strm zr) st') hn ;;;
          note (s"inf_setdict n=" ++ udecZ (zlength d) ++ s" rc=" ++ sdecZ (zr_rc zr) ++ nl) ;;;
          note_msg (zr_strm zr) ;;;
          ret (rc_okZ (zr_rc zr))
    end.

   
  Definition op_inf_getdict : ZMD Z :=
    w <- want_inf ;;
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        if negb (zt_dict_ok t) then ret DSL_SKIP
        else
          let '(rc, d) := inflateGetDictionary_m st in
          note (s"inf_getdict rc=" ++ sdecZ rc ++ s" n=" ++ udecZ (zlength d) ++ nl) ;;;
          (if ((rc =? Z_OK) && (zlength d <=? Z.of_N SC_DICT))%bool then report (s"  dict") rc d ;;; keep K_RAW d
           else ret tt) ;;;
          ret (rc_okZ rc)
    end.

  

  Definition op_inf_header : ZMD Z :=
    w <- want_inf ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        ok <- dsl_zalloc Lz SIZEOF_gz_header ;;
        if negb ok then ret DSL_SKIP
        else
          em <- dsl_bounded Lz 256 ;; nm <- dsl_bounded Lz 128 ;; cm <- dsl_bounded Lz 128 ;;
          eok <- (if (em =? 0)%N then ret false else dsl_zalloc Lz em) ;;
          nok <- (if (nm =? 0)%N then ret false else dsl_zalloc Lz nm) ;;
          cok <- (if (cm =? 0)%N then ret false else dsl_zalloc Lz cm) ;;
          let emax := if eok then Z.of_N em else 0 in
          let nmax := if nok then Z.of_N nm else 0 in
          let cmax := if cok then Z.of_N cm else 0 in
          let h := mkGZH 0 0 0 0 (if eok then Some (repeatN em 0) else None) 0 emax
                         (if nok then Some (repeatN nm 0) else None) nmax
                         (if cok then Some (repeatN cm 0) else None) cmax 0 0 in
          hid <- hd_new h ;;
          ib_put hid {| ib_extra := gzh_extra h; ib_name := gzh_name h; ib_comm := gzh_comment h |} ;;;
          let '(st', rc, h') := inflateGetHeader_m st hid h in
          hd_put hid h' ;;;
          hstore slot K_INF (ZO_inf z st') hn ;;;
          note (s"inf_header wb=" ++ sdecZ (WB_OF hn) ++ s" emax=" ++ udecZ emax ++ s" nmax=" ++ udecZ nmax
                ++ s" cmax=" ++ udecZ cmax ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
          if rc =? Z_OK then (t <- zget ;; zput (zt_set_ihdr t hid) ;;; ret (DSL_OK))
          else ret (DSL_LIBERR)
    end.

   
  Definition op_inf_prime : ZMD Z :=
    w <- want_inf ;;
    b <- dsl_choice 19 ;; value <- dsl_u16 ;;
    let bits := -1 + Z.of_N b in
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        let '(st', rc) := inflatePrime_m st bits value in
        hstore slot K_INF (ZO_inf z st') hn ;;;
        note (s"inf_prime bits=" ++ sdecZ bits ++ s" val=" ++ sdecZ value ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
        ret (rc_okZ rc)
    end.

  Definition inf_flushes (i : N) : Z := nthN i [Z_NO_FLUSH; Z_SYNC_FLUSH; Z_FINISH; Z_BLOCK; Z_TREES] 0.

  

  Definition op_inf_push : ZMD Z :=
    w <- want_inf ;;
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP
        else
          inb <- stage SC_IN K_ZBUF ;;
          oc <- dsl_bounded Lz SC_OUT ;;
          fl <- dsl_choice 5 ;;
          let in_n := zlength inb in
          let out_cap := Z.of_N oc in
          let flush := inf_flushes fl in
          hd <- hd_get (is_head st) ;;
          r <- zliftD req_fa G0 (fun hk => inflate_hm iv hk st (mkZCall inb out_cap z) flush hd) ;;
          let '((st', zr), hd') := r in
          hd_put_sync (is_head st) hd' ;;;
          let produced := zr_output zr in
          let left := in_n - zr_consumed zr in
          let rc := zr_rc zr in
          hstore slot K_INF (ZO_inf (zr_strm zr) st') hn ;;;
          note (s"inf_push wb=" ++ sdecZ (WB_OF hn) ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ in_n
                ++ s" cap=" ++ udecZ out_cap ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ nl) ;;;
          report (s"inf_push") rc produced ;;;
          note_counters (zr_strm zr) ;;;
          note_msg (zr_strm zr) ;;;
          report_ihdr (s"hdr") ;;;
          keep K_RAW produced ;;;
          ret ((if ((rc =? Z_OK) || (rc =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR))
    end.

  

  Definition op_inf_query : ZMD Z :=
    w <- want_inf ;;
    check <- dsl_flag ;; subvert <- dsl_flag ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        let mark := inflateMark_m st in
        let used := inflateCodesUsed_m st in
        let sync := inflateSyncPoint_m st in
        let '(st1, rcv) := Api14.inflateValidate14_m st (if check then 1 else 0) in
        let '(st2, rcu) := inflateUndermine_m st1 (if subvert then 1 else 0) in
        hstore slot K_INF (ZO_inf z st2) hn ;;;
        note (s"inf_query mark=" ++ sdecZ mark ++ s" codes=" ++ udecZ used ++ s" syncpt=" ++ sdecZ sync
              ++ s" val=" ++ sdecZ rcv ++ s"(" ++ sdecZ (if check then 1 else 0) ++ s") und=" ++ sdecZ rcu
              ++ s"(" ++ sdecZ (if subvert then 1 else 0) ++ s")" ++ nl) ;;;
        ret (rc_okZ rcv)
    end.

   
  Definition op_inf_sync : ZMD Z :=
    w <- want_inf ;;
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        if negb (zt_in_ok t) then ret DSL_SKIP
        else
          inb <- stage SC_IN K_ZBUF ;;
          let in_n := zlength inb in
           
          r <- zliftD req_fa G0 (fun hk => InflateSync.V14.inflateSync_m iv hk st (mkZCall inb 0 z)) ;;
          let '(st', zr) := r in
          let rc := zr_rc zr in
          hstore slot K_INF (ZO_inf (zr_strm zr) st') hn ;;;
          note (s"inf_sync in=" ++ udecZ in_n ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ (in_n - zr_consumed zr)
                ++ s" tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ s" syncpt=" ++ sdecZ (inflateSyncPoint_m st') ++ nl) ;;;
          note_msg (zr_strm zr) ;;;
          ret (rc_okZ rc)
    end.

  

  Definition op_inf_copy : ZMD Z :=
    w <- want_inf ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        ok <- new_stream ;;
        if negb ok then ret DSL_SKIP
        else
          r <- zliftD req_fa G0 (fun hk => Api14.inflateCopy14_m hk st) ;;
          let '(od, rc) := r in
          note (s"inf_copy rc=" ++ sdecZ rc ++ nl) ;;;
          match od with
          | Some dd => if rc =? Z_OK
                       then (_ <- dsl_hput Lz KILLD K_INF (Some (ZO_inf z dd)) hn ;; ret (DSL_OK))
                       else ret (DSL_LIBERR)
          | None => ret (DSL_LIBERR)
          end
    end.

  

  Definition ib_inst := (bool * list Z)%type.
  Definition ib_in (c : ib_inst) : ib_inst * list Z :=
    let '(served, bs) := c in
    if served then (c, []) else match bs with [] => (c, []) | _ => ((true, bs), bs) end.
  Record ib_outst := { ibo_calls : Z; ibo_total : Z; ibo_stopped : Z; ibo_h : Z }.
  Definition ib_out (c : ib_outst) (buf : list Z) : ib_outst * bool :=
    let h := fnv_fold (ibo_h c) buf in
    let total := ibo_total c + zlength buf in
    if IB_OUT_MAX <? total
    then ({| ibo_calls := ibo_calls c + 1; ibo_total := total; ibo_stopped := 1; ibo_h := h |}, true)
    else ({| ibo_calls := ibo_calls c + 1; ibo_total := total; ibo_stopped := ibo_stopped c; ibo_h := h |}, false).

  

  Definition op_inf_back : ZMD Z :=
    wbc <- dsl_choice 8 ;;
    prefeed <- dsl_flag ;;
    let wb := 8 + Z.of_N wbc in
    t <- zget ;;
    if negb (zt_in_ok t && zt_win_ok t) then ret DSL_SKIP
    else
      inb <- stage SC_IN K_ZBUF ;;
      let in_n := zlength inb in
      r <- zliftD req_fa G0 (fun hk => inflateBackInit_m hk zstrm0 wb false) ;;
      let '(os, z1, rc0) := r in
      match os with
      | None =>
          note (s"inf_back init wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc0 ++ nl) ;;; ret (DSL_LIBERR)
      | Some st =>
          if negb (rc0 =? Z_OK) then (note (s"inf_back init wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc0 ++ nl) ;;; ret (DSL_LIBERR))
          else
            t1 <- zget ;;
            let outs0 := {| ibo_calls := 0; ibo_total := 0; ibo_stopped := 0; ibo_h := fnv_basis |} in
            let res := (if prefeed
                        then inflateBack_m ib_in ib_out st (zt_win t1) false inb (true, inb) outs0 in_n
                        else inflateBack_m ib_in ib_out st (zt_win t1) true [] (false, inb) outs0 in_n) in
            zput (zt_set_win t1 (ibr_win res)) ;;;
            e <- zliftD req_fa G0 (fun hk => inflateBackEnd_m hk (ibr_s res) z1) ;;
            let '(_, rce) := e in
            let c := ibr_outs res in
            note (s"inf_back wb=" ++ sdecZ wb ++ s" in=" ++ udecZ in_n ++ s" pre=" ++ sdecZ (if prefeed then 1 else 0)
                  ++ s" rc=" ++ sdecZ (ibr_rc res) ++ s" end=" ++ sdecZ rce ++ nl) ;;;
            note (s"  outn=" ++ udecZ (ibo_total c) ++ s" calls=" ++ udecZ (ibo_calls c) ++ s" stopped=" ++ sdecZ (ibo_stopped c)
                  ++ s" h=" ++ hex16 (ibo_h c) ++ nl) ;;;
            ret ((if ibr_rc res =? Z_STREAM_END then DSL_OK else DSL_LIBERR))
      end.

   
  Definition op_end : ZMD Z :=
    which <- dsl_flag ;;
    dropped <- dsl_hdrop Lz KILLD (if which then K_DEF else K_INF) ;;
    note (s"end kind=" ++ (if which then s"def" else s"inf") ++ s" dropped=" ++ sdecZ (if dropped then 1 else 0) ++ nl) ;;;
    ret ((if dropped then DSL_OK else DSL_SKIP)).

  

  Definition op_checksum : ZMD Z :=
    t <- zget ;;
    if negb (zt_in_ok t) then ret DSL_SKIP
    else
      inb <- stage SC_IN K_RAW ;;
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
      ret (DSL_OK).

  

  Definition op_mutate : ZMD Z :=
    kf <- dsl_flag ;;
    mode <- dsl_choice 3 ;;
    let kind := if kf then K_ZBUF else K_RAW in
    g <- dsl_hget Lz kind ;;
    match (match g with Some (_, e) => match h_p e with Some o => Some (zobj_bytes o, h_n e) | None => None end
                 | None => None end) with
    | None => ret DSL_SKIP
    | Some (src, sn) =>
        if sn =? 0 then ret DSL_SKIP
        else
          o16 <- dsl_u16 ;; l16 <- dsl_u16 ;; mk <- dsl_choice 255 ;;
          let off := o16 mod sn in
          let len := 1 + l16 mod sn in
          let mask := 1 + Z.of_N mk in
          let newn := if (mode =? 1)%N then (if off =? 0 then 1 else off) else sn in
          c <- dsl_dup Lz (zfirstn newn src) 0 ;;
          match c with
          | None => ret DSL_SKIP
          | Some copy =>
              r <- (if (mode =? 0)%N then
                      ret (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask), 0)
                    else if (mode =? 2)%N then
                      (let len' := if newn - off <? len then newn - off else len in
                       fb <- dsl_fill (Z.to_N len') ;;
                       ret (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + len')) copy, len'))
                    else ret (copy, len)) ;;
              let '(copy', lenr) := r in
              note (s"mutate kind=" ++ (if kf then s"zbuf" else s"raw") ++ s" mode=" ++ udecN mode
                    ++ s" src=" ++ udecZ sn ++ s" off=" ++ udecZ off ++ s" len=" ++ udecZ (if (mode =? 2)%N then lenr else 0)
                    ++ s" mask=" ++ hex2 mask ++ nl) ;;;
              report (s"  out") 0 copy' ;;;
              _ <- dsl_hput Lz KILLD kind (Some (obj_of_kind kind copy')) newn ;;
              ret (DSL_OK)
          end
    end.

 
 
 
 
 

  

  Definition op_info_r2 : ZMD Z :=
    sl <- dsl_u32 ;;
    let slen := Z.land sl 1048575 in
    note (s"info flags=" ++ hex8 zlibCompileFlags_m ++ s" cbound=" ++ udecZ (compressBound_m slen) ++ nl) ;;;
    report (s"  version") 0 zlibVersion_m ;;;
    ret (DSL_OK).

  

  Definition op_def_params_r2 : ZMD Z :=
    w <- want_def ;;
    lv <- dsl_choice 11 ;; stc <- dsl_choice 5 ;;
    let level := -1 + Z.of_N lv in
    let strategy := Z.of_N stc in
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        if negb (zt_out_ok t) then ret DSL_SKIP
        else
          let hn' := Z.lor hn DEF_USED in
          hstore slot K_DEF (ZO_def z ds) hn' ;;;
          oc <- dsl_bounded Lz SC_OUT ;;
          let out_cap := Z.of_N oc in
          gzh <- hd_get (ds_gzhead ds) ;;
          let '(ds', zr) := deflateParams_pm gzh ds (mkZCall [] out_cap z) level strategy in
          let rc := zr_rc zr in
          let '(_, pending, bits) := deflatePending14_m ds' in
          hstore slot K_DEF (ZO_def (zr_strm zr) ds') hn' ;;;
          note (s"def_params lvl=" ++ sdecZ level ++ s" st=" ++ sdecZ strategy ++ s" rc=" ++ sdecZ rc
                ++ s" pend=" ++ udecZ pending ++ s" bits=" ++ sdecZ bits ++ nl) ;;;
          (match zr_output zr with [] => ret tt | out => report (s"  out") rc out end) ;;;
          note_msg (zr_strm zr) ;;;
          ret (rc_okZ rc)
    end.

   
  Definition op_def_getdict_r2 : ZMD Z :=
    w <- want_def ;;
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        if negb (zt_dict_ok t) then ret DSL_SKIP
        else
          let '(rc, d) := deflateGetDictionary_m ds in
          note (s"def_getdict rc=" ++ sdecZ rc ++ s" n=" ++ udecZ (zlength d) ++ nl) ;;;
          (if ((rc =? Z_OK) && (zlength d <=? Z.of_N SC_DICT))%bool then report (s"  dict") rc d ;;; keep K_RAW d
           else ret tt) ;;;
          ret (rc_okZ rc)
    end.

   
  Definition op_def_push_r2 : ZMD Z :=
    w <- want_def ;;
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP
        else
          inb <- stage SC_IN K_RAW ;;
          oc <- dsl_bounded Lz SC_OUT ;;
          fl <- dsl_choice 7 ;;
          let in_n := zlength inb in
          let out_cap := Z.of_N oc in
          let flush := def_flushes fl in
          gzh <- hd_get (ds_gzhead ds) ;;
          let '(ds', zr) := deflate_gm gzh ds (mkZCall inb out_cap z) flush in
          let hn' := Z.lor hn DEF_USED in
          let produced := zr_output zr in
          let left := in_n - zr_consumed zr in
          let rc := zr_rc zr in
          hstore slot K_DEF (ZO_def (zr_strm zr) ds') hn' ;;;
          note (s"def_push wb=" ++ sdecZ (WB_OF hn) ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ in_n
                ++ s" cap=" ++ udecZ out_cap ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ nl) ;;;
          report (s"def_push") rc produced ;;;
          note_counters (zr_strm zr) ;;;
          note_msg (zr_strm zr) ;;;
          keep K_ZBUF produced ;;;
          ret ((if ((rc =? Z_OK) || (rc =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR))
    end.

  

  Definition op_def_reset_r2 : ZMD Z :=
    w <- want_def ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) =>
        let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
        let rc := zr_rc zr in
        let z' := zr_strm zr in
        let hn' := if rc =? Z_OK then Z.land hn (Z.lnot DEF_USED) else hn in
        hstore slot K_DEF (ZO_def z' ds') hn' ;;;
        note (s"def_reset rc=" ++ sdecZ rc ++ s" adler=" ++ hex8 (zs_adler z') ++ nl) ;;;
        ret (rc_okZ rc)
    end.

  

  Definition op_inf_reset_r2 : ZMD Z :=
    w <- want_inf ;;
    which <- dsl_choice 2 ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        let wb := WB_OF hn in
        r <- (if (which =? 0)%N then (x <- zliftD req_fa G0 (fun hk => InflateSync.inflateResetH_m hk st z) ;;
                                         let '(st', z', rc) := x in ret (st', z', rc, wb, hn))
              else
                bs <- dsl_choice 8 ;; md <- dsl_choice 5 ;;
                let nwb := iwb_of (8 + Z.of_N bs) md in
                x <- zliftD req_fa G0 (fun hk => inflateReset2_m hk st z nwb) ;;
                let '(st', z', rc) := x in
                if rc =? Z_OK then ret (st', z', rc, nwb, nwb + WB_BIAS) else ret (st', z', rc, wb, hn)) ;;
        let '(st', z', rc, wb', hn') := r in
        hstore slot K_INF (ZO_inf z' st') hn' ;;;
        note (s"inf_reset which=" ++ udecN which ++ s" wb=" ++ sdecZ wb' ++ s" rc=" ++ sdecZ rc ++ nl) ;;;
        ret (rc_okZ rc)
    end.

  

  Definition op_inf_query_r2 : ZMD Z :=
    w <- want_inf ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        let mark := inflateMark_m st in
        note (s"inf_query mark=" ++ sdecZ mark ++ nl) ;;;
        ret (if mark =? - 65536 then DSL_LIBERR else DSL_OK)
    end.

  

  Definition op_inf_sync_r2 : ZMD Z :=
    w <- want_inf ;;
    t <- zget ;;
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, st) =>
        if negb (zt_in_ok t) then ret DSL_SKIP
        else
          inb <- stage SC_IN K_ZBUF ;;
          let in_n := zlength inb in
           
          r <- zliftD req_fa G0 (fun hk => InflateSync.V14.inflateSync_m iv hk st (mkZCall inb 0 z)) ;;
          let '(st', zr) := r in
          let rc := zr_rc zr in
          hstore slot K_INF (ZO_inf (zr_strm zr) st') hn ;;;
          note (s"inf_sync in=" ++ udecZ in_n ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ (in_n - zr_consumed zr)
                ++ s" tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ nl) ;;;
          note_msg (zr_strm zr) ;;;
          ret (rc_okZ rc)
    end.

  

  Definition z_stepD_all (op : N) : ZMD Z :=
    match op with
    | 0%N => op_info_r2 | 1%N => op_compress | 2%N => op_uncompress | 3%N => op_def_new
    | 4%N => op_def_params_r2 | 5%N => op_def_tune | 6%N => op_def_setdict | 7%N => op_def_getdict_r2
    | 8%N => op_def_header | 9%N => op_def_prime | 10%N => op_def_push_r2 | 11%N => op_def_query
    | 12%N => op_def_copy | 13%N => op_def_reset_r2 | 14%N => op_inf_new | 15%N => op_inf_reset_r2
    | 16%N => op_inf_setdict | 17%N => op_inf_getdict | 18%N => op_inf_header | 19%N => op_inf_prime
    | 20%N => op_inf_push | 21%N => op_inf_query_r2 | 22%N => op_inf_sync_r2 | 23%N => op_inf_copy
    | 24%N => op_inf_back | 25%N => op_end | 26%N => op_checksum | _ => op_mutate
    end.

   
  Lemma op_checksum_hand : op_checksum = opD_checksum (ptr:=ptr) get_so set_so.  Proof. reflexivity. Qed.
  Lemma op_compress_hand : op_compress = opD_compress dmalloc dfree get_so set_so.  Proof. reflexivity. Qed.
  Lemma op_uncompress_hand : op_uncompress = opD_uncompress dmalloc dfree get_so set_so.  Proof. reflexivity. Qed.
  Lemma op_mutate_hand : op_mutate = op_mutateS dmalloc get_so set_so (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree).  Proof. reflexivity. Qed.
End ArmsGen.

 
Definition z_stepD_allP : N -> MD PState bptr zt zobj Z := z_stepD_all raw_malloc raw_free ps_so set_so_ps.
