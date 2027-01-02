(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import ZBitsIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import Checksum.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import Inflate.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Inflate14 () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6InfCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate5InfSt00C47Corelib4Init5Logic3notI47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6q_modeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0AK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0BK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0CK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0DK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0EI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7InfStep00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate14:inf_HEAD14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_FLAGSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_TIMEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate6inf_OSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_EXLENC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_EXTRAC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_NAMEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate;inf_COMMENTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_HCRCC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_DICTIDC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_DICTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_TYPEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_TYPEDOC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_STOREDC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_COPY_C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_COPYC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate14;inf_TABLE14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate14=inf_LENLENS14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate14>inf_CODELENS14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate14:inf_LEN_14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate149inf_LEN14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_LENEXTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_DISTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate;inf_DISTEXTC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_MATCHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7inf_LITC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_CHECKC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate:inf_LENGTHC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_DONEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7inf_BADC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7inf_MEMC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_SYNCC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_HEADC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate9inf_TABLEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate;inf_LENLENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate<inf_CODELENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_LEN_C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate7inf_LENK47Corelib4Init5Logic2eq01C47Corelib4Init5Logic9False_indK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode02K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode04K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode05K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode06K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode07K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode08K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode09K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0:K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0;K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0<K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0=K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0>K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0?K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0@K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0FK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0GK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0HK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0IK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0JK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0KK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0LK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0MK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0NK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0OK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate4Mode0PC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9Inflate14:inf_step14C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Inflate8inf_step".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.
Local Open Scope bool_scope.

(** [case LEN] at 1.4: [inf_LEN]'s text with the fast-path guard [have >= 6 && left >= 258 && bits < 8]. *)
Definition inf_LEN14 (q : InfSt) : InfStep :=
  let st := q_st q in
  let tb := s_tab st in
  let b  := q_br q in
  let o  := q_ob q in
  if Z.leb 6 (br_have b) && Z.leb 258 (o_left o) && Z.ltb (br_bits b) 8 then
    let q0 := q_restore q in
    match if_model {| a_inbuf     := br_in b;
                      a_next_in   := br_next b;
                      a_avail_in  := br_have b;
                      a_buf       := o_buf o;
                      a_next_out  := o_put o;
                      a_avail_out := o_left o;
                      a_start     := q_out q;
                      a_wsize     := w_wsize (s_win st);
                      a_whave     := w_whave (s_win st);
                      a_wnext     := w_wnext (s_win st);
                      a_window    := w_win (s_win st);
                      a_lcode     := tbl_of st (t_lencode tb);
                      a_dcode     := tbl_of st (t_distcode tb);
                      a_lenbits   := t_lenbits tb;
                      a_distbits  := t_distbits tb;
                      a_sane      := t_sane tb;
                      a_hold      := s_hold (q_st q0);
                      a_bits      := s_bits (q_st q0) |} with
    | None => InfFuel
    | Some y =>
        let st1 := set_bits (set_hold (q_st q0) (y_hold y)) (y_bits y) in
        let q1  := qset_st q0 st1 in
        let q2  := qset_br q1 {| br_in := br_in b; br_have := y_avail_in y;
                                 br_next := y_in y;
                                 br_hold := br_hold b; br_bits := br_bits b |} in
        let q3  := qset_ob q2 {| o_buf := y_buf y; o_put := y_out y;
                                 o_left := y_avail_out y |} in
        let q4  := match y_exit y with
                   | ExLen    => q3
                   | ExType   => qmode q3 M_TYPE
                   | ExBad m  => qbad q3 m
                   end in
        let q5 := q_load q4 in
        InfCont (match q_mode q5 with
                 | M_TYPE => qset_st q5 (set_back (q_st q5) (-1))
                 | _ => q5
                 end)
    end
  else
    let q0 := qset_st q (set_back st 0) in
    match inf_decode sub_len (tbl_of st (t_lencode tb)) (t_lenbits tb) b with
    | DecFuel      => InfFuel
    | DecLeave b'  => InfLeave (qset_br q0 b')
    | DecOk h b' nb =>
        let st1 := set_length (set_back (q_st q0) (0 + nb)) (c_val h) in
        let q1  := qset_br (qset_st q0 st1) b' in
        if Z.eqb (c_op h) 0 then
          InfCont (qmode q1 M_LIT)
        else if negb (Z.eqb (Z.land (c_op h) 32) 0) then
          InfCont (qmode (qset_st q1 (set_back (q_st q1) (-1))) M_TYPE)
        else if negb (Z.eqb (Z.land (c_op h) 64) 0) then
          InfCont (qbad q1 MSG_LIT_LEN_CODE)
        else
          let st2 := set_extra (q_st q1) (Z.land (c_op h) 15) in
          inf_LENEXT (qmode (qset_st q1 st2) M_LENEXT)
    end.

Definition inf_LEN_14 (q : InfSt) : InfStep := inf_LEN14 (qmode q M_LEN).

(** [case CODELENS] at 1.4: 1.3.1's text, falling through to the 1.4 LEN_. *)
Definition inf_CODELENS14 (c : InfCtx) (q : InfSt) : InfStep :=
  let st := q_st q in
  let bd := s_bld st in
  let tb := s_tab st in
  let tot := b_nlen bd + b_ndist bd in
  let put_cl (s : ClSt) : InfSt :=
    qset_br (qset_st q (set_lens (set_have st (cl_have s)) (cl_lens s)))
            (cl_br s) in
  match cl_loop (S (Z.to_nat tot)) (tbl_of st (t_lencode tb)) (t_lenbits tb)
                tot {| cl_have := b_have bd; cl_lens := b_lens bd;
                       cl_br := q_br q |} with
  | None             => InfFuel
  | Some ClFuel      => InfFuel
  | Some (ClCont _)  => InfFuel
  | Some (ClLeave s) => InfLeave (put_cl s)
  | Some (ClBad s m) => InfCont (qbad (put_cl s) m)
  | Some (ClDone s) =>
      let q1 := put_cl s in
      let st1 := q_st q1 in
      if Z.eqb (cl_lens s 256) 0 then
        InfCont (qbad q1 MSG_NO_EOB)
      else
        match inf_table st1 CT_LENS (cl_lens s) (b_nlen bd) 9 0 with
        | None => InfFuel
        | Some (rl, bl, nx, cd) =>
            let st2 := set_codes (set_next (set_lenbits
                          (set_lencode st1 (TRcodes 0)) bl) nx) cd in
            let q2 := qset_ret (qset_st q1 st2) rl in
            if negb (Z.eqb rl 0) then InfCont (qbad q2 MSG_LIT_LEN_SET)
            else
              match inf_table st2 CT_DISTS
                      (fun i => cl_lens s (i + b_nlen bd)) (b_ndist bd) 6 nx with
              | None => InfFuel
              | Some (rd, bdst, nx2, cd2) =>
                  let st3 := set_codes (set_next (set_distbits
                                (set_distcode st2 (TRcodes nx)) bdst) nx2) cd2 in
                  let q3 := qset_ret (qset_st q2 st3) rd in
                  if negb (Z.eqb rd 0) then InfCont (qbad q3 MSG_DIST_SET)
                  else if Z.eqb (n_flush c) Z_TREES then
                    InfLeave (qmode q3 M_LEN_)
                  else inf_LEN_14 (qmode q3 M_LEN_)
              end
        end
  end.

(** [case LENLENS] at 1.4: distcode is set with lencode, then 1.4's CODELENS. *)
Definition inf_LENLENS14 (c : InfCtx) (q : InfSt) : InfStep :=
  let st := q_st q in
  let bd := s_bld st in
  match ll_go 19 (b_ncode bd) (b_have bd) (b_lens bd) (q_br q) with
  | LlLeave hv ls b =>
      InfLeave (qset_br (qset_st q (set_lens (set_have st hv) ls)) b)
  | LlOk hv ls b =>
      let '(hv1, ls1) := ll_zero 19 hv ls in
      let st1 := set_lens (set_have st hv1) ls1 in
      match inf_table st1 CT_CODES ls1 19 7 0 with
      | None => InfFuel
      | Some (rc, bc, nx, cd) =>
          let st2 := set_codes (set_next (set_lenbits
                        (set_distcode (set_lencode st1 (TRcodes 0)) (TRcodes 0)) bc) nx) cd in
          let q1 := qset_ret (qset_br (qset_st q st2) b) rc in
          if negb (Z.eqb rc 0) then InfCont (qbad q1 MSG_CODE_LENGTHS)
          else inf_CODELENS14 c (qmode (qset_st q1 (set_have (q_st q1) 0))
                                       M_CODELENS)
      end
  end.

(** [case TABLE] at 1.4: 1.3.1's text, falling through to 1.4's LENLENS. *)
Definition inf_TABLE14 (c : InfCtx) (q : InfSt) : InfStep :=
  match inf_nb 14 (q_br q) with
  | NBLeave b => InfLeave (qset_br q b)
  | NBOk b =>
      let nlen  := br_bits_of 5 b + 257 in
      let b1    := br_dropbits 5 b in
      let ndist := br_bits_of 5 b1 + 1 in
      let b2    := br_dropbits 5 b1 in
      let ncode := br_bits_of 4 b2 + 4 in
      let b3    := br_dropbits 4 b2 in
      let st1   := set_ncode (set_ndist (set_nlen (q_st q) nlen) ndist) ncode in
      let q1    := qset_br (qset_st q st1) b3 in
      if Z.ltb 286 nlen || Z.ltb 30 ndist then InfCont (qbad q1 MSG_TOO_MANY)
      else inf_LENLENS14 c (qmode (qset_st q1 (set_have (q_st q1) 0)) M_LENLENS)
  end.

(** [case HEAD] at 1.4: the window-size check before the [wbits] store; a zero [wbits] is not compared. *)
Definition inf_HEAD14 (c : InfCtx) (q : InfSt) : InfStep :=
  let st := q_st q in
  let h  := s_hdr st in
  if Z.eqb (h_wrap h) 0 then
    inf_TYPEDO c (qmode q M_TYPEDO)
  else
    match inf_nb 16 (q_br q) with
    | NBLeave b => InfLeave (qset_br q b)
    | NBOk b =>
        if negb (Z.eqb (Z.land (h_wrap h) 2) 0) && Z.eqb (br_hold b) 35615 then
          let st1 := if Z.eqb (w_wbits (s_win st)) 0 then set_wbits st 15 else st in
          let st2 := set_check st1 (crc32_z 0 true 0 []) in
          let ck  := crc32_z (h_check (s_hdr st2)) false 0
                             [Z.land (br_hold b) 255;
                              Z.land (Z.shiftr (br_hold b) 8) 255] in
          InfCont (qmode (qset_br (qset_st q (set_check st2 ck))
                                  (br_initbits b)) M_FLAGS)
        else if Z.eqb (Z.land (h_wrap h) 1) 0
                || negb (Z.eqb ((Z.shiftl (br_bits_of 8 b) 8
                                 + Z.shiftr (br_hold b) 8) mod 31) 0) then
          InfCont (qbad (qset_br q b) MSG_HEADER_CHECK)
        else if negb (Z.eqb (br_bits_of 4 b) Z_DEFLATED) then
          InfCont (qbad (qset_br q b) MSG_UNKNOWN_METHOD)
        else
          let b1  := br_dropbits 4 b in
          let len := br_bits_of 4 b1 + 8 in
          if Z.ltb 15 len
             || (negb (Z.eqb (w_wbits (s_win st)) 0) && Z.ltb (w_wbits (s_win st)) len) then
            InfCont (qbad (qset_br q b1) MSG_WINDOW_SIZE)
          else
            let st1 := if Z.eqb (w_wbits (s_win st)) 0 then set_wbits st len else st in
            let st2 := set_flags (set_dmax st1 (Z.shiftl 1 len)) 0 in
            let q1  := qcheck (qset_st q st2) (adler32_z 0 true []) in
            let m   := if Z.eqb (Z.land (br_hold b1) 512) 0 then M_TYPE else M_DICTID in
            let q2  := qset_br (qmode q1 m) (br_initbits b1) in
            InfCont q2
    end.

(** The 1.4 switch: [inf_step] with the six twins. *)
Definition inf_step14 (c : InfCtx) (q : InfSt) : InfStep :=
  match q_mode q with
  | M_HEAD     => inf_HEAD14 c q
  | M_FLAGS    => inf_FLAGS q
  | M_TIME     => inf_TIME q
  | M_OS       => inf_OS q
  | M_EXLEN    => inf_EXLEN q
  | M_EXTRA    => inf_EXTRA q
  | M_NAME     => inf_NAME q
  | M_COMMENT  => inf_COMMENT q
  | M_HCRC     => inf_HCRC q
  | M_DICTID   => inf_DICTID c q
  | M_DICT     => inf_DICT c q
  | M_TYPE     => inf_TYPE c q
  | M_TYPEDO   => inf_TYPEDO c q
  | M_STORED   => inf_STORED c q
  | M_COPY_    => inf_COPY_ q
  | M_COPY     => inf_COPY q
  | M_TABLE    => inf_TABLE14 c q
  | M_LENLENS  => inf_LENLENS14 c q
  | M_CODELENS => inf_CODELENS14 c q
  | M_LEN_     => inf_LEN_14 q
  | M_LEN      => inf_LEN14 q
  | M_LENEXT   => inf_LENEXT q
  | M_DIST     => inf_DIST q
  | M_DISTEXT  => inf_DISTEXT q
  | M_MATCH    => inf_MATCH q
  | M_LIT      => inf_LIT q
  | M_CHECK    => inf_CHECK q
  | M_LENGTH   => inf_LENGTH q
  | M_DONE     => inf_DONE q
  | M_BAD      => inf_BAD q
  | M_MEM      => inf_MEM q
  | M_SYNC     => inf_SYNC q
  end.

Fixpoint inf_iter14 (k : nat) (c : InfCtx) (q : InfSt) {struct k} : option InfSt :=
  match k with
  | O => Some q
  | S k' => match inf_step14 c q with
            | InfCont q' => inf_iter14 k' c q'
            | _ => None
            end
  end.

Fixpoint inf_loop14 (n : nat) (c : InfCtx) (q : InfSt) {struct n} : option InfStep :=
  match n with
  | O => None
  | S k => match inf_step14 c q with
           | InfCont q' => inf_loop14 k c q'
           | r => Some r
           end
  end.

Definition inflate_model14 (a : InfArgs) : option InfRes :=
  let q0 := inf_st0 a in
  if g_state_null a || g_out_null a
     || (g_in_null a && negb (Z.eqb (g_avail_in a) 0)) then
    Some {| r_ret := Z_STREAM_ERROR; r_q := q0 |}
  else
    let c := inf_ctx a in
    match inf_loop14 (inf_fuel q0) c q0 with
    | None              => None
    | Some InfFuel      => None
    | Some (InfDead _)  => None
    | Some (InfCont _)  => None
    | Some (InfRet q r) => Some {| r_ret := r; r_q := q |}
    | Some (InfLeave q) =>
        let '(q', r) := inf_leave c q in Some {| r_ret := r; r_q := q' |}
    end.

Lemma inf_iter14_S : forall k c q,
  inf_iter14 (S k) c q = match inf_step14 c q with
                         | InfCont q' => inf_iter14 k c q'
                         | _ => None
                         end.
Proof. reflexivity. Qed.

Lemma inf_loop14_S : forall n c q,
  inf_loop14 (S n) c q = match inf_step14 c q with
                         | InfCont q' => inf_loop14 n c q'
                         | r => Some r
                         end.
Proof. reflexivity. Qed.

(** The twins agree with 1.3.1 off the three changed arms, and on them where 1.4 behaves as 1.3.1. *)
Lemma inf_LEN14_low : forall q, br_bits (q_br q) < 8 -> inf_LEN14 q = inf_LEN q.
Proof.
  intros q H. unfold inf_LEN14, inf_LEN. cbv zeta.
  rewrite (proj2 (Z.ltb_lt _ _) H), andb_true_r. reflexivity.
Qed.

Lemma inf_step14_same : forall c q,
  q_mode q <> M_HEAD -> q_mode q <> M_TABLE -> q_mode q <> M_LENLENS -> q_mode q <> M_CODELENS ->
  q_mode q <> M_LEN_ -> q_mode q <> M_LEN ->
  inf_step14 c q = inf_step c q.
Proof.
  ltac2:(KReplay.run1 (kr_t_Inflate14 ()) [] "p%1p%2p'2g0000g001Ug0039S10g003RS11g003lS12g005OS13f0O1g0072S14O3O1Q10Q11Q12Q13f1O1g008US15O3O1Q10Q11Q12Q13f2O1g00:8S16O3O1Q10Q11Q12Q13f3O1g00;[S17O3O1Q10Q11Q12Q13f4O1g00=>S18O3O1Q10Q11Q12Q13f5O1g00>aS19O3O1Q13f6O1Q12Q12Q10Q11Q12f0Q14O3O1Q10Q11Q12f1Q15O3O1Q10Q11Q12f2Q16O3O1Q10Q11Q12f3Q17O3O1Q10Q11Q12f4Q18O3O1Q10Q11Q12f5Q19O3O1Q11g00@DS1:Q12Q1:f6g00Ajf?f>O2S1;g00CSS1<f>O1g00E9S1=f>O1g00F^S1>f>O1g00HAS1?f>O1g00IgS1@f>O1g00KMS1Af>O1g00M2S1Bf>O1g00NZS1Cf>O1g00P?S1Df?f>O2S1Eg00QfS1Ff?f>O2S1Gg00SKS1Hf?f>O2S1Ig00U0S1Jf?f>O2S1Kg00VWS1Lf?f>O2S1Mg00X>S1Nf>O1g00YdS1Of>O1g00[If?f>O2S1Pg00]3f?f>O2S1Qg00^_f?f>O2S1Rg00`LS1Sf>O1g00b5S1Tf>O1g00c]S1Uf>O1g00eDS1Vf>O1g00fiS1Wf>O1g00hQS1Xf>O1g00j7S1Yf>O1g00k[S1Zf>O1g00mAS1[f>O1g00nhS1\f>O1g010MS1]f>O1g0121S1^f>O1g013US1_f>O1i201xn01120000P0000000000000000000000000000000000000000000000000000000000000000Q12Q1:f6g015:f?f>O2S1`Q1<f>O1Q1=f>O1Q1>f>O1Q1?f>O1Q1@f>O1Q1Af>O1Q1Bf>O1Q1Cf>O1Q1EQ1GQ1IQ1KQ1MQ1Nf>O1Q1Of>O1g016_f?f>O2S1ag018Ef?f>O2S1bg019mf?f>O2S1cg01;VS1df>O1g01=;S1ef>O1Q1Uf>O1Q1Vf>O1Q1Wf>O1Q1Xf>O1Q1Yf>O1Q1Zf>O1Q1[f>O1Q1\f>O1Q1]f>O1Q1^f>O1Q1_f>O1n01120000P0000000000000000000000000000000000000000000000000000000000000000O3i212H6pB1121i222H5pB1122i232H4pB1123i242H3pB1124i252H2pB1125i262H1pB1126f0Q10Q11Q12Q14Q14O3S1fO1Q10Q11Q12Q14Q15O3O1Q10Q11Q12Q14Q16O3O1Q10Q11Q12Q14Q17O3O1Q10Q11Q12Q14Q18O3O1Q10Q11Q12Q14Q19O3O1g01>_S1gQ12Q14O2Q1fg01?9S1hQ11Q1:Q1;Q1`O3f6f0O1O2i273HeqpB2127pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01?XS1iQ14O3O1Q10Q11Q12Q1iQ15O3O1Q10Q11Q12Q1iQ16O3O1Q10Q11Q12Q1iQ17O3O1Q10Q11Q12Q1iQ18O3O1Q10Q11Q12Q1iQ19O3O1Q1gQ1:Q1<f=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01A;S1jQ14O3O1Q10Q11Q12Q1jQ15O3O1Q10Q11Q12Q1jQ16O3O1Q10Q11Q12Q1jQ17O3O1Q10Q11Q12Q1jQ18O3O1Q10Q11Q12Q1jQ19O3O1Q1gQ1:Q1=f=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01B^S1kQ14O3O1Q10Q11Q12Q1kQ15O3O1Q10Q11Q12Q1kQ16O3O1Q10Q11Q12Q1kQ17O3O1Q10Q11Q12Q1kQ18O3O1Q10Q11Q12Q1kQ19O3O1Q1gQ1:Q1>f=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01DAS1lQ14O3O1Q10Q11Q12Q1lQ15O3O1Q10Q11Q12Q1lQ16O3O1Q10Q11Q12Q1lQ17O3O1Q10Q11Q12Q1lQ18O3O1Q10Q11Q12Q1lQ19O3O1Q1gQ1:Q1?f=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01EdS1mQ14O3O1Q10Q11Q12Q1mQ15O3O1Q10Q11Q12Q1mQ16O3O1Q10Q11Q12Q1mQ17O3O1Q10Q11Q12Q1mQ18O3O1Q10Q11Q12Q1mQ19O3O1Q1gQ1:Q1@f=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01GGS1nQ14O3O1Q10Q11Q12Q1nQ15O3O1Q10Q11Q12Q1nQ16O3O1Q10Q11Q12Q1nQ17O3O1Q10Q11Q12Q1nQ18O3O1Q10Q11Q12Q1nQ19O3O1Q1gQ1:Q1Af=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01HjS1oQ14O3O1Q10Q11Q12Q1oQ15O3O1Q10Q11Q12Q1oQ16O3O1Q10Q11Q12Q1oQ17O3O1Q10Q11Q12Q1oQ18O3O1Q10Q11Q12Q1oQ19O3O1Q1gQ1:Q1Bf=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01JMS1pQ14O3O1Q10Q11Q12Q1pQ15O3O1Q10Q11Q12Q1pQ16O3O1Q10Q11Q12Q1pQ17O3O1Q10Q11Q12Q1pQ18O3O1Q10Q11Q12Q1pQ19O3O1Q1gQ1:Q1Cf=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01L0S1qQ14O3O1Q10Q11Q12Q1qQ15O3O1Q10Q11Q12Q1qQ16O3O1Q10Q11Q12Q1qQ17O3O1Q10Q11Q12Q1qQ18O3O1Q10Q11Q12Q1qQ19O3O1Q1gQ1:Q1Df>f=O2O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01MSS1rQ14O3O1Q10Q11Q12Q1rQ15O3O1Q10Q11Q12Q1rQ16O3O1Q10Q11Q12Q1rQ17O3O1Q10Q11Q12Q1rQ18O3O1Q10Q11Q12Q1rQ19O3O1Q1gQ1:Q1Ff>f=O2O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01O6S1sQ14O3O1Q10Q11Q12Q1sQ15O3O1Q10Q11Q12Q1sQ16O3O1Q10Q11Q12Q1sQ17O3O1Q10Q11Q12Q1sQ18O3O1Q10Q11Q12Q1sQ19O3O1Q1gQ1:Q1Hf>f=O2O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01PYS1tQ14O3O1Q10Q11Q12Q1tQ15O3O1Q10Q11Q12Q1tQ16O3O1Q10Q11Q12Q1tQ17O3O1Q10Q11Q12Q1tQ18O3O1Q10Q11Q12Q1tQ19O3O1Q1gQ1:Q1Jf>f=O2O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01R<S1uQ14O3O1Q10Q11Q12Q1uQ15O3O1Q10Q11Q12Q1uQ16O3O1Q10Q11Q12Q1uQ17O3O1Q10Q11Q12Q1uQ18O3O1Q10Q11Q12Q1uQ19O3O1Q1gQ1:Q1Lf>f=O2O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01S_S1vQ14O3O1Q10Q11Q12Q1vQ15O3O1Q10Q11Q12Q1vQ16O3O1Q10Q11Q12Q1vQ17O3O1Q10Q11Q12Q1vQ18O3O1Q10Q11Q12Q1vQ19O3O1Q1gQ1:Q1Nf=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01UBS1wQ14O3O1Q10Q11Q12Q1wQ15O3O1Q10Q11Q12Q1wQ16O3O1Q10Q11Q12Q1wQ17O3O1Q10Q11Q12Q1wQ18O3O1Q10Q11Q12Q1wQ19O3O1Q1gQ1:Q1Of=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12Q15Q14O3O1Q10Q11Q12Q15Q15O3S1xO1Q10Q11Q12Q15Q16O3O1Q10Q11Q12Q15Q17O3O1Q10Q11Q12Q15Q18O3O1Q10Q11Q12Q15Q19O3O1Q1gQ12Q15O2Q1xQ1hQ11Q1:Q1PQ1aO3f5f0O1O2pB2127pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12Q16Q14O3O1Q10Q11Q12Q16Q15O3O1Q10Q11Q12Q16Q16O3S1yO1Q10Q11Q12Q16Q17O3O1Q10Q11Q12Q16Q18O3O1Q10Q11Q12Q16Q19O3O1Q1gQ12Q16O2Q1yQ1hQ11Q1:Q1QQ1bO3f4f0O1O2pB2127pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12Q17Q14O3O1Q10Q11Q12Q17Q15O3O1Q10Q11Q12Q17Q16O3O1Q10Q11Q12Q17Q17O3S1zO1Q10Q11Q12Q17Q18O3O1Q10Q11Q12Q17Q19O3O1Q1gQ12Q17O2Q1zQ1hQ11Q1:Q1RQ1cO3f3f0O1O2pB2127pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12Q18Q14O3O1Q10Q11Q12Q18Q15O3O1Q10Q11Q12Q18Q16O3O1Q10Q11Q12Q18Q17O3O1Q10Q11Q12Q18Q18O3S1{O1Q10Q11Q12Q18Q19O3O1Q1gQ12Q18O2Q1{Q1hQ11Q1:Q1Sf>O1Q1df>O1O3f2f0O1O2pB2127pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12Q19Q14O3O1Q10Q11Q12Q19Q15O3O1Q10Q11Q12Q19Q16O3O1Q10Q11Q12Q19Q17O3O1Q10Q11Q12Q19Q18O3O1Q10Q11Q12Q19Q19O3S1|O1Q1gQ12Q19O2Q1|Q1hQ11Q1:Q1Tf>O1Q1ef>O1O3f1f0O1O2pB2127pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01VeS1}Q14O3O1Q10Q11Q12Q1}Q15O3O1Q10Q11Q12Q1}Q16O3O1Q10Q11Q12Q1}Q17O3O1Q10Q11Q12Q1}Q18O3O1Q10Q11Q12Q1}Q19O3O1Q1gQ1:Q1Uf=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01XHS1~Q14O3O1Q10Q11Q12Q1~Q15O3O1Q10Q11Q12Q1~Q16O3O1Q10Q11Q12Q1~Q17O3O1Q10Q11Q12Q1~Q18O3O1Q10Q11Q12Q1~Q19O3O1Q1gQ1:Q1Vf=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01YkS20Q14O3O1Q10Q11Q12Q20Q15O3O1Q10Q11Q12Q20Q16O3O1Q10Q11Q12Q20Q17O3O1Q10Q11Q12Q20Q18O3O1Q10Q11Q12Q20Q19O3O1Q1gQ1:Q1Wf=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01[NS21Q14O3O1Q10Q11Q12Q21Q15O3O1Q10Q11Q12Q21Q16O3O1Q10Q11Q12Q21Q17O3O1Q10Q11Q12Q21Q18O3O1Q10Q11Q12Q21Q19O3O1Q1gQ1:Q1Xf=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01]1S22Q14O3O1Q10Q11Q12Q22Q15O3O1Q10Q11Q12Q22Q16O3O1Q10Q11Q12Q22Q17O3O1Q10Q11Q12Q22Q18O3O1Q10Q11Q12Q22Q19O3O1Q1gQ1:Q1Yf=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01^TS23Q14O3O1Q10Q11Q12Q23Q15O3O1Q10Q11Q12Q23Q16O3O1Q10Q11Q12Q23Q17O3O1Q10Q11Q12Q23Q18O3O1Q10Q11Q12Q23Q19O3O1Q1gQ1:Q1Zf=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01`7S24Q14O3O1Q10Q11Q12Q24Q15O3O1Q10Q11Q12Q24Q16O3O1Q10Q11Q12Q24Q17O3O1Q10Q11Q12Q24Q18O3O1Q10Q11Q12Q24Q19O3O1Q1gQ1:Q1[f=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01aZS25Q14O3O1Q10Q11Q12Q25Q15O3O1Q10Q11Q12Q25Q16O3O1Q10Q11Q12Q25Q17O3O1Q10Q11Q12Q25Q18O3O1Q10Q11Q12Q25Q19O3O1Q1gQ1:Q1\f=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01c=S26Q14O3O1Q10Q11Q12Q26Q15O3O1Q10Q11Q12Q26Q16O3O1Q10Q11Q12Q26Q17O3O1Q10Q11Q12Q26Q18O3O1Q10Q11Q12Q26Q19O3O1Q1gQ1:Q1]f=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01d`S27Q14O3O1Q10Q11Q12Q27Q15O3O1Q10Q11Q12Q27Q16O3O1Q10Q11Q12Q27Q17O3O1Q10Q11Q12Q27Q18O3O1Q10Q11Q12Q27Q19O3O1Q1gQ1:Q1^f=O1O2pB0121pB0122pB0123pB0124pB0125pB0126Q10Q11Q12g01fCS28Q14O3O1Q10Q11Q12Q28Q15O3O1Q10Q11Q12Q28Q16O3O1Q10Q11Q12Q28Q17O3O1Q10Q11Q12Q28Q18O3O1Q10Q11Q12Q28Q19O3O1Q1gQ1:Q1_f=O1O2pB0121pB0122pB0123pB0124pB0125pB0126i281mn01128010P0100000000000000000000000000000001010101010000000000000000000000f6f5f4f3f2f1O6pB2128Q11Q1:g01gff7f6O2g01iOf7f6O2O3epB0121pB0122pB0123pB0124pB0125pB0126i291qpB0129i2:1cpB012:o").
Qed.
