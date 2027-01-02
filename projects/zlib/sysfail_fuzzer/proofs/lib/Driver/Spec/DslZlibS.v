(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate Inflate
     GzHeader ZApiMisc DeflateApi2 InflateApi2.
Import -(notations) ZIface DeflateState InflateState Deflate Inflate GzHeader ZApiMisc DeflateApi2 InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Export DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState.
Import ListNotations.
Local Open Scope Z_scope.

 
 
 

 
Definition K_GZ : Z := 5.
Definition K_FD : Z := 6.

 
Definition GZ_R : Z := 1.
Definition GZ_W : Z := 2.

 
Definition ENOMEM : Z := 12.



Definition SC_IO : N := 32768.
Definition SC_FILE : N := 65536.
Definition FILE_GET_MAX : N := 16384.
Definition ASTR_MAX : N := 40000.

 
 
 



Inductive zobj : Type :=
  | ZO_raw (bs : list Z)
  | ZO_zbuf (bs : list Z)
  | ZO_def (z : zstrm) (ds : deflate_state)
  | ZO_inf (z : zstrm) (st : inflate_state)
  | ZO_gz (g : GzStateS.gzst)
  | ZO_fd (fd : Z).

Definition zobj_bytes (o : zobj) : list Z :=
  match o with ZO_raw bs | ZO_zbuf bs => bs | _ => [] end.

 
Definition obj_of_kind (kind : Z) (bs : list Z) : zobj :=
  if kind =? K_ZBUF then ZO_zbuf bs else ZO_raw bs.



Fixpoint forget_first (kind : Z) (same : zobj -> bool) (hs : list (handle zobj)) : list (handle zobj) :=
  match hs with
  | [] => []
  | e :: r =>
      if (h_kind e =? kind) && (match h_p e with Some o => same o | None => false end)
      then h_empty :: r
      else e :: forget_first kind same r
  end.
Definition same_fd (fd : Z) (o : zobj) : bool := match o with ZO_fd fd' => fd' =? fd | _ => false end.
Definition forget_fd (fd : Z) (hs : list (handle zobj)) : list (handle zobj) := forget_first K_FD (same_fd fd) hs.
Definition forget_slot (slot : N) (hs : list (handle zobj)) : list (handle zobj) := set_nthN slot hs h_empty.

 
 
 



Record zt := {
  zt_in_ok : bool;
  zt_out_ok : bool;
  zt_dict_ok : bool;
  zt_win_ok : bool;
  zt_win : parr Z;
  zt_ihdr : Z;
  zt_next_hid : Z;
  zt_heads : list (Z * gz_header);
  zt_ibufs : list (Z * ibufs);
  zt_sys : SysState.sysS;
  zt_errno : Z }.



Definition zt_init_e (e0 : Z) : zt := {|
  zt_in_ok := false; zt_out_ok := false; zt_dict_ok := false; zt_win_ok := false;
  zt_win := arr_make (Z.of_N SC_WIN) 0; zt_ihdr := 0; zt_next_hid := 1; zt_heads := []; zt_ibufs := [];
  zt_sys := SysState.sys_zero; zt_errno := e0 |}.
 
Definition zt_init : zt := zt_init_e 0.

 
Definition zt_end (t : zt) : zt := {|
  zt_in_ok := false; zt_out_ok := false; zt_dict_ok := false; zt_win_ok := false;
  zt_win := arr_make (Z.of_N SC_WIN) 0; zt_ihdr := 0; zt_next_hid := 1; zt_heads := []; zt_ibufs := [];
  zt_sys := SysState.sysm_reset (zt_sys t); zt_errno := zt_errno t |}.

Definition zt_set_heads (t : zt) (v : list (Z * gz_header)) : zt :=
  {| zt_in_ok := zt_in_ok t; zt_out_ok := zt_out_ok t; zt_dict_ok := zt_dict_ok t; zt_win_ok := zt_win_ok t;
     zt_win := zt_win t; zt_ihdr := zt_ihdr t; zt_next_hid := zt_next_hid t; zt_heads := v; zt_ibufs := zt_ibufs t;
     zt_sys := zt_sys t; zt_errno := zt_errno t |}.
Definition zt_set_ibufs (t : zt) (v : list (Z * ibufs)) : zt :=
  {| zt_in_ok := zt_in_ok t; zt_out_ok := zt_out_ok t; zt_dict_ok := zt_dict_ok t; zt_win_ok := zt_win_ok t;
     zt_win := zt_win t; zt_ihdr := zt_ihdr t; zt_next_hid := zt_next_hid t; zt_heads := zt_heads t; zt_ibufs := v;
     zt_sys := zt_sys t; zt_errno := zt_errno t |}.
Definition zt_set_ihdr (t : zt) (v : Z) : zt :=
  {| zt_in_ok := zt_in_ok t; zt_out_ok := zt_out_ok t; zt_dict_ok := zt_dict_ok t; zt_win_ok := zt_win_ok t;
     zt_win := zt_win t; zt_ihdr := v; zt_next_hid := zt_next_hid t; zt_heads := zt_heads t; zt_ibufs := zt_ibufs t;
     zt_sys := zt_sys t; zt_errno := zt_errno t |}.
Definition zt_set_win (t : zt) (v : parr Z) : zt :=
  {| zt_in_ok := zt_in_ok t; zt_out_ok := zt_out_ok t; zt_dict_ok := zt_dict_ok t; zt_win_ok := zt_win_ok t;
     zt_win := v; zt_ihdr := zt_ihdr t; zt_next_hid := zt_next_hid t; zt_heads := zt_heads t; zt_ibufs := zt_ibufs t;
     zt_sys := zt_sys t; zt_errno := zt_errno t |}.
Definition zt_set_sys (t : zt) (v : SysState.sysS) : zt :=
  {| zt_in_ok := zt_in_ok t; zt_out_ok := zt_out_ok t; zt_dict_ok := zt_dict_ok t; zt_win_ok := zt_win_ok t;
     zt_win := zt_win t; zt_ihdr := zt_ihdr t; zt_next_hid := zt_next_hid t; zt_heads := zt_heads t; zt_ibufs := zt_ibufs t;
     zt_sys := v; zt_errno := zt_errno t |}.
Definition zt_set_errno (t : zt) (v : Z) : zt :=
  {| zt_in_ok := zt_in_ok t; zt_out_ok := zt_out_ok t; zt_dict_ok := zt_dict_ok t; zt_win_ok := zt_win_ok t;
     zt_win := zt_win t; zt_ihdr := zt_ihdr t; zt_next_hid := zt_next_hid t; zt_heads := zt_heads t; zt_ibufs := zt_ibufs t;
     zt_sys := zt_sys t; zt_errno := v |}.

 
Definition zt_new_head (t : zt) (h : gz_header) : Z * zt :=
  let id := zt_next_hid t in
  (id, {| zt_in_ok := zt_in_ok t; zt_out_ok := zt_out_ok t; zt_dict_ok := zt_dict_ok t; zt_win_ok := zt_win_ok t;
          zt_win := zt_win t; zt_ihdr := zt_ihdr t; zt_next_hid := id + 1;
          zt_heads := hd_update (zt_heads t) id h; zt_ibufs := zt_ibufs t;
          zt_sys := zt_sys t; zt_errno := zt_errno t |}).
