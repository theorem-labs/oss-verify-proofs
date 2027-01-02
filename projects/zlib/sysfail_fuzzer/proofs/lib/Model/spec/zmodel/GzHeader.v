(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Local Open Scope Z_scope.

Record gz_header := mkGZH {
  gzh_text : Z;
  gzh_time : Z;
  gzh_xflags : Z;
  gzh_os : Z;
  gzh_extra : option (list Z);
  gzh_extra_len : Z;
  gzh_extra_max : Z;
  gzh_name : option (list Z);
  gzh_name_max : Z;
  gzh_comment : option (list Z);
  gzh_comm_max : Z;
  gzh_hcrc : Z;
  gzh_done : Z
}.

 
Definition SIZEOF_gz_header : N := 80.

 
Definition buf_upd (l : list Z) (off : Z) (src : list Z) : list Z :=
  firstn (Z.to_nat off) l ++ src ++ skipn (Z.to_nat off + length src) l.

 
Definition gz_header_zero : gz_header := mkGZH 0 0 0 0 None 0 0 None 0 None 0 0 0.

Definition gzh_set_text (h : gz_header) (v : Z) : gz_header :=
  mkGZH v (gzh_time h) (gzh_xflags h) (gzh_os h) (gzh_extra h) (gzh_extra_len h) (gzh_extra_max h)
        (gzh_name h) (gzh_name_max h) (gzh_comment h) (gzh_comm_max h) (gzh_hcrc h) (gzh_done h).
Definition gzh_set_time (h : gz_header) (v : Z) : gz_header :=
  mkGZH (gzh_text h) v (gzh_xflags h) (gzh_os h) (gzh_extra h) (gzh_extra_len h) (gzh_extra_max h)
        (gzh_name h) (gzh_name_max h) (gzh_comment h) (gzh_comm_max h) (gzh_hcrc h) (gzh_done h).
Definition gzh_set_xflags (h : gz_header) (v : Z) : gz_header :=
  mkGZH (gzh_text h) (gzh_time h) v (gzh_os h) (gzh_extra h) (gzh_extra_len h) (gzh_extra_max h)
        (gzh_name h) (gzh_name_max h) (gzh_comment h) (gzh_comm_max h) (gzh_hcrc h) (gzh_done h).
Definition gzh_set_os (h : gz_header) (v : Z) : gz_header :=
  mkGZH (gzh_text h) (gzh_time h) (gzh_xflags h) v (gzh_extra h) (gzh_extra_len h) (gzh_extra_max h)
        (gzh_name h) (gzh_name_max h) (gzh_comment h) (gzh_comm_max h) (gzh_hcrc h) (gzh_done h).
Definition gzh_set_extra (h : gz_header) (v : option (list Z)) : gz_header :=
  mkGZH (gzh_text h) (gzh_time h) (gzh_xflags h) (gzh_os h) v (gzh_extra_len h) (gzh_extra_max h)
        (gzh_name h) (gzh_name_max h) (gzh_comment h) (gzh_comm_max h) (gzh_hcrc h) (gzh_done h).
Definition gzh_set_extra_len (h : gz_header) (v : Z) : gz_header :=
  mkGZH (gzh_text h) (gzh_time h) (gzh_xflags h) (gzh_os h) (gzh_extra h) v (gzh_extra_max h)
        (gzh_name h) (gzh_name_max h) (gzh_comment h) (gzh_comm_max h) (gzh_hcrc h) (gzh_done h).
Definition gzh_set_extra_max (h : gz_header) (v : Z) : gz_header :=
  mkGZH (gzh_text h) (gzh_time h) (gzh_xflags h) (gzh_os h) (gzh_extra h) (gzh_extra_len h) v
        (gzh_name h) (gzh_name_max h) (gzh_comment h) (gzh_comm_max h) (gzh_hcrc h) (gzh_done h).
Definition gzh_set_name (h : gz_header) (v : option (list Z)) : gz_header :=
  mkGZH (gzh_text h) (gzh_time h) (gzh_xflags h) (gzh_os h) (gzh_extra h) (gzh_extra_len h) (gzh_extra_max h)
        v (gzh_name_max h) (gzh_comment h) (gzh_comm_max h) (gzh_hcrc h) (gzh_done h).
Definition gzh_set_name_max (h : gz_header) (v : Z) : gz_header :=
  mkGZH (gzh_text h) (gzh_time h) (gzh_xflags h) (gzh_os h) (gzh_extra h) (gzh_extra_len h) (gzh_extra_max h)
        (gzh_name h) v (gzh_comment h) (gzh_comm_max h) (gzh_hcrc h) (gzh_done h).
Definition gzh_set_comment (h : gz_header) (v : option (list Z)) : gz_header :=
  mkGZH (gzh_text h) (gzh_time h) (gzh_xflags h) (gzh_os h) (gzh_extra h) (gzh_extra_len h) (gzh_extra_max h)
        (gzh_name h) (gzh_name_max h) v (gzh_comm_max h) (gzh_hcrc h) (gzh_done h).
Definition gzh_set_comm_max (h : gz_header) (v : Z) : gz_header :=
  mkGZH (gzh_text h) (gzh_time h) (gzh_xflags h) (gzh_os h) (gzh_extra h) (gzh_extra_len h) (gzh_extra_max h)
        (gzh_name h) (gzh_name_max h) (gzh_comment h) v (gzh_hcrc h) (gzh_done h).
Definition gzh_set_hcrc (h : gz_header) (v : Z) : gz_header :=
  mkGZH (gzh_text h) (gzh_time h) (gzh_xflags h) (gzh_os h) (gzh_extra h) (gzh_extra_len h) (gzh_extra_max h)
        (gzh_name h) (gzh_name_max h) (gzh_comment h) (gzh_comm_max h) v (gzh_done h).
Definition gzh_set_done (h : gz_header) (v : Z) : gz_header :=
  mkGZH (gzh_text h) (gzh_time h) (gzh_xflags h) (gzh_os h) (gzh_extra h) (gzh_extra_len h) (gzh_extra_max h)
        (gzh_name h) (gzh_name_max h) (gzh_comment h) (gzh_comm_max h) (gzh_hcrc h) v.
