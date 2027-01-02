(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import ListNotations.
Open Scope Z_scope.

 
Definition GZ_NONE : Z := 0.
Definition GZ_READ : Z := 7247.
Definition GZ_WRITE : Z := 31153.
Definition GZ_APPEND : Z := 1.
Definition LOOK : Z := 0.  Definition COPY : Z := 1.  Definition GZIP : Z := 2.
Definition GZBUFSIZE : Z := 8192.
 
Abbreviation Z_OK := ZIface.Z_OK (only parsing).
Abbreviation Z_MEM_ERROR := ZIface.Z_MEM_ERROR (only parsing).
Abbreviation Z_DEFAULT_COMPRESSION := ZIface.Z_DEFAULT_COMPRESSION (only parsing).
Abbreviation Z_DEFAULT_STRATEGY := ZIface.Z_DEFAULT_STRATEGY (only parsing).
Abbreviation Z_FILTERED := ZIface.Z_FILTERED (only parsing).
Abbreviation Z_HUFFMAN_ONLY := ZIface.Z_HUFFMAN_ONLY (only parsing).
Abbreviation Z_RLE := ZIface.Z_RLE (only parsing).
Abbreviation Z_FIXED := ZIface.Z_FIXED (only parsing).


Definition O_RDONLY : Z := 0.  Definition O_WRONLY : Z := 1.  Definition O_CREAT : Z := 64.  Definition O_EXCL : Z := 128.
Definition O_TRUNC : Z := 512.  Definition O_APPEND : Z := 1024.  Definition O_NONBLOCK : Z := 2048.
Definition O_LARGEFILE : Z := 32768.
Definition O_CLOEXEC : Z := 524288.
Definition GZ_OPEN_PERM : Z := 438.    

 
 
Inductive gzmsg := GzNoMsg | GzMsg (blk : N) (bytes : list Z).
 
Inductive gzptr := GpBuf (q : Z) | GpAt (a : Z).


Inductive gzstrm := GzNoStrm
  | GzDef (z : ZIface.zstrm) (ds : DeflateState.deflate_state)
  | GzInf (z : ZIface.zstrm) (st : InflateState.inflate_state).

 
Record gzst := mkGz {
  gz_self : N;                   
  gz_have : Z; gz_next : Z; gz_pos : Z;             
  gz_mode : Z; gz_fd : Z;
  gz_path_blk : N; gz_path : list Z;                
  gz_size : Z; gz_want : Z;
  gz_in : option (N * list Z); gz_out : option (N * list Z);     
  gz_direct : Z; gz_junk : Z; gz_how : Z; gz_again : Z; gz_start : Z; gz_eof : Z; gz_past : Z;
  gz_level : Z; gz_strategy : Z; gz_reset : Z; gz_finish : Z;
  gz_skip : Z;
  gz_err : Z; gz_msg : gzmsg;
  gz_next_in : gzptr; gz_avail_in : Z;              
  gz_next_out : gzptr; gz_avail_out : Z;            
  gz_strm : gzstrm }.



Definition gz_oblk (b : option N) : list N := match b with Some b => [b] | None => [] end.
Definition gz_def_blks (ds : DeflateState.deflate_state) : list N :=
  DeflateState.ds_self_blk ds :: gz_oblk (DeflateState.ds_window_blk ds) ++ gz_oblk (DeflateState.ds_prev_blk ds)
  ++ gz_oblk (DeflateState.ds_head_blk ds) ++ gz_oblk (DeflateState.ds_pending_buf_blk ds).
Definition gz_inf_blks (st : InflateState.inflate_state) : list N :=
  InflateState.is_self_blk st :: gz_oblk (InflateState.is_window_blk st).
Definition gz_strm_blks (s : gzstrm) : list N :=
  match s with GzNoStrm => [] | GzDef _ ds => gz_def_blks ds | GzInf _ st => gz_inf_blks st end.
Definition gz_blks (g : gzst) : list N :=
  [gz_self g; gz_path_blk g]
  ++ match gz_in g with Some (b, _) => [b] | None => [] end
  ++ match gz_out g with Some (b, _) => [b] | None => [] end
  ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end
  ++ gz_strm_blks (gz_strm g).



Definition gz_u32 (v : Z) : Prop := 0 <= v < 2^32.
Definition gz_s32 (v : Z) : Prop := -2^31 <= v < 2^31.
Definition gz_s64 (v : Z) : Prop := -2^63 <= v < 2^63.
 
Definition GZ_OFF_MAX : Z := 2^63 - 1.


Definition gz_posbound (g : gzst) : Prop :=
  (0 <= gz_skip g /\ 0 <= gz_pos g + gz_have g) /\ gz_pos g + gz_skip g + gz_have g <= GZ_OFF_MAX.


Definition gz_bytes_ok (g : gzst) : Prop :=
  Forall (fun c => 0 < c < 256) (gz_path g)
  /\ match gz_msg g with GzMsg _ bs => Forall (fun c => 0 < c < 256) bs | GzNoMsg => True end
  /\ match gz_in g with Some (_, s) => Forall (fun c => 0 <= c < 256) s | None => True end
  /\ match gz_out g with Some (_, s) => Forall (fun c => 0 <= c < 256) s | None => True end.
Definition gz_ranges (g : gzst) : Prop :=
  gz_u32 (gz_have g) /\ gz_s64 (gz_pos g) /\ gz_s32 (gz_mode g) /\ gz_s32 (gz_fd g)
  /\ gz_u32 (gz_size g) /\ gz_u32 (gz_want g) /\ gz_s32 (gz_direct g) /\ gz_s32 (gz_junk g) /\ gz_s32 (gz_how g)
  /\ gz_s32 (gz_again g) /\ gz_s64 (gz_start g) /\ gz_s32 (gz_eof g) /\ gz_s32 (gz_past g)
  /\ gz_s32 (gz_level g) /\ gz_s32 (gz_strategy g) /\ gz_s32 (gz_reset g) /\ gz_s32 (gz_finish g)
  /\ gz_s64 (gz_skip g) /\ gz_s32 (gz_err g) /\ gz_u32 (gz_avail_in g) /\ gz_u32 (gz_avail_out g)
  /\ gz_bytes_ok g
  /\ gz_posbound g.      



Definition gz_in_live (g : gzst) : Z * Z :=
  match gz_next_in g with
  | GpBuf q => if gz_avail_in g =? 0 then (0, 0) else (q, q + gz_avail_in g)
  | GpAt _ => (0, 0)
  end.
Definition gz_out_live (g : gzst) : Z * Z :=
  if gz_mode g =? GZ_READ then (if 0 <? gz_have g then (gz_next g, gz_next g + gz_have g) else (0, 0))
  else match gz_strm g, gz_next_out g with
       | GzDef _ _, GpBuf q => (gz_next g, q)
       | _, _ => (0, 0)
       end.
Definition gz_slice (s : list Z) (lo hi : Z) : list Z := firstn (Z.to_nat (hi - lo)) (skipn (Z.to_nat lo) s).



Definition gz_set_self (v : N) (g : gzst) : gzst :=
  mkGz v (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g) (gz_want g)
    (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_have (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) v (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g) (gz_want g)
    (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_next (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) v (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g) (gz_want g)
    (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_pos (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) v (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g) (gz_want
    g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_mode (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) v (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g) (gz_want g)
    (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_fd (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) v (gz_path_blk g) (gz_path g) (gz_size g) (gz_want
    g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_path_blk (v : N) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) v (gz_path g) (gz_size g) (gz_want g)
    (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_path (v : list Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) v (gz_size g) (gz_want g)
    (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_size (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) v (gz_want g)
    (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_want (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g) v
    (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_in (v : option (N * list Z)) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) v (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_out (v : option (N * list Z)) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) v (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_direct (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) v (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_junk (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) v (gz_how g) (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_how (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) v (gz_again g) (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_again (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) v (gz_start g) (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_start (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) v (gz_eof g) (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_eof (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) v (gz_past g)
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_past (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g) v
    (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_level (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g)
    (gz_past g) v (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_strategy (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g)
    (gz_past g) (gz_level g) v (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_reset (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g)
    (gz_past g) (gz_level g) (gz_strategy g) v (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_finish (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g)
    (gz_past g) (gz_level g) (gz_strategy g) (gz_reset g) v (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_skip (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g)
    (gz_past g) (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) v (gz_err g) (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_err (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g)
    (gz_past g) (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) v (gz_msg g) (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_msg (v : gzmsg) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g)
    (gz_past g) (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) v (gz_next_in g)
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_next_in (v : gzptr) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g)
    (gz_past g) (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) v
    (gz_avail_in g) (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_avail_in (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g)
    (gz_past g) (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in
    g) v (gz_next_out g) (gz_avail_out g) (gz_strm g).
Definition gz_set_next_out (v : gzptr) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g)
    (gz_past g) (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in
    g) (gz_avail_in g) v (gz_avail_out g) (gz_strm g).
Definition gz_set_avail_out (v : Z) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g)
    (gz_past g) (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in
    g) (gz_avail_in g) (gz_next_out g) v (gz_strm g).
Definition gz_set_strm (v : gzstrm) (g : gzst) : gzst :=
  mkGz (gz_self g) (gz_have g) (gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g)
    (gz_want g) (gz_in g) (gz_out g) (gz_direct g) (gz_junk g) (gz_how g) (gz_again g) (gz_start g) (gz_eof g)
    (gz_past g) (gz_level g) (gz_strategy g) (gz_reset g) (gz_finish g) (gz_skip g) (gz_err g) (gz_msg g) (gz_next_in
    g) (gz_avail_in g) (gz_next_out g) (gz_avail_out g) v.
Definition gz_set_x (h n p : Z) (g : gzst) : gzst := gz_set_pos p (gz_set_next n (gz_set_have h g)).



Record gzmode := mkMode { gm_mode : Z; gm_level : Z; gm_strategy : Z; gm_direct : Z;
                          gm_excl : bool; gm_cloexec : bool; gm_nonblock : bool }.
Definition gm_init : gzmode := mkMode GZ_NONE Z_DEFAULT_COMPRESSION Z_DEFAULT_STRATEGY 0 false false false.
Fixpoint gz_scan (s : list Z) (g : gzmode) : option gzmode :=
  match s with
  | [] => Some g
  | c :: r =>
      if (48 <=? c) && (c <=? 57) then gz_scan r (mkMode (gm_mode g) (c - 48) (gm_strategy g) (gm_direct g)
                                                       (gm_excl g) (gm_cloexec g) (gm_nonblock g))
      else if c =? 114   then gz_scan r (mkMode GZ_READ (gm_level g) (gm_strategy g) (gm_direct g)
                                                     (gm_excl g) (gm_cloexec g) (gm_nonblock g))
      else if c =? 119   then gz_scan r (mkMode GZ_WRITE (gm_level g) (gm_strategy g) (gm_direct g)
                                                     (gm_excl g) (gm_cloexec g) (gm_nonblock g))
      else if c =? 97   then gz_scan r (mkMode GZ_APPEND (gm_level g) (gm_strategy g) (gm_direct g)
                                                    (gm_excl g) (gm_cloexec g) (gm_nonblock g))
      else if c =? 43   then None
      else if c =? 101   then gz_scan r (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g)
                                                     (gm_excl g) true (gm_nonblock g))
      else if c =? 120   then gz_scan r (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g)
                                                     true (gm_cloexec g) (gm_nonblock g))
      else if c =? 102   then gz_scan r (mkMode (gm_mode g) (gm_level g) Z_FILTERED (gm_direct g)
                                                     (gm_excl g) (gm_cloexec g) (gm_nonblock g))
      else if c =? 104   then gz_scan r (mkMode (gm_mode g) (gm_level g) Z_HUFFMAN_ONLY (gm_direct g)
                                                     (gm_excl g) (gm_cloexec g) (gm_nonblock g))
      else if c =? 82   then gz_scan r (mkMode (gm_mode g) (gm_level g) Z_RLE (gm_direct g)
                                                    (gm_excl g) (gm_cloexec g) (gm_nonblock g))
      else if c =? 70   then gz_scan r (mkMode (gm_mode g) (gm_level g) Z_FIXED (gm_direct g)
                                                    (gm_excl g) (gm_cloexec g) (gm_nonblock g))
      else if c =? 71   then gz_scan r (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (-1)
                                                    (gm_excl g) (gm_cloexec g) (gm_nonblock g))
      else if c =? 78   then gz_scan r (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g)
                                                    (gm_excl g) (gm_cloexec g) true)
      else if c =? 84   then gz_scan r (mkMode (gm_mode g) (gm_level g) (gm_strategy g) 1
                                                    (gm_excl g) (gm_cloexec g) (gm_nonblock g))
      else gz_scan r g                                    
  end.
Definition gz_mode_of (s : list Z) : option gzmode :=
  match gz_scan s gm_init with
  | None => None
  | Some g =>
      if gm_mode g =? GZ_NONE then None
      else if gm_mode g =? GZ_READ then
        (if gm_direct g =? 1 then None
         else if gm_direct g =? 0 then Some (mkMode GZ_READ (gm_level g) (gm_strategy g) 1 (gm_excl g)
                                                    (gm_cloexec g) (gm_nonblock g))
         else Some g)
      else if gm_direct g =? -1 then None
      else Some g
  end.
 
Definition gz_oflag (g : gzmode) : Z :=
  Z.lor (Z.lor O_LARGEFILE (Z.lor (if gm_cloexec g then O_CLOEXEC else 0) (if gm_nonblock g then O_NONBLOCK else 0)))
    (if gm_mode g =? GZ_READ then O_RDONLY
     else Z.lor (Z.lor O_WRONLY O_CREAT)
            (Z.lor (if gm_excl g then O_EXCL else 0) (if gm_mode g =? GZ_WRITE then O_TRUNC else O_APPEND))).



Definition gz_opened (self pblk : N) (path : list Z) (g : gzmode) (fd start : Z) : gzst :=
  let rd := gm_mode g =? GZ_READ in
  mkGz self 0 0 0 (if rd then GZ_READ else GZ_WRITE) fd pblk path 0 GZBUFSIZE None None
       (gm_direct g) (if rd then -1 else 0) (if rd then LOOK else 0) 0 (if rd then start else 0) 0 0
       (gm_level g) (gm_strategy g) 0 0 0 Z_OK GzNoMsg (GpAt 0) 0 (GpAt 0) 0 GzNoStrm.



Definition gz_reset_m (g : gzst) : gzst :=
  let rd := gz_mode g =? GZ_READ in
  mkGz (gz_self g) 0 (gz_next g) 0 (gz_mode g) (gz_fd g) (gz_path_blk g) (gz_path g) (gz_size g) (gz_want g)
       (gz_in g) (gz_out g) (gz_direct g) (if rd then -1 else gz_junk g) (if rd then LOOK else gz_how g) 0
       (gz_start g) (if rd then 0 else gz_eof g) 0 (gz_level g) (gz_strategy g)
       (if rd then gz_reset g else 0) (if rd then gz_finish g else 0) 0 Z_OK GzNoMsg
       (gz_next_in g) 0 (gz_next_out g) (gz_avail_out g) (gz_strm g).



Definition gz_set_errmsg (e : Z) (m : gzmsg) (g : gzst) : gzst := gz_set_msg m (gz_set_err e g).
Definition gz_error_m (g : gzst) (err : Z) (msg : option (list Z)) (alloc : option N) : gzst :=
  match msg with
  | None => gz_set_errmsg err GzNoMsg g
  | Some s =>
      if err =? Z_MEM_ERROR then gz_set_errmsg err GzNoMsg g                  
      else match alloc with
           | None => gz_set_errmsg Z_MEM_ERROR GzNoMsg g                      
           | Some b => gz_set_errmsg err (GzMsg b (gz_path g ++ [58; 32] ++ s)) g      
           end
  end.
 
Definition gz_msg_size (g : gzst) (s : list Z) : Z := Z.of_nat (length (gz_path g)) + Z.of_nat (length s) + 3.
 
Definition gz_msg_freed (g : gzst) : option N :=
  match gz_msg g with GzMsg b _ => if gz_err g =? Z_MEM_ERROR then None else Some b | GzNoMsg => None end.
