(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzI.IRepS — gzio's full inflate-state relation in srep_inf's form (          , gzio H1d D4; DRAFT,          
      route (i): srep_infP / srep_infA ported onto gzio, the line's spec/zmodel state)

    The line's DUA/Zi/ZiRepA.srep_infA_at_hz minus what is the dsl's (its block map / allocator ids, the header-id map,
    the hooks' header, AddrA's constants), over any segment list and gzio's constants:
    - the z_stream's PRIVATE 64 bytes ([zsprivS]; gzio's gz layer already holds the public part, zs_head): msg (an
      address [msgok] allows for the state's code: on gzio's ASan image codes 23..25 have two strings, as J6A/MsgA on
      the dsl's), the state pointer, zalloc / zfree, opaque 0, adler; data_type and its pad are any 8 bytes (core
      change 3,                 after inflateInit2 that word is still gz_open's malloc junk, and neither gzio nor R0
      reads it);
    - the block: J6S/ISLayout's scalars, the lens / work / codes arrays and the window as E1/MemRel cells (the line's
      exact layout, so HNE-2's ported walks read it as they stand);
    - ZiRepA's isk_ranges / wr / apart / inv over gzio's placement [placed]; no shadow conjunct (gzio's ASan walks
      read the shadow of a live chunk through the runtime's ART);
    - the image bound is a predicate [placed a n] on each allocation [a, a + n) (              ): plain's mallocng may
      place a block below the image (GzEnvLaws.law_heap_img, port-small), so the plain instance takes the line's
      plain isk_inv form (DU/Zi/ZiRepU: [0 < a /\ (a + n <= img_lo \/ img_hi <= a)]); the ASan one [img_hi <= a];
    - gzio's state facts (pc-inflate        item 1 (a)): no gzip header record ([is_head s = 0], R0's Part D
      carrier), wrap 6 (inflateInit2(15 + 16): the zlib-header arm is dead), mode never SYNC (gzio never calls
      inflateSync); D1 / D2 establish them, inflate keeps them;
    - the state is held up to never-written bytes ([srepS]: an exact twin s' with InflateIeq.SEQ s s', the srep_inf
      twin form);
    - the model state's call invariants are one predicate, [smodS] (core change 4,                /         UI, WCL,
      bits <= 39, InflateCarDef.LXSw);
    - the model stream's u64 fields are one predicate, [zrngS] (core change 5,                 adler and both
      totals). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.Cells ubsan_halts.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface
  ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateIeq
  Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflateCarDef.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.E1.MemRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.J6S.ISLayout.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section RepS.
Context {fx : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.PropExec.FPState}.
Variable segs : list Segment.
Variables (LF DF zc zf : Z).
(** [placed a n]: an allocation [a, a + n) sits where the image's walks allow (apart from the image) *)
Variable placed : Z -> Z -> Prop.
Variable msgok : Z -> Z -> Prop.

Definition IS_SIZE_S : Z := ISLayout.isl_SIZE.

(** the model stream's u64 fields, as ONE predicate (core change 5,                M4: the walk's zcall_ok needs the
    totals in u64; the reset sets them to 0 and inflate keeps them by InflateCall.inflate_p_post's zret_ok) *)
Definition zrngS (z : zstrm) : Prop :=
  0 <= zs_adler z < 2^64 /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64.

(** the z_stream's private 64 bytes at [pv + 48] *)
Definition zsprivS (m : mem) (pv S : Z) (z : zstrm) : Prop :=
  (exists msgp jdt jrs, msgok (zs_msg z) msgp
     /\ rw_cells segs m (pv + 48) [C8 (wz msgp); C8 (wz S); C8 (wz zc); C8 (wz zf); C8 (wz 0);
                                    CB 8 jdt; C8 (wz (zs_adler z)); CB 8 jrs])
  /\ zrngS z.

(** ZiRepA's isk_rangesA, word for word *)
Definition isk_rangesS (s : inflate_state) : Prop :=
  HEAD <= is_mode s <= SYNC
  /\ -2^31 <= is_last s < 2^31 /\ -2^31 <= is_wrap s < 2^31 /\ -2^31 <= is_havedict s < 2^31
  /\ -2^31 <= is_flags s < 2^31 /\ 0 <= is_dmax s < 2^32 /\ 0 <= is_check s < 2^64 /\ 0 <= is_total s < 2^64
  /\ 0 <= is_wbits s < 2^32 /\ 0 <= is_wsize s < 2^32 /\ 0 <= is_whave s < 2^32 /\ 0 <= is_wnext s < 2^32
  /\ 0 <= is_hold s < 2^64 /\ 0 <= is_bits s < 2^32
  /\ 0 <= is_length s < 2^32 /\ 0 <= is_offset s < 2^32 /\ 0 <= is_extra s < 2^32
  /\ match is_lencode s with CDyn ofs => 0 <= ofs < 1444 | _ => True end
  /\ match is_distcode s with CDyn ofs => 0 <= ofs < 1444 | _ => True end
  /\ 0 <= is_lenbits s < 2^32 /\ 0 <= is_distbits s < 2^32
  /\ 0 <= is_ncode s < 2^32 /\ 0 <= is_nlen s < 2^32 /\ 0 <= is_ndist s < 2^32 /\ 0 <= is_have s < 2^32
  /\ 0 <= is_next s <= 1444
  /\ -2^31 <= is_sane s < 2^31 /\ -2^31 <= is_back s < 2^31 /\ 0 <= is_was s < 2^32
  /\ (forall i, 0 <= i < 320 -> 0 <= arr_get (is_lens s) i < 2^16)
  /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (is_work s) i < 2^16)
  /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes s) i < 2^32)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)
  /\ is_bits s < 64 /\ is_hold s < 2 ^ is_bits s.

(** writable; pairwise disjoint (ZiRepA's isk_wrA / isk_apartA over [segs]; of the z_stream only the private part:
    gzio's gz layer holds the public part's cells, writability included) *)
Definition isk_wrS (m : mem) (s : inflate_state) (S W pv : Z) : Prop :=
  wr_at segs m S IS_SIZE_S /\ (W <> 0 -> wr_at segs m W (arr_len (is_window s))) /\ wr_at segs m (pv + 48) 64.
Definition isk_apartS (pv S W : Z) (s : inflate_state) : Prop :=
  (pv + 112 <= S \/ S + IS_SIZE_S <= pv)
  /\ (W <> 0 -> (pv + 112 <= W \/ W + arr_len (is_window s) <= pv) /\ (S + IS_SIZE_S <= W \/ W + arr_len (is_window s) <= S)).

(** placement and the window facts the code reads (ZiRepA's isk_invA with gzio's placement, no amem_rng) *)
Definition isk_invS (s : inflate_state) (S W pv : Z) : Prop :=
  S mod 8 = 0 /\ placed S IS_SIZE_S /\ S + IS_SIZE_S <= 2^47
  /\ placed pv 112 /\ pv mod 8 = 0 /\ pv + 112 <= 2^47
  /\ (W = 0 <-> is_window_blk s = None)
  /\ (W <> 0 -> 0 <= is_wbits s <= 23 /\ arr_len (is_window s) = 2 ^ is_wbits s
                /\ placed W (arr_len (is_window s)) /\ W + arr_len (is_window s) <= 2^47)
  /\ (is_wsize s = 0 \/ (W <> 0 /\ is_wsize s = arr_len (is_window s)))
  /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s /\ is_whave s <= is_wsize s)
  /\ (is_wsize s <> 0 -> is_whave s < is_wsize s -> is_wnext s = is_whave s).

(** the exact part at the block / window addresses [S] / [W], the stream at [pv] *)
Definition srepS_at (m : mem) (pv : Z) (z : zstrm) (s : inflate_state) (S W : Z) : Prop :=
  zsprivS m pv S z
  /\ is_head s = 0 /\ is_wrap s = 6 /\ is_mode s <> SYNC
  /\ ISLayout.isl_scalars segs LF DF m S (ISLayout.ISP pv W) s
  /\ MemRel.cells segs m (S + 168) 2 2 320 (arr_get (is_lens s))
  /\ MemRel.cells segs m (S + 808) 2 2 288 (arr_get (is_work s))
  /\ MemRel.cells segs m (S + 1384) 4 4 1444 (arr_get (is_codes s))
  /\ (W <> 0 -> MemRel.cells segs m W 1 1 (arr_len (is_window s)) (arr_get (is_window s)))
  /\ isk_rangesS s /\ isk_wrS m s S W pv /\ isk_apartS pv S W s /\ isk_invS s S W pv.

(** the MODEL state's call invariants, as ONE predicate (so a new one changes no destruct pattern):
    - InflateInvCall.UI and InflateInvW.WCL: inflate's post needs them (pc-inflate        item 2);
    - [is_bits s <= 39]: with UI it gives InflateInvC.UIc, the walk's SAFE (              );
    - InflateCarDef.LXSw: LXN's five clauses and BKm's, the walk's LXS4 off SYNC (              ; the light carrier
      file, not InflateLxsFrame's closure).
    D1 / D2 establish them, inflate keeps them. *)
Definition smodS (s : inflate_state) : Prop :=
  InflateInvCall.UI s /\ InflateInvW.WCL s /\ is_bits s <= 39 /\ InflateCarDef.LXSw s.

(** the twin form: memory holds an exact twin of [s], equal but for never-written bytes; the model state keeps
    [smodS] *)
Definition srepS (m : mem) (pv : Z) (z : zstrm) (s : inflate_state) (S W : Z) : Prop :=
  smodS s /\ exists s' : inflate_state, InflateIeq.SEQ s s' /\ srepS_at m pv z s' S W.

End RepS.
