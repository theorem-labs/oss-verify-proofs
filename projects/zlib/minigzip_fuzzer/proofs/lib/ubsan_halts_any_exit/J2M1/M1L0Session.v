(** * J2M1.M1L0Session — M1's session class at level 0 (deflate_stored, any strategy): the invariant and the three
      obligations, STATEMENTS r0 (pc-inflate, 2026-11-03, TL 05:04Z item 3)

    The class and the face are        's ([M1ClsHR.m1_l0_b], [M1ClsHR.M1_face_L0]).  The shape is SF0's: start,
    keep, end over [sess_face_cls].  The ended state is M1Session's [m1_ended] (so [sess_end] is        's
    [M1End.m1_end]); the FINISH_STATE fin / dead states are M1Session's too.  The level-0 states are mine:
    - [m1_init0]: deflateInit2 done at level 0, no call yet;
    - [m1_open0]: the header is out, then non-final stored blocks [blks]; everything consumed is either in a block
      or in the window's pending tail [block_start, strstart) (SwWin's [WinInv]: the window is the last strstart
      bytes consumed); the writer is byte-aligned (every stored block ends with bi_windup);
    - [m1_closing0]: dst_tail's finish_started: the final stored block is out, FINISH_STATE, the trailer waits.
    At level 0 a stored block is its 5-byte header (ZReproL0.zr_stored_hdr) and its bytes, from a byte boundary. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Checksum Chunk ZBitsOut BwStream Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import ZRepro DeclIface SwWin SwTally SwInv SwEv SwStep RtSession.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZReproL0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require Import M1Session M1ClsHR M1Tail.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Stored blocks at a byte boundary *)

Definition st_enc (last : Z) (dat : list Z) : list Z := ZReproL0.zr_stored_hdr last (zlen dat) ++ dat.

(** The non-final blocks, in order. *)
Definition st_body (blks : list (list Z)) : list Z := concat (map (st_enc 0) blks).

Definition st_blk_ok (dat : list Z) : Prop := zlen dat < 65536 /\ Forall (fun b => 0 <= b < 256) dat.

(** ** 2. The level-0 configuration *)

(** gzio's geometry (windowBits 15, memLevel 8), at level 0.  min_block = min(65531, 32768) = 32768. *)
Definition m1_cfg0 (g : DeflGeom) : Prop :=
  GeomOk2 g 15 15 /\ dg_level g = 0 /\ dg_pending_buf_size g = 65536 /\ dg_sym_end g = 49149
  /\ dg_w_bits g = 15.

(** ** 3. The level-0 session states *)

Definition m1_init0 (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  d_status t = (if Z.eqb wbits 31 then GZIP_STATE else INIT_STATE)
  /\ d_wrap t = m1_wrap wbits
  /\ fed = [] /\ zs_in (d_strm t) = [] /\ zs_done (d_strm t) = [] /\ zs_out (d_strm t) = []
  /\ ts_bw (d_ts t) = mkBW [] 0 0
  /\ WinInv (d_cfg t) 0 (d_ls t) (d_strm t)
  /\ ls_blockstart (d_ls t) = 0 /\ ls_lookahead (d_ls t) = 0
  /\ CkInv (m1_wrap wbits) (d_strm t)
  /\ m1_cfg0 (d_cfg t).

Definition m1_open0 (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr blks slid,
    m1_hdr_ok wbits hdr
    /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    (* the stream so far: the header and the non-final stored blocks, byte-aligned *)
    /\ zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t)) = hdr ++ st_body blks
    /\ bw_valid (ts_bw (d_ts t)) = 0 /\ bw_buf (ts_bw (d_ts t)) = 0
    /\ Forall st_blk_ok blks
    (* what the blocks hold: everything consumed before the window's pending tail *)
    /\ concat blks = firstn (Z.to_nat (slid + ls_blockstart (d_ls t))) (zs_done (d_strm t))
    /\ WinInv (d_cfg t) slid (d_ls t) (d_strm t)
    /\ 0 <= ls_blockstart (d_ls t) <= ls_strstart (d_ls t) /\ ls_lookahead (d_ls t) = 0
    /\ CkInv (m1_wrap wbits) (d_strm t)
    /\ zs_done (d_strm t) ++ zs_in (d_strm t) = fed
    /\ m1_cfg0 (d_cfg t).

Definition m1_closing0 (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr blks fin,
    m1_hdr_ok wbits hdr
    /\ d_status t = FINISH_STATE /\ d_wrap t = m1_wrap wbits
    /\ zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t)) = hdr ++ st_body blks ++ st_enc 1 fin
    /\ bw_valid (ts_bw (d_ts t)) = 0 /\ bw_buf (ts_bw (d_ts t)) = 0
    /\ Forall st_blk_ok (blks ++ [fin])
    /\ concat blks ++ fin = fed
    /\ ls_lookahead (d_ls t) = 0 /\ zs_in (d_strm t) = [] /\ zs_done (d_strm t) = fed
    /\ zs_totalin (d_strm t) = zlen fed /\ CkInv (m1_wrap wbits) (d_strm t)
    /\ m1_cfg0 (d_cfg t).

(** r1: in        's kit shape (init \/ open \/ closing \/ fin \/ dead), with level 0's open and closing states in
    the open slot, so the kit's FINISH_STATE keeps (fin, dead, and M1Session's closing, which a level-0 session never
    reaches) serve as they stand.  r2 (2026-11-03 08:3xZ): on        's [M1Tail.inv_ioc] at [C := m1_closing], the
    same predicate as M1Kit r1's [inv_io], which M1Kit r2 moved out. *)
Definition m1_opc0 (wbits : Z) (t : DSt) (fed : list Z) : Prop := m1_open0 wbits t fed \/ m1_closing0 wbits t fed.
Definition m1_inv0 : Z -> DSt -> list Z -> Prop := inv_ioc m1_init0 m1_opc0 m1_closing.

(** ** 4. The three obligations and the face *)

Definition M1_start0 : Prop := sess_start_cls m1_inv0 m1_l0_b true.
Definition M1_keep0 : Prop := sess_keep m1_op m1_inv0 m1_ended.

Theorem m1_face_l0_of : M1_start0 -> M1_keep0 -> M1_end -> M1_face_L0.
Proof. exact (sess_face_cls m1_op m1_inv0 m1_ended m1_l0_b true). Qed.
