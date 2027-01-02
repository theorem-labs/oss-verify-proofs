(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_Cost.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_Cost.v from live:BOBGzDAB/DAB_Cost.v, source md5                                  *)
(** * GzDAB.DAB_Cost — the W credit of the B arms (port-design-2,           )

    B's deflate top targets A's GzDAA.DAA_Stmt4.deflate_in_cpsG4 at bosegs (team            , target (i)): A's W
    credit (A.Zg_defl_ifaceA's za_W / za_wpre / za_wpost, each strategy's forced flag).  B's own Zg_defl_ifaceA still
    has the older credit, so these are image-free copies of A's text under zb_ names (the lineages stay separate);
    a B twin of A's definitions with the same bodies is convertible with them.  deflate's own forced flag
    ([defl_forced_core] on A) is a parameter [FO] of the deflateParams statement (DAB_ParStmt), so B's deflate top
    supplies its own. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDP.DP_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** A.Zg_defl_ifaceA's za_W / za_wpre / za_wpost *)
Definition zb_W (d : deflate_state) : Z :=
  ds_sym_next d / 3 + ds_lookahead d + cs_avail_in (ds_strm d) + ds_match_available d.
Definition zb_wpre (d : deflate_state) (fo : Z) : Z :=
  (3 * zb_W d + 3 * (ds_lit_bufsize d - 1) * fo + (ds_lit_bufsize d - 2)) / (ds_lit_bufsize d - 1).
Definition zb_wpost (d d' : deflate_state) (fo : Z) : Z :=
  (3 * (zb_W d - zb_W d') + 3 * (ds_lit_bufsize d - 1) * fo) / (ds_lit_bufsize d - 1).

(** A.Zg_defl_ifaceA's tail_forced / loop_forced / huff_forced / rle_forced *)
Definition zb_tail_forced (t : deflate_state) (flush : Z) : Z :=
  if (flush =? Z_FINISH) || negb (ds_sym_next t =? 0) then 1 else 0.
Definition zb_loop_forced (r : deflate_state * option block_state) (pre : deflate_state -> deflate_state) (flush : Z) : Z :=
  match snd r with Some _ => 0 | None => zb_tail_forced (pre (fst r)) flush end.
Definition zb_huff_forced (d : deflate_state) (flush : Z) : Z :=
  zb_loop_forced (deflate_huff_loop (lz_fuel d) d flush) (fun s => set_insert s 0) flush.
Definition zb_rle_forced (d : deflate_state) (flush : Z) : Z :=
  zb_loop_forced (deflate_rle_loop (lz_fuel d) d flush) (fun s => set_insert s 0) flush.

(** GzDAA.DAA_Iface's ZA_HUFF_COSTG / ZA_RLE_COSTG *)
Definition ZB_HUFF_COSTG (d : deflate_state) (flush : Z) : Z := zb_wpre d (zb_huff_forced d flush).
Definition ZB_RLE_COSTG (d : deflate_state) (flush : Z) : Z := zb_wpre d (zb_rle_forced d flush).

(** GzDAA.DAA_ParStmt's dparams_forced / ZA_DPARAMS_COSTG, with deflate's forced flag [FO] a parameter *)
Definition zb_dparams_forced (FO : deflate_state -> Z -> Z) (s : deflate_state) (level strategy : Z) : Z :=
  if deflateStateCheck s then 0
  else if (dp_level level <? 0) || (9 <? dp_level level) || (strategy <? 0) || (Z_FIXED <? strategy) then 0
  else if dparams_flushes s (dp_level level) strategy then FO s Z_BLOCK else 0.
Definition ZB_DPARAMS_COSTG (FO : deflate_state -> Z -> Z) (d : deflate_state) (level strategy : Z) : Z :=
  zb_wpre d (zb_dparams_forced FO d level strategy).
