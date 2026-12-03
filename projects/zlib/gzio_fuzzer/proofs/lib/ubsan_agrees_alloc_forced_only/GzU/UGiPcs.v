(* SPDX-License-Identifier: MIT *)
(** * GzU.UGiPcs — U4: the callee entries the read side's plain machine kits name as constants, on the UBSan image

    GzI/GiKit (GI_INFLATERESET2, GI_INFLATEEND), GzR/RLook (GI_FREE, GZ_ERROR_FN), GzR/RAvail (GI_READ) and
    GzR/RRead (GI_MEMCPY) state these at the plain link.  A U4 file that imports such a kit imports this file after
    it, so these names are the UBSan entries.  inflate's own walks on the UBSan image are
    U1 / U3's; the read side only calls them, by contract. *)

From Stdlib Require Import ZArith.
Local Open Scope Z_scope.

Definition GI_INFLATERESET2 : Z := 0x19cf0.
Definition GI_INFLATEEND : Z := 0x1c950.
Definition GI_FREE : Z := 0x27eb8.
Definition GZ_ERROR_FN : Z := 0x17c8c.
Definition GI_READ : Z := 0x2fb94.
Definition GI_MEMCPY : Z := 0x2f040.
Definition GI_MALLOC : Z := 0x27ff8.
Definition GI_INFLATEINIT2_ : Z := 0x19e14.

(** The read side's own entries, which each GzR kit states in its own file. *)
Definition GZ_RDAPI : Z := 0x18748.
Definition GZ_RD : Z := 0x18884.
Definition GZ_FREAD : Z := 0x18ab0.
Definition GZ_GETC : Z := 0x18bb8.
Definition GZ_GETC_ : Z := 0x18c9c.
Definition GZ_UNGETC : Z := 0x18ca0.
Definition GZ_LOOK : Z := 0x18e94.
Definition GZ_GETS : Z := 0x19260.
Definition GZ_FETCH : Z := 0x1946c.
Definition GZ_DIRECT : Z := 0x195b8.
Definition GZ_CLOSE_R : Z := 0x1968c.
Definition GZ_AVAIL : Z := 0x19a54.
(** UBSan only: gz_load and gz_skip are functions of their own (GzPcU's GZ_LOAD_PC_U / GZ_SKIP_PC_U). *)
