(*                              r2 SITE CONSTANTS of the stage_bytes family, UBSan (DU) TWIN (        R3,    ,    ) of
                                   (      , md5         ; module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.stage_consts_r2).
   11-15                                       (P_STAGE_BYTES, STAGE_DEPTHP) and                          (scr_cap); the UBSan
   11-15 depth                      l.39. The text is the plain twin's word for word except AddrU and the UBSan depth:
   r2 UBSan pin                      (                         , symbol + offset): stage_bytes+0x0 [add sp,sp,-48] (48-byte
   frame); its callees dsl_u8 (+0x28, +0x8c, +0x98: leaf, no frame), dsl_hget (+0x68: 32-byte frame, calls the leaf dsl_u8),
   dsl_fill (+0xc4: leaf), dsl_take (+0xdc: 48-byte frame, calls the leaf dsl_u8 at dsl_take+0x24 / +0x30), memcpy (+0xfc:
   leaf); no jalr, no UBSan handler call. So STAGE_DEPTHP = 48 + max (32, 48) = 96 (plain r2: 80), as           and          
   measured and as 11-15 UBSan H_stage.v l.39. Definitions only. *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Open Scope Z_scope.

Definition P_STAGE_BYTES : Z := AddrU.f_stage_bytes.
Definition STAGE_DEPTHP : Z := 96.          (** r2 UBSan: own frame 48 + dsl_take's 48 (dsl_u8, dsl_fill, memcpy: leaves; dsl_hget 32) *)

(** the three scratch buffers by index: capacity (the model's [cap] argument of stageD) *)
Definition scr_cap (i : nat) : N := match i with O => SC_IN | 1%nat => SC_OUT | _ => SC_DICT end.
