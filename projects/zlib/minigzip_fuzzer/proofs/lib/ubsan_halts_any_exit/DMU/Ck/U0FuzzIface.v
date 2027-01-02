(* RELOCATED Tgt_minigzip_fuzzer_ubsan -> Tgt_minigzip_fuzzer_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export] *)
(* RELOCATED Tgt_checksum_fuzzer_ubsan -> Tgt_minigzip_fuzzer_ubsan (cross-target law cku2du) by                                       from                                  + SPEC                                                       literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
 *)
(* PORTED by                                  port-file --from zu0 --to nu0 from
   Addresses/idents were rewritten mechanically; see the port report. *)
(* [comment removed for export]


































 *)

(*         (E14, 2026-10-30,             's ruling C1): U0_crc32_z_stmt / U0_crc32_stmt take the two-sided input premise
   (see CkStmtDU). Edited here by hand: the relocation tool and its source named above are not on this host. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 b7b9f5f6d7c1d811c10db55983267b6f, map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare Frame RefMemcpyLib FuzzMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU.Ck Require Import U0FuzzBase.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Section FXG. Context {fx : FPState}.

(** frame sizes *)
(* DCE: removed Definition U0_CRC_FR *)
(* DCE: removed Definition U0_ADL_FR *)

(* ========================================================================= *)
(** ** crc32_z  (0x14508 .. 0x14c80), wrapper crc32 (0x14c84: zext.w a2; j crc32_z) *)
(* ========================================================================= *)

(** main arm: buf <> NULL *)
Definition U0_crc32_z_stmt : Prop :=
  forall regs m rom (retw : word) (usp c adr len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 c -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    0 <= c < 2 ^ 64 -> 1 <= adr -> 0 <= len -> adr + len < 2 ^ 64 -> 112 <= usp < 2 ^ 64 ->
    store_ok USEGS m (Z_to_bv 64 (usp - 112)) 112 = true ->
    (1 <= len -> adr + len <= usp - 112 \/ usp <= adr) ->
    img_ok m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps USEGS (mkst regs ((waddr! AddrU.f_crc32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_z_model adr c (bytes_at USEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 112), 112%Z)].

(** NULL arm: the prologue spills first, then [beqz a1] returns 0 through the epilogue *)
Definition U0_crc32_z_null_stmt : Prop :=
  forall regs m rom (retw : word) (usp : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 11 = Z_to_bv 64 0 ->
    112 <= usp < 2 ^ 64 ->
    store_ok USEGS m (Z_to_bv 64 (usp - 112)) 112 = true ->
    exists r m',
      msteps USEGS (mkst regs ((waddr! AddrU.f_crc32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 0
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 112), 112%Z)].

(** the wrapper [crc32(crc, buf, len) = crc32_z(crc, buf, (uInt)len)]:
    a2 holds any 64-bit [v]; the length used is [len = v mod 2^32] *)
Definition U0_crc32_stmt : Prop :=
  forall regs m rom (retw : word) (usp c adr v len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 c -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 v ->
    0 <= v < 2 ^ 64 -> v mod 2 ^ 32 = len ->
    0 <= c < 2 ^ 64 -> 1 <= adr -> adr + len < 2 ^ 64 -> 112 <= usp < 2 ^ 64 ->
    store_ok USEGS m (Z_to_bv 64 (usp - 112)) 112 = true ->
    (1 <= len -> adr + len <= usp - 112 \/ usp <= adr) ->
    img_ok m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps USEGS (mkst regs ((waddr! AddrU.f_crc32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_z_model adr c (bytes_at USEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 112), 112%Z)].

Definition U0_crc32_null_stmt : Prop :=
  forall regs m rom (retw : word) (usp : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 11 = Z_to_bv 64 0 ->
    112 <= usp < 2 ^ 64 ->
    store_ok USEGS m (Z_to_bv 64 (usp - 112)) 112 = true ->
    exists r m',
      msteps USEGS (mkst regs ((waddr! AddrU.f_crc32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 0
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 112), 112%Z)].

(* ========================================================================= *)
(** ** adler32_z (0x14e80 .. 0x153ac), wrapper adler32 (0x153b0: zext.w a2; j adler32_z) *)
(* ========================================================================= *)

(** main arm: buf <> NULL *)
Definition U0_adler32_z_stmt : Prop :=
  forall regs m rom (retw : word) (usp a adr len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    0 <= a < 2 ^ 64 -> 1 <= adr -> 0 <= len -> adr + len < 2 ^ 64 -> 128 <= usp < 2 ^ 64 ->
    store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true ->
    (1 <= len -> adr + len <= usp - 128) ->
    img_ok m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps USEGS (mkst regs ((waddr! AddrU.f_adler32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at USEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 128), 128%Z)].

(** NULL arm with len = 0 (the harness's [adler32(0L, Z_NULL, 0)]): the prologue
    spills first, then returns 1 through the epilogue *)
Definition U0_adler32_z_null_stmt : Prop :=
  forall regs m rom (retw : word) (usp : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 11 = Z_to_bv 64 0 -> getr regs 12 = Z_to_bv 64 0 ->
    128 <= usp < 2 ^ 64 ->
    store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true ->
    exists r m',
      msteps USEGS (mkst regs ((waddr! AddrU.f_adler32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 1
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 128), 128%Z)].

Definition U0_adler32_stmt : Prop :=
  forall regs m rom (retw : word) (usp a adr v len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 v ->
    0 <= v < 2 ^ 64 -> v mod 2 ^ 32 = len ->
    0 <= a < 2 ^ 64 -> 1 <= adr -> adr + len < 2 ^ 64 -> 128 <= usp < 2 ^ 64 ->
    store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true ->
    (1 <= len -> adr + len <= usp - 128) ->
    img_ok m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps USEGS (mkst regs ((waddr! AddrU.f_adler32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at USEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 128), 128%Z)].

Definition U0_adler32_null_stmt : Prop :=
  forall regs m rom (retw : word) (usp : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 11 = Z_to_bv 64 0 -> getr regs 12 = Z_to_bv 64 0 ->
    128 <= usp < 2 ^ 64 ->
    store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true ->
    exists r m',
      msteps USEGS (mkst regs ((waddr! AddrU.f_adler32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 1
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 128), 128%Z)].

(* ========================================================================= *)
(* [comment removed for export] *)
(* ========================================================================= *)

(* pc-inflate U5 (b), 2026-11-04: minigzip-ubsan has no combine functions; their statements are dropped.
(** crc32_combine(crc1, crc2, len2) = multmodp(x2nmodp(len2, 3), crc1) ^ (crc2 & 0xffffffff);
    reads x2n_table; [len2] is signed (non-negative here, else x2nmodp diverges) *)
Definition U0_crc32_combine_stmt : Prop :=
  forall regs m rom (retw : word) (crc1 crc2 len2 : Z),
    getr regs 1 = retw -> ret_ok retw ->
    getr regs 10 = Z_to_bv 64 crc1 -> getr regs 11 = Z_to_bv 64 crc2 -> getr regs 12 = Z_to_bv 64 len2 ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
    img_ok m ->
    exists r,
      msteps USEGS (mkst regs ((waddr! AddrU.f_crc32_combine) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine crc1 crc2 len2)
      /\ keeps_cs regs r.

(** crc32_combine_gen(len2) = x2nmodp(len2, 3); reads x2n_table *)
Definition U0_crc32_combine_gen_stmt : Prop :=
  forall regs m rom (retw : word) (len2 : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 10 = Z_to_bv 64 len2 ->
    0 <= len2 < 2 ^ 63 ->
    img_ok m ->
    exists r,
      msteps USEGS (mkst regs ((waddr! AddrU.f_crc32_combine_gen) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine_gen len2)
      /\ keeps_cs regs r.

(** crc32_combine_op(crc1, crc2, op) = multmodp(op, crc1) ^ (crc2 & 0xffffffff);
    [op mod 2^32 <> 0] or multmodp's loop does not terminate *)
Definition U0_crc32_combine_op_stmt : Prop :=
  forall regs m rom (retw : word) (crc1 crc2 op : Z),
    getr regs 1 = retw -> ret_ok retw ->
    getr regs 10 = Z_to_bv 64 crc1 -> getr regs 11 = Z_to_bv 64 crc2 -> getr regs 12 = Z_to_bv 64 op ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
    exists r,
      msteps USEGS (mkst regs ((waddr! AddrU.f_crc32_combine_op) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine_op crc1 crc2 op)
      /\ keeps_cs regs r.

(** adler32_combine(adler1, adler2, len2); reads the u64 reciprocal at 0x119e0;
    [len2] signed, non-negative here *)
Definition U0_adler32_combine_stmt : Prop :=
  forall regs m rom (retw : word) (a1 a2 len2 : Z),
    getr regs 1 = retw -> ret_ok retw ->
    getr regs 10 = Z_to_bv 64 a1 -> getr regs 11 = Z_to_bv 64 a2 -> getr regs 12 = Z_to_bv 64 len2 ->
    0 <= a1 < 2 ^ 64 -> 0 <= a2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
    img_ok m ->
    exists r,
      msteps USEGS (mkst regs ((waddr! AddrU.f_adler32_combine) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_combine_model a1 a2 len2)
      /\ keeps_cs regs r.
*)
End FXG.
