(* RELOCATED Tgt_minigzip_fuzzer_ubsan -> Tgt_minigzip_fuzzer_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]










 *)
(*         (E14, 2026-10-30,             's ruling C1): DU_crc32_z_stmt / DU_crc32_stmt take the two-sided input premise
   `adr + len <= usp - 112 \/ usp <= adr` (the adler32 statement's form), so deflate's read_buf can pass its window. Edited
   here by hand: the relocation tool and its source named above are not on this host. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 b7b9f5f6d7c1d811c10db55983267b6f, map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare Frame RefMemcpyLib FuzzMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Abbreviation DSEGS := Tgt_minigzip_fuzzer_ubsan.M.loaded_segments.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** entry pcs and frame sizes on U *)
(* pc-inflate U5 (b), 2026-11-04: minigzip-ubsan has no adler32_combine / crc32_combine* (           fdiff ONLY_A), so
   their entries, statements and record fields are dropped; the rodata window starts at adler32_z's first datum (the
   dsl build's a_adler32_combine_1 is the same datum, shared by both functions there). *)
Definition DU_CRC32_Z : Z := AddrU.f_crc32_z.        Definition DU_CRC32 : Z := AddrU.f_crc32.
Definition DU_ADLER32_Z : Z := AddrU.f_adler32_z.      Definition DU_ADLER32 : Z := AddrU.f_adler32.
Definition DU_CRC_FR : Z := 112.
Definition DU_ADL_FR : Z := 128.

(** the read-only window the walks read through the overlay (must be pristine) *)
Definition DU_RO_LO : Z := AddrU.a_adler32_z_1.
Definition DU_RO_HI : Z := AddrU.a_inflate_1.
Definition img_okDU (m : word -> option byte) : Prop :=
  forall i, (DU_RO_LO <= i < DU_RO_HI)%Z -> m (Z_to_bv 64 i) = None.

(* ========================================================================= *)
(** ** crc32_z (frame 112), wrapper crc32 (zext.w a2; j crc32_z)                *)
(* ========================================================================= *)
Definition DU_crc32_z_stmt : Prop :=
  forall regs m rom (retw : word) (usp c adr len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 c -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    0 <= c < 2 ^ 64 -> 1 <= adr -> 0 <= len -> adr + len < 2 ^ 64 -> 112 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 112)) 112 = true ->
    (1 <= len -> adr + len <= usp - 112 \/ usp <= adr) ->
    img_okDU m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn DSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrU.f_crc32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_z_model adr c (bytes_at DSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 112), 112%Z)].

Definition DU_crc32_z_null_stmt : Prop :=
  forall regs m rom (retw : word) (usp : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 11 = Z_to_bv 64 0 ->
    112 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 112)) 112 = true ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrU.f_crc32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 0
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 112), 112%Z)].

Definition DU_crc32_stmt : Prop :=
  forall regs m rom (retw : word) (usp c adr v len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 c -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 v ->
    0 <= v < 2 ^ 64 -> v mod 2 ^ 32 = len ->
    0 <= c < 2 ^ 64 -> 1 <= adr -> adr + len < 2 ^ 64 -> 112 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 112)) 112 = true ->
    (1 <= len -> adr + len <= usp - 112 \/ usp <= adr) ->
    img_okDU m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn DSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrU.f_crc32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_z_model adr c (bytes_at DSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 112), 112%Z)].

Definition DU_crc32_null_stmt : Prop :=
  forall regs m rom (retw : word) (usp : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 11 = Z_to_bv 64 0 ->
    112 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 112)) 112 = true ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrU.f_crc32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 0
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 112), 112%Z)].

(* ========================================================================= *)
(** ** adler32_z (frame 128), wrapper adler32 (zext.w a2; j adler32_z)          *)
(* ========================================================================= *)
Definition DU_adler32_z_stmt : Prop :=
  forall regs m rom (retw : word) (usp a adr len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    0 <= a < 2 ^ 64 -> 1 <= adr -> 0 <= len -> adr + len < 2 ^ 64 -> 128 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 128)) 128 = true ->
    (1 <= len -> adr + len <= usp - 128) ->
    img_okDU m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn DSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrU.f_adler32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at DSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 128), 128%Z)].

Definition DU_adler32_z_null_stmt : Prop :=
  forall regs m rom (retw : word) (usp : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 11 = Z_to_bv 64 0 -> getr regs 12 = Z_to_bv 64 0 ->
    128 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 128)) 128 = true ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrU.f_adler32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 1
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 128), 128%Z)].

Definition DU_adler32_stmt : Prop :=
  forall regs m rom (retw : word) (usp a adr v len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 v ->
    0 <= v < 2 ^ 64 -> v mod 2 ^ 32 = len ->
    0 <= a < 2 ^ 64 -> 1 <= adr -> adr + len < 2 ^ 64 -> 128 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 128)) 128 = true ->
    (1 <= len -> adr + len <= usp - 128) ->
    img_okDU m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn DSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrU.f_adler32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at DSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 128), 128%Z)].

Definition DU_adler32_null_stmt : Prop :=
  forall regs m rom (retw : word) (usp : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 11 = Z_to_bv 64 0 -> getr regs 12 = Z_to_bv 64 0 ->
    128 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 128)) 128 = true ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrU.f_adler32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 1
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 128), 128%Z)].

(* pc-inflate U5 (b): the dsl's combine leaves, not in minigzip-ubsan (dropped):
(* ========================================================================= *)
(** ** the frameless leaves                                                     *)
(* ========================================================================= *)
Definition DU_crc32_combine_stmt : Prop :=
  forall regs m rom (retw : word) (crc1 crc2 len2 : Z),
    getr regs 1 = retw -> ret_ok retw ->
    getr regs 10 = Z_to_bv 64 crc1 -> getr regs 11 = Z_to_bv 64 crc2 -> getr regs 12 = Z_to_bv 64 len2 ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
    img_okDU m ->
    exists r,
      msteps DSEGS (mkst regs ((waddr! AddrU.f_crc32_combine) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine crc1 crc2 len2)
      /\ keeps_cs regs r.

Definition DU_crc32_combine_gen_stmt : Prop :=
  forall regs m rom (retw : word) (len2 : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 10 = Z_to_bv 64 len2 ->
    0 <= len2 < 2 ^ 63 ->
    img_okDU m ->
    exists r,
      msteps DSEGS (mkst regs ((waddr! AddrU.f_crc32_combine_gen) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine_gen len2)
      /\ keeps_cs regs r.

Definition DU_crc32_combine_op_stmt : Prop :=
  forall regs m rom (retw : word) (crc1 crc2 op : Z),
    getr regs 1 = retw -> ret_ok retw ->
    getr regs 10 = Z_to_bv 64 crc1 -> getr regs 11 = Z_to_bv 64 crc2 -> getr regs 12 = Z_to_bv 64 op ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
    exists r,
      msteps DSEGS (mkst regs ((waddr! AddrU.f_crc32_combine_op) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine_op crc1 crc2 op)
      /\ keeps_cs regs r.

Definition DU_adler32_combine_stmt : Prop :=
  forall regs m rom (retw : word) (a1 a2 len2 : Z),
    getr regs 1 = retw -> ret_ok retw ->
    getr regs 10 = Z_to_bv 64 a1 -> getr regs 11 = Z_to_bv 64 a2 -> getr regs 12 = Z_to_bv 64 len2 ->
    0 <= a1 < 2 ^ 64 -> 0 <= a2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
    img_okDU m ->
    exists r,
      msteps DSEGS (mkst regs ((waddr! AddrU.f_adler32_combine) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_combine_model a1 a2 len2)
      /\ keeps_cs regs r.
*)

(** the record the arm walks take as ONE hypothesis (pc-inflate U5 (b): without the dsl's four combine fields) *)
Record ck_libDU : Prop := mkCkLibDU {
  ck_crc32_z : DU_crc32_z_stmt;           ck_crc32_z_null : DU_crc32_z_null_stmt;
  ck_crc32 : DU_crc32_stmt;               ck_crc32_null : DU_crc32_null_stmt;
  ck_adler32_z : DU_adler32_z_stmt;       ck_adler32_z_null : DU_adler32_z_null_stmt;
  ck_adler32 : DU_adler32_stmt;           ck_adler32_null : DU_adler32_null_stmt }.
End FXG.
