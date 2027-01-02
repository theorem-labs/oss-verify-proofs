(*         2026-11-02 (HNE-2 plain P2): moved to gzio's plain image by                           (crc32 only). *)
(* mmap-port 2026-10-27: the PLAIN twin of DU/Ck/CkStmtDU (ck_libDP: crc32_z / crc32 / adler32_z / adler32, their null cases,
   crc32_combine / _gen / _op, adler32_combine), STATEMENTS ONLY (            's 01:48Z ruling; ledger row CK_P_STMT). Made by
                         AddrU -> AddrP, the UBSan image -> the plain image Src_zlib_minigzip_fuzzer_repro, DU_ -> DP_, and the
   plain frames read from the b021314 listings: crc32_z 80 bytes (UBSan 112), adler32_z 32 bytes (UBSan 128), both leaf
   functions; the combine functions are leaf and store nothing, as on UBSan. The proofs stay with the U owners (B3 / unit E).
   mmap-port 2026-10-30 (E14b P side,             's ruling C1,        's ask): DP_crc32_z_stmt / DP_crc32_stmt take the
   two-sided input premise `adr + len <= usp - 80 \/ usp <= adr`, as DU_crc32_z_stmt / DU_crc32_stmt since E14a. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare Frame RefMemcpyLib FuzzMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Abbreviation DSEGS := Src_zlib_minigzip_fuzzer_repro.M.loaded_segments.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** entry pcs and frame sizes on plain *)
Definition DP_CRC32_Z : Z := AddrP.f_crc32_z.        Definition DP_CRC32 : Z := AddrP.f_crc32.
Definition DP_CRC_FR : Z := 80.
Definition DP_ADL_FR : Z := 32.

(** the read-only window the walks read through the overlay (must be pristine) *)
Definition DP_RO_LO : Z := AddrP.a_adler32_z_1.
Definition DP_RO_HI : Z := AddrP.a_inflate_1.
Definition img_okDP (m : word -> option byte) : Prop :=
  forall i, (DP_RO_LO <= i < DP_RO_HI)%Z -> m (Z_to_bv 64 i) = None.

(* ========================================================================= *)
(** ** crc32_z (frame 80), wrapper crc32 (zext.w a2; j crc32_z)                *)
(* ========================================================================= *)
Definition DP_crc32_z_stmt : Prop :=
  forall regs m rom (retw : word) (usp c adr len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 c -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    0 <= c < 2 ^ 64 -> 1 <= adr -> 0 <= len -> adr + len < 2 ^ 64 -> 80 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 80)) 80 = true ->
    (1 <= len -> adr + len <= usp - 80 \/ usp <= adr) ->
    img_okDP m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn DSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrP.f_crc32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_z_model adr c (bytes_at DSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 80), 80%Z)].

Definition DP_crc32_z_null_stmt : Prop :=
  forall regs m rom (retw : word) (usp : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 11 = Z_to_bv 64 0 ->
    80 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 80)) 80 = true ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrP.f_crc32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 0
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 80), 80%Z)].

Definition DP_crc32_stmt : Prop :=
  forall regs m rom (retw : word) (usp c adr v len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 c -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 v ->
    0 <= v < 2 ^ 64 -> v mod 2 ^ 32 = len ->
    0 <= c < 2 ^ 64 -> 1 <= adr -> adr + len < 2 ^ 64 -> 80 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 80)) 80 = true ->
    (1 <= len -> adr + len <= usp - 80 \/ usp <= adr) ->
    img_okDP m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn DSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrP.f_crc32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_z_model adr c (bytes_at DSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 80), 80%Z)].

Definition DP_crc32_null_stmt : Prop :=
  forall regs m rom (retw : word) (usp : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 11 = Z_to_bv 64 0 ->
    80 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 80)) 80 = true ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrP.f_crc32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 0
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 80), 80%Z)].

(** the record the arm walks take as ONE hypothesis *)
Record ck_libDP : Prop := mkCkLibDP {
  ck_crc32_z : DP_crc32_z_stmt;           ck_crc32_z_null : DP_crc32_z_null_stmt;
  ck_crc32 : DP_crc32_stmt;               ck_crc32_null : DP_crc32_null_stmt }.
End FXG.
