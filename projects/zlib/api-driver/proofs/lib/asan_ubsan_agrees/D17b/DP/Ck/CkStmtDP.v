(* mmap-port             the PLAIN twin of                (ck_libDP: crc32_z / crc32 / adler32_z / adler32, their null cases,
   crc32_combine / _gen / _op, adler32_combine), STATEMENTS ONLY (            's              ; ledger row CK_P_STMT). Made by
                         AddrU -> AddrP, the UBSan image -> the plain image Src_zlib_checksum_fuzzer_dsl, DU_ -> DP_, and the
   plain frames read from the b021314 listings: crc32_z 80 bytes (UBSan 112), adler32_z 32 bytes (UBSan 128), both leaf
   functions; the combine functions are leaf and store nothing, as on UBSan. The proofs stay with the U owners (B3 / unit E).
   mmap-port            (E14b P side,             's ruling C1,        's ask): DP_crc32_z_stmt / DP_crc32_stmt take the
   two-sided input premise `adr + len <= usp - 80 \/ usp <= adr`, as DU_crc32_z_stmt / DU_crc32_stmt since E14a. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare Frame RefMemcpyLib FuzzMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Abbreviation DSEGS := Src_zlib_checksum_fuzzer_dsl.M.loaded_segments.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** entry pcs and frame sizes on plain *)
Definition DP_CRC32_Z : Z := AddrP.f_crc32_z.        Definition DP_CRC32 : Z := AddrP.f_crc32.
Definition DP_CRC32_COMBINE : Z := AddrP.f_crc32_combine.  Definition DP_CRC32_COMBINE_GEN : Z := AddrP.f_crc32_combine_gen.  Definition DP_CRC32_COMBINE_OP : Z := AddrP.f_crc32_combine_op.
Definition DP_ADLER32_Z : Z := AddrP.f_adler32_z.      Definition DP_ADLER32 : Z := AddrP.f_adler32.            Definition DP_ADLER32_COMBINE : Z := AddrP.f_adler32_combine.
Definition DP_CRC_FR : Z := 80.
Definition DP_ADL_FR : Z := 32.

(** the read-only window the walks read through the overlay (must be pristine) *)
Definition DP_RO_LO : Z := AddrP.a_adler32_combine_1.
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

(* ========================================================================= *)
(** ** adler32_z (frame 32), wrapper adler32 (zext.w a2; j adler32_z)          *)
(* ========================================================================= *)
Definition DP_adler32_z_stmt : Prop :=
  forall regs m rom (retw : word) (usp a adr len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    0 <= a < 2 ^ 64 -> 1 <= adr -> 0 <= len -> adr + len < 2 ^ 64 -> 32 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 32)) 32 = true ->
    (1 <= len -> adr + len <= usp - 32) ->
    img_okDP m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn DSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrP.f_adler32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at DSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 32), 32%Z)].

Definition DP_adler32_z_null_stmt : Prop :=
  forall regs m rom (retw : word) (usp : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 11 = Z_to_bv 64 0 -> getr regs 12 = Z_to_bv 64 0 ->
    32 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 32)) 32 = true ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrP.f_adler32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 1
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 32), 32%Z)].

Definition DP_adler32_stmt : Prop :=
  forall regs m rom (retw : word) (usp a adr v len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 v ->
    0 <= v < 2 ^ 64 -> v mod 2 ^ 32 = len ->
    0 <= a < 2 ^ 64 -> 1 <= adr -> adr + len < 2 ^ 64 -> 32 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 32)) 32 = true ->
    (1 <= len -> adr + len <= usp - 32) ->
    img_okDP m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn DSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrP.f_adler32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at DSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 32), 32%Z)].

Definition DP_adler32_null_stmt : Prop :=
  forall regs m rom (retw : word) (usp : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 11 = Z_to_bv 64 0 -> getr regs 12 = Z_to_bv 64 0 ->
    32 <= usp < 2 ^ 64 ->
    store_ok DSEGS m (Z_to_bv 64 (usp - 32)) 32 = true ->
    exists r m',
      msteps DSEGS (mkst regs ((waddr! AddrP.f_adler32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 1
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 32), 32%Z)].

(* ========================================================================= *)
(** ** the frameless leaves                                                     *)
(* ========================================================================= *)
Definition DP_crc32_combine_stmt : Prop :=
  forall regs m rom (retw : word) (crc1 crc2 len2 : Z),
    getr regs 1 = retw -> ret_ok retw ->
    getr regs 10 = Z_to_bv 64 crc1 -> getr regs 11 = Z_to_bv 64 crc2 -> getr regs 12 = Z_to_bv 64 len2 ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
    img_okDP m ->
    exists r,
      msteps DSEGS (mkst regs ((waddr! AddrP.f_crc32_combine) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine crc1 crc2 len2)
      /\ keeps_cs regs r.

Definition DP_crc32_combine_gen_stmt : Prop :=
  forall regs m rom (retw : word) (len2 : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 10 = Z_to_bv 64 len2 ->
    0 <= len2 < 2 ^ 63 ->
    img_okDP m ->
    exists r,
      msteps DSEGS (mkst regs ((waddr! AddrP.f_crc32_combine_gen) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine_gen len2)
      /\ keeps_cs regs r.

Definition DP_crc32_combine_op_stmt : Prop :=
  forall regs m rom (retw : word) (crc1 crc2 op : Z),
    getr regs 1 = retw -> ret_ok retw ->
    getr regs 10 = Z_to_bv 64 crc1 -> getr regs 11 = Z_to_bv 64 crc2 -> getr regs 12 = Z_to_bv 64 op ->
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
    exists r,
      msteps DSEGS (mkst regs ((waddr! AddrP.f_crc32_combine_op) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_combine_op crc1 crc2 op)
      /\ keeps_cs regs r.

Definition DP_adler32_combine_stmt : Prop :=
  forall regs m rom (retw : word) (a1 a2 len2 : Z),
    getr regs 1 = retw -> ret_ok retw ->
    getr regs 10 = Z_to_bv 64 a1 -> getr regs 11 = Z_to_bv 64 a2 -> getr regs 12 = Z_to_bv 64 len2 ->
    0 <= a1 < 2 ^ 64 -> 0 <= a2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
    img_okDP m ->
    exists r,
      msteps DSEGS (mkst regs ((waddr! AddrP.f_adler32_combine) : word) m rom) (mkst r retw m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_combine_model a1 a2 len2)
      /\ keeps_cs regs r.

(** the record the arm walks take as ONE hypothesis *)
Record ck_libDP : Prop := mkCkLibDP {
  ck_crc32_z : DP_crc32_z_stmt;           ck_crc32_z_null : DP_crc32_z_null_stmt;
  ck_crc32 : DP_crc32_stmt;               ck_crc32_null : DP_crc32_null_stmt;
  ck_adler32_z : DP_adler32_z_stmt;       ck_adler32_z_null : DP_adler32_z_null_stmt;
  ck_adler32 : DP_adler32_stmt;           ck_adler32_null : DP_adler32_null_stmt;
  ck_crc32_combine : DP_crc32_combine_stmt;
  ck_crc32_combine_gen : DP_crc32_combine_gen_stmt;
  ck_crc32_combine_op : DP_crc32_combine_op_stmt;
  ck_adler32_combine : DP_adler32_combine_stmt }.
End FXG.
