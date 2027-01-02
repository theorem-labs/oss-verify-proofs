(** * DU/Zc/ZcU2DtU: the data_type of uncompress2's stream (unit-d, C5;           fix (B),                     /       ).
    Machine-free, so both INFINIT_ZC statements (ZcHkStmtIU, ZcHkStmtIP) can name [dt_of].

    uncompress2's z_stream is a stack local: only next_in, avail_in, zalloc, zfree and opaque are set before inflateInit,
    and inflateInit_ never writes data_type (neither zlib 1.3.1's C nor the model's inflateInit2_m / inflateResetKeep).
    So the stream inflateInit_ hands back holds the caller's junk there: [dt_of junk2], the signed 32-bit value of the
    entry's bytes at offset 88 (the first 4 of the statement's [CB 24 junk2]). INFINIT_ZC states the post's stream as
    [InflateIeqApi.zs_with_dt (zr_strm zr) (dt_of junk2)], the model's stream with that data_type; [zr_dt] is the same
    change on a whole ZRet. U2_DT (that uncompress2's model after the init does not read it) is in ZcU2DtRunU. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeqApi.
(* LIA_LEAK: InflateIeqApi's kits set zify's division flag to false for every loader; back to the default *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Open Scope Z_scope.

(** the data_type the entry stream holds: junk2's first 4 bytes, as a signed int *)
Definition dt_of (junk2 : list byte) : Z := bv_swrap 32 (bytes_le_to_Z (firstn 4 junk2)).

Lemma dt_of_range : forall junk2, -2^31 <= dt_of junk2 < 2^31.
Proof.
  intros junk2. unfold dt_of, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  pose proof (Z.mod_pos_bound (bytes_le_to_Z (firstn 4 junk2) + 2147483648) 4294967296 ltac:(lia)). lia.
Qed.

(** a call result with its stream's data_type set *)
Definition zr_dt (r : ZRet) (dt : Z) : ZRet :=
  mkZRet (zr_consumed r) (zr_output r) (InflateIeqApi.zs_with_dt (zr_strm r) dt) (zr_rc r).

Lemma zr_dt_strm : forall r dt, zr_strm (zr_dt r dt) = InflateIeqApi.zs_with_dt (zr_strm r) dt.
Proof. reflexivity. Qed.
Lemma zr_dt_rc : forall r dt, zr_rc (zr_dt r dt) = zr_rc r.
Proof. reflexivity. Qed.
Lemma zr_dt_consumed : forall r dt, zr_consumed (zr_dt r dt) = zr_consumed r.
Proof. reflexivity. Qed.
Lemma zr_dt_output : forall r dt, zr_output (zr_dt r dt) = zr_output r.
Proof. reflexivity. Qed.
