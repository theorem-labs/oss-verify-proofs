(** * spec/zmodel/ZApiMisc — the small zlib entry points the dsl driver calls: zlibVersion, zlibCompileFlags,
    zError (and the message strings behind [strm->msg]), compress, adler32 / crc32 at the API (NULL buffer
    included), and the combine family.

    Reconstructed for Part D (            ,           ).  The m1b kit used this module but did not ship it.
    Its shapes come from the kit's use sites.  Common/CkZAgree.v proves each [*_m] below equal to the cks
    machine models by [reflexivity] or a one-step unfold, so the bodies here mirror               and
    cks/CkTables.v, under their own names.  compress itself is Deflate.compress_m.
    Sources: zlib 1.3.1 as issued (zutil.c, adler32.c, crc32.c). *)
From Stdlib Require Import ZArith List Bool Ascii String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface ZChecksum Deflate.
Import ListNotations.
Local Open Scope Z_scope.

(** a C string literal's bytes (no NUL) *)
Definition cbytes (s : string) : list Z := map (fun a => Z.of_N (N_of_ascii a)) (list_ascii_of_string s).

(* ------------------------------------------------------------------------- *)
(** ** zlibVersion, zlibCompileFlags (zutil.c)                                *)
(* ------------------------------------------------------------------------- *)

(** [ZLIB_VERSION] of the issued zlib.h *)
Definition zlibVersion_m : list Z := cbytes "1.4".

(** riscv64 LP64: sizeof(uInt) = 4 (+1), sizeof(uLong) = 8 (+2<<2), sizeof(voidpf) = 8 (+2<<4),
    sizeof(z_off_t) = 8 (+2<<6); no optional feature bit is set in the issued build. *)
Definition zlibCompileFlags_m : Z := 169.

(* ------------------------------------------------------------------------- *)
(** ** the message strings: z_errmsg[0..9] (zutil.c) and inflate's [strm->msg] literals (ZIface's MSG_* ids) *)
(* ------------------------------------------------------------------------- *)
Definition zmsg_table : list string :=
  [ "need dictionary"; "stream end"; ""; "file error"; "stream error"; "data error";
    "insufficient memory"; "buffer error"; "incompatible version"; "";
    "incorrect header check"; "unknown compression method"; "invalid window size";
    "unknown header flags set"; "header crc mismatch"; "invalid block type"; "invalid stored block lengths";
    "too many length or distance symbols"; "invalid code lengths set"; "invalid bit length repeat";
    "invalid code -- missing end-of-block"; "invalid literal/lengths set"; "invalid distances set";
    "invalid literal/length code"; "invalid distance code"; "invalid distance too far back";
    "incorrect data check"; "incorrect length check" ]%string.

(** the bytes [strm->msg] points at, for a message id (MSG_NULL and unknown ids: no bytes) *)
Definition zmsg (id : Z) : list Z :=
  if id <? 0 then [] else cbytes (nth (Z.to_nat id) zmsg_table EmptyString).

(** [zError(err)] = [ERR_MSG(err)] = [z_errmsg[err < -6 || err > 2 ? 9 : 2 - err]] *)
Definition zError_m (err : Z) : list Z := zmsg (MSG_ERR err).

(* compress (compress.c) is Deflate.compress_m, where the kit cites it. *)

(** [get_crc_table()[n]] for 0 <= n < 256: crc32.c's table entry, x^(8) applied to [n] (as cks/CkXt.crc_tab) *)
Definition crc_tab (n : Z) : Z := xtn 8 n.

(* ------------------------------------------------------------------------- *)
(** ** adler32 / crc32 at the API: a NULL buffer returns the initial value     *)
(* ------------------------------------------------------------------------- *)

(** [adler32(adler, buf, len)]: [buf == Z_NULL] -> 1 *)
Definition adler32_m (adler : Z) (buf : option (list Z)) : Z :=
  match buf with None => 1 | Some bs => adler32_model adler bs end.

(** [crc32(crc, buf, len)]: [buf == Z_NULL] -> 0; the [uLong crc] is cut to 32 bits *)
Definition crc32_m (crc : Z) (buf : option (list Z)) : Z :=
  match buf with None => 0 | Some bs => crc32_model (wrap32 crc) bs end.

(* ------------------------------------------------------------------------- *)
(** ** multmodp / x2nmodp (crc32.c 146-178), as cks/CkModel.v                 *)
(* ------------------------------------------------------------------------- *)
Definition C_M32  : Z := 4294967295.
Definition C_POLY : Z := 3988292384.
Definition C_X0   : Z := 2147483648.
Definition C_BASE : Z := 65521.

Definition c_bstep (b : Z) : Z :=
  if Z.odd b then Z.lxor (Z.shiftr b 1) C_POLY else Z.shiftr b 1.

Fixpoint mm_loop_m (i : nat) (a b p : Z) : Z :=
  let hit := Z.testbit a (Z.of_nat i) in
  let p' := if hit then Z.lxor p b else p in
  if hit && (a mod 2 ^ (Z.of_nat i) =? 0) then p'
  else match i with
       | O => p'
       | S i' => mm_loop_m i' a (c_bstep b) p'
       end.
Definition multmodp_m (a b : Z) : Z := mm_loop_m 31 a b 0.

Definition x2n_table_m : list Z := [
   1073741824; 536870912; 134217728; 8388608; 32768; 3988292384; 2984685714; 2691310871;
   3982654894; 2295415911; 3619421802; 3963911953; 2390663536; 1680310286; 1296546528; 167662735;
   2206543119; 808857370; 2069535939; 838779241; 2683044394; 1821240772; 366380877; 1608415822;
   3134787127; 776888047; 1319870996; 2829349568; 1117427358; 344797226; 3289097936; 3303156796 ]%Z.
Definition x2n_m (i : Z) : Z := nth (Z.to_nat i) x2n_table_m 0.

Fixpoint x2n_loop_m (fuel : nat) (n k p : Z) : Z :=
  match fuel with
  | O => p
  | S f =>
      if n =? 0 then p
      else x2n_loop_m f (Z.shiftr n 1) (k + 1)
             (if Z.odd n then multmodp_m (x2n_m (k mod 32)) p else p)
  end.
Definition x2nmodp_m (n k : Z) : Z := x2n_loop_m 64 n k C_X0.

(* ------------------------------------------------------------------------- *)
(** ** crc32_combine64 / crc32_combine_gen64 / crc32_combine_op (crc32.c 1019-1049): the z_crc_t arguments
       are cut to 32 bits *)
(* ------------------------------------------------------------------------- *)
(* zlib 1.4 (                       ; crc32.c 1.4 l.954-982, as cks/CkModel's 1.4 text): crc32_combine_gen64 is 0 for
   a negative length; crc32_combine_op is 0 for op = 0; crc32_combine64 is crc32_combine_op at crc32_combine_gen64 *)
Definition crc32_combine_gen_m (len2 : Z) : Z := if len2 <? 0 then 0 else x2nmodp_m len2 3.
Definition crc32_combine_op_m (crc1 crc2 op : Z) : Z :=
  if op =? 0 then 0 else Z.lxor (multmodp_m (Z.land op C_M32) (Z.land crc1 C_M32)) (Z.land crc2 C_M32).
(* crc32_combine64 (1.4) = crc32_combine_op(crc1, crc2, crc32_combine_gen64(len2)), written out. op_m keeps 1.3.1's
   32-bit cut of op: multmodp reads only bits 31..0 of op at 1.4 too, so the cut changes nothing on a terminating
   call; x2nmodp's result is below 2^32 anyway *)
Definition crc32_combine_m (crc1 crc2 len2 : Z) : Z :=
  if len2 <? 0 then 0
  else if x2nmodp_m len2 3 =? 0 then 0
  else Z.lxor (multmodp_m (x2nmodp_m len2 3) (Z.land crc1 C_M32)) (Z.land crc2 C_M32).

(* ------------------------------------------------------------------------- *)
(** ** adler32_combine64 (adler32.c 136-164), as cks/CkModel.adler32_combine_model *)
(* ------------------------------------------------------------------------- *)
Definition c_csub (x : Z) : Z := if C_BASE <=? x then x - C_BASE else x.
Definition c_adler_comb (a b : Z) : Z := Z.lor a (Z.shiftl b 16).
Definition adler32_combine_m (adler1 adler2 len2 : Z) : Z :=
  if len2 <? 0 then C_M32
  else
    let rem := len2 mod C_BASE in
    let sum1 := Z.land adler1 65535 in
    let sum2 := (rem * sum1) mod C_BASE in
    let sum1 := sum1 + (Z.land adler2 65535 + C_BASE - 1) in
    let sum2 := sum2 + (Z.land (Z.shiftr adler1 16) 65535
                        + Z.land (Z.shiftr adler2 16) 65535 + C_BASE - rem) in
    let sum1 := c_csub sum1 in
    let sum1 := c_csub sum1 in
    let sum2 := if 2 * C_BASE <=? sum2 then sum2 - 2 * C_BASE else sum2 in
    let sum2 := c_csub sum2 in
    c_adler_comb sum1 sum2.
