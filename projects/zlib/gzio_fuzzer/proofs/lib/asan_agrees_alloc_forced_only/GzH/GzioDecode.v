(* SPDX-License-Identifier: MIT *)
(** * GzH.GzioDecode — what projects/zlib/gzio_fuzzer/source/gzio_fuzzer.c reads out of its input, as a pure function.

    [LLVMFuzzerTestOneInput(data, dataLen)] of the fuzz target's C source, projects/zlib/gzio_fuzzer/source/gzio_fuzzer.c, decoded
    exactly as the C does it, so that the harness model ([GzioHarness]) only has to say what each decoded
    operation DOES:

    - the gzopen mode: [mode_sz] from the first byte ([(b | 2) & 0xF], or 8 for an empty input), a stack
      cell of [mode_sz] bytes holding a copied prefix of the input, then junk, then a NUL;
    - up to two operations, each one byte [% 26] plus its operand bytes.

    What the C reads and does NOT consume is kept apart from what it consumes: the mode and every
    [memcpy] into a cell only PEEK at [data] (the bytes are read again as operands), and so do the
    unaligned long, int and float loads of cases 4 and 11.  char is unsigned on riscv64, so every byte
    operand is 0..255.

    A stack cell ([vla]) records its size and the bytes copied into it; its other bytes are not a function
    of the input (uninitialized stack, except case 11's default arm, which is zero-initialized).  The
    model leaves them to the instance ([GzioHarness.h_vla_open]).  [zlen] and the SEEK constants are
    [Gz.GzDefs]'. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs.
Import ListNotations.
Local Open Scope Z_scope.

(** A stack cell: [v_size] bytes, of which the first [length v_copy] were copied from the input. *)
Record vla : Type := mkVla { v_size : Z; v_copy : list Z }.

(** [memcpy(cell, data, dataLen >= sz ? sz - 1 : dataLen)] into a fresh cell of [sz] bytes. *)
Definition vla_peek (sz : Z) (d : list Z) : vla :=
  mkVla sz (firstn (Z.to_nat (if sz <=? zlen d then sz - 1 else zlen d)) d).

(** [dataLen ? f(--dataLen, *data++) : dflt]. *)
Definition byte_map (f : Z -> Z) (dflt : Z) (d : list Z) : Z * list Z :=
  match d with [] => (dflt, []) | b :: d' => (f b, d') end.
Definition byte_or (dflt : Z) (d : list Z) : Z * list Z := byte_map (fun b => b) dflt d.
(** [dataLen ? ((--dataLen, *data++) & 0xF) + 1 : 8], the size operand of cases 1, 2 and 11/3-4. *)
Definition size16_or8 (d : list Z) : Z * list Z := byte_map (fun b => Z.land b 15 + 1) 8 d.

(** Little-endian reads of the first bytes (the C's unaligned casts). *)
Definition le32 (d : list Z) : Z :=
  nth 0 d 0 + 256 * nth 1 d 0 + 65536 * nth 2 d 0 + 16777216 * nth 3 d 0.
Definition s32 (x : Z) : Z := if x <? 2147483648 then x else x - 4294967296.

(** [int whences[5] = {SEEK_CUR, SEEK_SET, SEEK_END, 18}]; the fifth element is 0. *)
Definition whences : list Z := [SEEK_CUR; SEEK_SET; SEEK_END; 18; 0].

(** IEEE single 1.0f, case 11/1's default operand. *)
Definition F32_ONE : Z := 1065353216.

(** The 26 operations (case 11 split by its own selector), with their decoded operands. *)
Inductive gop : Type :=
| GPutc (c : Z)                       (* 0: gzputc(file, c) *)
| GPuts (v : vla)                     (* 1: gzputs(file, input) *)
| GFwrite (sz nitems : Z) (v : vla)   (* 2: gzfwrite(input, sz, nitems, file), cell of sz * nitems *)
| GRead (sz : Z)                      (* 3: gzread(file, uncompr, sz), cell of sz, never initialized *)
| GSeek (offset whence : Z)           (* 4: gzseek(file, offset, whence) *)
| GTell                               (* 5 *)
| GGetc                               (* 6: the function (gzgetc is #undef'd) *)
| GUngetc (c : Z)                     (* 7: gzungetc(c, file) *)
| GGets (sz : Z)                      (* 8: gzgets(file, uncompr, sz), cell of sz *)
| GSetparams (level strategy : Z)     (* 9 *)
| GFlush (flush : Z)                  (* 10 *)
| GPrintfD (value : Z)                (* 11/0: gzprintf(file, "%d", value) *)
| GPrintfF (bits : Z)                 (* 11/1: gzprintf(file, "%f", (double) value), value's float bits *)
| GPrintfC (c : Z)                    (* 11/2: gzprintf(file, "%c", value) *)
| GPrintfS (v : vla)                  (* 11/3: gzprintf(file, "%s", input) *)
| GPrintfFmt (v : vla)                (* 11/4: gzprintf(file, input), zero-initialized, '%' -> '!' *)
| GOffset | GRewind | GEof | GDirect  (* 12-15 *)
| GBuffer (sz : Z)                    (* 16: gzbuffer(file, sz) *)
| GError | GClearerr                  (* 17-18 *)
| GFread (sz nitems : Z)              (* 19: gzfread(buffer, sz, nitems, file), cell of sz * nitems *)
| GGetc_                              (* 20: gzgetc_ *)
| GClose                              (* 21: gzclose(file); file = NULL *)
| GVersion | GCompileFlags | GCrcTable  (* 22-24 *)
| GZError (err : Z).                  (* 25 *)

(** One operation: its selector byte is consumed, then its operands. *)
Definition dec_op_body (sel : Z) (d : list Z) : gop * list Z :=
  match sel with
  | 0 => let '(c, d1) := byte_or 99 d in (GPutc c, d1)
  | 1 => let '(sz, d1) := size16_or8 d in (GPuts (vla_peek sz d1), d1)
  | 2 => let '(sz, d1) := size16_or8 d in
         let '(nitems, d2) := size16_or8 d1 in
         (GFwrite sz nitems (vla_peek (sz * nitems) d2), d2)
  | 3 => let '(sz, d1) := byte_or 8 d in (GRead sz, d1)
  | 4 => let '(w, d1) := byte_map (fun b => nth (Z.to_nat (b mod 5)) whences 0) SEEK_CUR d in
         let off := if 8 <=? zlen d1 then nth 0 d1 0 + 1 else 1 in
         (GSeek off w, d1)
  | 5 => (GTell, d)
  | 6 => (GGetc, d)
  | 7 => let '(c, d1) := byte_or 99 d in (GUngetc c, d1)
  | 8 => let '(sz, d1) := byte_or 8 d in (GGets sz, d1)
  | 9 => let '(l, d1) := byte_or 1 d in let '(s, d2) := byte_or 2 d1 in (GSetparams l s, d2)
  | 10 => let '(f, d1) := byte_or 0 d in (GFlush f, d1)
  | 11 =>
      let '(nf, d1) := byte_map (fun b => b mod 5) 1 d in
      match nf with
      | 0 => (GPrintfD (if 4 <=? zlen d1 then s32 (le32 d1) else 1), d1)
      | 1 => (GPrintfF (if 4 <=? zlen d1 then le32 d1 else F32_ONE), d1)
      | 2 => (GPrintfC (if 1 <=? zlen d1 then nth 0 d1 0 else 1), d1)
      | 3 => let '(sz, d2) := size16_or8 d1 in (GPrintfS (vla_peek sz d2), d2)
      | _ => let '(sz, d2) := size16_or8 d1 in (GPrintfFmt (vla_peek sz d2), d2)
      end
  | 12 => (GOffset, d)
  | 13 => (GRewind, d)
  | 14 => (GEof, d)
  | 15 => (GDirect, d)
  | 16 => let '(sz, d1) := byte_map (fun b => Z.lor b 1) 128 d in (GBuffer sz, d1)
  | 17 => (GError, d)
  | 18 => (GClearerr, d)
  | 19 => let '(sz, d1) := byte_or 8 d in let '(n, d2) := byte_or 8 d1 in (GFread sz n, d2)
  | 20 => (GGetc_, d)
  | 21 => (GClose, d)
  | 22 => (GVersion, d)
  | 23 => (GCompileFlags, d)
  | 24 => (GCrcTable, d)
  | _ => let '(e, d1) := byte_or 0 d in (GZError e, d1)
  end.

(** The loop test [op_count-- && dataLen > 0]: no operation on an empty remainder. *)
Definition dec_op (d : list Z) : option (gop * list Z) :=
  match d with
  | [] => None
  | b :: d' => Some (dec_op_body (b mod 26) d')
  end.

(** The whole decoded input: the mode cell and up to two operations. *)
Record plan : Type := mkPlan { p_mode : vla; p_ops : list gop }.

Definition dec_mode (d : list Z) : vla * list Z :=
  match d with
  | [] => (mkVla 8 [], [])
  | b :: d' => (vla_peek (Z.land (Z.lor b 2) 15) d', d')
  end.

Definition dec_plan (d : list Z) : plan :=
  let '(mv, d1) := dec_mode d in
  match dec_op d1 with
  | None => mkPlan mv []
  | Some (o1, d2) =>
      match dec_op d2 with
      | None => mkPlan mv [o1]
      | Some (o2, _) => mkPlan mv [o1; o2]
      end
  end.

(** The C string a cell holds, up to its first NUL ([fill] supplies the uninitialized bytes; the cell's
    last byte is always the harness's own [0]). *)
Fixpoint upto_nul (l : list Z) : list Z :=
  match l with [] => [] | b :: r => if b =? 0 then [] else b :: upto_nul r end.

(** The bytes of a cell whose uninitialized part is [junk] (case 11/4 passes zeros). *)
Definition vla_bytes (v : vla) (junk : list Z) : list Z :=
  let n := Z.to_nat (v_size v - 1) in
  firstn n (v_copy v ++ junk ++ repeat 0 n) ++ (if 1 <=? v_size v then [0] else []).

(** Case 11/4 rewrites every '%' (37) among the first [sz - 1] bytes to '!' (33). *)
Definition no_percent (l : list Z) : list Z := map (fun b => if b =? 37 then 33 else b) l.

(** Cases 3, 8 and 19 size their cell from an operand that may be 0: a zero-length VLA (the UBSan
    defect).  The other cells are at least 1 byte by construction. *)
Definition vla_sizes (o : gop) : list Z :=
  match o with
  | GPuts v | GFwrite _ _ v | GPrintfS v | GPrintfFmt v => [v_size v]
  | GRead sz | GGets sz => [sz]
  | GFread sz n => [sz * n]
  | _ => []
  end.
