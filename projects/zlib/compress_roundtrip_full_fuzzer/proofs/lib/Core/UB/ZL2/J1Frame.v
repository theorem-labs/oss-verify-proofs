(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* UB twin of               (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * ZL2.J1Frame —       's frame interface J1 (pc-inflate,           ;           s4). DRAFT r1, not frozen.

    The one statement both halves of       's round trip prove against: the deflate half PRODUCES these facts about the
    stream it writes, the inflate half CONSUMES them. It names only landed vocabulary (DeclIface's zlib frame, ZRepro's
    gzip trailer spelling, DeflateSpec's declarative decoder) plus four new clauses the old faces did not need:

    - [J1Body]: the body decodes to X with fewer than 8 bits left over (the final block's padding), so the trailer
      starts on the next byte and inflate's success follows from the frame alone;
    - every back-reference is at most [2 ^ j1_weff w] back (deflate's largest is 2^w - 262), the clause a decompressor
      window below 15 needs; at 15 the format's own limit (32768) already gives it;
    - zlib's code-set rules the declarative decoder does not check, per dynamic block: HLIT <= 29, HDIST <= 29, and
      complete code-length, literal/length and distance codes (deflate's build_tree always forces two codes). This
      is stricter than zlib, which also takes a lone one-bit distance code; deflate never writes one;
    - [J1FlushPoint]: after a partial, sync or full flush the bytes so far hold every block before the flush, whole and
      not final, and those blocks give the data so far; what follows inside those bytes is the start of a block that
      gives nothing (partial flush: the empty fixed block's first bits; sync / full: nothing).

    The window: [w] is deflateInit2's window after the format's sign or +16 is removed (8..15 zlib, 9..15 raw and
    gzip). deflate writes and uses 9 for 8 ([j1_weff]); the zlib header's CINFO is [j1_weff w - 8].

    PARAMETER ORDER IS LOAD-BEARING: [J1Frame f w enc X], [J1FlushPoint f enc n Xk], [J1FlushPoints f enc X pts].
    Any later clause is appended AFTER the last conjunct of the clause it extends; landed binders stay positionally
    exact. The new checkers are boolean so that a concrete stream discharges them by computation. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Bits Core.Spec.PngModel.Huff Core.Spec.PngModel.DeflateSpec Core.Spec.PngModel.Checksum
  Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.DeclIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZRepro.
Import ListNotations.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

(** ** 1. Format and window *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Inductive j1_fmt : Set := J1Raw | J1Zlib | J1Gzip.

Definition j1_window_ok (f : j1_fmt) (w : Z) : Prop :=
  match f with
  | J1Zlib => 8 <= w <= 15
  | _ => 9 <= w <= 15
  end.

(** deflate.c: "if (windowBits == 8) windowBits = 9", for zlib only (8 is refused for raw and gzip). *)
Definition j1_weff (w : Z) : Z := if Z.eqb w 8 then 9 else w.

(** The windowBits deflateInit2 receives. *)
Definition j1_wbits (f : j1_fmt) (w : Z) : Z :=
  match f with
  | J1Raw => - w
  | J1Zlib => w
  | J1Gzip => 16 + w
  end.

(** Header bytes before the body. *)
Definition j1_hlen (f : j1_fmt) : nat :=
  match f with
  | J1Raw => 0
  | J1Zlib => 2
  | J1Gzip => 10
  end.

(** ** 2. The new body clauses, as checkers over the declarative decoder's own parse *)

(** Every back-reference of one block is at most [W] back. *)
Definition syms_within_b (W : Z) (syms : list lz_sym) : bool :=
  forallb (fun s => match s with LzRef _ d => Z.leb (Z.of_nat d) W | _ => true end) syms.

(** zlib's rules for one dynamic header beyond [decode_dynamic_tables]: at most 286 literal/length codes and 30
    distance codes, and all three code sets complete (inflate_table refuses an incomplete set except a single
    one-bit code, which deflate never writes). *)
Definition dyn_hdr_zlib_ok_b (bits : list bool) : bool :=
  match read_bits 5%nat bits with
  | None => false
  | Some (hlit, r1) =>
      match read_bits 5%nat r1 with
      | None => false
      | Some (hdist, r2) =>
          match read_bits 4%nat r2 with
          | None => false
          | Some (hclen, r3) =>
              let nlit := (Z.to_nat hlit + 257)%nat in
              let ndist := (Z.to_nat hdist + 1)%nat in
              match read_cl_lengths (Z.to_nat hclen + 4)%nat r3 with
              | None => false
              | Some (cl, r4) =>
                  match read_lengths cl (nlit + ndist)%nat r4 with
                  | None => false
                  | Some (ls, _) =>
                      Z.leb hlit 29 && Z.leb hdist 29
                      && Nat.eqb (kraft_sum cl 7) (Nat.pow 2 7)
                      && Nat.eqb (kraft_sum (firstn nlit ls) 15) (Nat.pow 2 15)
                      && Nat.eqb (kraft_sum (skipn nlit ls) 15) (Nat.pow 2 15)
                  end
              end
          end
      end
  end.

(** One block at the head of [bits], parsed exactly as [dec_blk] parses it. *)
Definition blk_ok_b (W : Z) (bits : list bool) : bool :=
  match read_bits 1%nat bits with
  | None => false
  | Some (_, r1) =>
      match read_bits 2%nat r1 with
      | None => false
      | Some (btype, r2) =>
          if Z.eqb btype 0 then true
          else if Z.eqb btype 1 then
            match decode_symbols fixed_lit_lengths fixed_dist_lengths r2 with
            | None => false
            | Some (syms, _) => syms_within_b W syms
            end
          else if Z.eqb btype 2 then
            dyn_hdr_zlib_ok_b r2
            && match decode_dynamic_tables r2 with
               | None => false
               | Some (lit, dst, r3) =>
                   match decode_symbols lit dst r3 with
                   | None => false
                   | Some (syms, _) => syms_within_b W syms
                   end
               end
          else false
      end
  end.

(** Every block of the stream, walked as [dec_stream_fuel] walks it. *)
Fixpoint blocks_ok_fuel (fuel : nat) (W : Z) (bits : list bool) (acc : list Z) : bool :=
  match fuel with
  | O => false
  | S f =>
      match dec_blk bits acc with
      | None => false
      | Some (fin, acc', rem) => blk_ok_b W bits && (if fin then true else blocks_ok_fuel f W rem acc')
      end
  end.

Definition blocks_ok_b (W : Z) (bits : list bool) : bool := blocks_ok_fuel (S (length bits)) W bits [].

(** ** 3. The body and the three frames *)

Definition j1_bytes (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.

Definition J1Body (w : Z) (body X : list Z) : Prop :=
  j1_bytes body
  /\ (exists rem, dec_stream_rem (bytes_bits body) = Some (X, rem) /\ (length rem < 8)%nat)
  /\ blocks_ok_b (2 ^ j1_weff w) (bytes_bits body) = true.

Definition J1Frame (f : j1_fmt) (w : Z) (enc X : list Z) : Prop :=
  j1_window_ok f w
  /\ match f with
     | J1Raw => J1Body w enc X
     | J1Zlib =>
         exists b0 b1 body ad,
           ZlibFramed enc b0 b1 body ad
           /\ 0 <= b0 < 256 /\ 0 <= b1 < 256
           /\ ZlibHeaderOk b0 b1
           /\ Z.shiftr (u8 b0) 4 + 8 = j1_weff w
           /\ J1Body w body X
           /\ TrailerMatchesPayload ad X
     | J1Gzip =>
         exists hd body,
           enc = [31; 139; 8; 0] ++ hd ++ body
                 ++ zr_le32 (crc32_z zr_crc_init false 0 X) ++ zr_le32 (zlen X)
           /\ length hd = 6%nat /\ j1_bytes hd
           /\ J1Body w body X
     end.

(** ** 4. Flush points *)

(** [bits] is exactly a run of whole blocks, none final; their output after [acc]. *)
Fixpoint dec_nonfinal_fuel (fuel : nat) (bits : list bool) (acc : list Z) : option (list Z) :=
  match fuel with
  | O => None
  | S f =>
      match bits with
      | [] => Some acc
      | _ :: _ =>
          match dec_blk bits acc with
          | Some (false, acc', rem) => dec_nonfinal_fuel f rem acc'
          | _ => None
          end
      end
  end.

Definition dec_nonfinal (bits : list bool) (acc : list Z) : option (list Z) :=
  dec_nonfinal_fuel (S (length bits)) bits acc.

(** After a partial, sync or full flush that leaves [n] bytes written and the data so far [Xk]. *)
Definition J1FlushPoint (f : j1_fmt) (enc : list Z) (n : nat) (Xk : list Z) : Prop :=
  (j1_hlen f <= n)%nat
  /\ exists B T,
       bytes_bits (firstn (n - j1_hlen f) (skipn (j1_hlen f) enc)) = B ++ T
       /\ dec_nonfinal B [] = Some Xk
       /\ (T = [] \/ exists E rem, dec_blk (T ++ E) Xk = Some (false, Xk, rem)).

(** A session's flush points: each (t, n) is a partial, sync or full flush after [t] data bytes and [n] stream
    bytes. *)
Definition J1FlushPoints (f : j1_fmt) (enc X : list Z) (pts : list (nat * nat)) : Prop :=
  Forall (fun p => J1FlushPoint f enc (snd p) (firstn (fst p) X)) pts.

End RtBudS.
