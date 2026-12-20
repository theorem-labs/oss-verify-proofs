(** * GzI.IInstRUi — the inflate state relation over IRealS's istate at minigzip's UBSan image (pc-inflate U5 (b),
(* sizeof_args: 7160 -> 7176 (zl14-ubsan) *)
      2026-11-04): the istate wrapper of GzI/IInstRU and its two laws, the UBSan twin of GzI/IInstRSi's first part
      (       , plain). inflateReset / inflateEnd at the UBSan instance are U2's (gzio's UGiReset2 / UGiEnd relocated),
      not here.

    - [zriUI m S i]: [zriSU] at istate's projections (the model stream and state, the block, the window's address,
      0 when inflate has not allocated it), and a window handle is never at address 0;
    - [zriUI_keep] (GzContracts.zri_keep_law) and [zriUI_frame] (the frame hypothesis GzR / GzP take). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require PropExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require DUImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRepS IRepSK IInstRU IRealS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section InstIU.
Context {ptr : Type}.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Variable addr : ptr -> Z.

Definition win_addr_u (i : istate ptr) : Z := match ii_w i with Some w => addr w | None => 0 end.

Definition zriUI (m : mem) (S : Z) (i : istate ptr) : Prop :=
  zriSU m S (ii_z i) (ii_x i) (addr (ii_s i)) (win_addr_u i) /\ (forall w, ii_w i = Some w -> addr w <> 0)
  (*        2026-11-12, zlib 1.4 (as the plain GzI/IInstRSi.zriPI in union u5): 1.4's inflateReset keeps the window
     only when wbits = reqbits; a gz stream's wbits is 15 *)
  /\ is_wbits (ii_x i) = 15.

Lemma zriUI_keep : zri_keep_law DUImg.psegs addr zriUI iblocks.
Proof.
  intros m m' S i (H & WN) K. split; [| exact WN].
  unfold iblocks, fp_of, ZSTREAM_PUB, ZSTREAM_SIZE in K. cbn [map fst snd] in K.
  eapply srepS_keep; [exact H| exact K| left; reflexivity| right; left; reflexivity|].
  intros NZ. unfold win_addr_u in NZ |- *. revert NZ. destruct (ii_w i) as [w|]; intros NZ;
    [right; right; left; reflexivity| exfalso; apply NZ; reflexivity].
Qed.

Lemma zriUI_frame : forall W m m' S i, zriUI m S i -> munch W m m' -> wmono DUImg.psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zriUI m' S i.
Proof.
  intros W m m' S i (H & WN) MU WM D1 D2. split; [| exact WN].
  unfold iblocks, fp_of, ZSTREAM_PUB, ZSTREAM_SIZE in *. cbn [map fst snd] in D2.
  inversion D2 as [|? ? Dst DW]; subst. cbn [fst snd] in Dst.
  eapply srepS_frame; [exact H| exact MU| | |].
  - exact D1.
  - unfold SIZEOF_inflate_state in Dst.
    change IS_SIZE_S with 7176. replace 7176 with (addr (ii_s i) + 7176 - addr (ii_s i)) at 1 by lia.
    exact Dst.
  - intros NZ. unfold win_addr_u in NZ |- *. revert NZ DW. destruct (ii_w i) as [w|]; intros NZ DW;
      [| exfalso; apply NZ; reflexivity].
    cbn [map] in DW. inversion DW as [|? ? DW1 _]; subst. cbn [fst snd] in DW1.
    replace (arr_len (is_window (ii_x i))) with (addr w + arr_len (is_window (ii_x i)) - addr w) by lia. exact DW1.
Qed.

End InstIU.
