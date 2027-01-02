(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_Fe.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_Fe.v from live:BOBGzDAB/DAB_Fe.v, source md5                                  *)
(** * GzDAB.DAB_Fe — the UBSan conditions of deflate_huff / deflate_rle on gzio's combined image B (port-design-2,
              )

    GzDAB/ is the B image's huff / rle / deflateParams directory (team             /         port-design-2 cuts the
    shared files, gz-deflate-arms-2 the rle walks, prefix DAB_Rl).  This file is image-free: the B copies of the U lineage's
    conditions (the B stage carries no GzUW, and the lineages stay separate), over the ASan model GzDAA.DAA_Model the
    B statements share with A:
    - [hbs_ok] / [rbs_ok]: block_start in range at each trip's start and after its fill (GzUW.UW_DA_Stmt's), as B's
      deflate_fast has [fbs_ok]: UBSan's FLUSH_BLOCK guards [(long)strstart - block_start] and the window pointer;
    - [huff_fe] / [rle_fe]: [RefDeflSafeFB.fb_entry] at each flush site (GzUW.UW_Hf_fe's / UW_Rl_fe's), as B's
      deflate_fast has [fast_fe]: B's _tr_flush_block takes the fb_entry form (UBSan's signed checks on the trees). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.SendModel
  ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSafeW ubsan_halts.Z.RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** block_start in range (UW_DA_Stmt's) *)
Definition bs_rng (s : deflate_state) : Prop := - 2 ^ 62 <= ds_block_start s < 2 ^ 62.

Fixpoint hbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => bs_rng s /\ bs_rng (fst (hu_fill s flush))
           /\ match snd (deflate_huff_body s flush) with
              | LCont => hbs_ok f (fst (deflate_huff_body s flush)) flush
              | _ => True
              end
  end.

Fixpoint rbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => bs_rng s /\ bs_rng (fst (rl_fill s flush))
           /\ match snd (deflate_rle_body s flush) with
              | LCont => rbs_ok f (fst (deflate_rle_body s flush)) flush
              | _ => True
              end
  end.

(** ** fb_entry at deflate_huff's flush sites (UW_Hf_fe's) *)
Definition htrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (hu_fill s flush) = None ->
  let s1 := set_match_length (fst (hu_fill s flush)) 0 in
  snd (st_lit s1) = true -> fb_entry (fst (st_lit s1)) 0.

Fixpoint hloop_fe (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => htrip_fe s flush
           /\ match snd (deflate_huff_body s flush) with
              | LCont => hloop_fe f (fst (deflate_huff_body s flush)) flush
              | _ => True
              end
  end.

Lemma hloop_fe_S : forall f s flush,
  hloop_fe (S f) s flush
  = (htrip_fe s flush
     /\ match snd (deflate_huff_body s flush) with LCont => hloop_fe f (fst (deflate_huff_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

Definition htail_fe1 (s : deflate_state) (flush : Z) : Prop :=
  (flush = Z_FINISH -> fb_entry (set_insert s 0) 1)
  /\ (flush <> Z_FINISH -> ds_sym_next s <> 0 -> fb_entry (set_insert s 0) 0).

Definition htail_fe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_huff_loop f X flush) with Some _ => True | None => htail_fe1 (fst (deflate_huff_loop f X flush)) flush end.

Lemma htail_fe_S : forall flush f X,
  htail_fe flush (S f) X = match snd (deflate_huff_body X flush) with
                           | LCont => htail_fe flush f (fst (deflate_huff_body X flush))
                           | LBreak => htail_fe1 (fst (deflate_huff_body X flush)) flush
                           | LRet bs => True
                           end.
Proof.
  intros flush f X. unfold htail_fe. cbn [deflate_huff_loop].
  destruct (deflate_huff_body X flush) as [s' o]. cbn [fst snd]. destruct o; reflexivity.
Qed.

Definition huff_fe (d : deflate_state) (flush : Z) : Prop := hloop_fe (lz_fuel d) d flush /\ htail_fe flush (lz_fuel d) d.

(** ** fb_entry at deflate_rle's flush sites (UW_Rl_fe's) *)
Definition rtrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (rl_fill s flush) = None -> fb_entry (fst (rl_tally (rl_scan (fst (rl_fill s flush))))) 0.

Definition rtail_fe1 (s1 : deflate_state) (flush : Z) : Prop :=
  (flush = Z_FINISH -> fb_entry (set_insert s1 0) 1)
  /\ (flush <> Z_FINISH -> ds_sym_next s1 <> 0 -> fb_entry (set_insert s1 0) 0).

Fixpoint rfe_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => rtrip_fe s flush
           /\ match snd (deflate_rle_body s flush) with
              | LCont => rfe_ok f (fst (deflate_rle_body s flush)) flush
              | LBreak => rtail_fe1 (fst (deflate_rle_body s flush)) flush
              | LRet _ => True
              end
  end.

Definition rle_fe (d : deflate_state) (flush : Z) : Prop := rfe_ok (lz_fuel d) d flush.
