(** * spec/zmodel/InflatePadOk: the pad a J6U inflate call may run over (      , Part D, C3 / PAD_OBLIV, 2026-10-31;
                 04:27Z form (a)). The call layer views the input 4 bytes early; those 4 bytes are [p], the memory below
    next_in. [pad_ok p inb out_cap]: they are zero (dsl: sc_in's arena header), or inflate_fast cannot run in this call
    (fewer than 6 input or 258 output bytes), so nothing below next_in is read (PRIME_UNDERFLOW; pc-inflate's
    pad_obliv). One named premise, so a change to the condition touches one line.
    Also here: the record facts over pc-inflate's [spad p] the call theorems need, and [padobl_stmt], the loop
    equation over [spad p] for both cases of pad_ok (pc-inflate's pad_obliv, with the zero case), stated over the padded
    record (NI is the padded length). NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From Stdlib Require FunctionalExtensionality.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflatePadObliv InflatePadOblivLoop.
Import ListNotations.
Local Open Scope Z_scope.

(** the condition, in the call's terms (the unpadded input list, the output room) *)
Definition pad_ok (p inb : list Z) (out_cap : Z) : Prop := p = [0; 0; 0; 0] \/ zlength inb < 6 \/ out_cap < 258.

(** the pad is 4 bytes (they come from memory) *)
Definition pad_bytes (p : list Z) : Prop := length p = 4%nat /\ forall i, 0 <= i < 4 -> 0 <= nth (Z.to_nat i) p 0 < 256.

Lemma pad_bytes_zero : pad_bytes [0; 0; 0; 0].
Proof.
  split; [reflexivity|]. intros i Hi. destruct (Z.to_nat i) as [|[|[|[|k]]]]; cbn; try lia. destruct k; cbn; lia.
Qed.

(** the loop over a record padded with [p] (padobl_stmt): pc-inflate's pad_obliv_ok (           ), the short case, or
    a record the pad leaves as it is *)
Definition padobl_stmt : Prop :=
  forall (iv : ivariant) (flush NI NO WN TOT0 : Z) (p : list Z) (w : iw),
    0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> pinvc NI NO WN TOT0 w -> 4 <= ir_next (w_r w) ->
    (NO < 258 \/ NI < 10) \/ InflatePadObliv.spad p w = w ->
    inf_loop iv flush (InflatePadObliv.spad p w)
    = (fst (inf_loop iv flush w), InflatePadObliv.spad p (snd (inf_loop iv flush w))).

Lemma padobl_ok : padobl_stmt.
Proof.
  intros iv flush NI NO WN TOT0 p w N32 O32 PI N4 C.
  exact (InflatePadOblivLoop.pad_obliv_ok iv flush NI NO WN TOT0 p N32 O32 w PI N4 C).
Qed.

Lemma arr_get_padp_lo : forall p a i, 0 <= i < 4 -> arr_get (InflatePadObliv.arr_padp p a) i = nth (Z.to_nat i) p 0.
Proof.
  intros p a i Hi. unfold InflatePadObliv.arr_padp. rewrite InflatePadObliv.arr_get_init'.
  replace (i <? 4) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
Lemma arr_len_padp : forall p a, arr_len (InflatePadObliv.arr_padp p a) = arr_len a.
Proof. reflexivity. Qed.

(** CINV / LRNGq over the padded record: only the input bytes' clause reads the pad *)
Lemma cinv_cpad : forall NI NO p c, pad_bytes p -> CINV NI NO c -> CINV NI NO (InflatePadObliv.cpad p c).
Proof.
  intros NI NO p c PB (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14).
  refine (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C8 (conj _ (conj C10 (conj C11 (conj C12
            (conj C13 C14))))))))))))).
  intros i Hi. unfold InflatePadObliv.cpad. cbn [ic_input icset_input]. destruct (Z_lt_le_dec i 4) as [Lo|Hi4].
  - rewrite arr_get_padp_lo by lia. apply (proj2 PB). lia.
  - rewrite InflatePadObliv.arr_get_padp by exact Hi4. apply C9. exact Hi.
Qed.
Lemma lrngq_spad : forall NI NO WN TOT0 p w, pad_bytes p ->
  LRNGq NI NO WN TOT0 w -> LRNGq NI NO WN TOT0 (InflatePadObliv.spad p w).
Proof.
  intros NI NO WN TOT0 p [s c r] PB L. apply LRNGq_iff in L. destruct L as (S & C & R & W & X).
  unfold InflatePadObliv.spad. cbn [w_s w_c w_r]. apply LRNGq_iff.
  exact (conj S (conj (cinv_cpad NI NO p c PB C) (conj R (conj W X)))).
Qed.

(** pinvc over the padded record: LRNGq as above; the rest reads no input entry *)
Lemma pinvc_spad : forall NI NO WN TOT0 p w, pad_bytes p ->
  pinvc NI NO WN TOT0 w -> pinvc NI NO WN TOT0 (InflatePadObliv.spad p w).
Proof.
  intros NI NO WN TOT0 p w PB (R & L & S & X & B & C & W).
  split; [exact R|]. split; [exact (lrngq_spad NI NO WN TOT0 p w PB L)|].
  destruct w as [s c r]. exact (conj S (conj X (conj B (conj C W)))).
Qed.

(** the zero case on the call layer's padded record: wpad of an input built by arr_of_list (arr_pad4 is an arr_init
    with an empty map, 0 below 4 since arr_of_list's default is 0), so the zero pad leaves it as it is
    (functional_extensionality on the default function; pc-inflate's             note, item 2) *)
Lemma spad_zero_wpad : forall (w : iw) (l : list Z), ic_input (w_c w) = arr_of_list l ->
  InflatePadObliv.spad [0; 0; 0; 0] (wpad w) = wpad w.
Proof.
  intros [s c r] l E. cbn [w_c] in E. unfold InflatePadObliv.spad, wpad. cbn [w_s w_c w_r]. f_equal.
  unfold InflatePadObliv.cpad. cbn [ic_input icset_input icset_next_in]. unfold InflatePadObliv.arr_padp, arr_pad4.
  rewrite arr_len_init.
  replace (fun i => if i <? 4 then nth (Z.to_nat i) [0; 0; 0; 0] 0 else arr_get (arr_init (arr_len (ic_input c) + 4)
             (fun i0 => arr_get (ic_input c) (i0 - 4))) i)
    with (fun i => arr_get (ic_input c) (i - 4)).
  - destruct c; reflexivity.
  - apply FunctionalExtensionality.functional_extensionality. intros i. rewrite arr_get_init.
    destruct (Z.ltb_spec i 4) as [Lo|Hi]; [|reflexivity].
    rewrite E. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 (i - 4) 0).
    replace (0 <=? i - 4) with false by (symmetry; apply Z.leb_gt; lia). cbn [andb]. rewrite arr_get_make.
    destruct (Z.to_nat i) as [|[|[|[|k]]]]; try reflexivity. destruct k; reflexivity.
Qed.
