(*         (E9z-model,           ; turned around            by             's E9z shapes r6): the window-bits clause
   kept beside UIc. wbits is 0 only with a zlib / gzip wrapper (wrap <> 0: raw streams get wbits 8..15 from
   inflateReset2, and 15u's inflateSync sets wbits 15 before it goes raw), and then only before a header (HEAD) or after
   an error (BAD, MEM, SYNC), with no window. Definitions only; the facts over it are InfcWb0's. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState.
Local Open Scope Z_scope.

Definition WCL (s : inflate_state) : Prop :=
  is_wbits s = 0 -> is_wrap s <> 0 /\ (is_mode s = HEAD \/ BAD <= is_mode s) /\ is_window_blk s = None.

(*         (E9z-model, (B'),           ): folded forms of SRNGq's window-bits range and window shape. The kits' pinv_open
   keeps these (and WCL) folded, since lia splits on every disjunction and implication in its context, and adds the
   conjunctive range [0 <= wbits <= 23] that lia can use *)
Definition WBH (x : Z) : Prop := x = 0 \/ 8 <= x <= 23.
Definition WSH (b : option blk) (n x : Z) : Prop := b <> None -> n = 2 ^ x.
Lemma wbh_in : forall x, x = 0 \/ 8 <= x <= 23 -> WBH x /\ 0 <= x <= 23.
Proof. intros x H. split; [exact H | destruct H; lia]. Qed.
Lemma wsh_in : forall (b : option blk) (n x : Z), (b <> None -> n = 2 ^ x) -> WSH b n x.
Proof. intros b n x H. exact H. Qed.
