(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of            (md5                                 ), pc-inflate           , I4a; module paths only *)
(* g-residue            (I4a 15 -> WB, for pc-inflate;           s2, pc-inflate's        split): KEEP at any nonzero
   wbits. Section KeepI's invariant and keep_dead read wbits <> 0 (was wbits = 15). KEEP_dispatch is now stated as
   UB.R2W.ZTW.T_KEEPw; NEW KEEP_dispatch_nz (no GZ), KEEP_dispatch_WB (ZS2i.Section Call's H_KEEP at WB, 0 < WB) and
   KEEP_dispatch15 (the old wbits-15 text, under a new name). *)
(** * R2.ZTrav — Z1 piece (3a): what one trip of the slow machine keeps (       ,           ;           Z1 split,
      pc-inflate's amendments 1 / 3 / 4 / 5, its        answer and its        /        asks)

    A weakest-precondition form: [Wp Qr Ql m w] says every ARun outcome of [m] at [w] satisfies [Qr] and every ALeave
    outcome satisfies [Ql]. It composes through [abind] ([wp_bind]); a value read by [gs] is the state's own field.
    The loops are closed once: NEEDBITS / DECODE end at an [SEB] state (only the bit registers moved), the code-length
    loops at a [CL] state (also lens / have, and mode BAD). [wsolve] runs an arm's program.
    - [WIN_dispatch]: a trip keeps the window fields (only the exit's updatewindow writes them). NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvTbl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------- *)
(** *** The weakest precondition and its rules                          *)
(* ------------------------------------------------------------------- *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition Wp {A} (Qr : A -> iw -> Prop) (Ql : iw -> Prop) (m : AM A) (w : iw) : Prop :=
  (forall a w1, m w = ARun a w1 -> Qr a w1) /\ (forall w1, m w = ALeave w1 -> Ql w1).

Lemma wp_bind : forall {A B} (Qr : B -> iw -> Prop) Ql (m : AM A) (f : A -> AM B) w,
  Wp (fun a w1 => Wp Qr Ql (f a) w1) Ql m w -> Wp Qr Ql (abind m f) w.
Proof.
  intros A B Qr Ql m f w [H1 H2]. unfold abind. split.
  - intros b w2. destruct (m w) as [a w1|w1|rc w1] eqn:Em; intros E; [|discriminate E|discriminate E].
    exact (proj1 (H1 a w1 eq_refl) b w2 E).
  - intros w2. destruct (m w) as [a w1|w1|rc w1] eqn:Em; intros E; [| |discriminate E].
    + exact (proj2 (H1 a w1 eq_refl) w2 E).
    + injection E as <-. exact (H2 w1 eq_refl).
Qed.

End RtBudS.
Local Ltac prim_e E :=
  cbv beta iota zeta delta [aret aleave areturn gs gc gr us uc ur amodify aget] in E;
  first [ injection E as <- <-; assumption | injection E as <-; assumption | discriminate E ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac prim := split;
  [ let a := fresh "a" in let w1 := fresh "w" in let E := fresh "E" in intros a w1 E; prim_e E
  | let w1 := fresh "w" in let E := fresh "E" in intros w1 E; prim_e E ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma wp_ret : forall {A} (Qr : A -> iw -> Prop) Ql a w, Qr a w -> Wp Qr Ql (aret a) w.
Proof. intros. prim. Qed.
Lemma wp_leave : forall {A} (Qr : A -> iw -> Prop) Ql w, Ql w -> Wp Qr Ql aleave w.
Proof. intros. prim. Qed.
Lemma wp_return : forall {A} (Qr : A -> iw -> Prop) Ql rc w, Wp Qr Ql (areturn rc) w.
Proof. intros. prim. Qed.
Lemma wp_gs : forall {A} (Qr : A -> iw -> Prop) Ql f w, Qr (f (w_s w)) w -> Wp Qr Ql (gs f) w.
Proof. intros. prim. Qed.
Lemma wp_gc : forall {A} (Qr : A -> iw -> Prop) Ql f w, Qr (f (w_c w)) w -> Wp Qr Ql (gc f) w.
Proof. intros. prim. Qed.
Lemma wp_gr : forall {A} (Qr : A -> iw -> Prop) Ql f w, Qr (f (w_r w)) w -> Wp Qr Ql (gr f) w.
Proof. intros. prim. Qed.
Lemma wp_us : forall (Qr : unit -> iw -> Prop) Ql f w, Qr tt (wset_s w (f (w_s w))) -> Wp Qr Ql (us f) w.
Proof. intros. prim. Qed.
Lemma wp_uc : forall (Qr : unit -> iw -> Prop) Ql f w, Qr tt (wset_c w (f (w_c w))) -> Wp Qr Ql (uc f) w.
Proof. intros. prim. Qed.
Lemma wp_ur : forall (Qr : unit -> iw -> Prop) Ql f w, Qr tt (wset_r w (f (w_r w))) -> Wp Qr Ql (ur f) w.
Proof. intros. prim. Qed.
Lemma wp_mod : forall (Qr : unit -> iw -> Prop) Ql f w, Qr tt (f w) -> Wp Qr Ql (amodify f) w.
Proof. intros. prim. Qed.
Lemma wp_aget : forall (Qr : iw -> iw -> Prop) Ql w, Qr w w -> Wp Qr Ql aget w.
Proof. intros. prim. Qed.
Lemma wp_raw : forall {A} (Qr : A -> iw -> Prop) Ql (m : AM A) w,
  (forall a w1, m w = ARun a w1 -> Qr a w1) -> (forall w1, m w = ALeave w1 -> Ql w1) -> Wp Qr Ql m w.
Proof. intros A Qr Ql m w H1 H2. split; assumption. Qed.

(* ------------------------------------------------------------------- *)
(** *** The loops: NEEDBITS / DECODE move only the bit registers          *)
(* ------------------------------------------------------------------- *)
Definition SEB (w w' : iw) : Prop :=
  w_s w' = w_s w /\ w_c w' = w_c w /\ ir_put (w_r w') = ir_put (w_r w) /\ ir_left (w_r w') = ir_left (w_r w)
  /\ ir_in (w_r w') = ir_in (w_r w) /\ ir_out (w_r w') = ir_out (w_r w) /\ ir_ret (w_r w') = ir_ret (w_r w)
  /\ (0 <= ir_have (w_r w) -> 0 <= ir_have (w_r w'))
  /\ (ir_have (w_r w) = 0 -> ir_have (w_r w') = 0 /\ ir_bits (w_r w') = ir_bits (w_r w))
  /\ ir_next (w_r w) <= ir_next (w_r w').

Lemma SEB_refl : forall w, SEB w w.
Proof. intros w. unfold SEB. repeat split; intros; try split; auto; lia. Qed.
Lemma SEB_trans : forall w1 w2 w3, SEB w1 w2 -> SEB w2 w3 -> SEB w1 w3.
Proof.
  intros w1 w2 w3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10)
    (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
  unfold SEB. rewrite B1, B2, B3, B4, B5, B6, B7.
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
  split; [exact A6|]. split; [exact A7|]. split; [intros H0; exact (B8 (A8 H0))|]. split; [|lia].
  intros H0. destruct (A9 H0) as [X Y]. destruct (B9 X) as [U V]. split; [exact U | rewrite V; exact Y].
Qed.

(** PULLBYTE leaves unchanged (when [have = 0]); it runs only when [have <> 0] *)
Lemma wp_pull : forall Qr Ql w,
  (forall w', SEB w w' -> ir_have (w_r w) <> 0 -> Qr tt w') -> Ql w -> Wp Qr Ql PULLBYTE w.
Proof.
  intros Qr Ql w HR HL. unfold PULLBYTE. split.
  - intros a w1. cbv beta zeta. destruct (ir_have (w_r w) =? 0) eqn:Eh; intros E; [discriminate E|].
    injection E as <- <-. apply Z.eqb_neq in Eh. apply HR; [|exact Eh].
    unfold SEB. cbn [w_s w_c w_r wset_r ir_put ir_left ir_in ir_out ir_ret ir_have ir_bits ir_next].
    repeat split; try reflexivity.
    (* [split] also opens the [have = 0 -> ..] clause, so its goals come with that premise in context *)
    all: first [ intros H0; exact (proj1 (wrap32_range _)) | exfalso; apply Eh; assumption | lia ].
  - intros w1. cbv beta zeta. destruct (ir_have (w_r w) =? 0); intros E; [|discriminate E].
    injection E as <-. exact HL.
Qed.

(** NEEDBITS: a run from [have = 0] pulled nothing, so [n <= bits]; a leave is a PULLBYTE called at [bits < n] *)
Lemma wp_needbits_k : forall k n Qr Ql w,
  (forall w', SEB w w' -> (ir_have (w_r w) = 0 -> (0 < k)%nat -> n <= ir_bits (w_r w)) -> Qr tt w') ->
  (forall w', SEB w w' -> ir_bits (w_r w') < n -> Ql w') -> Wp Qr Ql (NEEDBITS_k k n) w.
Proof.
  induction k as [|k IH]; intros n Qr Ql w HR HL; cbn [NEEDBITS_k].
  - apply wp_ret. apply HR; [apply SEB_refl | intros _ H; inversion H].
  - apply wp_bind. apply wp_gr. cbv beta.
    destruct (ir_bits (w_r w) <? n) eqn:Eb.
    + apply wp_bind. apply wp_pull.
      * intros w' S1 Hh. cbv beta. apply IH.
        -- intros w'' S2 _. apply HR; [eapply SEB_trans; eassumption | intros H0; contradiction].
        -- intros w'' S2 Hb. apply HL; [eapply SEB_trans; eassumption | exact Hb].
      * apply HL; [apply SEB_refl | apply Z.ltb_lt; exact Eb].
    + apply wp_ret. apply HR; [apply SEB_refl | intros _ _; apply Z.ltb_ge; exact Eb].
Qed.

Lemma wp_decode_k : forall k p index need Qr Ql w,
  (forall a w', SEB w w' -> Qr a w') -> (forall w', SEB w w' -> Ql w') -> Wp Qr Ql (DECODE_k k p index need) w.
Proof.
  induction k as [|k IH]; intros p index need Qr Ql w HR HL; cbn [DECODE_k]; unfold HOLD.
  - apply wp_bind. apply wp_gr. cbv beta. apply wp_gs. apply HR. apply SEB_refl.
  - apply wp_bind. apply wp_gr. cbv beta. apply wp_bind. apply wp_gr. cbv beta. apply wp_bind. apply wp_gs. cbv beta.
    match goal with |- context [if ?c then _ else _] => destruct c end.
    + apply wp_ret. apply HR. apply SEB_refl.
    + apply wp_bind. apply wp_pull.
      * intros w' S1 _. cbv beta. apply IH; intros; [apply HR | apply HL]; eapply SEB_trans; eassumption.
      * apply HL. apply SEB_refl.
Qed.

(* ------------------------------------------------------------------- *)
(** *** The code-length loops: also lens / have, msg, and mode BAD        *)
(* ------------------------------------------------------------------- *)
Definition scrub (s : inflate_state) : inflate_state := iset_mode (iset_have (iset_lens s (arr_make 0 0)) 0) 0.

Definition CL (w w' : iw) : Prop :=
  scrub (w_s w') = scrub (w_s w) /\ icset_msg (w_c w') 0 = icset_msg (w_c w) 0
  /\ ir_put (w_r w') = ir_put (w_r w) /\ ir_left (w_r w') = ir_left (w_r w) /\ ir_in (w_r w') = ir_in (w_r w)
  /\ ir_out (w_r w') = ir_out (w_r w) /\ ir_ret (w_r w') = ir_ret (w_r w)
  /\ (is_mode (w_s w') = is_mode (w_s w) \/ is_mode (w_s w') = BAD)
  /\ (0 <= ir_have (w_r w) -> 0 <= ir_have (w_r w'))
  /\ (ir_have (w_r w) = 0 -> ir_have (w_r w') = 0)
  /\ ir_next (w_r w) <= ir_next (w_r w').

Lemma CL_refl : forall w, CL w w.
Proof. intros w. unfold CL. repeat split; auto; lia. Qed.
Lemma CL_trans : forall w1 w2 w3, CL w1 w2 -> CL w2 w3 -> CL w1 w3.
Proof.
  intros w1 w2 w3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11)
    (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  unfold CL. rewrite B1, B2, B3, B4, B5, B6, B7.
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
  split; [exact A6|]. split; [exact A7|].
  split; [destruct A8 as [A8|A8]; destruct B8 as [B8|B8]; rewrite ?B8, ?A8; auto|].
  split; [intros H0; exact (B9 (A9 H0))|]. split; [intros H0; exact (B10 (A10 H0))|]. lia.
Qed.
Lemma SEB_CL : forall w w', SEB w w' -> CL w w'.
Proof.
  intros w w' (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10). unfold CL. rewrite A1, A2.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
  split; [exact A6|]. split; [exact A7|]. split; [left; reflexivity|]. split; [exact A8|].
  split; [intros H0; exact (proj1 (A9 H0))|]. exact A10.
Qed.

(** field transfer across a [CL] step *)
Lemma CL_s : forall w w', CL w w' -> forall (f : inflate_state -> Z), (forall s, f (scrub s) = f s) ->
  f (w_s w') = f (w_s w).
Proof. intros w w' (A & _) f Hf. rewrite <- (Hf (w_s w')), <- (Hf (w_s w)), A. reflexivity. Qed.
Lemma CL_c : forall w w', CL w w' -> ic_outbuf (w_c w') = ic_outbuf (w_c w).
Proof. intros w w' (_ & A & _). exact (f_equal ic_outbuf A). Qed.

(** reduction of record projections over setters, on the state argument only *)
End RtBudS.
Local Ltac wnormt t :=
  eval cbn [w_s w_c w_r wset_s wset_c wset_r
       is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk
       iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize
       iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode
       iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work
       iset_codes iset_sane iset_back iset_was iset_self_blk
       ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out
       icset_adler icset_data_type icset_msg
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
       irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret] in t.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac wnorm :=
  lazymatch goal with
  | |- Wp ?Qr ?Ql ?m ?w => let w' := wnormt w in change (Wp Qr Ql m w')
  | _ => idtac
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac wred := cbn [w_s w_c w_r wset_s wset_c wset_r
       is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk
       iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize
       iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode
       iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work
       iset_codes iset_sane iset_back iset_was iset_self_blk
       ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out
       icset_adler icset_data_type icset_msg
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
       irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret scrub CL SEB] in *.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** after an SEB loop: the new state is [mkW s c (mkIR n h put left hold bits in out ret)] with s, c, put, left, in,
    out, ret the old ones *)
End RtBudS.
Local Ltac seb_fin w' HS :=
  let s := fresh "s" in let c := fresh "c" in
  let n := fresh "n" in let h := fresh "h" in let p := fresh "p" in let l := fresh "l" in
  let ho := fresh "ho" in let b := fresh "b" in let i := fresh "i" in let o := fresh "o" in let rt := fresh "rt" in
  destruct w' as [s c [n h p l ho b i o rt]];
  let Es := fresh "Es" in let Ec := fresh "Ec" in let Ep := fresh "Ep" in let El := fresh "El" in
  let Ei := fresh "Ei" in let Eo := fresh "Eo" in let Er := fresh "Er" in let Eh := fresh "Eh" in
  let Eh0 := fresh "Eh0" in let Enx := fresh "Enx" in
  destruct HS as (Es & Ec & Ep & El & Ei & Eo & Er & Eh & Eh0 & Enx);
  cbn [w_s w_c w_r ir_put ir_left ir_in ir_out ir_ret ir_have ir_bits ir_next] in *;
  subst s c p l i o rt; cbv beta; wnorm.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac seb_intro := let w' := fresh "w" in let HS := fresh "HS" in intros w' HS; seb_fin w' HS.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac seb_intro1 :=
  let w' := fresh "w" in let HS := fresh "HS" in let HN := fresh "HN" in intros w' HS HN; seb_fin w' HS.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** a raw [fun w => ...] program: run it and read its outcome *)
End RtBudS.
Local Ltac wraw_e E :=
  cbv beta iota zeta in E;
  repeat (match type of E with context [match ?x with _ => _ end] =>
            let Hx := fresh "Hx" in destruct x eqn:Hx; cbv beta iota zeta in E end);
  first [ injection E as <- <-; cbv beta; wnorm | discriminate E ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac wraw :=
  apply wp_raw;
  [ let a := fresh "a" in let w1 := fresh "w" in let E := fresh "E" in intros a w1 E; wraw_e E
  | let w1 := fresh "w" in let E := fresh "E" in intros w1 E; wraw_e E ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** one step of an arm's program. [arm_tac] closes a chained arm by its lemma (and must fail elsewhere); [loop_tac]
    closes a code-length loop. Dead branches of [ivar_slow] / [Z_NO_FLUSH] die by [cbn] on their condition. *)
End RtBudS.
Local Ltac wstep arm_tac loop_tac :=
  lazymatch goal with
  | |- Wp _ _ (abind _ _) _ => apply wp_bind
  | |- Wp _ _ (aret _) _ => apply wp_ret; cbv beta iota zeta
  | |- Wp _ _ aleave _ => apply wp_leave; cbv beta
  | |- Wp _ _ (areturn _) _ => apply wp_return
  | |- Wp _ _ (gs _) _ => apply wp_gs; cbv beta iota zeta; wnorm
  | |- Wp _ _ (gc _) _ => apply wp_gc; cbv beta iota zeta; wnorm
  | |- Wp _ _ (gr _) _ => apply wp_gr; cbv beta iota zeta; wnorm
  | |- Wp _ _ (us _) _ => apply wp_us; cbv beta iota zeta; wnorm
  | |- Wp _ _ (uc _) _ => apply wp_uc; cbv beta iota zeta; wnorm
  | |- Wp _ _ (ur _) _ => apply wp_ur; cbv beta iota zeta; wnorm
  | |- Wp _ _ (amodify _) _ => apply wp_mod; cbv beta iota zeta; wnorm
  | |- Wp _ _ aget _ => apply wp_aget; cbv beta iota zeta; wnorm
  | |- Wp _ _ PULLBYTE _ => apply wp_pull; [ seb_intro1 | cbv beta ]
  | |- Wp _ _ (NEEDBITS_k _ _) _ => apply wp_needbits_k; seb_intro1
  | |- Wp _ _ (DECODE_k _ _ _ _) _ => apply wp_decode_k; [ let v := fresh "v" in intros v; seb_intro | seb_intro ]
  | |- Wp _ _ (codelens_while _) _ => loop_tac
  | |- Wp _ _ (lenlens_while1 _) _ => loop_tac
  | |- Wp _ _ (lenlens_while2 _) _ => loop_tac
  | |- Wp _ _ (match (if ?c then _ else _) with _ => _ end) _ =>
      let Hc := fresh "Hc" in destruct c eqn:Hc; cbv beta iota zeta
  | |- Wp _ _ (if ?c then _ else _) _ =>
      let Hc := fresh "Hc" in destruct c eqn:Hc; cbv beta iota zeta; try (exfalso; cbn in Hc; discriminate Hc)
  | |- Wp _ _ (match ?x with _ => _ end) _ => let Hx := fresh "Hx" in destruct x eqn:Hx; cbv beta iota zeta
  | |- Wp _ _ (fun _ => _) _ => wraw
  | |- Wp _ _ ?m _ =>
      first [ arm_tac
            | progress unfold NEEDBITS, DECODE1, DECODE2, set_mode, set_msg, go_bad, set_adler_check, BITS, HOLD,
                DROPBITS, INITBITS, BYTEBITS, CRC2, CRC4, crc_input, aux, set_back, add_back, set_lens, lens_repeat,
                name_like, codelens_body
            | fail 1 "wstep: no rule for" m ]
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac wsolve arm_tac loop_tac := repeat (wstep arm_tac loop_tac).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** a [have] fact through a chain of loops: [0 <= have] and [have = 0] pass along each loop's implication *)
End RtBudS.
Local Ltac have_chain :=
  let H0 := fresh "H0" in intros H0;
  repeat match goal with
         | E : 0 <= ?a -> 0 <= ?h, H : 0 <= ?a |- _ => specialize (E H)
         | E : ?a = 0 -> ?h = 0 /\ _, H : ?a = 0 |- _ => let X := fresh in destruct (E H) as [X _]; clear E
         | E : ?a = 0 -> ?h = 0, H : ?a = 0 |- _ => specialize (E H)
         end; assumption.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** the leaf closer of the loop lemmas *)
End RtBudS.
Local Ltac cl_close :=
  repeat (match goal with |- context [match ?x with (_, _) => _ end] => destruct x; cbv beta iota end);
  unfold CL, scrub; wred; repeat split; try reflexivity; try assumption; try have_chain;
  try (match goal with |- ir_next _ <= _ => lia end);
  first [ left; reflexivity | right; reflexivity | idtac ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma wp_codelens_body : forall Qr Ql w,
  (forall a w', CL w w' -> (a = true -> is_mode (w_s w') = is_mode (w_s w)) -> Qr a w') ->
  (forall w', CL w w' -> is_mode (w_s w') = is_mode (w_s w) -> Ql w') -> Wp Qr Ql codelens_body w.
Proof.
  intros Qr Ql w HR HL. unfold codelens_body. wsolve fail fail.
  all: first [ apply HR | apply HL ]; cl_close.
  all: first [ intros ?; wred; reflexivity | let E := fresh in intros E; discriminate E ].
Qed.

Lemma wp_codelens_while : forall k Qr Ql w,
  (forall w', CL w w' -> Qr tt w') ->
  (forall w', CL w w' -> is_mode (w_s w') = is_mode (w_s w) -> Ql w') -> Wp Qr Ql (codelens_while k) w.
Proof.
  induction k as [|k IH]; intros Qr Ql w HR HL; cbn [codelens_while].
  - apply wp_ret. apply HR. apply CL_refl.
  - apply wp_bind. apply wp_gs. cbv beta.
    destruct (is_have (w_s w) <? is_nlen (w_s w) + is_ndist (w_s w)).
    + apply wp_bind. apply wp_codelens_body.
      * intros c w' C1 M1. cbv beta. destruct c.
        -- specialize (M1 eq_refl). apply IH.
           ++ intros w'' C2. apply HR. eapply CL_trans; eassumption.
           ++ intros w'' C2 M2. apply HL; [eapply CL_trans; eassumption | rewrite M2; exact M1].
        -- apply wp_ret. apply HR. exact C1.
      * intros w' C1 M1. apply HL; assumption.
    + apply wp_ret. apply HR. apply CL_refl.
Qed.

Lemma wp_lenlens_while1 : forall k Qr Ql w,
  (forall w', CL w w' -> is_mode (w_s w') = is_mode (w_s w) -> Qr tt w') ->
  (forall w', CL w w' -> is_mode (w_s w') = is_mode (w_s w) -> Ql w') -> Wp Qr Ql (lenlens_while1 k) w.
Proof.
  induction k as [|k IH]; intros Qr Ql w HR HL; cbn [lenlens_while1].
  - apply wp_ret. apply HR; [apply CL_refl | reflexivity].
  - wsolve fail ltac:(apply IH).
    all: try (let w'' := fresh "w" in let C2 := fresh "C2" in let M2 := fresh "M2" in intros w'' C2 M2;
              first [ apply HR | apply HL ]; [ eapply CL_trans; [| exact C2] | rewrite M2; wred; reflexivity ]).
    all: first [ apply HR | apply HL | idtac ]; cl_close.
Qed.

Lemma wp_lenlens_while2 : forall k Qr Ql w,
  (forall w', CL w w' -> is_mode (w_s w') = is_mode (w_s w) -> Qr tt w') ->
  (forall w', CL w w' -> is_mode (w_s w') = is_mode (w_s w) -> Ql w') -> Wp Qr Ql (lenlens_while2 k) w.
Proof.
  induction k as [|k IH]; intros Qr Ql w HR HL; cbn [lenlens_while2].
  - apply wp_ret. apply HR; [apply CL_refl | reflexivity].
  - wsolve fail ltac:(apply IH).
    all: try (let w'' := fresh "w" in let C2 := fresh "C2" in let M2 := fresh "M2" in intros w'' C2 M2;
              first [ apply HR | apply HL ]; [ eapply CL_trans; [| exact C2] | rewrite M2; wred; reflexivity ]).
    all: first [ apply HR | apply HL | idtac ]; cl_close.
Qed.

(** a [CL] state, written out: the old state with new lens / have / mode (the old mode or BAD) / msg / bit registers *)
Lemma scrub_eq : forall s s', scrub s' = scrub s ->
  s' = iset_mode (iset_have (iset_lens s (is_lens s')) (is_have s')) (is_mode s').
Proof.
  intros s s' H. unfold scrub, iset_mode, iset_have, iset_lens in *. destruct s, s'. cbn in H |- *.
  injection H; intros; subst; reflexivity.
Qed.
Lemma msg_eq : forall c c', icset_msg c' 0 = icset_msg c 0 -> c' = icset_msg c (ic_msg c').
Proof. intros c c' H. unfold icset_msg in *. destruct c, c'. cbn in H |- *. injection H; intros; subst; reflexivity. Qed.

Lemma CL_form : forall w w', CL w w' ->
  exists L H Mo Mg n h ho b,
    w' = mkW (iset_mode (iset_have (iset_lens (w_s w) L) H) Mo) (icset_msg (w_c w) Mg)
             (mkIR n h (ir_put (w_r w)) (ir_left (w_r w)) ho b (ir_in (w_r w)) (ir_out (w_r w)) (ir_ret (w_r w)))
    /\ (Mo = is_mode (w_s w) \/ Mo = BAD) /\ (0 <= ir_have (w_r w) -> 0 <= h) /\ (ir_have (w_r w) = 0 -> h = 0)
    /\ ir_next (w_r w) <= n.
Proof.
  intros w [s' c' r'] (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11). cbn [w_s w_c w_r] in *.
  exists (is_lens s'), (is_have s'), (is_mode s'), (ic_msg c'), (ir_next r'), (ir_have r'), (ir_hold r'), (ir_bits r').
  split; [|exact (conj A8 (conj A9 (conj A10 A11)))].
  rewrite <- (scrub_eq _ _ A1), <- (msg_eq _ _ A2). destruct r' as [n' h' p' l' ho' b' i' o' rt'].
  cbn [ir_put ir_left ir_in ir_out ir_ret ir_next ir_have ir_hold ir_bits] in *. subst. reflexivity.
Qed.

End RtBudS.
Local Ltac cl_loop :=
  first [ apply wp_codelens_while | apply wp_lenlens_while1 | apply wp_lenlens_while2 ];
  let w' := fresh "w" in let HC := fresh "HC" in intros w' HC;
  (* a leave keeps the mode: the BAD case of [CL] is rewritten away there *)
  let HMd := fresh "HMd" in (try intros HMd);
  let L := fresh "L" in let H := fresh "H" in let Mo := fresh "Mo" in let Mg := fresh "Mg" in
  let n := fresh "n" in let h := fresh "h" in let ho := fresh "ho" in let b := fresh "b" in
  let Ew := fresh "Ew" in let EMo := fresh "EMo" in let Ehc := fresh "Ehc" in let Ehz := fresh "Ehz" in
  let Enc := fresh "Enc" in
  destruct (CL_form _ _ HC) as (L & H & Mo & Mg & n & h & ho & b & Ew & [EMo|EMo] & Ehc & Ehz & Enc); clear HC;
  subst w' Mo;
  try (cbn [w_s is_mode iset_mode] in HMd; rewrite HMd);
  cbv beta; wnorm.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** a chained arm, closed by its lemma only when the program's head is that arm: a failed [eapply] against another arm
    unfolds both bodies and runs for minutes *)
End RtBudS.
Local Ltac head_of t := lazymatch t with ?f _ => head_of f | _ => t end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac call_arm c lem := idtac;
  lazymatch goal with |- Wp _ _ ?m _ => let h := head_of m in tryif constr_eq h c then eapply lem else fail end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** the arm lemmas' mode premises *)
End RtBudS.
Local Ltac mode_close :=
  first [ reflexivity | assumption | (left; assumption) | (right; reflexivity) | (left; reflexivity)
        | (apply Z.eqb_eq; assumption) | (right; apply Z.eqb_eq; assumption) | (left; apply Z.eqb_eq; assumption) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* ------------------------------------------------------------------- *)
(** *** WinEq: no arm writes the window fields                           *)
(* ------------------------------------------------------------------- *)
Lemma WinEq_refl : forall w, WinEq w w.
Proof. intros w. unfold WinEq. repeat split; reflexivity. Qed.

Lemma CL_any : forall w w', CL w w' -> forall {T} (f : inflate_state -> T), (forall s, f (scrub s) = f s) ->
  f (w_s w') = f (w_s w).
Proof. intros w w' (A & _) T f Hf. rewrite <- (Hf (w_s w')), <- (Hf (w_s w)), A. reflexivity. Qed.

Section Win.
  Variable w0 : iw.
  Local Notation WW m w := (Wp (fun _ w1 => WinEq w0 w1) (fun w1 => WinEq w0 w1) m w).

  Local Ltac side := first [ mode_close | (unfold WinEq in *; wred; tauto) ].
  Local Ltac go arm := wsolve arm cl_loop; try side.

  Lemma win_DONE : forall w, is_mode (w_s w) = DONE -> WinEq w0 w -> WW arm_DONE w.
  Proof. intros w HM HI. unfold arm_DONE. go fail. Qed.
  Lemma win_LENGTH : forall w, is_mode (w_s w) = LENGTH -> WinEq w0 w -> WW arm_LENGTH w.
  Proof. intros w HM HI. unfold arm_LENGTH. go ltac:(call_arm arm_DONE win_DONE). Qed.
  Lemma win_CHECK : forall w, is_mode (w_s w) = CHECK -> WinEq w0 w -> WW arm_CHECK w.
  Proof. intros w HM HI. unfold arm_CHECK. go ltac:(call_arm arm_LENGTH win_LENGTH). Qed.
  Lemma win_LIT : forall w, is_mode (w_s w) = LIT -> WinEq w0 w -> WW arm_LIT w.
  Proof. intros w HM HI. unfold arm_LIT. go fail. Qed.
  Lemma win_MATCH : forall w, is_mode (w_s w) = MATCH -> WinEq w0 w -> WW (arm_MATCH ivar_slow) w.
  Proof. intros w HM HI. unfold arm_MATCH. go fail. Qed.
  Lemma win_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> WinEq w0 w -> WW (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM HI. unfold arm_DISTEXT. go ltac:(call_arm arm_MATCH win_MATCH). Qed.
  Lemma win_DIST : forall w, is_mode (w_s w) = DIST -> WinEq w0 w -> WW (arm_DIST ivar_slow) w.
  Proof. intros w HM HI. unfold arm_DIST. go ltac:(call_arm arm_DISTEXT win_DISTEXT). Qed.
  Lemma win_LENEXT : forall w, is_mode (w_s w) = LENEXT -> WinEq w0 w -> WW (arm_LENEXT ivar_slow) w.
  Proof. intros w HM HI. unfold arm_LENEXT. go ltac:(call_arm arm_DIST win_DIST). Qed.
  Lemma win_LEN : forall w, is_mode (w_s w) = LEN -> WinEq w0 w -> WW (arm_LEN ivar_slow) w.
  Proof. intros w HM HI. unfold arm_LEN. go ltac:(call_arm arm_LENEXT win_LENEXT). Qed.
  Lemma win_LEN_ : forall w, is_mode (w_s w) = LEN_ -> WinEq w0 w -> WW (arm_LEN_ ivar_slow) w.
  Proof. intros w HM HI. unfold arm_LEN_. go ltac:(call_arm arm_LEN win_LEN). Qed.
  Lemma win_CODELENS : forall w, is_mode (w_s w) = CODELENS -> WinEq w0 w ->
    WW (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. unfold arm_CODELENS. go ltac:(call_arm arm_LEN_ win_LEN_). Qed.
  Lemma win_LENLENS : forall w, is_mode (w_s w) = LENLENS -> WinEq w0 w ->
    WW (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. unfold arm_LENLENS. go ltac:(call_arm arm_CODELENS win_CODELENS). Qed.
  Lemma win_TABLE : forall w, is_mode (w_s w) = TABLE -> WinEq w0 w -> WW (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. unfold arm_TABLE. go ltac:(call_arm arm_LENLENS win_LENLENS). Qed.
  Lemma win_COPY : forall w, is_mode (w_s w) = COPY -> WinEq w0 w -> WW arm_COPY w.
  Proof. intros w HM HI. unfold arm_COPY. go fail. Qed.
  Lemma win_COPY_ : forall w, is_mode (w_s w) = COPY_ -> WinEq w0 w -> WW arm_COPY_ w.
  Proof. intros w HM HI. unfold arm_COPY_. go ltac:(call_arm arm_COPY win_COPY). Qed.
  Lemma win_STORED : forall w, is_mode (w_s w) = STORED -> WinEq w0 w -> WW (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. unfold arm_STORED. go ltac:(call_arm arm_COPY_ win_COPY_). Qed.
  Lemma win_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO -> WinEq w0 w ->
    WW (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. unfold arm_TYPEDO. go fail. Qed.
  Lemma win_TYPE : forall w, is_mode (w_s w) = TYPE -> WinEq w0 w -> WW (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. unfold arm_TYPE. go ltac:(call_arm arm_TYPEDO win_TYPEDO). Qed.
  Lemma win_DICT : forall w, is_mode (w_s w) = DICT -> WinEq w0 w -> WW (arm_DICT ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. unfold arm_DICT. go ltac:(call_arm arm_TYPE win_TYPE). Qed.
  Lemma win_DICTID : forall w, is_mode (w_s w) = DICTID -> WinEq w0 w -> WW (arm_DICTID ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. unfold arm_DICTID. go ltac:(call_arm arm_DICT win_DICT). Qed.
  Lemma win_HCRC : forall w, is_mode (w_s w) = HCRC -> WinEq w0 w -> WW arm_HCRC w.
  Proof. intros w HM HI. unfold arm_HCRC. go fail. Qed.
  Lemma win_COMMENT : forall w, is_mode (w_s w) = COMMENT -> WinEq w0 w -> WW arm_COMMENT w.
  Proof. intros w HM HI. unfold arm_COMMENT. go ltac:(call_arm arm_HCRC win_HCRC). Qed.
  Lemma win_NAME : forall w, is_mode (w_s w) = NAME -> WinEq w0 w -> WW arm_NAME w.
  Proof. intros w HM HI. unfold arm_NAME. go ltac:(call_arm arm_COMMENT win_COMMENT). Qed.
  Lemma win_EXTRA : forall w, is_mode (w_s w) = EXTRA -> WinEq w0 w -> WW arm_EXTRA w.
  Proof. intros w HM HI. unfold arm_EXTRA. go ltac:(call_arm arm_NAME win_NAME). Qed.
  Lemma win_EXLEN : forall w, is_mode (w_s w) = EXLEN -> WinEq w0 w -> WW arm_EXLEN w.
  Proof. intros w HM HI. unfold arm_EXLEN. go ltac:(call_arm arm_EXTRA win_EXTRA). Qed.
  Lemma win_OS : forall w, is_mode (w_s w) = OS -> WinEq w0 w -> WW arm_OS w.
  Proof. intros w HM HI. unfold arm_OS. go ltac:(call_arm arm_EXLEN win_EXLEN). Qed.
  Lemma win_TIME : forall w, is_mode (w_s w) = TIME -> WinEq w0 w -> WW arm_TIME w.
  Proof. intros w HM HI. unfold arm_TIME. go ltac:(call_arm arm_OS win_OS). Qed.
  Lemma win_FLAGS : forall w, is_mode (w_s w) = FLAGS -> WinEq w0 w -> WW arm_FLAGS w.
  Proof. intros w HM HI. unfold arm_FLAGS. go ltac:(call_arm arm_TIME win_TIME). Qed.
  Lemma win_HEAD : forall w, is_mode (w_s w) = HEAD -> WinEq w0 w -> WW (arm_HEAD ivar_slow) w.
  Proof. intros w HM HI. unfold arm_HEAD. go fail. Qed.

  Lemma win_dispatch : forall w, WinEq w0 w -> WW (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w HI. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go ltac:(first [ call_arm arm_HEAD win_HEAD | call_arm arm_FLAGS win_FLAGS | call_arm arm_TIME win_TIME | call_arm arm_OS win_OS | call_arm arm_EXLEN win_EXLEN
                   | call_arm arm_EXTRA win_EXTRA | call_arm arm_NAME win_NAME | call_arm arm_COMMENT win_COMMENT | call_arm arm_HCRC win_HCRC | call_arm arm_DICTID win_DICTID
                   | call_arm arm_DICT win_DICT | call_arm arm_TYPE win_TYPE | call_arm arm_TYPEDO win_TYPEDO | call_arm arm_STORED win_STORED | call_arm arm_COPY_ win_COPY_
                   | call_arm arm_COPY win_COPY | call_arm arm_TABLE win_TABLE | call_arm arm_LENLENS win_LENLENS | call_arm arm_CODELENS win_CODELENS | call_arm arm_LEN_ win_LEN_
                   | call_arm arm_LEN win_LEN | call_arm arm_LENEXT win_LENEXT | call_arm arm_DIST win_DIST | call_arm arm_DISTEXT win_DISTEXT | call_arm arm_MATCH win_MATCH
                   | call_arm arm_LIT win_LIT | call_arm arm_CHECK win_CHECK | call_arm arm_LENGTH win_LENGTH | call_arm arm_DONE win_DONE ]).
  Qed.
End Win.

(** (3a'') pc-inflate's amendment 4 (      ), word for word. *)
Theorem WIN_dispatch : forall w,
  (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ARun tt w1 -> WinEq w w1) /\
  (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> WinEq w w1).
Proof.
  intros w. destruct (win_dispatch w w (WinEq_refl w)) as [H1 H2].
  split; [intros w1 E; exact (H1 tt w1 E) | exact H2].
Qed.

(* ------------------------------------------------------------------- *)
(** *** GZ: a gzip-only state stays gzip-only (pc-inflate's amendment 3) *)
(* ------------------------------------------------------------------- *)
End RtBudS.
Local Ltac tmode_ne := let E := fresh in intros E;
  unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY,
         TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC in E;
  discriminate E.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** the dead branches under GZ: wrap = 0, the zlib header, the dictionary modes *)
End RtBudS.
Local Ltac gz_dead :=
  exfalso;
  match goal with
  | H : (?m =? ?M) = true, D : ?m <> ?M |- _ => apply Z.eqb_eq in H; exact (D H)
  | H : negb (?m =? ?M) = false, D : ?m <> ?M |- _ => apply negb_false_iff, Z.eqb_eq in H; exact (D H)
  | H : negb (?a =? 0) && negb (?b =? 0) = false, Wa : ?a <> 0 |- _ =>
      apply andb_false_iff in H; destruct H as [H|H]; apply negb_false_iff, Z.eqb_eq in H;
      [ exact (Wa H)
      | match goal with F : _ -> _ -> _ -> _ -> _ -> ?b <> 0, HM : is_mode _ = _ |- _ =>
          revert H; apply F; rewrite HM; tmode_ne end ]
  | H : ((Z.land ?x 1 =? 0) || _) = false, W : Z.land ?x 1 = 0 |- _ => rewrite W in H; cbn in H; discriminate H
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac gz_flags :=
  let H1 := fresh in let H2 := fresh in let H3 := fresh in let H4 := fresh in let H5 := fresh in
  intros H1 H2 H3 H4 H5;
  first [ exfalso; first [ apply H1; reflexivity | apply H2; reflexivity | apply H3; reflexivity
                         | apply H4; reflexivity | apply H5; reflexivity ]
        | match goal with F : _ -> _ -> _ -> _ -> _ -> ?fl <> 0 |- ?fl <> 0 => apply F; assumption end
        | match goal with F : _ -> _ -> _ -> _ -> _ -> ?fl <> 0, HM : is_mode _ = _ |- ?fl <> 0 =>
            apply F; rewrite HM; tmode_ne end
        | match goal with F : _ -> _ -> _ -> _ -> _ -> ?fl <> 0, HM : _ \/ _ |- ?fl <> 0 =>
            apply F; destruct HM as [HM|HM]; rewrite HM; tmode_ne end
        | let E := fresh in intro E;
          match goal with H : negb (Z.land ?f 255 =? _) = false |- _ => rewrite E in H; vm_compute in H; discriminate H end ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac gz_leaf :=
  first [ assumption | tmode_ne | (match goal with HM : is_mode _ = _ |- _ => rewrite HM; tmode_ne end) | gz_flags ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section GzI.
  Local Notation WG m w := (Wp (fun _ w1 => GZ w1) (fun w1 => GZ w1) m w).
  Local Notation INV_gz w := (GZ w).
  Local Ltac pre_gz := let HI0 := fresh "HI0" in
    match goal with HI : GZ _ |- _ => pose proof HI as HI0 end;
    unfold GZ in HI0; cbv zeta in HI0;
    let W1 := fresh "W1" in let W2 := fresh "W2" in let D1 := fresh "D1" in let D2 := fresh "D2" in
    let F := fresh "F" in destruct HI0 as (W1 & W2 & D1 & D2 & F).
  Local Ltac side_gz := first [ mode_close | gz_dead | (unfold GZ; cbv zeta; wred; repeat split; gz_leaf) ].
  Local Ltac go_gz arm := wsolve arm cl_loop; try side_gz.

  Lemma gz_DONE : forall w, is_mode (w_s w) = DONE -> INV_gz w -> WG arm_DONE w.
  Proof. intros w HM HI. pre_gz. unfold arm_DONE. go_gz fail. Qed.
  Lemma gz_LENGTH : forall w, is_mode (w_s w) = LENGTH -> INV_gz w -> WG arm_LENGTH w.
  Proof. intros w HM HI. pre_gz. unfold arm_LENGTH. go_gz ltac:(call_arm arm_DONE gz_DONE). Qed.
  Lemma gz_CHECK : forall w, is_mode (w_s w) = CHECK -> INV_gz w -> WG arm_CHECK w.
  Proof. intros w HM HI. pre_gz. unfold arm_CHECK. go_gz ltac:(call_arm arm_LENGTH gz_LENGTH). Qed.
  Lemma gz_LIT : forall w, is_mode (w_s w) = LIT -> INV_gz w -> WG arm_LIT w.
  Proof. intros w HM HI. pre_gz. unfold arm_LIT. go_gz fail. Qed.
  Lemma gz_MATCH : forall w, is_mode (w_s w) = MATCH -> INV_gz w -> WG (arm_MATCH ivar_slow) w.
  Proof. intros w HM HI. pre_gz. unfold arm_MATCH. go_gz fail. Qed.
  Lemma gz_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> INV_gz w -> WG (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM HI. pre_gz. unfold arm_DISTEXT. go_gz ltac:(call_arm arm_MATCH gz_MATCH). Qed.
  Lemma gz_DIST : forall w, is_mode (w_s w) = DIST -> INV_gz w -> WG (arm_DIST ivar_slow) w.
  Proof. intros w HM HI. pre_gz. unfold arm_DIST. go_gz ltac:(call_arm arm_DISTEXT gz_DISTEXT). Qed.
  Lemma gz_LENEXT : forall w, is_mode (w_s w) = LENEXT -> INV_gz w -> WG (arm_LENEXT ivar_slow) w.
  Proof. intros w HM HI. pre_gz. unfold arm_LENEXT. go_gz ltac:(call_arm arm_DIST gz_DIST). Qed.
  Lemma gz_LEN : forall w, is_mode (w_s w) = LEN -> INV_gz w -> WG (arm_LEN ivar_slow) w.
  Proof. intros w HM HI. pre_gz. unfold arm_LEN. go_gz ltac:(call_arm arm_LENEXT gz_LENEXT). Qed.
  Lemma gz_LEN_ : forall w, is_mode (w_s w) = LEN_ -> INV_gz w -> WG (arm_LEN_ ivar_slow) w.
  Proof. intros w HM HI. pre_gz. unfold arm_LEN_. go_gz ltac:(call_arm arm_LEN gz_LEN). Qed.
  Lemma gz_CODELENS : forall w, is_mode (w_s w) = CODELENS -> INV_gz w -> WG (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_gz. unfold arm_CODELENS. go_gz ltac:(call_arm arm_LEN_ gz_LEN_). Qed.
  Lemma gz_LENLENS : forall w, is_mode (w_s w) = LENLENS -> INV_gz w -> WG (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_gz. unfold arm_LENLENS. go_gz ltac:(call_arm arm_CODELENS gz_CODELENS). Qed.
  Lemma gz_TABLE : forall w, is_mode (w_s w) = TABLE -> INV_gz w -> WG (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_gz. unfold arm_TABLE. go_gz ltac:(call_arm arm_LENLENS gz_LENLENS). Qed.
  Lemma gz_COPY : forall w, is_mode (w_s w) = COPY -> INV_gz w -> WG arm_COPY w.
  Proof. intros w HM HI. pre_gz. unfold arm_COPY. go_gz fail. Qed.
  Lemma gz_COPY_ : forall w, is_mode (w_s w) = COPY_ -> INV_gz w -> WG arm_COPY_ w.
  Proof. intros w HM HI. pre_gz. unfold arm_COPY_. go_gz ltac:(call_arm arm_COPY gz_COPY). Qed.
  Lemma gz_STORED : forall w, is_mode (w_s w) = STORED -> INV_gz w -> WG (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_gz. unfold arm_STORED. go_gz ltac:(call_arm arm_COPY_ gz_COPY_). Qed.
  Lemma gz_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO -> INV_gz w -> WG (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_gz. unfold arm_TYPEDO. go_gz fail. Qed.
  Lemma gz_TYPE : forall w, is_mode (w_s w) = TYPE -> INV_gz w -> WG (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_gz. unfold arm_TYPE. go_gz ltac:(call_arm arm_TYPEDO gz_TYPEDO). Qed.
  Lemma gz_HCRC : forall w, is_mode (w_s w) = HCRC -> INV_gz w -> WG arm_HCRC w.
  Proof. intros w HM HI. pre_gz. unfold arm_HCRC. go_gz fail. Qed.
  Lemma gz_COMMENT : forall w, is_mode (w_s w) = COMMENT -> INV_gz w -> WG arm_COMMENT w.
  Proof. intros w HM HI. pre_gz. unfold arm_COMMENT. go_gz ltac:(call_arm arm_HCRC gz_HCRC). Qed.
  Lemma gz_NAME : forall w, is_mode (w_s w) = NAME -> INV_gz w -> WG arm_NAME w.
  Proof. intros w HM HI. pre_gz. unfold arm_NAME. go_gz ltac:(call_arm arm_COMMENT gz_COMMENT). Qed.
  Lemma gz_EXTRA : forall w, is_mode (w_s w) = EXTRA -> INV_gz w -> WG arm_EXTRA w.
  Proof. intros w HM HI. pre_gz. unfold arm_EXTRA. go_gz ltac:(call_arm arm_NAME gz_NAME). Qed.
  Lemma gz_EXLEN : forall w, is_mode (w_s w) = EXLEN -> INV_gz w -> WG arm_EXLEN w.
  Proof. intros w HM HI. pre_gz. unfold arm_EXLEN. go_gz ltac:(call_arm arm_EXTRA gz_EXTRA). Qed.
  Lemma gz_OS : forall w, is_mode (w_s w) = OS -> INV_gz w -> WG arm_OS w.
  Proof. intros w HM HI. pre_gz. unfold arm_OS. go_gz ltac:(call_arm arm_EXLEN gz_EXLEN). Qed.
  Lemma gz_TIME : forall w, is_mode (w_s w) = TIME -> INV_gz w -> WG arm_TIME w.
  Proof. intros w HM HI. pre_gz. unfold arm_TIME. go_gz ltac:(call_arm arm_OS gz_OS). Qed.
  Lemma gz_FLAGS : forall w, is_mode (w_s w) = FLAGS -> INV_gz w -> WG arm_FLAGS w.
  Proof. intros w HM HI. pre_gz. unfold arm_FLAGS. go_gz ltac:(call_arm arm_TIME gz_TIME). Qed.
  Lemma gz_HEAD : forall w, is_mode (w_s w) = HEAD -> INV_gz w -> WG (arm_HEAD ivar_slow) w.
  Proof. intros w HM HI. pre_gz. unfold arm_HEAD. go_gz fail. Qed.

  Lemma gz_dispatch : forall w, INV_gz w -> WG (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w HI. pre_gz. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go_gz ltac:(first [ call_arm arm_DONE gz_DONE
                   | call_arm arm_LENGTH gz_LENGTH
                   | call_arm arm_CHECK gz_CHECK
                   | call_arm arm_LIT gz_LIT
                   | call_arm arm_MATCH gz_MATCH
                   | call_arm arm_DISTEXT gz_DISTEXT
                   | call_arm arm_DIST gz_DIST
                   | call_arm arm_LENEXT gz_LENEXT
                   | call_arm arm_LEN gz_LEN
                   | call_arm arm_LEN_ gz_LEN_
                   | call_arm arm_CODELENS gz_CODELENS
                   | call_arm arm_LENLENS gz_LENLENS
                   | call_arm arm_TABLE gz_TABLE
                   | call_arm arm_COPY gz_COPY
                   | call_arm arm_COPY_ gz_COPY_
                   | call_arm arm_STORED gz_STORED
                   | call_arm arm_TYPEDO gz_TYPEDO
                   | call_arm arm_TYPE gz_TYPE
                   | call_arm arm_HCRC gz_HCRC
                   | call_arm arm_COMMENT gz_COMMENT
                   | call_arm arm_NAME gz_NAME
                   | call_arm arm_EXTRA gz_EXTRA
                   | call_arm arm_EXLEN gz_EXLEN
                   | call_arm arm_OS gz_OS
                   | call_arm arm_TIME gz_TIME
                   | call_arm arm_FLAGS gz_FLAGS
                   | call_arm arm_HEAD gz_HEAD ]).
  Qed.
End GzI.

(** (3a') pc-inflate's amendment 3 (      ), word for word. *)
Theorem GZ_dispatch : forall w, GZ w ->
  (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ARun tt w1 -> GZ w1)
  /\ (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> GZ w1).
Proof.
  intros w H. destruct (gz_dispatch w H) as [H1 H2].
  split; [intros w1 E; exact (H1 tt w1 E) | exact H2].
Qed.

End RtBudS.
Local Ltac umodes :=
  unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY,
         TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC in *.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac gz_core := unfold GZ; cbv zeta; wred; repeat split; gz_leaf.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* ------------------------------------------------------------------- *)
(** *** PH: after CHECK's accounting, out = left at LENGTH and DONE (pc-inflate's amendment 5) *)
(* ------------------------------------------------------------------- *)
(** a mode equation [E] that contradicts a constant, possibly through the arm's mode premise *)
End RtBudS.
Local Ltac hm_contra E :=
  exfalso;
  first [ revert E; tmode_ne
        | match goal with HM : is_mode _ = _ |- _ => rewrite HM in E; revert E; tmode_ne end
        | match goal with HM : _ \/ _ |- _ => destruct HM as [HM|HM]; rewrite HM in E; revert E; tmode_ne end
        | match goal with Hc : (is_mode _ =? _) = true |- _ =>
            apply Z.eqb_eq in Hc; rewrite Hc in E; revert E; tmode_ne end ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac ph_leaf :=
  unfold PH; wred; let E := fresh "E" in intros E;
  first [ reflexivity
        | (match goal with P : _ \/ _ -> ir_out _ = ir_left _ |- _ =>
             apply P; first [ assumption | left; assumption | right; assumption ] end)
        | (destruct E as [E|E]; hm_contra E) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section PhI.
  Local Notation WPH m w := (Wp (fun _ w1 => PH w1) (fun w1 => PH w1) m w).
  Local Notation INV_ph w := (GZ w /\ PH w).
  Local Ltac pre_ph :=
    let HG := fresh "HG" in let HP := fresh "HP" in
    match goal with HI : GZ ?w /\ PH ?w |- _ => pose proof (proj1 HI) as HG; pose proof (proj2 HI) as HP end;
    unfold GZ in HG; cbv zeta in HG; unfold PH in HP;
    let W1 := fresh "W1" in let W2 := fresh "W2" in let D1 := fresh "D1" in let D2 := fresh "D2" in
    let F := fresh "F" in destruct HG as (W1 & W2 & D1 & D2 & F).
  Local Ltac side_ph := first [ mode_close | gz_dead | (split; [ gz_core | ph_leaf ]) | ph_leaf ].
  Local Ltac go_ph arm := wsolve arm cl_loop; try side_ph.

  Lemma ph_DONE : forall w, is_mode (w_s w) = DONE -> INV_ph w -> WPH arm_DONE w.
  Proof. intros w HM HI. pre_ph. unfold arm_DONE. go_ph fail. Qed.
  Lemma ph_LENGTH : forall w, is_mode (w_s w) = LENGTH -> INV_ph w -> WPH arm_LENGTH w.
  Proof. intros w HM HI. pre_ph. unfold arm_LENGTH. go_ph ltac:(call_arm arm_DONE ph_DONE). Qed.
  Lemma ph_CHECK : forall w, is_mode (w_s w) = CHECK -> INV_ph w -> WPH arm_CHECK w.
  Proof. intros w HM HI. pre_ph. unfold arm_CHECK. go_ph ltac:(call_arm arm_LENGTH ph_LENGTH). Qed.
  Lemma ph_LIT : forall w, is_mode (w_s w) = LIT -> INV_ph w -> WPH arm_LIT w.
  Proof. intros w HM HI. pre_ph. unfold arm_LIT. go_ph fail. Qed.
  Lemma ph_MATCH : forall w, is_mode (w_s w) = MATCH -> INV_ph w -> WPH (arm_MATCH ivar_slow) w.
  Proof. intros w HM HI. pre_ph. unfold arm_MATCH. go_ph fail. Qed.
  Lemma ph_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> INV_ph w -> WPH (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM HI. pre_ph. unfold arm_DISTEXT. go_ph ltac:(call_arm arm_MATCH ph_MATCH). Qed.
  Lemma ph_DIST : forall w, is_mode (w_s w) = DIST -> INV_ph w -> WPH (arm_DIST ivar_slow) w.
  Proof. intros w HM HI. pre_ph. unfold arm_DIST. go_ph ltac:(call_arm arm_DISTEXT ph_DISTEXT). Qed.
  Lemma ph_LENEXT : forall w, is_mode (w_s w) = LENEXT -> INV_ph w -> WPH (arm_LENEXT ivar_slow) w.
  Proof. intros w HM HI. pre_ph. unfold arm_LENEXT. go_ph ltac:(call_arm arm_DIST ph_DIST). Qed.
  Lemma ph_LEN : forall w, is_mode (w_s w) = LEN -> INV_ph w -> WPH (arm_LEN ivar_slow) w.
  Proof. intros w HM HI. pre_ph. unfold arm_LEN. go_ph ltac:(call_arm arm_LENEXT ph_LENEXT). Qed.
  Lemma ph_LEN_ : forall w, is_mode (w_s w) = LEN_ -> INV_ph w -> WPH (arm_LEN_ ivar_slow) w.
  Proof. intros w HM HI. pre_ph. unfold arm_LEN_. go_ph ltac:(call_arm arm_LEN ph_LEN). Qed.
  Lemma ph_CODELENS : forall w, is_mode (w_s w) = CODELENS -> INV_ph w -> WPH (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ph. unfold arm_CODELENS. go_ph ltac:(call_arm arm_LEN_ ph_LEN_). Qed.
  Lemma ph_LENLENS : forall w, is_mode (w_s w) = LENLENS -> INV_ph w -> WPH (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ph. unfold arm_LENLENS. go_ph ltac:(call_arm arm_CODELENS ph_CODELENS). Qed.
  Lemma ph_TABLE : forall w, is_mode (w_s w) = TABLE -> INV_ph w -> WPH (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ph. unfold arm_TABLE. go_ph ltac:(call_arm arm_LENLENS ph_LENLENS). Qed.
  Lemma ph_COPY : forall w, is_mode (w_s w) = COPY -> INV_ph w -> WPH arm_COPY w.
  Proof. intros w HM HI. pre_ph. unfold arm_COPY. go_ph fail. Qed.
  Lemma ph_COPY_ : forall w, is_mode (w_s w) = COPY_ -> INV_ph w -> WPH arm_COPY_ w.
  Proof. intros w HM HI. pre_ph. unfold arm_COPY_. go_ph ltac:(call_arm arm_COPY ph_COPY). Qed.
  Lemma ph_STORED : forall w, is_mode (w_s w) = STORED -> INV_ph w -> WPH (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ph. unfold arm_STORED. go_ph ltac:(call_arm arm_COPY_ ph_COPY_). Qed.
  Lemma ph_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO -> INV_ph w -> WPH (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ph. unfold arm_TYPEDO. go_ph fail. Qed.
  Lemma ph_TYPE : forall w, is_mode (w_s w) = TYPE -> INV_ph w -> WPH (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ph. unfold arm_TYPE. go_ph ltac:(call_arm arm_TYPEDO ph_TYPEDO). Qed.
  Lemma ph_HCRC : forall w, is_mode (w_s w) = HCRC -> INV_ph w -> WPH arm_HCRC w.
  Proof. intros w HM HI. pre_ph. unfold arm_HCRC. go_ph fail. Qed.
  Lemma ph_COMMENT : forall w, is_mode (w_s w) = COMMENT -> INV_ph w -> WPH arm_COMMENT w.
  Proof. intros w HM HI. pre_ph. unfold arm_COMMENT. go_ph ltac:(call_arm arm_HCRC ph_HCRC). Qed.
  Lemma ph_NAME : forall w, is_mode (w_s w) = NAME -> INV_ph w -> WPH arm_NAME w.
  Proof. intros w HM HI. pre_ph. unfold arm_NAME. go_ph ltac:(call_arm arm_COMMENT ph_COMMENT). Qed.
  Lemma ph_EXTRA : forall w, is_mode (w_s w) = EXTRA -> INV_ph w -> WPH arm_EXTRA w.
  Proof. intros w HM HI. pre_ph. unfold arm_EXTRA. go_ph ltac:(call_arm arm_NAME ph_NAME). Qed.
  Lemma ph_EXLEN : forall w, is_mode (w_s w) = EXLEN -> INV_ph w -> WPH arm_EXLEN w.
  Proof. intros w HM HI. pre_ph. unfold arm_EXLEN. go_ph ltac:(call_arm arm_EXTRA ph_EXTRA). Qed.
  Lemma ph_OS : forall w, is_mode (w_s w) = OS -> INV_ph w -> WPH arm_OS w.
  Proof. intros w HM HI. pre_ph. unfold arm_OS. go_ph ltac:(call_arm arm_EXLEN ph_EXLEN). Qed.
  Lemma ph_TIME : forall w, is_mode (w_s w) = TIME -> INV_ph w -> WPH arm_TIME w.
  Proof. intros w HM HI. pre_ph. unfold arm_TIME. go_ph ltac:(call_arm arm_OS ph_OS). Qed.
  Lemma ph_FLAGS : forall w, is_mode (w_s w) = FLAGS -> INV_ph w -> WPH arm_FLAGS w.
  Proof. intros w HM HI. pre_ph. unfold arm_FLAGS. go_ph ltac:(call_arm arm_TIME ph_TIME). Qed.
  Lemma ph_HEAD : forall w, is_mode (w_s w) = HEAD -> INV_ph w -> WPH (arm_HEAD ivar_slow) w.
  Proof. intros w HM HI. pre_ph. unfold arm_HEAD. go_ph fail. Qed.

  Lemma ph_dispatch : forall w, INV_ph w -> WPH (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w HI. pre_ph. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go_ph ltac:(first [ call_arm arm_DONE ph_DONE
                   | call_arm arm_LENGTH ph_LENGTH
                   | call_arm arm_CHECK ph_CHECK
                   | call_arm arm_LIT ph_LIT
                   | call_arm arm_MATCH ph_MATCH
                   | call_arm arm_DISTEXT ph_DISTEXT
                   | call_arm arm_DIST ph_DIST
                   | call_arm arm_LENEXT ph_LENEXT
                   | call_arm arm_LEN ph_LEN
                   | call_arm arm_LEN_ ph_LEN_
                   | call_arm arm_CODELENS ph_CODELENS
                   | call_arm arm_LENLENS ph_LENLENS
                   | call_arm arm_TABLE ph_TABLE
                   | call_arm arm_COPY ph_COPY
                   | call_arm arm_COPY_ ph_COPY_
                   | call_arm arm_STORED ph_STORED
                   | call_arm arm_TYPEDO ph_TYPEDO
                   | call_arm arm_TYPE ph_TYPE
                   | call_arm arm_HCRC ph_HCRC
                   | call_arm arm_COMMENT ph_COMMENT
                   | call_arm arm_NAME ph_NAME
                   | call_arm arm_EXTRA ph_EXTRA
                   | call_arm arm_EXLEN ph_EXLEN
                   | call_arm arm_OS ph_OS
                   | call_arm arm_TIME ph_TIME
                   | call_arm arm_FLAGS ph_FLAGS
                   | call_arm arm_HEAD ph_HEAD ]).
  Qed.
End PhI.

(** (3a''') pc-inflate's amendment 5 (      ), word for word. *)
Theorem PH_dispatch : forall w, GZ w -> PH w ->
  (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ARun tt w1 -> PH w1)
  /\ (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> PH w1).
Proof.
  intros w HG HP. destruct (ph_dispatch w (conj HG HP)) as [H1 H2].
  split; [intros w1 E; exact (H1 tt w1 E) | exact H2].
Qed.

(* ------------------------------------------------------------------- *)
(** *** PHC: a state at CHECK has not done the accounting (pc-inflate's        answer) *)
(* ------------------------------------------------------------------- *)
(** the trip invariant: up to CHECK, [out - left = put] (pinv's xinv gives it below CHECK, PHC at CHECK) *)
Definition PHCs (w : iw) : Prop := is_mode (w_s w) <= CHECK -> ir_out (w_r w) - ir_left (w_r w) = ir_put (w_r w).

Lemma PHCs_of : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> PHC w -> PHCs w.
Proof.
  intros NI NO WN TOT0 w P HC HL. destruct P as (_ & _ & _ & XI & _).
  unfold xinv in XI. cbv zeta in XI. destruct XI as (_ & _ & X3).
  destruct (Z.eq_dec (is_mode (w_s w)) CHECK) as [E|E]; [exact (HC E)|].
  destruct X3 as [X3|[_ X3]]; [exact X3|exfalso; lia].
Qed.

End RtBudS.
Local Ltac mode_le_h :=
  first [ (match goal with E : is_mode ?s = CHECK |- is_mode ?s <= CHECK => rewrite E; lia end)
        | (match goal with HM : is_mode _ = _ |- _ => rewrite HM; umodes; lia end)
        | (match goal with HM : _ \/ _ |- _ => destruct HM as [HM|HM]; rewrite HM; umodes; lia end) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac apply_P :=
  match goal with P : is_mode _ <= CHECK -> ir_out _ - ir_left _ = ir_put _ |- _ => apply P; mode_le_h end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac phc_leaf :=
  unfold PHC; wred; let E := fresh "E" in intros E; first [ apply_P | hm_contra E ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac phcs_goal :=
  unfold PHCs; wred; let L := fresh "L" in intros L; first [ (exfalso; revert L; umodes; lia) | apply_P ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section PhcI.
  Local Notation WPC m w := (Wp (fun _ w1 => PHC w1) (fun w1 => PHC w1) m w).
  Local Notation INV_phc w := (PHCs w).
  Local Ltac pre_phc := let P := fresh "P" in match goal with HI : PHCs _ |- _ => pose proof HI as P end;
    unfold PHCs in P.
  Local Ltac side_phc := first [ mode_close | phcs_goal | phc_leaf ].
  Local Ltac go_phc arm := wsolve arm cl_loop; try side_phc.

  Lemma phc_DONE : forall w, is_mode (w_s w) = DONE -> INV_phc w -> WPC arm_DONE w.
  Proof. intros w HM HI. pre_phc. unfold arm_DONE. go_phc fail. Qed.
  Lemma phc_LENGTH : forall w, is_mode (w_s w) = LENGTH -> INV_phc w -> WPC arm_LENGTH w.
  Proof. intros w HM HI. pre_phc. unfold arm_LENGTH. go_phc ltac:(call_arm arm_DONE phc_DONE). Qed.
  Lemma phc_CHECK : forall w, is_mode (w_s w) = CHECK -> INV_phc w -> WPC arm_CHECK w.
  Proof. intros w HM HI. pre_phc. unfold arm_CHECK. go_phc ltac:(call_arm arm_LENGTH phc_LENGTH). Qed.
  Lemma phc_LIT : forall w, is_mode (w_s w) = LIT -> INV_phc w -> WPC arm_LIT w.
  Proof. intros w HM HI. pre_phc. unfold arm_LIT. go_phc fail. Qed.
  Lemma phc_MATCH : forall w, is_mode (w_s w) = MATCH -> INV_phc w -> WPC (arm_MATCH ivar_slow) w.
  Proof. intros w HM HI. pre_phc. unfold arm_MATCH. go_phc fail. Qed.
  Lemma phc_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> INV_phc w -> WPC (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM HI. pre_phc. unfold arm_DISTEXT. go_phc ltac:(call_arm arm_MATCH phc_MATCH). Qed.
  Lemma phc_DIST : forall w, is_mode (w_s w) = DIST -> INV_phc w -> WPC (arm_DIST ivar_slow) w.
  Proof. intros w HM HI. pre_phc. unfold arm_DIST. go_phc ltac:(call_arm arm_DISTEXT phc_DISTEXT). Qed.
  Lemma phc_LENEXT : forall w, is_mode (w_s w) = LENEXT -> INV_phc w -> WPC (arm_LENEXT ivar_slow) w.
  Proof. intros w HM HI. pre_phc. unfold arm_LENEXT. go_phc ltac:(call_arm arm_DIST phc_DIST). Qed.
  Lemma phc_LEN : forall w, is_mode (w_s w) = LEN -> INV_phc w -> WPC (arm_LEN ivar_slow) w.
  Proof. intros w HM HI. pre_phc. unfold arm_LEN. go_phc ltac:(call_arm arm_LENEXT phc_LENEXT). Qed.
  Lemma phc_LEN_ : forall w, is_mode (w_s w) = LEN_ -> INV_phc w -> WPC (arm_LEN_ ivar_slow) w.
  Proof. intros w HM HI. pre_phc. unfold arm_LEN_. go_phc ltac:(call_arm arm_LEN phc_LEN). Qed.
  Lemma phc_CODELENS : forall w, is_mode (w_s w) = CODELENS -> INV_phc w -> WPC (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_phc. unfold arm_CODELENS. go_phc ltac:(call_arm arm_LEN_ phc_LEN_). Qed.
  Lemma phc_LENLENS : forall w, is_mode (w_s w) = LENLENS -> INV_phc w -> WPC (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_phc. unfold arm_LENLENS. go_phc ltac:(call_arm arm_CODELENS phc_CODELENS). Qed.
  Lemma phc_TABLE : forall w, is_mode (w_s w) = TABLE -> INV_phc w -> WPC (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_phc. unfold arm_TABLE. go_phc ltac:(call_arm arm_LENLENS phc_LENLENS). Qed.
  Lemma phc_COPY : forall w, is_mode (w_s w) = COPY -> INV_phc w -> WPC arm_COPY w.
  Proof. intros w HM HI. pre_phc. unfold arm_COPY. go_phc fail. Qed.
  Lemma phc_COPY_ : forall w, is_mode (w_s w) = COPY_ -> INV_phc w -> WPC arm_COPY_ w.
  Proof. intros w HM HI. pre_phc. unfold arm_COPY_. go_phc ltac:(call_arm arm_COPY phc_COPY). Qed.
  Lemma phc_STORED : forall w, is_mode (w_s w) = STORED -> INV_phc w -> WPC (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_phc. unfold arm_STORED. go_phc ltac:(call_arm arm_COPY_ phc_COPY_). Qed.
  Lemma phc_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO -> INV_phc w -> WPC (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_phc. unfold arm_TYPEDO. go_phc fail. Qed.
  Lemma phc_TYPE : forall w, is_mode (w_s w) = TYPE -> INV_phc w -> WPC (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_phc. unfold arm_TYPE. go_phc ltac:(call_arm arm_TYPEDO phc_TYPEDO). Qed.
  Lemma phc_DICT : forall w, is_mode (w_s w) = DICT -> INV_phc w -> WPC (arm_DICT ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_phc. unfold arm_DICT. go_phc ltac:(call_arm arm_TYPE phc_TYPE). Qed.
  Lemma phc_DICTID : forall w, is_mode (w_s w) = DICTID -> INV_phc w -> WPC (arm_DICTID ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_phc. unfold arm_DICTID. go_phc ltac:(call_arm arm_DICT phc_DICT). Qed.
  Lemma phc_HCRC : forall w, is_mode (w_s w) = HCRC -> INV_phc w -> WPC arm_HCRC w.
  Proof. intros w HM HI. pre_phc. unfold arm_HCRC. go_phc fail. Qed.
  Lemma phc_COMMENT : forall w, is_mode (w_s w) = COMMENT -> INV_phc w -> WPC arm_COMMENT w.
  Proof. intros w HM HI. pre_phc. unfold arm_COMMENT. go_phc ltac:(call_arm arm_HCRC phc_HCRC). Qed.
  Lemma phc_NAME : forall w, is_mode (w_s w) = NAME -> INV_phc w -> WPC arm_NAME w.
  Proof. intros w HM HI. pre_phc. unfold arm_NAME. go_phc ltac:(call_arm arm_COMMENT phc_COMMENT). Qed.
  Lemma phc_EXTRA : forall w, is_mode (w_s w) = EXTRA -> INV_phc w -> WPC arm_EXTRA w.
  Proof. intros w HM HI. pre_phc. unfold arm_EXTRA. go_phc ltac:(call_arm arm_NAME phc_NAME). Qed.
  Lemma phc_EXLEN : forall w, is_mode (w_s w) = EXLEN -> INV_phc w -> WPC arm_EXLEN w.
  Proof. intros w HM HI. pre_phc. unfold arm_EXLEN. go_phc ltac:(call_arm arm_EXTRA phc_EXTRA). Qed.
  Lemma phc_OS : forall w, is_mode (w_s w) = OS -> INV_phc w -> WPC arm_OS w.
  Proof. intros w HM HI. pre_phc. unfold arm_OS. go_phc ltac:(call_arm arm_EXLEN phc_EXLEN). Qed.
  Lemma phc_TIME : forall w, is_mode (w_s w) = TIME -> INV_phc w -> WPC arm_TIME w.
  Proof. intros w HM HI. pre_phc. unfold arm_TIME. go_phc ltac:(call_arm arm_OS phc_OS). Qed.
  Lemma phc_FLAGS : forall w, is_mode (w_s w) = FLAGS -> INV_phc w -> WPC arm_FLAGS w.
  Proof. intros w HM HI. pre_phc. unfold arm_FLAGS. go_phc ltac:(call_arm arm_TIME phc_TIME). Qed.
  Lemma phc_HEAD : forall w, is_mode (w_s w) = HEAD -> INV_phc w -> WPC (arm_HEAD ivar_slow) w.
  Proof. intros w HM HI. pre_phc. unfold arm_HEAD. go_phc fail. Qed.

  Lemma phc_dispatch : forall w, INV_phc w -> WPC (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w HI. pre_phc. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go_phc ltac:(first [ call_arm arm_DONE phc_DONE
                   | call_arm arm_LENGTH phc_LENGTH
                   | call_arm arm_CHECK phc_CHECK
                   | call_arm arm_LIT phc_LIT
                   | call_arm arm_MATCH phc_MATCH
                   | call_arm arm_DISTEXT phc_DISTEXT
                   | call_arm arm_DIST phc_DIST
                   | call_arm arm_LENEXT phc_LENEXT
                   | call_arm arm_LEN phc_LEN
                   | call_arm arm_LEN_ phc_LEN_
                   | call_arm arm_CODELENS phc_CODELENS
                   | call_arm arm_LENLENS phc_LENLENS
                   | call_arm arm_TABLE phc_TABLE
                   | call_arm arm_COPY phc_COPY
                   | call_arm arm_COPY_ phc_COPY_
                   | call_arm arm_STORED phc_STORED
                   | call_arm arm_TYPEDO phc_TYPEDO
                   | call_arm arm_TYPE phc_TYPE
                   | call_arm arm_DICT phc_DICT
                   | call_arm arm_DICTID phc_DICTID
                   | call_arm arm_HCRC phc_HCRC
                   | call_arm arm_COMMENT phc_COMMENT
                   | call_arm arm_NAME phc_NAME
                   | call_arm arm_EXTRA phc_EXTRA
                   | call_arm arm_EXLEN phc_EXLEN
                   | call_arm arm_OS phc_OS
                   | call_arm arm_TIME phc_TIME
                   | call_arm arm_FLAGS phc_FLAGS
                   | call_arm arm_HEAD phc_HEAD ]).
  Qed.
End PhcI.

(** pc-inflate's        answer, word for word, with its free [NI NO WN TOT0] bound by the [forall]. *)
Theorem PHC_dispatch : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> GZ w -> PHC w ->
  (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ARun tt w1 -> PHC w1)
  /\ (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> PHC w1).
Proof.
  intros NI NO WN TOT0 w P _ HC. destruct (phc_dispatch w (PHCs_of _ _ _ _ _ P HC)) as [H1 H2].
  split; [intros w1 E; exact (H1 tt w1 E) | exact H2].
Qed.

(* ------------------------------------------------------------------- *)
(** *** RET: a leave keeps ret = Z_OK, except at DONE and BAD (pc-inflate's        (3a-v)) *)
(* ------------------------------------------------------------------- *)
Definition RETQ (w1 : iw) : Prop :=
  (ir_ret (w_r w1) = Z_OK /\ is_mode (w_s w1) <> DONE /\ is_mode (w_s w1) <> BAD)
  \/ (is_mode (w_s w1) = DONE /\ ir_ret (w_r w1) = Z_STREAM_END)
  \/ (is_mode (w_s w1) = BAD /\ ir_ret (w_r w1) = Z_DATA_ERROR).

End RtBudS.
Local Ltac ret_ne_done :=
  first [ tmode_ne
        | (match goal with HM : is_mode _ = _ |- _ => rewrite HM; tmode_ne end)
        | (match goal with HM : _ \/ _ |- _ => destruct HM as [HM|HM]; rewrite HM; tmode_ne end) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac ret_inv :=
  wred; first [ assumption
              | (match goal with H : negb (?r =? 0) = false |- ?r = Z_OK =>
                   apply negb_false_iff in H; apply Z.eqb_eq in H; rewrite H; reflexivity end) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac ret_leave :=
  unfold RETQ; wred;
  first [ (left; split; [ assumption | split; ret_ne_done ])
        | (right; left; split; [ assumption | reflexivity ])
        | (right; right; split; [ apply Z.eqb_eq; assumption | reflexivity ]) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section RetI.
  Local Notation WR m w := (Wp (fun _ _ => True) RETQ m w).
  Local Notation INV_ret w := (ir_ret (w_r w) = Z_OK).
  Local Ltac pre_ret := idtac.
  Local Ltac side_ret := first [ mode_close | exact I | ret_inv | ret_leave ].
  Local Ltac go_ret arm := wsolve arm cl_loop; try side_ret.

  Lemma ret_DONE : forall w, is_mode (w_s w) = DONE -> INV_ret w -> WR arm_DONE w.
  Proof. intros w HM HI. pre_ret. unfold arm_DONE. go_ret fail. Qed.
  Lemma ret_LENGTH : forall w, is_mode (w_s w) = LENGTH -> INV_ret w -> WR arm_LENGTH w.
  Proof. intros w HM HI. pre_ret. unfold arm_LENGTH. go_ret ltac:(call_arm arm_DONE ret_DONE). Qed.
  Lemma ret_CHECK : forall w, is_mode (w_s w) = CHECK -> INV_ret w -> WR arm_CHECK w.
  Proof. intros w HM HI. pre_ret. unfold arm_CHECK. go_ret ltac:(call_arm arm_LENGTH ret_LENGTH). Qed.
  Lemma ret_LIT : forall w, is_mode (w_s w) = LIT -> INV_ret w -> WR arm_LIT w.
  Proof. intros w HM HI. pre_ret. unfold arm_LIT. go_ret fail. Qed.
  Lemma ret_MATCH : forall w, is_mode (w_s w) = MATCH -> INV_ret w -> WR (arm_MATCH ivar_slow) w.
  Proof. intros w HM HI. pre_ret. unfold arm_MATCH. go_ret fail. Qed.
  Lemma ret_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> INV_ret w -> WR (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM HI. pre_ret. unfold arm_DISTEXT. go_ret ltac:(call_arm arm_MATCH ret_MATCH). Qed.
  Lemma ret_DIST : forall w, is_mode (w_s w) = DIST -> INV_ret w -> WR (arm_DIST ivar_slow) w.
  Proof. intros w HM HI. pre_ret. unfold arm_DIST. go_ret ltac:(call_arm arm_DISTEXT ret_DISTEXT). Qed.
  Lemma ret_LENEXT : forall w, is_mode (w_s w) = LENEXT -> INV_ret w -> WR (arm_LENEXT ivar_slow) w.
  Proof. intros w HM HI. pre_ret. unfold arm_LENEXT. go_ret ltac:(call_arm arm_DIST ret_DIST). Qed.
  Lemma ret_LEN : forall w, is_mode (w_s w) = LEN -> INV_ret w -> WR (arm_LEN ivar_slow) w.
  Proof. intros w HM HI. pre_ret. unfold arm_LEN. go_ret ltac:(call_arm arm_LENEXT ret_LENEXT). Qed.
  Lemma ret_LEN_ : forall w, is_mode (w_s w) = LEN_ -> INV_ret w -> WR (arm_LEN_ ivar_slow) w.
  Proof. intros w HM HI. pre_ret. unfold arm_LEN_. go_ret ltac:(call_arm arm_LEN ret_LEN). Qed.
  Lemma ret_CODELENS : forall w, is_mode (w_s w) = CODELENS -> INV_ret w -> WR (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ret. unfold arm_CODELENS. go_ret ltac:(call_arm arm_LEN_ ret_LEN_). Qed.
  Lemma ret_LENLENS : forall w, is_mode (w_s w) = LENLENS -> INV_ret w -> WR (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ret. unfold arm_LENLENS. go_ret ltac:(call_arm arm_CODELENS ret_CODELENS). Qed.
  Lemma ret_TABLE : forall w, is_mode (w_s w) = TABLE -> INV_ret w -> WR (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ret. unfold arm_TABLE. go_ret ltac:(call_arm arm_LENLENS ret_LENLENS). Qed.
  Lemma ret_COPY : forall w, is_mode (w_s w) = COPY -> INV_ret w -> WR arm_COPY w.
  Proof. intros w HM HI. pre_ret. unfold arm_COPY. go_ret fail. Qed.
  Lemma ret_COPY_ : forall w, is_mode (w_s w) = COPY_ -> INV_ret w -> WR arm_COPY_ w.
  Proof. intros w HM HI. pre_ret. unfold arm_COPY_. go_ret ltac:(call_arm arm_COPY ret_COPY). Qed.
  Lemma ret_STORED : forall w, is_mode (w_s w) = STORED -> INV_ret w -> WR (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ret. unfold arm_STORED. go_ret ltac:(call_arm arm_COPY_ ret_COPY_). Qed.
  Lemma ret_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO -> INV_ret w -> WR (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ret. unfold arm_TYPEDO. go_ret fail. Qed.
  Lemma ret_TYPE : forall w, is_mode (w_s w) = TYPE -> INV_ret w -> WR (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ret. unfold arm_TYPE. go_ret ltac:(call_arm arm_TYPEDO ret_TYPEDO). Qed.
  Lemma ret_DICT : forall w, is_mode (w_s w) = DICT -> INV_ret w -> WR (arm_DICT ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ret. unfold arm_DICT. go_ret ltac:(call_arm arm_TYPE ret_TYPE). Qed.
  Lemma ret_DICTID : forall w, is_mode (w_s w) = DICTID -> INV_ret w -> WR (arm_DICTID ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ret. unfold arm_DICTID. go_ret ltac:(call_arm arm_DICT ret_DICT). Qed.
  Lemma ret_HCRC : forall w, is_mode (w_s w) = HCRC -> INV_ret w -> WR arm_HCRC w.
  Proof. intros w HM HI. pre_ret. unfold arm_HCRC. go_ret fail. Qed.
  Lemma ret_COMMENT : forall w, is_mode (w_s w) = COMMENT -> INV_ret w -> WR arm_COMMENT w.
  Proof. intros w HM HI. pre_ret. unfold arm_COMMENT. go_ret ltac:(call_arm arm_HCRC ret_HCRC). Qed.
  Lemma ret_NAME : forall w, is_mode (w_s w) = NAME -> INV_ret w -> WR arm_NAME w.
  Proof. intros w HM HI. pre_ret. unfold arm_NAME. go_ret ltac:(call_arm arm_COMMENT ret_COMMENT). Qed.
  Lemma ret_EXTRA : forall w, is_mode (w_s w) = EXTRA -> INV_ret w -> WR arm_EXTRA w.
  Proof. intros w HM HI. pre_ret. unfold arm_EXTRA. go_ret ltac:(call_arm arm_NAME ret_NAME). Qed.
  Lemma ret_EXLEN : forall w, is_mode (w_s w) = EXLEN -> INV_ret w -> WR arm_EXLEN w.
  Proof. intros w HM HI. pre_ret. unfold arm_EXLEN. go_ret ltac:(call_arm arm_EXTRA ret_EXTRA). Qed.
  Lemma ret_OS : forall w, is_mode (w_s w) = OS -> INV_ret w -> WR arm_OS w.
  Proof. intros w HM HI. pre_ret. unfold arm_OS. go_ret ltac:(call_arm arm_EXLEN ret_EXLEN). Qed.
  Lemma ret_TIME : forall w, is_mode (w_s w) = TIME -> INV_ret w -> WR arm_TIME w.
  Proof. intros w HM HI. pre_ret. unfold arm_TIME. go_ret ltac:(call_arm arm_OS ret_OS). Qed.
  Lemma ret_FLAGS : forall w, is_mode (w_s w) = FLAGS -> INV_ret w -> WR arm_FLAGS w.
  Proof. intros w HM HI. pre_ret. unfold arm_FLAGS. go_ret ltac:(call_arm arm_TIME ret_TIME). Qed.
  Lemma ret_HEAD : forall w, is_mode (w_s w) = HEAD -> INV_ret w -> WR (arm_HEAD ivar_slow) w.
  Proof. intros w HM HI. pre_ret. unfold arm_HEAD. go_ret fail. Qed.

  Lemma ret_dispatch : forall w, INV_ret w -> WR (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w HI. pre_ret. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go_ret ltac:(first [ call_arm arm_DONE ret_DONE
                   | call_arm arm_LENGTH ret_LENGTH
                   | call_arm arm_CHECK ret_CHECK
                   | call_arm arm_LIT ret_LIT
                   | call_arm arm_MATCH ret_MATCH
                   | call_arm arm_DISTEXT ret_DISTEXT
                   | call_arm arm_DIST ret_DIST
                   | call_arm arm_LENEXT ret_LENEXT
                   | call_arm arm_LEN ret_LEN
                   | call_arm arm_LEN_ ret_LEN_
                   | call_arm arm_CODELENS ret_CODELENS
                   | call_arm arm_LENLENS ret_LENLENS
                   | call_arm arm_TABLE ret_TABLE
                   | call_arm arm_COPY ret_COPY
                   | call_arm arm_COPY_ ret_COPY_
                   | call_arm arm_STORED ret_STORED
                   | call_arm arm_TYPEDO ret_TYPEDO
                   | call_arm arm_TYPE ret_TYPE
                   | call_arm arm_DICT ret_DICT
                   | call_arm arm_DICTID ret_DICTID
                   | call_arm arm_HCRC ret_HCRC
                   | call_arm arm_COMMENT ret_COMMENT
                   | call_arm arm_NAME ret_NAME
                   | call_arm arm_EXTRA ret_EXTRA
                   | call_arm arm_EXLEN ret_EXLEN
                   | call_arm arm_OS ret_OS
                   | call_arm arm_TIME ret_TIME
                   | call_arm arm_FLAGS ret_FLAGS
                   | call_arm arm_HEAD ret_HEAD ]).
  Qed.
End RetI.

(** (3a-v) pc-inflate's        text, word for word (it implies the        one). *)
Theorem RET_dispatch : forall w w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> ir_ret (w_r w) = Z_OK ->
  (ir_ret (w_r w1) = Z_OK /\ is_mode (w_s w1) <> DONE)
  \/ (is_mode (w_s w1) = DONE /\ ir_ret (w_r w1) = Z_STREAM_END) \/ is_mode (w_s w1) = BAD.
Proof.
  intros w w1 E H. destruct (proj2 (ret_dispatch w H) w1 E) as [(A1 & A2 & _)|[B|[C _]]];
    [left; exact (conj A1 A2) | right; left; exact B | right; right; exact C].
Qed.

(** the same with the ret at BAD (Z_DATA_ERROR): a leave with ret OK is at neither DONE nor BAD (the exit's use) *)
Theorem RET_dispatch_q : forall w w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> ir_ret (w_r w) = Z_OK -> RETQ w1.
Proof. intros w w1 E H. exact (proj2 (ret_dispatch w H) w1 E). Qed.

(* ------------------------------------------------------------------- *)
(** *** LEAVE_LEN: a leave at LENGTH is LENGTH's NEEDBITS 32 starving (pc-inflate's        (3a-vii)) *)
(* ------------------------------------------------------------------- *)
Definition LLQ (w1 : iw) : Prop := is_mode (w_s w1) = LENGTH -> ir_bits (w_r w1) < 32.

End RtBudS.
Local Ltac ll_leave :=
  unfold LLQ; wred; let E := fresh "E" in intros E; first [ assumption | hm_contra E ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section LlI.
  Local Notation WL m w := (Wp (fun _ _ => True) LLQ m w).
  Local Notation INV_ll w := (w = w).
  Local Ltac pre_ll := idtac.
  Local Ltac side_ll := first [ mode_close | exact I | ll_leave ].
  Local Ltac go_ll arm := wsolve arm cl_loop; try side_ll.

  Lemma ll_DONE : forall w, is_mode (w_s w) = DONE -> INV_ll w -> WL arm_DONE w.
  Proof. intros w HM HI. pre_ll. unfold arm_DONE. go_ll fail. Qed.
  Lemma ll_LENGTH : forall w, is_mode (w_s w) = LENGTH -> INV_ll w -> WL arm_LENGTH w.
  Proof. intros w HM HI. pre_ll. unfold arm_LENGTH. go_ll ltac:(call_arm arm_DONE ll_DONE). Qed.
  Lemma ll_CHECK : forall w, is_mode (w_s w) = CHECK -> INV_ll w -> WL arm_CHECK w.
  Proof. intros w HM HI. pre_ll. unfold arm_CHECK. go_ll ltac:(call_arm arm_LENGTH ll_LENGTH). Qed.
  Lemma ll_LIT : forall w, is_mode (w_s w) = LIT -> INV_ll w -> WL arm_LIT w.
  Proof. intros w HM HI. pre_ll. unfold arm_LIT. go_ll fail. Qed.
  Lemma ll_MATCH : forall w, is_mode (w_s w) = MATCH -> INV_ll w -> WL (arm_MATCH ivar_slow) w.
  Proof. intros w HM HI. pre_ll. unfold arm_MATCH. go_ll fail. Qed.
  Lemma ll_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> INV_ll w -> WL (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM HI. pre_ll. unfold arm_DISTEXT. go_ll ltac:(call_arm arm_MATCH ll_MATCH). Qed.
  Lemma ll_DIST : forall w, is_mode (w_s w) = DIST -> INV_ll w -> WL (arm_DIST ivar_slow) w.
  Proof. intros w HM HI. pre_ll. unfold arm_DIST. go_ll ltac:(call_arm arm_DISTEXT ll_DISTEXT). Qed.
  Lemma ll_LENEXT : forall w, is_mode (w_s w) = LENEXT -> INV_ll w -> WL (arm_LENEXT ivar_slow) w.
  Proof. intros w HM HI. pre_ll. unfold arm_LENEXT. go_ll ltac:(call_arm arm_DIST ll_DIST). Qed.
  Lemma ll_LEN : forall w, is_mode (w_s w) = LEN -> INV_ll w -> WL (arm_LEN ivar_slow) w.
  Proof. intros w HM HI. pre_ll. unfold arm_LEN. go_ll ltac:(call_arm arm_LENEXT ll_LENEXT). Qed.
  Lemma ll_LEN_ : forall w, is_mode (w_s w) = LEN_ -> INV_ll w -> WL (arm_LEN_ ivar_slow) w.
  Proof. intros w HM HI. pre_ll. unfold arm_LEN_. go_ll ltac:(call_arm arm_LEN ll_LEN). Qed.
  Lemma ll_CODELENS : forall w, is_mode (w_s w) = CODELENS -> INV_ll w -> WL (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ll. unfold arm_CODELENS. go_ll ltac:(call_arm arm_LEN_ ll_LEN_). Qed.
  Lemma ll_LENLENS : forall w, is_mode (w_s w) = LENLENS -> INV_ll w -> WL (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ll. unfold arm_LENLENS. go_ll ltac:(call_arm arm_CODELENS ll_CODELENS). Qed.
  Lemma ll_TABLE : forall w, is_mode (w_s w) = TABLE -> INV_ll w -> WL (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ll. unfold arm_TABLE. go_ll ltac:(call_arm arm_LENLENS ll_LENLENS). Qed.
  Lemma ll_COPY : forall w, is_mode (w_s w) = COPY -> INV_ll w -> WL arm_COPY w.
  Proof. intros w HM HI. pre_ll. unfold arm_COPY. go_ll fail. Qed.
  Lemma ll_COPY_ : forall w, is_mode (w_s w) = COPY_ -> INV_ll w -> WL arm_COPY_ w.
  Proof. intros w HM HI. pre_ll. unfold arm_COPY_. go_ll ltac:(call_arm arm_COPY ll_COPY). Qed.
  Lemma ll_STORED : forall w, is_mode (w_s w) = STORED -> INV_ll w -> WL (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ll. unfold arm_STORED. go_ll ltac:(call_arm arm_COPY_ ll_COPY_). Qed.
  Lemma ll_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO -> INV_ll w -> WL (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ll. unfold arm_TYPEDO. go_ll fail. Qed.
  Lemma ll_TYPE : forall w, is_mode (w_s w) = TYPE -> INV_ll w -> WL (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ll. unfold arm_TYPE. go_ll ltac:(call_arm arm_TYPEDO ll_TYPEDO). Qed.
  Lemma ll_DICT : forall w, is_mode (w_s w) = DICT -> INV_ll w -> WL (arm_DICT ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ll. unfold arm_DICT. go_ll ltac:(call_arm arm_TYPE ll_TYPE). Qed.
  Lemma ll_DICTID : forall w, is_mode (w_s w) = DICTID -> INV_ll w -> WL (arm_DICTID ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_ll. unfold arm_DICTID. go_ll ltac:(call_arm arm_DICT ll_DICT). Qed.
  Lemma ll_HCRC : forall w, is_mode (w_s w) = HCRC -> INV_ll w -> WL arm_HCRC w.
  Proof. intros w HM HI. pre_ll. unfold arm_HCRC. go_ll fail. Qed.
  Lemma ll_COMMENT : forall w, is_mode (w_s w) = COMMENT -> INV_ll w -> WL arm_COMMENT w.
  Proof. intros w HM HI. pre_ll. unfold arm_COMMENT. go_ll ltac:(call_arm arm_HCRC ll_HCRC). Qed.
  Lemma ll_NAME : forall w, is_mode (w_s w) = NAME -> INV_ll w -> WL arm_NAME w.
  Proof. intros w HM HI. pre_ll. unfold arm_NAME. go_ll ltac:(call_arm arm_COMMENT ll_COMMENT). Qed.
  Lemma ll_EXTRA : forall w, is_mode (w_s w) = EXTRA -> INV_ll w -> WL arm_EXTRA w.
  Proof. intros w HM HI. pre_ll. unfold arm_EXTRA. go_ll ltac:(call_arm arm_NAME ll_NAME). Qed.
  Lemma ll_EXLEN : forall w, is_mode (w_s w) = EXLEN -> INV_ll w -> WL arm_EXLEN w.
  Proof. intros w HM HI. pre_ll. unfold arm_EXLEN. go_ll ltac:(call_arm arm_EXTRA ll_EXTRA). Qed.
  Lemma ll_OS : forall w, is_mode (w_s w) = OS -> INV_ll w -> WL arm_OS w.
  Proof. intros w HM HI. pre_ll. unfold arm_OS. go_ll ltac:(call_arm arm_EXLEN ll_EXLEN). Qed.
  Lemma ll_TIME : forall w, is_mode (w_s w) = TIME -> INV_ll w -> WL arm_TIME w.
  Proof. intros w HM HI. pre_ll. unfold arm_TIME. go_ll ltac:(call_arm arm_OS ll_OS). Qed.
  Lemma ll_FLAGS : forall w, is_mode (w_s w) = FLAGS -> INV_ll w -> WL arm_FLAGS w.
  Proof. intros w HM HI. pre_ll. unfold arm_FLAGS. go_ll ltac:(call_arm arm_TIME ll_TIME). Qed.
  Lemma ll_HEAD : forall w, is_mode (w_s w) = HEAD -> INV_ll w -> WL (arm_HEAD ivar_slow) w.
  Proof. intros w HM HI. pre_ll. unfold arm_HEAD. go_ll fail. Qed.

  Lemma ll_dispatch : forall w, INV_ll w -> WL (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w HI. pre_ll. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go_ll ltac:(first [ call_arm arm_DONE ll_DONE
                   | call_arm arm_LENGTH ll_LENGTH
                   | call_arm arm_CHECK ll_CHECK
                   | call_arm arm_LIT ll_LIT
                   | call_arm arm_MATCH ll_MATCH
                   | call_arm arm_DISTEXT ll_DISTEXT
                   | call_arm arm_DIST ll_DIST
                   | call_arm arm_LENEXT ll_LENEXT
                   | call_arm arm_LEN ll_LEN
                   | call_arm arm_LEN_ ll_LEN_
                   | call_arm arm_CODELENS ll_CODELENS
                   | call_arm arm_LENLENS ll_LENLENS
                   | call_arm arm_TABLE ll_TABLE
                   | call_arm arm_COPY ll_COPY
                   | call_arm arm_COPY_ ll_COPY_
                   | call_arm arm_STORED ll_STORED
                   | call_arm arm_TYPEDO ll_TYPEDO
                   | call_arm arm_TYPE ll_TYPE
                   | call_arm arm_DICT ll_DICT
                   | call_arm arm_DICTID ll_DICTID
                   | call_arm arm_HCRC ll_HCRC
                   | call_arm arm_COMMENT ll_COMMENT
                   | call_arm arm_NAME ll_NAME
                   | call_arm arm_EXTRA ll_EXTRA
                   | call_arm arm_EXLEN ll_EXLEN
                   | call_arm arm_OS ll_OS
                   | call_arm arm_TIME ll_TIME
                   | call_arm arm_FLAGS ll_FLAGS
                   | call_arm arm_HEAD ll_HEAD ]).
  Qed.
End LlI.

(** (3a-vii) pc-inflate's        text, word for word. *)
Theorem LEAVE_LEN : forall w w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 ->
  is_mode (w_s w1) = LENGTH -> ir_bits (w_r w1) < 32.
Proof. intros w w1 E. exact (proj2 (ll_dispatch w eq_refl) w1 E). Qed.

(* ------------------------------------------------------------------- *)
(** *** OF: a trip writes the output buffer only at [put, put'), and a trip that leaves writes nothing (pc-inflate's
        amendment 1, its        strong leave clause,        's        range premises) *)
(* ------------------------------------------------------------------- *)
Lemma OFr_nw : forall w0 x, ir_put (w_r x) = ir_put (w_r w0) -> ic_outbuf (w_c x) = ic_outbuf (w_c w0) -> OFr w0 x.
Proof. intros w0 x Ep Eo. unfold OFr, Z0. rewrite Ep, Eo. split; [lia|]. split; [reflexivity | auto]. Qed.

Lemma OFr_lit : forall w0 w x v, ir_put (w_r w) = ir_put (w_r w0) -> ic_outbuf (w_c w) = ic_outbuf (w_c w0) ->
  ir_put (w_r x) = ir_put (w_r w) + 1 -> ic_outbuf (w_c x) = arr_set (ic_outbuf (w_c w)) (ir_put (w_r w)) v ->
  OFr w0 x.
Proof.
  intros w0 w x v Ep Eo Ex Ob. unfold OFr, Z0. rewrite Ex, Ob, Ep, Eo. split; [lia|]. split.
  - intros i Hi. rewrite arr_get_set_other by lia. reflexivity.
  - intros Z i Hi. rewrite arr_get_set_other by lia. apply Z. lia.
Qed.

Lemma OFr_blit : forall w0 w x src sofs n, ir_put (w_r w) = ir_put (w_r w0) -> ic_outbuf (w_c w) = ic_outbuf (w_c w0) ->
  ir_put (w_r x) = ir_put (w_r w) + n -> ic_outbuf (w_c x) = arr_blit (ic_outbuf (w_c w)) (ir_put (w_r w)) src sofs n ->
  0 <= n -> OFr w0 x.
Proof.
  intros w0 w x src sofs n Ep Eo Ex Ob Hn. unfold OFr, Z0. rewrite Ex, Ob, Ep, Eo. split; [lia|]. split.
  - intros i Hi. rewrite arr_get_blit. replace (ir_put (w_r w0) <=? i) with false by (symmetry; apply Z.leb_gt; lia).
    reflexivity.
  - intros Z i Hi. rewrite arr_get_blit.
    replace (i <? ir_put (w_r w0) + Z.max 0 n) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite andb_false_r. cbn [andb]. apply Z. lia.
Qed.

(** MATCH's copy loop writes only at [put, put') and moves [put] up *)
Definition mc_inv (o0 : arr) (p0 : Z) (st : arr * Z * fromptr * Z) : Prop :=
  let '(ob', p', _, _) := st in
  p0 <= p' /\ (forall i, i < p0 -> arr_get ob' i = arr_get o0 i) /\ (forall i, p' <= i -> arr_get ob' i = arr_get o0 i).

Lemma mc_inv_keep : forall win o0 p0 st, mc_inv o0 p0 st -> mc_inv o0 p0 (match_copy win st).
Proof.
  intros win o0 p0 st H0. unfold match_copy. apply (loopZ_inv (mc_inv o0 p0)); [exact H0|].
  intros [[[ob' p'] f'] c'] H1. unfold mc_inv in H1. destruct H1 as (H1 & H2 & H3).
  unfold mc_inv. cbn [snd]. split; [lia|]. split.
  - intros i Hi. rewrite arr_get_set_other by lia. apply H2. exact Hi.
  - intros i Hi. rewrite arr_get_set_other by lia. apply H3. lia.
Qed.

Lemma OFr_mc : forall w0 w x win from copy ob p f c,
  ir_put (w_r w) = ir_put (w_r w0) -> ic_outbuf (w_c w) = ic_outbuf (w_c w0) ->
  match_copy win (ic_outbuf (w_c w), ir_put (w_r w), from, copy) = (ob, p, f, c) ->
  ir_put (w_r x) = p -> ic_outbuf (w_c x) = ob -> OFr w0 x.
Proof.
  intros w0 w x win from copy ob p f c Ep Eo M Ex Ob.
  assert (K0 : mc_inv (ic_outbuf (w_c w)) (ir_put (w_r w)) (ic_outbuf (w_c w), ir_put (w_r w), from, copy)).
  { unfold mc_inv. split; [lia|]. split; intros; reflexivity. }
  pose proof (mc_inv_keep win _ _ _ K0) as K. rewrite M in K. unfold mc_inv in K. destruct K as (I1 & I2 & I3).
  unfold OFr, Z0. rewrite Ex, Ob, <- Ep, <- Eo. split; [lia|]. split.
  - intros i Hi. apply I2. exact Hi.
  - intros Z i Hi. rewrite I3 by lia. apply Z. lia.
Qed.

(* U twin: name_like leaves have - copy unwrapped, so its range needs copy <= have (the original's wrap32 gave
   0 <= for free). The U scan_zero has no wrap at all, so this needs no upper bound on have. *)
Lemma scan_zero_loop_le : forall k inp next have cl,
  0 <= fst cl < have ->
  0 <= fst (loopZ (Z.of_nat k) (fun cl : Z * Z => let '(copy, _) := cl in
         let len := arr_get inp (next + copy) in
         let copy := (copy + 1) in
         (negb (len =? 0) && (copy <? have), (copy, len))) cl) <= have.
Proof.
  induction k as [|k IH]; intros inp next have [copy len] Hc; cbn [fst] in Hc.
  - rewrite loopZ_le0 by lia. cbn. lia.
  - rewrite (loopZ_step (Z.of_nat (S k))) by lia. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
    cbv beta iota zeta.
    destruct (negb (arr_get inp (next + copy) =? 0) && (copy + 1 <? have)) eqn:E.
    + apply andb_prop in E as [_ E]. apply Z.ltb_lt in E. apply IH; cbn; lia.
    + cbn [fst]. lia.
Qed.

Lemma scan_zero_le : forall inp next have, 0 < have -> 0 <= fst (scan_zero inp next have) <= have.
Proof.
  intros inp next have Hh. unfold scan_zero.
  pose proof (scan_zero_loop_le (Z.to_nat have) inp next have (0, 0) ltac:(cbn; lia)) as H.
  rewrite Z2Nat.id in H by lia. exact H.
Qed.

End RtBudS.
Local Ltac have_fwd :=
  repeat match goal with E : 0 <= ?a -> 0 <= ?h, H : 0 <= ?a |- _ => specialize (E H) end; assumption.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac of_leaf :=
  first [ assumption
        | exact (proj1 (wrap32_range _))
        | have_fwd
        | have_chain
        | (let E := fresh "E" in intros [E|E]; hm_contra E)
        | (intros _; apply Z.land_nonneg; right; lia)
        | (match goal with Hx : scan_zero ?i ?n ?h = (?c, _) |- _ =>
             let Hz := fresh "Hz" in pose proof (scan_zero_le i n h) as Hz; rewrite Hx in Hz; cbn [fst] in Hz;
             lia end)
        | (* U twin: EXTRA leaves have - min (have, length) unwrapped *)
          (repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia)
        | (intros _; match goal with I : _ \/ _ -> 0 <= _ |- _ => apply I end;
           first [ left; assumption | right; assumption ]) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac copy_nonneg :=
  match goal with I : _ \/ _ -> 0 <= is_length (w_s ?w) |- _ =>
    let L := fresh "L" in assert (L : 0 <= is_length (w_s w)) by (apply I; first [ left; assumption | right; assumption ])
  end;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section OfI.
  Variable w0 : iw.
  Local Notation WO m w := (Wp (fun _ w1 => OFr w0 w1)
    (fun w1 => ir_put (w_r w1) = ir_put (w_r w0) /\ ic_outbuf (w_c w1) = ic_outbuf (w_c w0)) m w).
  Local Notation INV_of w := (ir_put (w_r w) = ir_put (w_r w0) /\ ic_outbuf (w_c w) = ic_outbuf (w_c w0)
    /\ 0 <= ir_have (w_r w) /\ 0 <= ir_left (w_r w)
    /\ (is_mode (w_s w) = COPY_ \/ is_mode (w_s w) = COPY -> 0 <= is_length (w_s w))).
  Local Ltac pre_of :=
    let I := fresh "I" in match goal with HI : ir_put _ = _ /\ _ |- _ => pose proof HI as I end;
    let Ip := fresh "Ip" in let Io := fresh "Io" in let Ih := fresh "Ih" in let Il := fresh "Il" in
    let Ilen := fresh "Ilen" in destruct I as (Ip & Io & Ih & Il & Ilen).
  Local Ltac side_of :=
    first [ mode_close
          | (apply OFr_nw; wred; assumption)
          | (wred; split; assumption)
          | (wred; repeat split; of_leaf)
          | (eapply OFr_lit; [ eassumption | eassumption | wred; reflexivity | wred; reflexivity ])
          | (eapply OFr_blit; [ eassumption | eassumption | wred; reflexivity | wred; reflexivity | wred; copy_nonneg ])
          | (subst; wred; eapply OFr_mc; [ eassumption | eassumption | eassumption | reflexivity | reflexivity ]) ].
  Local Ltac go_of arm := wsolve arm cl_loop; try side_of.

  Lemma of_DONE : forall w, is_mode (w_s w) = DONE -> INV_of w -> WO arm_DONE w.
  Proof. intros w HM HI. pre_of. unfold arm_DONE. go_of fail. Qed.
  Lemma of_LENGTH : forall w, is_mode (w_s w) = LENGTH -> INV_of w -> WO arm_LENGTH w.
  Proof. intros w HM HI. pre_of. unfold arm_LENGTH. go_of ltac:(call_arm arm_DONE of_DONE). Qed.
  Lemma of_CHECK : forall w, is_mode (w_s w) = CHECK -> INV_of w -> WO arm_CHECK w.
  Proof. intros w HM HI. pre_of. unfold arm_CHECK. go_of ltac:(call_arm arm_LENGTH of_LENGTH). Qed.
  Lemma of_LIT : forall w, is_mode (w_s w) = LIT -> INV_of w -> WO arm_LIT w.
  Proof. intros w HM HI. pre_of. unfold arm_LIT. go_of fail. Qed.
  Lemma of_MATCH : forall w, is_mode (w_s w) = MATCH -> INV_of w -> WO (arm_MATCH ivar_slow) w.
  Proof. intros w HM HI. pre_of. unfold arm_MATCH. go_of fail. Qed.
  Lemma of_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> INV_of w -> WO (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM HI. pre_of. unfold arm_DISTEXT. go_of ltac:(call_arm arm_MATCH of_MATCH). Qed.
  Lemma of_DIST : forall w, is_mode (w_s w) = DIST -> INV_of w -> WO (arm_DIST ivar_slow) w.
  Proof. intros w HM HI. pre_of. unfold arm_DIST. go_of ltac:(call_arm arm_DISTEXT of_DISTEXT). Qed.
  Lemma of_LENEXT : forall w, is_mode (w_s w) = LENEXT -> INV_of w -> WO (arm_LENEXT ivar_slow) w.
  Proof. intros w HM HI. pre_of. unfold arm_LENEXT. go_of ltac:(call_arm arm_DIST of_DIST). Qed.
  Lemma of_LEN : forall w, is_mode (w_s w) = LEN -> INV_of w -> WO (arm_LEN ivar_slow) w.
  Proof. intros w HM HI. pre_of. unfold arm_LEN. go_of ltac:(call_arm arm_LENEXT of_LENEXT). Qed.
  Lemma of_LEN_ : forall w, is_mode (w_s w) = LEN_ -> INV_of w -> WO (arm_LEN_ ivar_slow) w.
  Proof. intros w HM HI. pre_of. unfold arm_LEN_. go_of ltac:(call_arm arm_LEN of_LEN). Qed.
  Lemma of_CODELENS : forall w, is_mode (w_s w) = CODELENS -> INV_of w -> WO (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_of. unfold arm_CODELENS. go_of ltac:(call_arm arm_LEN_ of_LEN_). Qed.
  Lemma of_LENLENS : forall w, is_mode (w_s w) = LENLENS -> INV_of w -> WO (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_of. unfold arm_LENLENS. go_of ltac:(call_arm arm_CODELENS of_CODELENS). Qed.
  Lemma of_TABLE : forall w, is_mode (w_s w) = TABLE -> INV_of w -> WO (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_of. unfold arm_TABLE. go_of ltac:(call_arm arm_LENLENS of_LENLENS). Qed.
  Lemma of_COPY : forall w, is_mode (w_s w) = COPY -> INV_of w -> WO arm_COPY w.
  Proof. intros w HM HI. pre_of. unfold arm_COPY. go_of fail. Qed.
  Lemma of_COPY_ : forall w, is_mode (w_s w) = COPY_ -> INV_of w -> WO arm_COPY_ w.
  Proof. intros w HM HI. pre_of. unfold arm_COPY_. go_of ltac:(call_arm arm_COPY of_COPY). Qed.
  Lemma of_STORED : forall w, is_mode (w_s w) = STORED -> INV_of w -> WO (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_of. unfold arm_STORED. go_of ltac:(call_arm arm_COPY_ of_COPY_). Qed.
  Lemma of_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO -> INV_of w -> WO (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_of. unfold arm_TYPEDO. go_of fail. Qed.
  Lemma of_TYPE : forall w, is_mode (w_s w) = TYPE -> INV_of w -> WO (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_of. unfold arm_TYPE. go_of ltac:(call_arm arm_TYPEDO of_TYPEDO). Qed.
  Lemma of_DICT : forall w, is_mode (w_s w) = DICT -> INV_of w -> WO (arm_DICT ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_of. unfold arm_DICT. go_of ltac:(call_arm arm_TYPE of_TYPE). Qed.
  Lemma of_DICTID : forall w, is_mode (w_s w) = DICTID -> INV_of w -> WO (arm_DICTID ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_of. unfold arm_DICTID. go_of ltac:(call_arm arm_DICT of_DICT). Qed.
  Lemma of_HCRC : forall w, is_mode (w_s w) = HCRC -> INV_of w -> WO arm_HCRC w.
  Proof. intros w HM HI. pre_of. unfold arm_HCRC. go_of fail. Qed.
  Lemma of_COMMENT : forall w, is_mode (w_s w) = COMMENT -> INV_of w -> WO arm_COMMENT w.
  Proof. intros w HM HI. pre_of. unfold arm_COMMENT. go_of ltac:(call_arm arm_HCRC of_HCRC). Qed.
  Lemma of_NAME : forall w, is_mode (w_s w) = NAME -> INV_of w -> WO arm_NAME w.
  Proof. intros w HM HI. pre_of. unfold arm_NAME. go_of ltac:(call_arm arm_COMMENT of_COMMENT). Qed.
  Lemma of_EXTRA : forall w, is_mode (w_s w) = EXTRA -> INV_of w -> WO arm_EXTRA w.
  Proof. intros w HM HI. pre_of. unfold arm_EXTRA. go_of ltac:(call_arm arm_NAME of_NAME). Qed.
  Lemma of_EXLEN : forall w, is_mode (w_s w) = EXLEN -> INV_of w -> WO arm_EXLEN w.
  Proof. intros w HM HI. pre_of. unfold arm_EXLEN. go_of ltac:(call_arm arm_EXTRA of_EXTRA). Qed.
  Lemma of_OS : forall w, is_mode (w_s w) = OS -> INV_of w -> WO arm_OS w.
  Proof. intros w HM HI. pre_of. unfold arm_OS. go_of ltac:(call_arm arm_EXLEN of_EXLEN). Qed.
  Lemma of_TIME : forall w, is_mode (w_s w) = TIME -> INV_of w -> WO arm_TIME w.
  Proof. intros w HM HI. pre_of. unfold arm_TIME. go_of ltac:(call_arm arm_OS of_OS). Qed.
  Lemma of_FLAGS : forall w, is_mode (w_s w) = FLAGS -> INV_of w -> WO arm_FLAGS w.
  Proof. intros w HM HI. pre_of. unfold arm_FLAGS. go_of ltac:(call_arm arm_TIME of_TIME). Qed.
  Lemma of_HEAD : forall w, is_mode (w_s w) = HEAD -> INV_of w -> WO (arm_HEAD ivar_slow) w.
  Proof. intros w HM HI. pre_of. unfold arm_HEAD. go_of fail. Qed.

  Lemma of_dispatch : forall w, INV_of w -> WO (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w HI. pre_of. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go_of ltac:(first [ call_arm arm_DONE of_DONE
                   | call_arm arm_LENGTH of_LENGTH
                   | call_arm arm_CHECK of_CHECK
                   | call_arm arm_LIT of_LIT
                   | call_arm arm_MATCH of_MATCH
                   | call_arm arm_DISTEXT of_DISTEXT
                   | call_arm arm_DIST of_DIST
                   | call_arm arm_LENEXT of_LENEXT
                   | call_arm arm_LEN of_LEN
                   | call_arm arm_LEN_ of_LEN_
                   | call_arm arm_CODELENS of_CODELENS
                   | call_arm arm_LENLENS of_LENLENS
                   | call_arm arm_TABLE of_TABLE
                   | call_arm arm_COPY of_COPY
                   | call_arm arm_COPY_ of_COPY_
                   | call_arm arm_STORED of_STORED
                   | call_arm arm_TYPEDO of_TYPEDO
                   | call_arm arm_TYPE of_TYPE
                   | call_arm arm_DICT of_DICT
                   | call_arm arm_DICTID of_DICTID
                   | call_arm arm_HCRC of_HCRC
                   | call_arm arm_COMMENT of_COMMENT
                   | call_arm arm_NAME of_NAME
                   | call_arm arm_EXTRA of_EXTRA
                   | call_arm arm_EXLEN of_EXLEN
                   | call_arm arm_OS of_OS
                   | call_arm arm_TIME of_TIME
                   | call_arm arm_FLAGS of_FLAGS
                   | call_arm arm_HEAD of_HEAD ]).
  Qed.
End OfI.

(** (3a) pc-inflate's amendment 1 (      ) with its        strong leave clause and        's        range premises,
    adopted by pc-inflate at         *)
Theorem OF_dispatch : forall w,
  0 <= ir_have (w_r w) -> 0 <= ir_left (w_r w) -> 0 <= is_length (w_s w) ->
  (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ARun tt w1 -> OFr w w1) /\
  (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 ->
     ir_put (w_r w1) = ir_put (w_r w) /\ ic_outbuf (w_c w1) = ic_outbuf (w_c w)).
Proof.
  intros w H1 H2 H3.
  destruct (of_dispatch w w (conj eq_refl (conj eq_refl (conj H1 (conj H2 (fun _ => H3)))))) as [R L].
  split; [intros w1 E; exact (R tt w1 E) | exact L].
Qed.

(* ------------------------------------------------------------------- *)
(** *** KEEP: a trip keeps wbits, the input array, the output buffer's length and the four stream counters
        (pc-inflate's        ask and its        amendment, R2/ZS2Defs5         ) *)
(* ------------------------------------------------------------------- *)
Lemma mc_len : forall win st, arr_len (fst (fst (fst (match_copy win st)))) = arr_len (fst (fst (fst st))).
Proof.
  intros win st. unfold match_copy.
  apply (loopZ_inv (fun st' : arr * Z * fromptr * Z => arr_len (fst (fst (fst st'))) = arr_len (fst (fst (fst st)))));
    [reflexivity|].
  intros [[[ob p] f] c] H. cbn [snd fst] in *. rewrite arr_len_set. exact H.
Qed.

Lemma KEEP_refl : forall w, KEEP w w.
Proof. intros w. unfold KEEP. repeat split; reflexivity. Qed.

End RtBudS.
Local Ltac keep_dead :=
  exfalso;
  match goal with Hc : (is_wbits ?s =? 0) = true, Kw : is_wbits ?s <> 0 |- _ => exact (Kw (proj1 (Z.eqb_eq _ _) Hc)) end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac keep_mc :=
  subst; wred;
  match goal with Hx : match_copy ?win ?st = (?ob, _, _, _) |- arr_len ?ob = _ =>
    let L := fresh "L" in pose proof (mc_len win st) as L; rewrite Hx in L; cbn [fst] in L; rewrite L; assumption end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac keep_leaf :=
  first [ reflexivity | assumption | (rewrite arr_len_set; assumption) | (rewrite arr_len_blit; assumption) | keep_mc ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section KeepI.
  Variable w0 : iw.
  Local Notation WK m w := (Wp (fun _ w1 => KEEP w0 w1) (fun w1 => KEEP w0 w1) m w).
  Local Notation INV_keep w := (KEEP w0 w /\ is_wbits (w_s w) <> 0).
  Local Ltac pre_keep :=
    let I := fresh "I" in match goal with HI : KEEP _ _ /\ _ |- _ => pose proof HI as I end;
    let Kk := fresh "Kk" in let Kw := fresh "Kw" in destruct I as [Kk Kw]; unfold KEEP in Kk;
    let K1 := fresh "K1" in let K2 := fresh "K2" in let K3 := fresh "K3" in let K4 := fresh "K4" in
    let K5 := fresh "K5" in let K6 := fresh "K6" in let K7 := fresh "K7" in
    destruct Kk as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
  Local Ltac side_keep :=
    first [ mode_close | keep_dead
          | (unfold KEEP; wred; repeat split; keep_leaf)
          | (split; [ unfold KEEP; wred; repeat split; keep_leaf | wred; keep_leaf ]) ].
  Local Ltac go_keep arm := wsolve arm cl_loop; try side_keep.

  Lemma keep_DONE : forall w, is_mode (w_s w) = DONE -> INV_keep w -> WK arm_DONE w.
  Proof. intros w HM HI. pre_keep. unfold arm_DONE. go_keep fail. Qed.
  Lemma keep_LENGTH : forall w, is_mode (w_s w) = LENGTH -> INV_keep w -> WK arm_LENGTH w.
  Proof. intros w HM HI. pre_keep. unfold arm_LENGTH. go_keep ltac:(call_arm arm_DONE keep_DONE). Qed.
  Lemma keep_CHECK : forall w, is_mode (w_s w) = CHECK -> INV_keep w -> WK arm_CHECK w.
  Proof. intros w HM HI. pre_keep. unfold arm_CHECK. go_keep ltac:(call_arm arm_LENGTH keep_LENGTH). Qed.
  Lemma keep_LIT : forall w, is_mode (w_s w) = LIT -> INV_keep w -> WK arm_LIT w.
  Proof. intros w HM HI. pre_keep. unfold arm_LIT. go_keep fail. Qed.
  Lemma keep_MATCH : forall w, is_mode (w_s w) = MATCH -> INV_keep w -> WK (arm_MATCH ivar_slow) w.
  Proof. intros w HM HI. pre_keep. unfold arm_MATCH. go_keep fail. Qed.
  Lemma keep_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> INV_keep w -> WK (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM HI. pre_keep. unfold arm_DISTEXT. go_keep ltac:(call_arm arm_MATCH keep_MATCH). Qed.
  Lemma keep_DIST : forall w, is_mode (w_s w) = DIST -> INV_keep w -> WK (arm_DIST ivar_slow) w.
  Proof. intros w HM HI. pre_keep. unfold arm_DIST. go_keep ltac:(call_arm arm_DISTEXT keep_DISTEXT). Qed.
  Lemma keep_LENEXT : forall w, is_mode (w_s w) = LENEXT -> INV_keep w -> WK (arm_LENEXT ivar_slow) w.
  Proof. intros w HM HI. pre_keep. unfold arm_LENEXT. go_keep ltac:(call_arm arm_DIST keep_DIST). Qed.
  Lemma keep_LEN : forall w, is_mode (w_s w) = LEN -> INV_keep w -> WK (arm_LEN ivar_slow) w.
  Proof. intros w HM HI. pre_keep. unfold arm_LEN. go_keep ltac:(call_arm arm_LENEXT keep_LENEXT). Qed.
  Lemma keep_LEN_ : forall w, is_mode (w_s w) = LEN_ -> INV_keep w -> WK (arm_LEN_ ivar_slow) w.
  Proof. intros w HM HI. pre_keep. unfold arm_LEN_. go_keep ltac:(call_arm arm_LEN keep_LEN). Qed.
  Lemma keep_CODELENS : forall w, is_mode (w_s w) = CODELENS -> INV_keep w -> WK (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_keep. unfold arm_CODELENS. go_keep ltac:(call_arm arm_LEN_ keep_LEN_). Qed.
  Lemma keep_LENLENS : forall w, is_mode (w_s w) = LENLENS -> INV_keep w -> WK (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_keep. unfold arm_LENLENS. go_keep ltac:(call_arm arm_CODELENS keep_CODELENS). Qed.
  Lemma keep_TABLE : forall w, is_mode (w_s w) = TABLE -> INV_keep w -> WK (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_keep. unfold arm_TABLE. go_keep ltac:(call_arm arm_LENLENS keep_LENLENS). Qed.
  Lemma keep_COPY : forall w, is_mode (w_s w) = COPY -> INV_keep w -> WK arm_COPY w.
  Proof. intros w HM HI. pre_keep. unfold arm_COPY. go_keep fail. Qed.
  Lemma keep_COPY_ : forall w, is_mode (w_s w) = COPY_ -> INV_keep w -> WK arm_COPY_ w.
  Proof. intros w HM HI. pre_keep. unfold arm_COPY_. go_keep ltac:(call_arm arm_COPY keep_COPY). Qed.
  Lemma keep_STORED : forall w, is_mode (w_s w) = STORED -> INV_keep w -> WK (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_keep. unfold arm_STORED. go_keep ltac:(call_arm arm_COPY_ keep_COPY_). Qed.
  Lemma keep_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO -> INV_keep w -> WK (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_keep. unfold arm_TYPEDO. go_keep fail. Qed.
  Lemma keep_TYPE : forall w, is_mode (w_s w) = TYPE -> INV_keep w -> WK (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_keep. unfold arm_TYPE. go_keep ltac:(call_arm arm_TYPEDO keep_TYPEDO). Qed.
  Lemma keep_DICT : forall w, is_mode (w_s w) = DICT -> INV_keep w -> WK (arm_DICT ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_keep. unfold arm_DICT. go_keep ltac:(call_arm arm_TYPE keep_TYPE). Qed.
  Lemma keep_DICTID : forall w, is_mode (w_s w) = DICTID -> INV_keep w -> WK (arm_DICTID ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_keep. unfold arm_DICTID. go_keep ltac:(call_arm arm_DICT keep_DICT). Qed.
  Lemma keep_HCRC : forall w, is_mode (w_s w) = HCRC -> INV_keep w -> WK arm_HCRC w.
  Proof. intros w HM HI. pre_keep. unfold arm_HCRC. go_keep fail. Qed.
  Lemma keep_COMMENT : forall w, is_mode (w_s w) = COMMENT -> INV_keep w -> WK arm_COMMENT w.
  Proof. intros w HM HI. pre_keep. unfold arm_COMMENT. go_keep ltac:(call_arm arm_HCRC keep_HCRC). Qed.
  Lemma keep_NAME : forall w, is_mode (w_s w) = NAME -> INV_keep w -> WK arm_NAME w.
  Proof. intros w HM HI. pre_keep. unfold arm_NAME. go_keep ltac:(call_arm arm_COMMENT keep_COMMENT). Qed.
  Lemma keep_EXTRA : forall w, is_mode (w_s w) = EXTRA -> INV_keep w -> WK arm_EXTRA w.
  Proof. intros w HM HI. pre_keep. unfold arm_EXTRA. go_keep ltac:(call_arm arm_NAME keep_NAME). Qed.
  Lemma keep_EXLEN : forall w, is_mode (w_s w) = EXLEN -> INV_keep w -> WK arm_EXLEN w.
  Proof. intros w HM HI. pre_keep. unfold arm_EXLEN. go_keep ltac:(call_arm arm_EXTRA keep_EXTRA). Qed.
  Lemma keep_OS : forall w, is_mode (w_s w) = OS -> INV_keep w -> WK arm_OS w.
  Proof. intros w HM HI. pre_keep. unfold arm_OS. go_keep ltac:(call_arm arm_EXLEN keep_EXLEN). Qed.
  Lemma keep_TIME : forall w, is_mode (w_s w) = TIME -> INV_keep w -> WK arm_TIME w.
  Proof. intros w HM HI. pre_keep. unfold arm_TIME. go_keep ltac:(call_arm arm_OS keep_OS). Qed.
  Lemma keep_FLAGS : forall w, is_mode (w_s w) = FLAGS -> INV_keep w -> WK arm_FLAGS w.
  Proof. intros w HM HI. pre_keep. unfold arm_FLAGS. go_keep ltac:(call_arm arm_TIME keep_TIME). Qed.
  Lemma keep_HEAD : forall w, is_mode (w_s w) = HEAD -> INV_keep w -> WK (arm_HEAD ivar_slow) w.
  Proof. intros w HM HI. pre_keep. unfold arm_HEAD. go_keep fail. Qed.

  Lemma keep_dispatch : forall w, INV_keep w -> WK (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w HI. pre_keep. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go_keep ltac:(first [ call_arm arm_DONE keep_DONE
                   | call_arm arm_LENGTH keep_LENGTH
                   | call_arm arm_CHECK keep_CHECK
                   | call_arm arm_LIT keep_LIT
                   | call_arm arm_MATCH keep_MATCH
                   | call_arm arm_DISTEXT keep_DISTEXT
                   | call_arm arm_DIST keep_DIST
                   | call_arm arm_LENEXT keep_LENEXT
                   | call_arm arm_LEN keep_LEN
                   | call_arm arm_LEN_ keep_LEN_
                   | call_arm arm_CODELENS keep_CODELENS
                   | call_arm arm_LENLENS keep_LENLENS
                   | call_arm arm_TABLE keep_TABLE
                   | call_arm arm_COPY keep_COPY
                   | call_arm arm_COPY_ keep_COPY_
                   | call_arm arm_STORED keep_STORED
                   | call_arm arm_TYPEDO keep_TYPEDO
                   | call_arm arm_TYPE keep_TYPE
                   | call_arm arm_DICT keep_DICT
                   | call_arm arm_DICTID keep_DICTID
                   | call_arm arm_HCRC keep_HCRC
                   | call_arm arm_COMMENT keep_COMMENT
                   | call_arm arm_NAME keep_NAME
                   | call_arm arm_EXTRA keep_EXTRA
                   | call_arm arm_EXLEN keep_EXLEN
                   | call_arm arm_OS keep_OS
                   | call_arm arm_TIME keep_TIME
                   | call_arm arm_FLAGS keep_FLAGS
                   | call_arm arm_HEAD keep_HEAD ]).
  Qed.
End KeepI.

(** I4a (g-residue): KEEP at any nonzero wbits; GZ is not needed. *)
Theorem KEEP_dispatch_nz : forall w, is_wbits (w_s w) <> 0 ->
  (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ARun tt w1 -> KEEP w w1)
  /\ (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> KEEP w w1).
Proof.
  intros w Hw. destruct (keep_dispatch w w (conj (KEEP_refl w) Hw)) as [H1 H2].
  split; [intros w1 E; exact (H1 tt w1 E) | exact H2].
Qed.

(** ZS2i.Section Call's / Z5Sess.Section Sess's H_KEEP at the session's window WB, word for word after [WB]
    (0 < WB is HWB's first half). *)
Theorem KEEP_dispatch_WB : forall WB, 0 < WB -> forall w, GZ w -> is_wbits (w_s w) = WB ->
  (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ARun tt w1 -> KEEP w w1)
  /\ (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> KEEP w w1).
Proof. intros WB HWB w _ Hw. apply KEEP_dispatch_nz. lia. Qed.

(** pc-inflate's T_KEEPw (R2W/ZTW, I4a        split), stated as the target itself, so Z5Close's [exact] fits by
    construction. *)
Theorem KEEP_dispatch : UB.R2W.ZTW.T_KEEPw.
Proof. unfold UB.R2W.ZTW.T_KEEPw. intros w _ Hw. exact (KEEP_dispatch_nz w Hw). Qed.

(** The 1.3.1 text (pc-inflate's        ask with its        KEEP, R2/ZS2Defs5; wbits 15), under a NEW name. *)
Theorem KEEP_dispatch15 : forall w, GZ w -> is_wbits (w_s w) = 15 ->
  (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ARun tt w1 -> KEEP w w1)
  /\ (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> KEEP w w1).
Proof. intros w G H15. exact (KEEP_dispatch_WB 15 ltac:(lia) w G H15). Qed.

(* ------------------------------------------------------------------- *)
(** *** PT: the leave facts pinv_partner needs: xinv's third clause, a mode below MEM, [next] only moves up *)
(* ------------------------------------------------------------------- *)
Definition XI3 (w : iw) : Prop :=
  ir_out (w_r w) - ir_left (w_r w) = ir_put (w_r w) \/ (ir_out (w_r w) = ir_left (w_r w) /\ CHECK <= is_mode (w_s w)).

Lemma scan_zero_nonneg : forall inp next have, 0 <= fst (scan_zero inp next have).
Proof.
  intros inp next have. unfold scan_zero. apply (loopZ_inv (fun cl : Z * Z => 0 <= fst cl)); [cbn; lia|].
  intros [copy len] Hc. cbn in *. lia.   (* U twin: the step is copy + 1, unwrapped *)
Qed.

End RtBudS.
Local Ltac pt_mode P2 :=
  first [ exact P2
        | (match goal with HM : is_mode _ = _ |- _ => rewrite HM in P2; umodes; lia end)
        | (match goal with HM : _ \/ _ |- _ => destruct HM as [HM|HM]; rewrite HM in P2; umodes; lia end)
        | (match goal with Hc : (is_mode _ =? _) = true |- _ => apply Z.eqb_eq in Hc; rewrite Hc in P2; umodes; lia end) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac pt_xi :=
  unfold XI3; wred;
  first [ assumption
        | (right; split; [reflexivity | umodes; lia])
        | (match goal with P : _ \/ (_ /\ CHECK <= _) |- _ =>
             let P1 := fresh "P1" in let P2 := fresh "P2" in
             destruct P as [P|[P1 P2]]; [left; exact P | right; split; [exact P1 | pt_mode P2]] end) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac pt_mem :=
  wred;
  first [ (umodes; lia)
        | (match goal with HM : is_mode _ = _ |- _ => rewrite HM; umodes; lia end)
        | (match goal with HM : _ \/ _ |- _ => destruct HM as [HM|HM]; rewrite HM; umodes; lia end)
        | (match goal with Hc : (is_mode _ =? _) = true |- _ => apply Z.eqb_eq in Hc; rewrite Hc; umodes; lia end) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac pt_next :=
  wred;
  first [ lia
        | (try (match goal with Pl : is_mode _ = EXTRA -> Z.land _ 1024 <> 0 -> _, HM : is_mode _ = EXTRA,
                                Hf : negb (Z.land _ 1024 =? 0) = true |- _ =>
                  pose proof (Pl HM (proj1 (Z.eqb_neq _ _) (proj1 (negb_true_iff _) Hf))) end);
           repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia)
        | (match goal with Hx : scan_zero ?i ?n ?h = (?c, _) |- _ =>
             let Hz := fresh "Hz" in pose proof (scan_zero_nonneg i n h) as Hz; rewrite Hx in Hz; cbn [fst] in Hz end;
           lia) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac pt_have := wred; first [ assumption | have_fwd | exact (proj1 (wrap32_range _))
  (* U twin: name_like / EXTRA leave have - copy unwrapped *)
  | (match goal with Hx : scan_zero ?i ?n ?h = (?c, _) |- _ =>
       let Hz := fresh "Hz" in pose proof (scan_zero_le i n h) as Hz; rewrite Hx in Hz; cbn [fst] in Hz; lia end)
  | (repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Local Ltac pt_extra :=
  wred; first [ assumption | (intros _ _; exact (proj1 (wrap32_range _))) | (let E := fresh "E" in intros E; hm_contra E)
              | (let Hf := fresh "Hf" in intros _ Hf; exfalso;
                 match goal with Hc : negb (Z.land ?f 1024 =? 0) = false |- _ =>
                   apply negb_false_iff, Z.eqb_eq in Hc; exact (Hf Hc) end) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section PtI.
  Variable w0 : iw.
  Local Notation WT m w := (Wp (fun _ _ => True)
    (fun w1 => XI3 w1 /\ is_mode (w_s w1) < MEM /\ ir_next (w_r w0) <= ir_next (w_r w1)) m w).
  Local Notation INV_pt w := (XI3 w /\ ir_next (w_r w0) <= ir_next (w_r w) /\ 0 <= ir_have (w_r w)
    /\ (is_mode (w_s w) = EXTRA -> Z.land (is_flags (w_s w)) 1024 <> 0 -> 0 <= is_length (w_s w))).
  Local Ltac pre_pt :=
    let I := fresh "I" in match goal with HI : XI3 _ /\ _ |- _ => pose proof HI as I end;
    let Px := fresh "Px" in let Pn := fresh "Pn" in let Ph := fresh "Ph" in let Pl := fresh "Pl" in
    destruct I as (Px & Pn & Ph & Pl); unfold XI3 in Px.
  Local Ltac side_pt :=
    first [ mode_close | exact I
          | (split; [ pt_xi | split; [ pt_mem | pt_next ] ])
          | (split; [ pt_xi | split; [ pt_next | split; [ pt_have | pt_extra ] ] ]) ].
  Local Ltac go_pt arm := wsolve arm cl_loop; try side_pt.

  Lemma pt_DONE : forall w, is_mode (w_s w) = DONE -> INV_pt w -> WT arm_DONE w.
  Proof. intros w HM HI. pre_pt. unfold arm_DONE. go_pt fail. Qed.
  Lemma pt_LENGTH : forall w, is_mode (w_s w) = LENGTH -> INV_pt w -> WT arm_LENGTH w.
  Proof. intros w HM HI. pre_pt. unfold arm_LENGTH. go_pt ltac:(call_arm arm_DONE pt_DONE). Qed.
  Lemma pt_CHECK : forall w, is_mode (w_s w) = CHECK -> INV_pt w -> WT arm_CHECK w.
  Proof. intros w HM HI. pre_pt. unfold arm_CHECK. go_pt ltac:(call_arm arm_LENGTH pt_LENGTH). Qed.
  Lemma pt_LIT : forall w, is_mode (w_s w) = LIT -> INV_pt w -> WT arm_LIT w.
  Proof. intros w HM HI. pre_pt. unfold arm_LIT. go_pt fail. Qed.
  Lemma pt_MATCH : forall w, is_mode (w_s w) = MATCH -> INV_pt w -> WT (arm_MATCH ivar_slow) w.
  Proof. intros w HM HI. pre_pt. unfold arm_MATCH. go_pt fail. Qed.
  Lemma pt_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> INV_pt w -> WT (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM HI. pre_pt. unfold arm_DISTEXT. go_pt ltac:(call_arm arm_MATCH pt_MATCH). Qed.
  Lemma pt_DIST : forall w, is_mode (w_s w) = DIST -> INV_pt w -> WT (arm_DIST ivar_slow) w.
  Proof. intros w HM HI. pre_pt. unfold arm_DIST. go_pt ltac:(call_arm arm_DISTEXT pt_DISTEXT). Qed.
  Lemma pt_LENEXT : forall w, is_mode (w_s w) = LENEXT -> INV_pt w -> WT (arm_LENEXT ivar_slow) w.
  Proof. intros w HM HI. pre_pt. unfold arm_LENEXT. go_pt ltac:(call_arm arm_DIST pt_DIST). Qed.
  Lemma pt_LEN : forall w, is_mode (w_s w) = LEN -> INV_pt w -> WT (arm_LEN ivar_slow) w.
  Proof. intros w HM HI. pre_pt. unfold arm_LEN. go_pt ltac:(call_arm arm_LENEXT pt_LENEXT). Qed.
  Lemma pt_LEN_ : forall w, is_mode (w_s w) = LEN_ -> INV_pt w -> WT (arm_LEN_ ivar_slow) w.
  Proof. intros w HM HI. pre_pt. unfold arm_LEN_. go_pt ltac:(call_arm arm_LEN pt_LEN). Qed.
  Lemma pt_CODELENS : forall w, is_mode (w_s w) = CODELENS -> INV_pt w -> WT (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_pt. unfold arm_CODELENS. go_pt ltac:(call_arm arm_LEN_ pt_LEN_). Qed.
  Lemma pt_LENLENS : forall w, is_mode (w_s w) = LENLENS -> INV_pt w -> WT (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_pt. unfold arm_LENLENS. go_pt ltac:(call_arm arm_CODELENS pt_CODELENS). Qed.
  Lemma pt_TABLE : forall w, is_mode (w_s w) = TABLE -> INV_pt w -> WT (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_pt. unfold arm_TABLE. go_pt ltac:(call_arm arm_LENLENS pt_LENLENS). Qed.
  Lemma pt_COPY : forall w, is_mode (w_s w) = COPY -> INV_pt w -> WT arm_COPY w.
  Proof. intros w HM HI. pre_pt. unfold arm_COPY. go_pt fail. Qed.
  Lemma pt_COPY_ : forall w, is_mode (w_s w) = COPY_ -> INV_pt w -> WT arm_COPY_ w.
  Proof. intros w HM HI. pre_pt. unfold arm_COPY_. go_pt ltac:(call_arm arm_COPY pt_COPY). Qed.
  Lemma pt_STORED : forall w, is_mode (w_s w) = STORED -> INV_pt w -> WT (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_pt. unfold arm_STORED. go_pt ltac:(call_arm arm_COPY_ pt_COPY_). Qed.
  Lemma pt_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO -> INV_pt w -> WT (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_pt. unfold arm_TYPEDO. go_pt fail. Qed.
  Lemma pt_TYPE : forall w, is_mode (w_s w) = TYPE -> INV_pt w -> WT (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_pt. unfold arm_TYPE. go_pt ltac:(call_arm arm_TYPEDO pt_TYPEDO). Qed.
  Lemma pt_DICT : forall w, is_mode (w_s w) = DICT -> INV_pt w -> WT (arm_DICT ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_pt. unfold arm_DICT. go_pt ltac:(call_arm arm_TYPE pt_TYPE). Qed.
  Lemma pt_DICTID : forall w, is_mode (w_s w) = DICTID -> INV_pt w -> WT (arm_DICTID ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_pt. unfold arm_DICTID. go_pt ltac:(call_arm arm_DICT pt_DICT). Qed.
  Lemma pt_HCRC : forall w, is_mode (w_s w) = HCRC -> INV_pt w -> WT arm_HCRC w.
  Proof. intros w HM HI. pre_pt. unfold arm_HCRC. go_pt fail. Qed.
  Lemma pt_COMMENT : forall w, is_mode (w_s w) = COMMENT -> INV_pt w -> WT arm_COMMENT w.
  Proof. intros w HM HI. pre_pt. unfold arm_COMMENT. go_pt ltac:(call_arm arm_HCRC pt_HCRC). Qed.
  Lemma pt_NAME : forall w, is_mode (w_s w) = NAME -> INV_pt w -> WT arm_NAME w.
  Proof. intros w HM HI. pre_pt. unfold arm_NAME. go_pt ltac:(call_arm arm_COMMENT pt_COMMENT). Qed.
  Lemma pt_EXTRA : forall w, is_mode (w_s w) = EXTRA -> INV_pt w -> WT arm_EXTRA w.
  Proof. intros w HM HI. pre_pt. unfold arm_EXTRA. go_pt ltac:(call_arm arm_NAME pt_NAME). Qed.
  Lemma pt_EXLEN : forall w, is_mode (w_s w) = EXLEN -> INV_pt w -> WT arm_EXLEN w.
  Proof. intros w HM HI. pre_pt. unfold arm_EXLEN. go_pt ltac:(call_arm arm_EXTRA pt_EXTRA). Qed.
  Lemma pt_OS : forall w, is_mode (w_s w) = OS -> INV_pt w -> WT arm_OS w.
  Proof. intros w HM HI. pre_pt. unfold arm_OS. go_pt ltac:(call_arm arm_EXLEN pt_EXLEN). Qed.
  Lemma pt_TIME : forall w, is_mode (w_s w) = TIME -> INV_pt w -> WT arm_TIME w.
  Proof. intros w HM HI. pre_pt. unfold arm_TIME. go_pt ltac:(call_arm arm_OS pt_OS). Qed.
  Lemma pt_FLAGS : forall w, is_mode (w_s w) = FLAGS -> INV_pt w -> WT arm_FLAGS w.
  Proof. intros w HM HI. pre_pt. unfold arm_FLAGS. go_pt ltac:(call_arm arm_TIME pt_TIME). Qed.
  Lemma pt_HEAD : forall w, is_mode (w_s w) = HEAD -> INV_pt w -> WT (arm_HEAD ivar_slow) w.
  Proof. intros w HM HI. pre_pt. unfold arm_HEAD. go_pt fail. Qed.

  Lemma pt_dispatch : forall w, INV_pt w -> WT (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w HI. pre_pt. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go_pt ltac:(first [ call_arm arm_DONE pt_DONE
                   | call_arm arm_LENGTH pt_LENGTH
                   | call_arm arm_CHECK pt_CHECK
                   | call_arm arm_LIT pt_LIT
                   | call_arm arm_MATCH pt_MATCH
                   | call_arm arm_DISTEXT pt_DISTEXT
                   | call_arm arm_DIST pt_DIST
                   | call_arm arm_LENEXT pt_LENEXT
                   | call_arm arm_LEN pt_LEN
                   | call_arm arm_LEN_ pt_LEN_
                   | call_arm arm_CODELENS pt_CODELENS
                   | call_arm arm_LENLENS pt_LENLENS
                   | call_arm arm_TABLE pt_TABLE
                   | call_arm arm_COPY pt_COPY
                   | call_arm arm_COPY_ pt_COPY_
                   | call_arm arm_STORED pt_STORED
                   | call_arm arm_TYPEDO pt_TYPEDO
                   | call_arm arm_TYPE pt_TYPE
                   | call_arm arm_DICT pt_DICT
                   | call_arm arm_DICTID pt_DICTID
                   | call_arm arm_HCRC pt_HCRC
                   | call_arm arm_COMMENT pt_COMMENT
                   | call_arm arm_NAME pt_NAME
                   | call_arm arm_EXTRA pt_EXTRA
                   | call_arm arm_EXLEN pt_EXLEN
                   | call_arm arm_OS pt_OS
                   | call_arm arm_TIME pt_TIME
                   | call_arm arm_FLAGS pt_FLAGS
                   | call_arm arm_HEAD pt_HEAD ]).
  Qed.
End PtI.

(** the leave facts of one trip from a pinv state (pinv_partner's use) *)
Theorem PT_dispatch : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w ->
  forall w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 ->
  XI3 w1 /\ is_mode (w_s w1) < MEM /\ ir_next (w_r w) <= ir_next (w_r w1).
Proof.
  intros NI NO WN TOT0 w P. destruct P as (_ & LR & _ & XI & _).
  destruct w as [s c r]. apply LRNGq_iff in LR. destruct LR as (SR & _ & RV & _ & _).
  destruct RV as (_ & RH & _).
  assert (HL : 0 <= is_length s).
  { destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LEN & _). lia. }
  unfold xinv in XI. cbv zeta in XI. destruct XI as (_ & _ & X3).
  apply (proj2 (pt_dispatch (mkW s c r) (mkW s c r) (conj X3 (conj (Z.le_refl _) (conj RH (fun _ _ => HL)))))).
Qed.

(** pc-inflate's T_RET (R2/ZS2n; its        form, ret at BAD is Z_DATA_ERROR), word for word. *)
Theorem RET_dispatch_T : forall w w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> ir_ret (w_r w) = Z_OK ->
  (ir_ret (w_r w1) = Z_OK /\ is_mode (w_s w1) <> DONE)
  \/ (is_mode (w_s w1) = DONE /\ ir_ret (w_r w1) = Z_STREAM_END)
  \/ (is_mode (w_s w1) = BAD /\ ir_ret (w_r w1) = Z_DATA_ERROR).
Proof.
  intros w w1 E H. destruct (RET_dispatch_q w w1 E H) as [(A1 & A2 & _)|[B|C]];
    [left; exact (conj A1 A2) | right; left; exact B | right; right; exact C].
Qed.

(* ------------------------------------------------------------------- *)
(** *** NOIN: with no input, a trip never reaches DONE (pc-inflate's        (3a-vi), with        's        range
        premises) *)
(* ------------------------------------------------------------------- *)
End RtBudS.
Local Ltac no_contra_done :=
  match goal with D : is_mode ?s <> DONE, HM : is_mode ?s = DONE |- _ => exfalso; exact (D HM) end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** LENGTH's NEEDBITS 32 ran with [have = 0], so [32 <= bits]; but at LENGTH [bits < 32] *)
End RtBudS.
Local Ltac no_needbits_dead :=
  exfalso;
  match goal with HN : ir_have (w_r ?w) = 0 -> _ -> ?n <= ir_bits (w_r ?w), H0 : ir_have (w_r ?w) = 0,
                  HB : is_mode (w_s ?w) = LENGTH -> ir_bits (w_r ?w) < 32, HM : is_mode (w_s ?w) = LENGTH |- _ =>
    let X1 := fresh "X1" in let X2 := fresh "X2" in
    pose proof (HN H0 (Nat.lt_0_succ _)) as X1; pose proof (HB HM) as X2; clear - X1 X2; lia end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** case on the innermost [<?] first, so no case hypothesis keeps an [if] *)
End RtBudS.
Local Ltac ltb_cases :=
  repeat match goal with |- context [?a <? ?b] =>
    lazymatch b with
    | context [_ <? _] => fail
    | _ => lazymatch a with context [_ <? _] => fail | _ => destruct (Z.ltb_spec a b) end
    end
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** the copy amount is 0 when have = 0, left >= 0 and length >= 0; lia sees only those three facts (an [=? = false]
    in context is a disjunction to lia, and the arms carry many) *)
End RtBudS.
Local Ltac no_copy_arith :=
  first [ match goal with Hh : ir_have (w_r ?w) = 0, Hl : 0 <= ir_left (w_r ?w), L : 0 <= is_length (w_s ?w) |- _ =>
            clear - Hh Hl L; ltb_cases; lia end
        | match goal with Hh : ir_have (w_r ?w) = 0, Hl : 0 <= ir_left (w_r ?w) |- _ =>
            clear - Hh Hl; ltb_cases; lia end ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** COPY / EXTRA / NAME / COMMENT with [have = 0]: the branch that consumes input is dead *)
End RtBudS.
Local Ltac no_dead_copy :=
  exfalso;
  try first
    [ match goal with I : _ \/ _ -> 0 <= is_length (w_s ?w) |- _ =>
        let L := fresh "L" in
        assert (L : 0 <= is_length (w_s w)) by (apply I; first [ left; assumption | right; assumption ])
      end
    | match goal with I : is_mode _ = EXTRA -> _ -> 0 <= is_length (w_s ?w), HM : is_mode _ = EXTRA,
                      Hf : negb (Z.land _ 1024 =? 0) = true |- _ =>
        let L := fresh "L" in
        assert (L : 0 <= is_length (w_s w)) by (apply I; [ exact HM | apply negb_true_iff, Z.eqb_neq in Hf; exact Hf ])
      end ];
  match goal with
  | H : (?c =? 0) = false |- _ =>
      lazymatch c with context [ir_have _] => idtac end;
      apply Z.eqb_neq in H; apply H; no_copy_arith
  | H : negb (?c =? 0) = true |- _ =>
      lazymatch c with context [ir_have _] => idtac end;
      apply negb_true_iff, Z.eqb_neq in H; apply H; no_copy_arith
  (* EXTRA: the copy test already reduced to [length] by [have <? length = false]; with have = 0 and length >= 0 the
     length is 0 (      dx1) *)
  | H : negb (?c =? 0) = true, Hx : (ir_have (w_r ?w) <? ?c) = false, Hh : ir_have (w_r ?w) = 0, L : 0 <= ?c |- _ =>
      apply negb_true_iff, Z.eqb_neq in H; apply H; apply Z.ltb_ge in Hx; clear - Hx Hh L; lia
  | H : (?c =? 0) = false, Hx : (ir_have (w_r ?w) <? ?c) = false, Hh : ir_have (w_r ?w) = 0, L : 0 <= ?c |- _ =>
      apply Z.eqb_neq in H; apply H; apply Z.ltb_ge in Hx; clear - Hx Hh L; lia
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac no_have :=
  repeat match goal with
         | E : ?a = 0 -> ?h = 0 /\ _, H : ?a = 0 |- _ => let X := fresh in destruct (E H) as [X _]; clear E
         | E : ?a = 0 -> ?h = 0, H : ?a = 0 |- _ => specialize (E H)
         end; assumption.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac no_bits :=
  repeat match goal with
         | E : ?a = 0 -> _ /\ ?b = _, H : ?a = 0 |- _ =>
             let X := fresh in let Y := fresh in destruct (E H) as [X Y]; rewrite ?Y; clear E
         end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac ne_done_hm :=
  first [ (match goal with HM : is_mode _ = _ |- _ <> DONE => rewrite HM; tmode_ne end)
        | (match goal with HM : _ \/ _ |- _ <> DONE => destruct HM as [HM|HM]; rewrite HM; tmode_ne end) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac no_lenclause :=
  first [ (intros _; exact (proj1 (wrap32_range _)))
        | (intros _ _; exact (proj1 (wrap32_range _)))
        | (intros _; apply Z.land_nonneg; right; discriminate)
        | (let E := fresh "E" in intros [E|E]; hm_contra E)
        | (let E := fresh "E" in intros E; hm_contra E)
        | (intros _; match goal with I : _ \/ _ -> 0 <= _ |- _ => apply I end;
           first [ left; assumption | right; assumption ])
        | (let Hf := fresh "Hf" in intros _ Hf; exfalso;
           match goal with Hc : negb (Z.land ?f 1024 =? 0) = false |- _ =>
             apply negb_false_iff, Z.eqb_eq in Hc; exact (Hf Hc) end) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac no_len :=
  let E := fresh "E" in intros E;
  first [ hm_contra E
        | lia
        | (match goal with HB : is_mode ?s = LENGTH -> ir_bits ?r < 32 |- _ => apply HB; exact E end)
        | (no_bits; match goal with HB : is_mode ?s = LENGTH -> ir_bits ?r < 32 |- _ => apply HB; exact E end) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Local Ltac no_leaf :=
  first [ assumption | tmode_ne | no_have | ne_done_hm | no_lenclause | no_len | exact (proj1 (wrap32_range _))
        (* U twin: name_like / EXTRA leave have - copy unwrapped *)
        | (match goal with Hx : scan_zero ?i ?n ?h = (?c, _) |- _ =>
             let Hz := fresh "Hz" in pose proof (scan_zero_le i n h) as Hz; rewrite Hx in Hz; cbn [fst] in Hz; lia end)
        | (repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; lia) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section NoinI.
  Local Notation WN m w := (Wp
    (fun _ w1 => ir_have (w_r w1) = 0 /\ is_mode (w_s w1) <> DONE
                 /\ (is_mode (w_s w1) = LENGTH -> ir_bits (w_r w1) < 32))
    (fun w1 => is_mode (w_s w1) <> DONE) m w).
  Local Notation INV_no w := (GZ w /\ ir_have (w_r w) = 0 /\ 0 <= ir_left (w_r w)
    /\ (is_mode (w_s w) = COPY_ \/ is_mode (w_s w) = COPY -> 0 <= is_length (w_s w))
    /\ (is_mode (w_s w) = EXTRA -> Z.land (is_flags (w_s w)) 1024 <> 0 -> 0 <= is_length (w_s w))
    /\ is_mode (w_s w) <> DONE /\ (is_mode (w_s w) = LENGTH -> ir_bits (w_r w) < 32)).
  Local Ltac pre_no :=
    let I := fresh "I" in match goal with HI : GZ _ /\ _ |- _ => pose proof HI as I end;
    let HG := fresh "HG" in let H0 := fresh "H0" in let Il := fresh "Il" in let Ilen := fresh "Ilen" in
    let Iex := fresh "Iex" in let Dn := fresh "Dn" in let HB := fresh "HB" in
    destruct I as (HG & H0 & Il & Ilen & Iex & Dn & HB);
    unfold GZ in HG; cbv zeta in HG;
    let W1 := fresh "W1" in let W2 := fresh "W2" in let D1 := fresh "D1" in let D2 := fresh "D2" in
    let F := fresh "F" in destruct HG as (W1 & W2 & D1 & D2 & F).
  (* the dead-branch killers run before the splitting closers, and the plain closer never runs on an INV_no goal: on
     the dead branch of COMMENT / NAME (have <> 0 with have = 0) its no_leaf ran for minutes (      dc4) *)
  Local Ltac side_no :=
    first [ no_contra_done | mode_close | gz_dead | no_needbits_dead | no_dead_copy
          | (split; [ gz_core | wred; repeat split; no_leaf ])
          | (lazymatch goal with |- GZ _ /\ _ => fail | _ => idtac end; wred; repeat split; no_leaf) ].
  Local Ltac go_no arm := wsolve arm cl_loop; try side_no.

  Lemma no_DONE : forall w, is_mode (w_s w) = DONE -> INV_no w -> WN arm_DONE w.
  Proof. intros w HM HI. pre_no. unfold arm_DONE. go_no fail. Qed.
  Lemma no_LENGTH : forall w, is_mode (w_s w) = LENGTH -> INV_no w -> WN arm_LENGTH w.
  Proof. intros w HM HI. pre_no. unfold arm_LENGTH. go_no ltac:(call_arm arm_DONE no_DONE). Qed.
  Lemma no_CHECK : forall w, is_mode (w_s w) = CHECK -> INV_no w -> WN arm_CHECK w.
  Proof. intros w HM HI. pre_no. unfold arm_CHECK. go_no ltac:(call_arm arm_LENGTH no_LENGTH). Qed.
  Lemma no_LIT : forall w, is_mode (w_s w) = LIT -> INV_no w -> WN arm_LIT w.
  Proof. intros w HM HI. pre_no. unfold arm_LIT. go_no fail. Qed.
  Lemma no_MATCH : forall w, is_mode (w_s w) = MATCH -> INV_no w -> WN (arm_MATCH ivar_slow) w.
  Proof. intros w HM HI. pre_no. unfold arm_MATCH. go_no fail. Qed.
  Lemma no_DISTEXT : forall w, is_mode (w_s w) = DISTEXT -> INV_no w -> WN (arm_DISTEXT ivar_slow) w.
  Proof. intros w HM HI. pre_no. unfold arm_DISTEXT. go_no ltac:(call_arm arm_MATCH no_MATCH). Qed.
  Lemma no_DIST : forall w, is_mode (w_s w) = DIST -> INV_no w -> WN (arm_DIST ivar_slow) w.
  Proof. intros w HM HI. pre_no. unfold arm_DIST. go_no ltac:(call_arm arm_DISTEXT no_DISTEXT). Qed.
  Lemma no_LENEXT : forall w, is_mode (w_s w) = LENEXT -> INV_no w -> WN (arm_LENEXT ivar_slow) w.
  Proof. intros w HM HI. pre_no. unfold arm_LENEXT. go_no ltac:(call_arm arm_DIST no_DIST). Qed.
  Lemma no_LEN : forall w, is_mode (w_s w) = LEN -> INV_no w -> WN (arm_LEN ivar_slow) w.
  Proof. intros w HM HI. pre_no. unfold arm_LEN. go_no ltac:(call_arm arm_LENEXT no_LENEXT). Qed.
  Lemma no_LEN_ : forall w, is_mode (w_s w) = LEN_ -> INV_no w -> WN (arm_LEN_ ivar_slow) w.
  Proof. intros w HM HI. pre_no. unfold arm_LEN_. go_no ltac:(call_arm arm_LEN no_LEN). Qed.
  Lemma no_CODELENS : forall w, is_mode (w_s w) = CODELENS -> INV_no w -> WN (arm_CODELENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_no. unfold arm_CODELENS. go_no ltac:(call_arm arm_LEN_ no_LEN_). Qed.
  Lemma no_LENLENS : forall w, is_mode (w_s w) = LENLENS -> INV_no w -> WN (arm_LENLENS ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_no. unfold arm_LENLENS. go_no ltac:(call_arm arm_CODELENS no_CODELENS). Qed.
  Lemma no_TABLE : forall w, is_mode (w_s w) = TABLE -> INV_no w -> WN (arm_TABLE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_no. unfold arm_TABLE. go_no ltac:(call_arm arm_LENLENS no_LENLENS). Qed.
  Lemma no_COPY : forall w, is_mode (w_s w) = COPY -> INV_no w -> WN arm_COPY w.
  Proof. intros w HM HI. pre_no. unfold arm_COPY. go_no fail. Qed.
  Lemma no_COPY_ : forall w, is_mode (w_s w) = COPY_ -> INV_no w -> WN arm_COPY_ w.
  Proof. intros w HM HI. pre_no. unfold arm_COPY_. go_no ltac:(call_arm arm_COPY no_COPY). Qed.
  Lemma no_STORED : forall w, is_mode (w_s w) = STORED -> INV_no w -> WN (arm_STORED ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_no. unfold arm_STORED. go_no ltac:(call_arm arm_COPY_ no_COPY_). Qed.
  Lemma no_TYPEDO : forall w, is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO -> INV_no w -> WN (arm_TYPEDO ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_no. unfold arm_TYPEDO. go_no fail. Qed.
  Lemma no_TYPE : forall w, is_mode (w_s w) = TYPE -> INV_no w -> WN (arm_TYPE ivar_slow Z_NO_FLUSH) w.
  Proof. intros w HM HI. pre_no. unfold arm_TYPE. go_no ltac:(call_arm arm_TYPEDO no_TYPEDO). Qed.
  Lemma no_HCRC : forall w, is_mode (w_s w) = HCRC -> INV_no w -> WN arm_HCRC w.
  Proof. intros w HM HI. pre_no. unfold arm_HCRC. go_no fail. Qed.
  Lemma no_COMMENT : forall w, is_mode (w_s w) = COMMENT -> INV_no w -> WN arm_COMMENT w.
  Proof. intros w HM HI. pre_no. unfold arm_COMMENT. go_no ltac:(call_arm arm_HCRC no_HCRC). Qed.
  Lemma no_NAME : forall w, is_mode (w_s w) = NAME -> INV_no w -> WN arm_NAME w.
  Proof. intros w HM HI. pre_no. unfold arm_NAME. go_no ltac:(call_arm arm_COMMENT no_COMMENT). Qed.
  Lemma no_EXTRA : forall w, is_mode (w_s w) = EXTRA -> INV_no w -> WN arm_EXTRA w.
  Proof. intros w HM HI. pre_no. unfold arm_EXTRA. go_no ltac:(call_arm arm_NAME no_NAME). Qed.
  Lemma no_EXLEN : forall w, is_mode (w_s w) = EXLEN -> INV_no w -> WN arm_EXLEN w.
  Proof. intros w HM HI. pre_no. unfold arm_EXLEN. go_no ltac:(call_arm arm_EXTRA no_EXTRA). Qed.
  Lemma no_OS : forall w, is_mode (w_s w) = OS -> INV_no w -> WN arm_OS w.
  Proof. intros w HM HI. pre_no. unfold arm_OS. go_no ltac:(call_arm arm_EXLEN no_EXLEN). Qed.
  Lemma no_TIME : forall w, is_mode (w_s w) = TIME -> INV_no w -> WN arm_TIME w.
  Proof. intros w HM HI. pre_no. unfold arm_TIME. go_no ltac:(call_arm arm_OS no_OS). Qed.
  Lemma no_FLAGS : forall w, is_mode (w_s w) = FLAGS -> INV_no w -> WN arm_FLAGS w.
  Proof. intros w HM HI. pre_no. unfold arm_FLAGS. go_no ltac:(call_arm arm_TIME no_TIME). Qed.
  Lemma no_HEAD : forall w, is_mode (w_s w) = HEAD -> INV_no w -> WN (arm_HEAD ivar_slow) w.
  Proof. intros w HM HI. pre_no. unfold arm_HEAD. go_no fail. Qed.

  Lemma no_dispatch : forall w, INV_no w -> WN (dispatch ivar_slow Z_NO_FLUSH) w.
  Proof.
    intros w HI. pre_no. unfold dispatch, arm_BAD, arm_MEM, arm_SYNC.
    go_no ltac:(first [ call_arm arm_DONE no_DONE
                   | call_arm arm_LENGTH no_LENGTH
                   | call_arm arm_CHECK no_CHECK
                   | call_arm arm_LIT no_LIT
                   | call_arm arm_MATCH no_MATCH
                   | call_arm arm_DISTEXT no_DISTEXT
                   | call_arm arm_DIST no_DIST
                   | call_arm arm_LENEXT no_LENEXT
                   | call_arm arm_LEN no_LEN
                   | call_arm arm_LEN_ no_LEN_
                   | call_arm arm_CODELENS no_CODELENS
                   | call_arm arm_LENLENS no_LENLENS
                   | call_arm arm_TABLE no_TABLE
                   | call_arm arm_COPY no_COPY
                   | call_arm arm_COPY_ no_COPY_
                   | call_arm arm_STORED no_STORED
                   | call_arm arm_TYPEDO no_TYPEDO
                   | call_arm arm_TYPE no_TYPE
                   | call_arm arm_HCRC no_HCRC
                   | call_arm arm_COMMENT no_COMMENT
                   | call_arm arm_NAME no_NAME
                   | call_arm arm_EXTRA no_EXTRA
                   | call_arm arm_EXLEN no_EXLEN
                   | call_arm arm_OS no_OS
                   | call_arm arm_TIME no_TIME
                   | call_arm arm_FLAGS no_FLAGS
                   | call_arm arm_HEAD no_HEAD ]).
  Qed.
End NoinI.

(** (3a-vi) pc-inflate's        text with        's        premises [0 <= ir_left (w_r w)] and
    [0 <= is_length (w_s w)] (pinv_rng3 gives both); the conclusion is word for word. *)
Theorem NOIN_dispatch : forall w, GZ w -> ir_have (w_r w) = 0 ->
  0 <= ir_left (w_r w) -> 0 <= is_length (w_s w) ->
  is_mode (w_s w) <> DONE -> (is_mode (w_s w) = LENGTH -> ir_bits (w_r w) < 32) ->
  (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ARun tt w1 ->
     ir_have (w_r w1) = 0 /\ is_mode (w_s w1) <> DONE /\ (is_mode (w_s w1) = LENGTH -> ir_bits (w_r w1) < 32))
  /\ (forall w1, dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> is_mode (w_s w1) <> DONE).
Proof.
  intros w HG H0 Hl Hlen Dn HB.
  destruct (no_dispatch w (conj HG (conj H0 (conj Hl (conj (fun _ => Hlen) (conj (fun _ _ => Hlen) (conj Dn HB)))))))
    as [R L].
  split; [intros w1 E; exact (R tt w1 E) | exact L].
Qed.

End RtBudS.
