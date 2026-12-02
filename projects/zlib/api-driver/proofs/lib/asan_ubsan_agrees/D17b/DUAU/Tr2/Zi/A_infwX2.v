(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zi/A_infwX2.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* g-residue (inflate() G6 case R, EXT = A_infwJRx.infw_exitA,           ): the exit bridge's memory, part 2, the
   z_stream.
   - The call record at inflate's return (InflA_CallG.finA's: the loop's at a return stop, the leave's restored one
     otherwise) keeps the cursor sums of LRNGq, its input, output buffer and message, and next_out = put.
   - The z_stream cells LMEMA holds at the loop's end (InflCtx6a.izsA), carried across the epilogue's three stores,
     as srep's ZRepA.zsrepA and the four cursors. Writability comes from the entry's (wmono); the reserved word is
     some word (A_infwStmt's srep keeps it existential); strm->msg goes from r8's MsgA.msgA_ok to srep's zmsg_infA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Cells Mem Step Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LvR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbPostKitA.
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** zlib 1.4 (                 , for s5's InflA_CallG.finA; ruling (b) for J6A): at a return stop the walk's record
    is InflCallC.ndfix's, the loop's last record with total_in fixed on Z_NEED_DICT. It keeps the read record and
    every field of the call record that [fin_callA] names *)
Lemma ndfix_keepA : forall rc (w : iw),
  w_r (InflCallC.ndfix rc w) = w_r w
  /\ ic_next_in (w_c (InflCallC.ndfix rc w)) = ic_next_in (w_c w)
  /\ ic_avail_in (w_c (InflCallC.ndfix rc w)) = ic_avail_in (w_c w)
  /\ ic_next_out (w_c (InflCallC.ndfix rc w)) = ic_next_out (w_c w)
  /\ ic_avail_out (w_c (InflCallC.ndfix rc w)) = ic_avail_out (w_c w)
  /\ ic_outbuf (w_c (InflCallC.ndfix rc w)) = ic_outbuf (w_c w)
  /\ ic_input (w_c (InflCallC.ndfix rc w)) = ic_input (w_c w)
  /\ ic_msg (w_c (InflCallC.ndfix rc w)) = ic_msg (w_c w).
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros rc [s c r]. unfold InflCallC.ndfix, InflatePad.tin_set.
  destruct (rc =? Z_NEED_DICT); destruct c; cbn; repeat split; reflexivity.
Qed.

(** ** the call record at inflate's return *)
Lemma fin_callA : forall (v : InflCtx6a.icvA) (stop : istop) (w' wf : iw) (rcf : Z),
  InflA_CallG.finA v stop w' = (wf, rcf) ->
  LRNGq (InflCtx6a.ca_NI v) (InflCtx6a.ca_NO v) (InflCtx6a.ca_WN v) (InflCtx6a.ca_TOT0 v) w' ->
  (forall rc0, stop = SRet rc0 -> ic_next_out (w_c w') = ir_put (w_r w')) ->
  0 <= ic_next_in (w_c wf) /\ 0 <= ic_avail_in (w_c wf) /\ ic_next_in (w_c wf) + ic_avail_in (w_c wf) = InflCtx6a.ca_NI v
  /\ 0 <= ic_next_out (w_c wf) /\ 0 <= ic_avail_out (w_c wf)
  /\ ic_next_out (w_c wf) + ic_avail_out (w_c wf) = InflCtx6a.ca_NO v
  /\ ic_next_out (w_c wf) = ir_put (w_r wf) /\ w_r wf = w_r w'
  /\ ic_outbuf (w_c wf) = ic_outbuf (w_c w') /\ ic_input (w_c wf) = ic_input (w_c w')
  /\ ic_msg (w_c wf) = ic_msg (w_c w').
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros v stop w' wf rcf EF LR SR.
  destruct w' as [s c r]. unfold LRNGq in LR. cbv zeta in LR. cbn [w_s w_c w_r] in LR, SR |- *.
  destruct LR as (_ & _ & _ & _ & _ & _ & _ & Ni & Ai & NAi & No & Ao & NAo & Rn & Rh & Rnh & Rp & Rl & Rpl & _).
  destruct stop as [|rc].
  - unfold InflA_CallG.finA in EF. cbv zeta in EF. cbn [w_r w_s w_c] in EF. injection EF as <- _.
    cbn [w_s w_c w_r]. unfold InflA_CallG.clA. cbn [w_c w_r w_s].
    unfold InflA_LvR6a.cLA, InflA_LvR1a.cTA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) r); destruct c; cbn; repeat split; first [lia | reflexivity].
  - unfold InflA_CallG.finA in EF. injection EF as <- _.
    pose proof (SR rc eq_refl) as E.
    (* the return record: the loop's (1.3.1 finA) or InflCallC.ndfix's of it (1.4 finA); both forms go through *)
    destruct (ndfix_keepA rc (mkW s c r)) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8).
    cbn [w_s w_c w_r] in K1, K2, K3, K4, K5, K6, K7, K8 |- *.
    rewrite ?K1, ?K2, ?K3, ?K4, ?K5, ?K6, ?K7, ?K8.
    repeat split; first [lia | reflexivity].
Qed.

(** ** the z_stream at the return memory *)
Lemma zmsg_of_ok : forall msg p, MsgA.msgA_ok msg p -> (msg = MSG_NULL \/ 10 <= msg <= 27) -> ZiRepA.zmsg_infA msg p.
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros msg p OK R. unfold ZiRepA.zmsg_infA. unfold MsgA.msgA_ok in OK.
  destruct R as [E | R].
  - left. split; [exact E|]. subst msg. destruct OK as [(_ & P) | I]; [exact P|].
    vm_compute in I. destruct I.
  - right. split; [exact R|]. destruct OK as [(E & P) | I]; [| exact I]. exfalso.
    assert (C : msg = 10 \/ msg = 11 \/ msg = 12 \/ msg = 13 \/ msg = 14 \/ msg = 15 \/ msg = 16 \/ msg = 17
                \/ msg = 18 \/ msg = 19 \/ msg = 20 \/ msg = 21 \/ msg = 22 \/ msg = 23 \/ msg = 24 \/ msg = 25
                \/ msg = 26 \/ msg = 27) by lia.
    repeat (destruct C as [C|C]; [subst msg; vm_compute in E; discriminate E|]).
    subst msg. vm_compute in E. discriminate E.
Qed.

Local Ltac cto AG D :=
  eapply (MemRel.cell_agree_out psegs _ _ _ _ _ _ AG); [intros x Hx; apply D; lia | lia | lia |].

Lemma x_zs : forall (M' m2 : mem) (F flagp pv S I0 P0 za zf : Z) (c : icall) (z' : zstrm),
  MemRel.agree_out [(F, 8); (shadow_of F, 8); (flagp, 1)] M' m2 ->
  MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] pv 112 ->
  wr_at psegs m2 pv 112 -> 0 < pv -> pv mod 8 = 0 -> pv + 2 ^ 8 <= 2 ^ 64 -> AddrAU.img_hi <= pv ->
  MemRel.cell psegs M' (pv + 0) 8 (I0 + ic_next_in c) -> MemRel.cell psegs M' (pv + 8) 4 (ic_avail_in c) ->
  MemRel.cell psegs M' (pv + 16) 8 (ic_total_in c) -> MemRel.cell psegs M' (pv + 24) 8 (P0 + ic_next_out c) ->
  MemRel.cell psegs M' (pv + 32) 4 (ic_avail_out c) -> MemRel.cell psegs M' (pv + 40) 8 (ic_total_out c) ->
  (exists ma, MemRel.cell psegs M' (pv + 48) 8 ma /\ MsgA.msgA_ok (ic_msg c) ma) ->
  MemRel.cell psegs M' (pv + 56) 8 S -> MemRel.cell psegs M' (pv + 64) 8 za -> MemRel.cell psegs M' (pv + 72) 8 zf ->
  MemRel.cell psegs M' (pv + 80) 8 0 -> MemRel.cell psegs M' (pv + 96) 8 (ic_adler c) ->
  MemRel.cell psegs M' (pv + 88) 4 (ic_data_type c) ->
  zs_total_in z' = ic_total_in c -> zs_total_out z' = ic_total_out c -> zs_adler z' = ic_adler c ->
  zs_data_type z' = ic_data_type c -> zs_msg z' = ic_msg c ->
  (zs_msg z' = MSG_NULL \/ 10 <= zs_msg z' <= 27) ->
  0 <= zs_total_in z' < 2 ^ 64 -> 0 <= zs_total_out z' < 2 ^ 64 -> 0 <= zs_adler z' < 2 ^ 64 ->
  - 2 ^ 31 <= zs_data_type z' < 2 ^ 31 ->
  ZRepA.zsrepA ZiRepA.zmsg_infA za zf m2 pv S z'
  /\ A_infwStmt.zi_cursorsA m2 pv (I0 + ic_next_in c) (ic_avail_in c) (P0 + ic_next_out c) (ic_avail_out c).
Proof using .   (*           R-pin (            (b)): the list its proof uses *)
  intros M' m2 F flagp pv S I0 P0 za zf c z' AG D WR P0p P8 P64 PI Z0 Z8 Z16 Z24 Z32 Z40 (ma & Z48 & MOK) Z56 Z64 Z72 Z80
    Z96 Z88 Eti Eto Ead Edt Ems MR R1 R2 R3 R4.
  pose proof WR as (W0 & W1 & _).
  (* each cell crosses the epilogue's stores, then becomes a kit cell on the writable z_stream *)
  assert (K8 : forall o v, 0 <= o -> o + 8 <= 112 -> MemRel.cell psegs M' (pv + o) 8 v ->
                 rw_cells psegs m2 (pv + o) [C8 (Z_to_bv 64 v)]).
  { intros o v O0 O1 C. apply IbPostKitA.rw8_ofA; [| exact (IbPostKitA.wr_subA m2 pv 112 o 8 WR O0 ltac:(lia) O1)].
    cto AG D. exact C. }
  assert (K4 : forall o v, 0 <= o -> o + 4 <= 112 -> MemRel.cell psegs M' (pv + o) 4 v ->
                 rw_cells psegs m2 (pv + o) [C4 (Z_to_bv 64 v)]).
  { intros o v O0 O1 C. apply IbPostKitA.rw4_ofA; [| exact (IbPostKitA.wr_subA m2 pv 112 o 4 WR O0 ltac:(lia) O1)].
    cto AG D. exact C. }
  (* the reserved word: some bytes of the writable z_stream *)
  assert (RSV : exists rs : word, rw_cells psegs m2 (pv + 104) [C8 rs]).
  { destruct (IbPostKitA.rw_cb_of_wviewA m2 (pv + 104) 8 ltac:(lia) ltac:(cbn; lia) ltac:(right; lia)) as (bs & CB).
    { intros a Ha. pose proof (IbPostKitA.wr_subA m2 pv 112 104 8 WR ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & Wa).
      pose proof (Wa (a - (pv + 104)) ltac:(cbn in Ha; lia)) as Q. replace (pv + 104 + (a - (pv + 104))) with a in Q by lia.
      exact Q. }
    destruct (ABytes.c8_of_CB m2 (pv + 104) bs CB) as (w & Cw & _). exists w. exact Cw. }
  destruct RSV as (rs & RS).
  split.
  - unfold ZRepA.zsrepA.
    split; [exact (K8 56 S ltac:(lia) ltac:(lia) Z56)|].
    split; [exact (K8 64 za ltac:(lia) ltac:(lia) Z64)|].
    split; [exact (K8 72 zf ltac:(lia) ltac:(lia) Z72)|].
    split; [exact (K8 80 0 ltac:(lia) ltac:(lia) Z80)|].
    split; [rewrite Eti; exact (K8 16 _ ltac:(lia) ltac:(lia) Z16)|].
    split; [rewrite Eto; exact (K8 40 _ ltac:(lia) ltac:(lia) Z40)|].
    split; [rewrite Edt; exact (K4 88 _ ltac:(lia) ltac:(lia) Z88)|].
    split; [rewrite Ead; exact (K8 96 _ ltac:(lia) ltac:(lia) Z96)|].
    split.
    { exists ma. split; [apply zmsg_of_ok; [rewrite Ems; exact MOK | exact MR] | exact (K8 48 _ ltac:(lia) ltac:(lia) Z48)]. }
    split.
    { exists (Z_to_bv 64 (I0 + ic_next_in c)), (Z_to_bv 64 (ic_avail_in c)), (Z_to_bv 64 (P0 + ic_next_out c)),
        (Z_to_bv 64 (ic_avail_out c)), rs.
      split; [exact (K8 0 _ ltac:(lia) ltac:(lia) Z0)|]. split; [exact (K4 8 _ ltac:(lia) ltac:(lia) Z8)|].
      split; [exact (K8 24 _ ltac:(lia) ltac:(lia) Z24)|]. split; [exact (K4 32 _ ltac:(lia) ltac:(lia) Z32)|].
      exact RS. }
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [lia|]. split; [exact P8 | lia].
  - unfold A_infwStmt.zi_cursorsA.
    split; [exact (K8 0 _ ltac:(lia) ltac:(lia) Z0)|]. split; [exact (K4 8 _ ltac:(lia) ltac:(lia) Z8)|].
    split; [exact (K8 24 _ ltac:(lia) ltac:(lia) Z24) | exact (K4 32 _ ltac:(lia) ltac:(lia) Z32)].
Qed.
End FXG.
