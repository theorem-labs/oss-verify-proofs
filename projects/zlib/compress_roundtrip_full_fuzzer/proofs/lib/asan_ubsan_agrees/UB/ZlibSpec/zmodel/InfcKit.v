(* U twin of                       (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(*         (E9p,           ): InflateInvKit over UB.spec.zmodel.InflateInvC.pinvc. The bit invariant binv goes, the count bound bcnt
   (bits <= 39, bits <= 8 * next + 7) takes its place; the proofs are the plain ones wherever binv was not used. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  InflateFast.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  InflateArms.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Inflate.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbFast.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZChecksum.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvDec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(* [comment removed for export] *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma ck_adl_init : ck_adl iadler32_init. Proof. exact I. Qed.
Lemma ck_adl_crc0 : ck_adl icrc32_init. Proof. exact I. Qed.
Lemma ck_adl_upd : forall a bs, ck_adl (iadler32_upd a bs). Proof. intros a bs. exact I. Qed.
(* the plain InflateInvKit, loaded through InflateInvC, has made it Global Opaque already *)
End RtBudS.
Transparent UPDATE_CHECK_bytes.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
Lemma ck_adl_UPD : forall s ck bs, is_flags s = 0 -> ck_adl (UPDATE_CHECK_bytes s ck bs).
Proof. intros s ck bs H. exact I. Qed.

(* [comment removed for export] *)
End RtBudS.
Global Opaque bkv sbv tab_ok tables_okf ctab_okf cat icrc32_upd iadler32_upd UPDATE_CHECK_bytes ZSWAP32 crc32_model adler32_model.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(*         (E9p,           ): the pinvc copy of InflateInvKit. apostc is InflateInvC's; the bit invariant binv is
   replaced by the count bound bcnt (bits <= 39, bits <= 8 * next + 7), opened eagerly by pinv_open. *)

(* [comment removed for export] *)
Definition wle (w w' : iw) : Prop :=
  ir_left (w_r w') <= ir_left (w_r w) /\ ir_bits (w_r w') + 8 * ir_have (w_r w') <= ir_bits (w_r w) + 8 * ir_have (w_r w).
Lemma wle_refl : forall w, wle w w.
Proof. intros w. unfold wle. lia. Qed.
Lemma wle_trans : forall w1 w2 w3, wle w1 w2 -> wle w2 w3 -> wle w1 w3.
Proof. intros w1 w2 w3 [A B] [C D]. unfold wle. lia. Qed.
Lemma PHI_wle : forall w w', wle w w' -> PHI w' - mrank (is_mode (w_s w')) <= PHI w - mrank (is_mode (w_s w)).
Proof. intros w w' [A B]. unfold PHI. lia. Qed.

(* [comment removed for export] *)
Lemma apost_mono : forall NI NO WN TOT0 wm w a,
  PHI wm <= PHI w -> apostc NI NO WN TOT0 wm a -> apostc NI NO WN TOT0 w a.
Proof. intros NI NO WN TOT0 wm w [u w'|w'|rc w'] H A; cbn [apostc] in *; [| exact A | exact A]. destruct A as [P M]. split; [exact P | lia]. Qed.


(* [comment removed for export] *)
End RtBudS.
Ltac wred0 :=
  cbv beta iota zeta delta [abind aret gs gc gr us ur uc aleave areturn amodify agets aget aput
       set_mode set_msg go_bad set_adler_check BITS HOLD DROPBITS INITBITS BYTEBITS aux fixedtables hcrc_on
       crc_input CRC2 CRC4 DECODE1 DECODE2 set_lens
       w_s w_c w_r wset_s wset_r wset_c
       is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk
       iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize
       iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode
       iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work
       iset_codes iset_sane iset_back iset_was iset_self_blk
       ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out icset_adler
       icset_data_type icset_msg
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
       irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac bsimp := cbn [andb orb negb xorb Z.eqb Z.ltb Z.leb Z.compare Pos.compare Pos.compare_cont Pos.eqb].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac wred := wred0; bsimp.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Tactic Notation "wred" "in" hyp(H) :=
  cbv beta iota zeta delta [abind aret gs gc gr us ur uc aleave areturn amodify agets aget aput
       set_mode set_msg go_bad set_adler_check BITS HOLD DROPBITS INITBITS BYTEBITS aux fixedtables hcrc_on
       crc_input CRC2 CRC4 DECODE1 DECODE2 set_lens
       w_s w_c w_r wset_s wset_r wset_c
       is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk
       iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize
       iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode
       iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work
       iset_codes iset_sane iset_back iset_was iset_self_blk
       ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out icset_adler
       icset_data_type icset_msg
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
       irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret] in H.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma mode_consts : HEAD = 16180 /\ FLAGS = 16181 /\ TIME = 16182 /\ OS = 16183 /\ EXLEN = 16184 /\ EXTRA = 16185
  /\ NAME = 16186 /\ COMMENT = 16187 /\ HCRC = 16188 /\ DICTID = 16189 /\ DICT = 16190 /\ TYPE = 16191 /\ TYPEDO = 16192
  /\ STORED = 16193 /\ COPY_ = 16194 /\ COPY = 16195 /\ TABLE = 16196 /\ LENLENS = 16197 /\ CODELENS = 16198
  /\ LEN_ = 16199 /\ LEN = 16200 /\ LENEXT = 16201 /\ DIST = 16202 /\ DISTEXT = 16203 /\ MATCH = 16204 /\ LIT = 16205
  /\ CHECK = 16206 /\ LENGTH = 16207 /\ DONE = 16208 /\ BAD = 16209 /\ MEM = 16210 /\ SYNC = 16211.
Proof. repeat split; reflexivity. Qed.
(* [comment removed for export] *)
End RtBudS.
Ltac mlia := cbv delta [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE
                        LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC
                        Z_OK Z_STREAM_END Z_NEED_DICT Z_ERRNO Z_STREAM_ERROR Z_DATA_ERROR Z_MEM_ERROR Z_BUF_ERROR] in *; lia.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* [comment removed for export] *)
End RtBudS.
Ltac dworld w :=
  let s := fresh "s" in let c := fresh "c" in let r := fresh "r" in
  destruct w as [s c r];
  destruct s as [f_mode f_last f_wrap f_havedict f_flags f_dmax f_check f_total f_head f_wbits f_wsize f_whave f_wnext
                 f_window f_window_blk f_hold f_bits f_length f_offset f_extra f_lencode f_distcode f_lenbits f_distbits
                 f_ncode f_nlen f_ndist f_have f_next f_lens f_work f_codes f_sane f_back f_was f_self_blk];
  destruct c as [c_input c_next_in c_avail_in c_outbuf c_next_out c_avail_out c_total_in c_total_out c_adler c_data_type c_msg];
  destruct r as [r_next r_have r_put r_left r_hold r_bits r_in r_out r_ret].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* [comment removed for export] *)
End RtBudS.
Ltac sinv_open SI :=
  unfold sinv in SI;
  cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk] in SI;
  destruct SI as (?Wh & ?Wn & (?Alens & ?Awork & ?Acodes) & ?Qtab & ?Qlenlens & ?Qcodelens & ?Qlenext & ?Qdist & ?Qdistext & ?Qmatch & ?Qcopy & ?Qrep & ?Qcrep).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac konly0 := repeat match goal with H : _ |- _ => clear H end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac triage_dec Q :=
  lazymatch type of Q with ?P -> _ =>
    first [ specialize (Q ltac:(konly0; mlia)) | (assert_succeeds (assert (~ P) by (konly0; mlia)); clear Q) | idtac ] end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac triage1 Q :=
  first [ specialize (Q eq_refl)
        | specialize (Q (or_introl eq_refl))
        | specialize (Q (or_intror eq_refl))
        | clear Q ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac pend_red_in H :=
  cbn [PEND Z.eqb Pos.eqb orb w_s w_r ir_bits ir_hold is_mode is_wrap is_flags is_extra is_have is_nlen is_ndist is_hold is_bits
       HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS
       LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC] in H.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac pend_red :=
  cbn [PEND Z.eqb Pos.eqb orb w_s w_r ir_bits ir_hold is_mode is_wrap is_flags is_extra is_have is_nlen is_ndist is_hold is_bits
       HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS
       LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac sinv_triage :=
  match goal with Qtab : codes_live _ = true -> tables_ok _ = true |- _ => triage1 Qtab | _ => idtac end;
  match goal with Q : codes_live _ = true -> tables_rep _ |- _ => triage1 Q | _ => idtac end;
  match goal with Q : _ = CODELENS -> ctab_rep _ |- _ => triage1 Q | _ => idtac end;
  match goal with Q : _ \/ PEND _ _ _ _ |- _ => pend_red_in Q | _ => idtac end;
  match goal with Q : _ = LENLENS -> _ |- _ => triage1 Q | _ => idtac end;
  match goal with Q : _ = CODELENS -> _ /\ _ |- _ => triage1 Q | _ => idtac end;
  match goal with Q : _ = LENEXT -> _ |- _ => triage1 Q | _ => idtac end;
  match goal with Q : _ = DIST -> _ |- _ => triage1 Q | _ => idtac end;
  match goal with Q : _ = DISTEXT -> _ |- _ => triage1 Q | _ => idtac end;
  match goal with Q : _ = MATCH -> _ |- _ => triage1 Q | _ => idtac end;
  match goal with Q : _ = COPY_ \/ _ = COPY -> _ |- _ => triage1 Q | _ => idtac end;
  (* [comment removed for export] *)
  match goal with Q : _ <= DICT -> _ = _ |- _ => triage_dec Q | _ => idtac end;
  match goal with Q : MEM <= _ -> _ /\ _ |- _ => triage_dec Q | _ => idtac end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* [comment removed for export] *)
(*         (E9z-model, (B'),           ): pinv's appended last conjunct WCL (w_s w), opened over the record's fields *)
End RtBudS.
Ltac wcl_open WC := cbn [w_s] in WC.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac pinv_open_rest B LR SI XI KI :=
  apply LRNGq_iff in LR; destruct LR as (SR & CI & RI & WI & CR);
  pose proof RI as RIr; pose proof CI as CIr;
  cbn [w_s w_c w_r] in SI, XI; pose proof SI as SIr; sinv_open SI;
  unfold SRNGq in SR;
  cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk] in SR;
  destruct SR as (Smode & Slast & Swrap & Shd & Sflags & Sdmax & Scheck & Stotal & Swbits & Swsize & Swhave & Swnext & Shold & Sbits
                  & Slength & Soffset & Sextra & Slenc & Sdistc & Slenbits & Sdistbits & Sncode & Snlen & Sndist & Shave & Snext
                  & Sarrb & Ssane & Sback & Swas & Shead & Swinb & Swhn & Swnh & Sshape);
  apply wbh_in in Swbits; destruct Swbits as [Swbits ?Swb23]; apply wsh_in in Sshape;
  unfold CINV in CI;
  cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in CI;
  destruct CI as (ClNI & ClNO & Cni & Cai & Cnai & Cno & Cao & Cnao & Cinb & Coutb & Cti & Cto & Cad & Cdt);
  unfold RINV in RI; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RI;
  destruct RI as (Rnx & Rhv & Rnh & Rpt & Rlf & Rpl & Rin & Rout & Rol & Rbits & Rhold);
  unfold WINV in WI; cbn [is_window is_wbits is_window_blk is_wsize] in WI;
  unfold CROSS in CR; cbn [ic_total_out ir_out ir_left ir_put] in CR;
  unfold xinv in XI; cbn [w_s w_c w_r ir_ret is_mode ic_next_out ir_put ir_out ir_left] in XI;
  destruct XI as (Xret & Xno & Xol);
  unfold cinv, cks in KI; cbn [w_s w_c w_r is_mode is_wrap is_flags is_check is_hold is_bits ic_next_out ic_avail_in ic_avail_out
                                ir_put ir_out ir_left ir_have ir_hold ir_bits] in KI;
  destruct KI as (Yck & Yhdr & Yms & Yxck & Yhv & Ylf);
  pose proof mode_consts as (Khead & Kflags & Ktime & Kos & Kexlen & Kextra & Kname & Kcomment & Khcrc & Kdictid & Kdict & Ktype & Ktypedo & Kstored & Kcopy_ & Kcopy & Ktable & Klenlens & Kcodelens & Klen_ & Klen & Klenext & Kdist & Kdistext & Kmatch & Klit & Kcheck & Klength & Kdone & Kbad & Kmem & Ksync).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac pinv_open PI :=
  let B := fresh "B" in let LR := fresh "LR" in let SI := fresh "SI" in let XI := fresh "XI" in let BI := fresh "BI" in
  let KI := fresh "KI" in let WC := fresh "WC" in
  destruct PI as (B & LR & SI & XI & BI & KI & WC);
  pinv_open_rest B LR SI XI KI; wcl_open WC;
  let BIc := fresh "BIc" in pose proof BI as BIc; unfold bcnt in BIc; cbn [w_s w_c w_r ir_bits ir_next] in BIc;
  destruct BIc as (?Bc39 & ?Bcnx).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac pinv0_open PI :=
  let B := fresh "B" in let LR := fresh "LR" in let SI := fresh "SI" in let XI := fresh "XI" in
  let KI := fresh "KI" in let WC := fresh "WC" in
  destruct PI as (B & LR & SI & XI & KI & WC);
  pinv_open_rest B LR SI XI KI; wcl_open WC.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* [comment removed for export] *)
(* [comment removed for export] *)
End RtBudS.
Ltac conj_split :=
  repeat (lazymatch goal with
          | |- _ <= _ < _ => fail | |- _ <= _ <= _ => fail | |- _ < _ <= _ => fail | |- _ < _ < _ => fail
          | |- _ /\ _ => split
          end).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac atrim :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch T with
             | Z.le _ _ => fail | Z.lt _ _ => fail | Z.ge _ _ => fail | Z.gt _ _ => fail
             | @eq Z _ _ => fail | (_ <= _ <= _) => fail | (_ <= _ < _) => fail | (_ < _ <= _) => fail | (_ < _ < _) => fail
             | not _ => fail | _ /\ _ => fail | _ \/ _ => fail
             | _ => lazymatch type of T with Prop => clear H end
             end
         end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac liaq_prune_logic :=
  repeat match goal with
         | H : _ -> _ |- _ => clear H
         | H : _ \/ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : exists _, _ |- _ => clear H
         | H : forall _, _ |- _ => clear H
         end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac liaq_nonlit e := lazymatch isZcst e with true => fail | _ => idtac end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac liaq_prune_nl :=
  repeat match goal with
         | H : context [Z.modulo _ ?e] |- _ => liaq_nonlit e; clear H
         | H : context [Z.div _ ?e] |- _ => liaq_nonlit e; clear H
         | H : context [Z.pow _ ?e] |- _ => liaq_nonlit e; clear H
         | H : context [Z.shiftl _ _] |- _ => clear H
         | H : context [Z.shiftr _ _] |- _ => clear H
         end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac liaq := first [ solve [liaq_prune_logic; liaq_prune_nl; lia] | solve [liaq_prune_logic; lia] | lia ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac niaq := first [ solve [liaq_prune_logic; liaq_prune_nl; nia] | solve [liaq_prune_logic; nia] | nia ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac glia := atrim; first [ solve [liaq_prune_logic; lia] | lia ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac phi_red :=
  unfold PHI, mrank; wred0;
  cbv beta iota delta [Z.eqb Pos.eqb orb
       HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS
       LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac phi_auto := phi_red; glia.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
Lemma hold64 : forall h b, 0 <= b < 64 -> 0 <= h < 2 ^ b -> 0 <= h < 2 ^ 64.
Proof. intros h b Hb Hh. pose proof (Z.pow_lt_mono_r 2 b 64 ltac:(lia) ltac:(lia)). lia. Qed.
End RtBudS.
Ltac range_fact :=
  lazymatch goal with
  | |- 0 <= wrap64 _ < _ => apply wrap64_range
  | |- 0 <= wrap32 _ < _ => apply wrap32_range
  | |- 0 <= wrap16 _ < _ => apply wrap16_range
  | |- - _ <= swrap32 _ < _ => apply swrap32_range
  | |- 0 <= icrc32_upd _ [_; _] < _ => apply CRC2_range
  | |- 0 <= icrc32_upd _ [_; _; _; _] < _ => apply CRC4_range
  | |- 0 <= ZSWAP32 _ < _ => apply ZSWAP32_range
  | |- 0 <= iadler32_upd _ _ < _ => apply iadler32_upd_range
  | |- 0 <= icrc32_init < _ => unfold icrc32_init; lia
  | |- - _ <= bkv _ _ _ < _ => apply bkv_range; first [assumption | liaq | range_fact]
  | |- - _ <= sbv _ _ _ < _ => apply sbv_range; first [assumption | liaq | range_fact]
  | |- 0 <= iadler32_init < _ => unfold iadler32_init; lia
  | |- 0 <= ?h < 2 ^ 64 =>
      first [ assumption
            | match goal with H : 0 <= h < 2 ^ ?b |- _ =>
                match goal with H' : 0 <= b < 64 |- _ => exact (hold64 h b H' H) end end ]
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac arrb_solve := lazymatch goal with |- ARRB _ _ _ => first [ assumption | (apply ARRB_lens_set; [assumption | first [apply wrap16_range | (clear; lia)]]) | idtac ] end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac conj_solve := conj_split; first [assumption | arrb_solve | glia | range_fact | auto].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac srng_close := unfold SRNGq; cbn [w_s w_c w_r is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac cinv_close := unfold CINV; cbn [w_s w_c w_r ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac rinv_close := unfold RINV; cbn [w_s w_c w_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac winv_close := unfold WINV; cbn [w_s w_c w_r is_window is_wbits is_window_blk is_wsize].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac cross_close := unfold CROSS; cbn [w_s w_c w_r ic_total_out ir_out ir_left ir_put].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac xinv_close := unfold xinv; cbn [w_s w_c w_r ir_ret is_mode ic_next_out ir_put ir_out ir_left].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac binv_close := unfold bcnt; cbn [w_s w_c w_r ir_bits ir_next].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* [comment removed for export] *)
End RtBudS.
Ltac rsimp_in H := cbv beta iota delta [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
                        irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret] in H.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac rinv_open H :=
  let H' := fresh in pose proof H as H';
  unfold RINV in H'; rsimp_in H';
  destruct H' as (?Qnx & ?Qhv & ?Qnh & ?Qpt & ?Qlf & ?Qpl & ?Qin & ?Qout & ?Qol & ?Qbits & ?Qhold).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* [comment removed for export] *)
End RtBudS.
Ltac needbits_run n RI NI32 NO32 ClNI Cinb :=
  match goal with |- context [NEEDBITS n (mkW ?s ?c ?r)] =>
    let NB := fresh "NB" in
    pose proof (NEEDBITS_run _ _ NI32 NO32 n s c r RI ltac:(liaq) ClNI Cinb) as NB;
    destruct (NEEDBITS n (mkW s c r)) as [? ?w1|?w1|? ?w1]; [ | | destruct NB]
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac dropbits n RI RI' NI32 NO32 :=
  let Hd := fresh "Hd" in let EW := fresh "EW" in
  lazymatch type of RI with RINV _ _ (mkIR _ _ _ _ ?h ?b _ _ _) =>
    assert (Hd : 0 <= n <= b) by glia;
    pose proof (RINV_drop _ _ NI32 NO32 _ n RI Hd) as [EW RI']; rsimp_in EW; rsimp_in RI';
    rewrite ?EW in *; clear Hd
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac decode_run RI HN NI32 NO32 ClNI Cinb :=
  lazymatch type of HN with forall h, _ -> _ <= ?NB =>
  match goal with |- context [DECODE_k ?k ?p ?index ?need (mkW ?s ?c ?r)] =>
    let DC := fresh "DC" in let H1 := fresh in let H2 := fresh in
    assert (H1 : 0 <= NB <= 56) by liaq;
    assert (H2 : NB <= ir_bits r + 8 * Z.of_nat k) by (cbn; glia);
    pose proof (DECODE_k_run _ _ NI32 NO32 k p index need NB s c r RI H1 H2 HN ClNI Cinb) as DC;
    clear H1 H2;
    destruct (DECODE_k k p index need (mkW s c r)) as [?here ?w1|?w1|? ?w1]; [ | | destruct DC]
  end end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac decode_arun DC r1 RI1 Hhere Hneed :=
  let S5 := fresh "S" in let E := fresh "E" in let Htc := fresh "Htc" in let Hdhv := fresh "Hdhv" in
  let Hdpre := fresh "Hdpre" in let Hdle := fresh "Hdle" in let Hdmin := fresh "Hdmin" in
  destruct DC as (r1 & E & RI1 & S5 & Htc & Hhere & Hneed & Hdhv & Hdpre & Hdle & Hdmin); match type of E with ?x = _ => subst x end;
  destruct r1 as [?n1 ?h1 ?p1 ?l1 ?ho1 ?b1 ?i1 ?o1 ?rt1];
  unfold same5 in S5; unfold tcons in Htc; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in S5, Htc, Hhere, Hneed, Hdhv, Hdpre, Hdle, Hdmin;
  destruct S5 as (-> & -> & -> & -> & ->).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac decode_aleave DC r1 RI1 :=
  let S5 := fresh "S" in let E := fresh "E" in let Htc := fresh "Htc" in let Hz := fresh "Hz" in
  let Hdlt := fresh "Hdlt" in let Hdpre := fresh "Hdpre" in let Hdle := fresh "Hdle" in
  destruct DC as (r1 & E & RI1 & S5 & Htc & Hz & Hdlt & Hdpre & Hdle); match type of E with ?x = _ => subst x end;
  destruct r1 as [?n1 ?h1 ?p1 ?l1 ?ho1 ?b1 ?i1 ?o1 ?rt1];
  unfold same5 in S5; unfold tcons in Htc; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in S5, Htc, Hz, Hdlt, Hdpre, Hdle;
  destruct S5 as (-> & -> & -> & -> & ->).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac auxstep := first [rewrite add_back_eq | rewrite set_back_eq]; wred.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac needbits_arun NB r1 RI1 :=
  let S5 := fresh "S" in let E := fresh "E" in let Htc := fresh "Htc" in
  let Hnb := fresh "Hnb" in let Hnor := fresh "Hnor" in let Hnhv := fresh "Hnhv" in
  let Hnpre := fresh "Hnpre" in let Hnle := fresh "Hnle" in
  destruct NB as (r1 & E & RI1 & S5 & Htc & Hnb & Hnor & Hnhv & Hnpre & Hnle); match type of E with ?x = _ => subst x end;
  destruct r1 as [?n1 ?h1 ?p1 ?l1 ?ho1 ?b1 ?i1 ?o1 ?rt1];
  unfold same5 in S5; unfold tcons in Htc; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in S5, Htc, Hnb, Hnor, Hnhv, Hnpre, Hnle;
  destruct S5 as (-> & -> & -> & -> & ->).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac needbits_aleave NB r1 RI1 :=
  let S5 := fresh "S" in let E := fresh "E" in let Htc := fresh "Htc" in let Hz := fresh "Hz" in
  let Hnlt := fresh "Hnlt" in let Hnpre := fresh "Hnpre" in let Hnle := fresh "Hnle" in
  destruct NB as (r1 & E & RI1 & S5 & Htc & Hz & Hnlt & Hnpre & Hnle); match type of E with ?x = _ => subst x end;
  destruct r1 as [?n1 ?h1 ?p1 ?l1 ?ho1 ?b1 ?i1 ?o1 ?rt1];
  unfold same5 in S5; unfold tcons in Htc; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in S5, Htc, Hz, Hnlt, Hnpre, Hnle;
  destruct S5 as (-> & -> & -> & -> & ->).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac same5_rw H :=
  unfold same5 in H; cbn [ir_put ir_left ir_in ir_out ir_ret] in H;
  destruct H as (?E1 & ?E2 & ?E3 & ?E4 & ?E5); rewrite ?E1, ?E2, ?E3, ?E4, ?E5 in *.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac sinv_goal :=
  unfold sinv;
  cbn [w_s w_c w_r is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac vacuous := let Hx := fresh in intros Hx; exfalso; clear -Hx; cbv -[Z.le Z.lt Z.ge Z.gt Z.add Z.sub Z.mul Z.pow] in Hx;
  first [discriminate Hx | (destruct Hx as [Hx|Hx]; discriminate Hx)].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac arith_goal :=
  lazymatch goal with
  | |- (_ <= _)%Z => idtac | |- (_ < _)%Z => idtac | |- (_ >= _)%Z => idtac | |- (_ > _)%Z => idtac | |- @eq Z _ _ => idtac
  | |- (_ <= _ <= _)%Z => idtac | |- (_ <= _ < _)%Z => idtac | |- (_ < _ <= _)%Z => idtac | |- (_ < _ < _)%Z => idtac
  | |- not _ => idtac | |- _ \/ _ => idtac | |- False => idtac | |- forall _, _ => idtac
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac sinv_easy :=
  sinv_goal; conj_split;
  try first [ assumption
            | (intros; assumption)
            | vacuous
            | arith_goal; glia
            | (intros; conj_split; solve [assumption | arith_goal; glia]) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac xinv_auto :=
  let X := fresh "Xa" in let Y := fresh "Ya" in
  xinv_close;
  split; [ first [ assumption | (left; assumption) | (left; reflexivity) | (right; reflexivity)
                 | match goal with Xret : _ = Z_OK \/ _ = BAD |- _ =>
                     destruct Xret as [X|X]; [left; exact X | exfalso; atrim; mlia] end ] |];
  split; [ glia |];
  try match goal with Xol : _ - _ = _ \/ (_ = _ /\ CHECK <= _) |- _ => destruct Xol as [X|[X Y]] end;
  first [ assumption | (left; glia) | (right; split; [glia | mlia]) | (exfalso; mlia) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* [comment removed for export] *)
End RtBudS.
Ltac chain2 P :=
  lazymatch type of P with forall w, ?PINV w -> _ =>
  lazymatch goal with |- _ _ (_ ?w) =>
    let PW := fresh "PW" in
    enough (PW : PINV w); [eapply apost_mono; [| exact (proj2 (P w PW eq_refl))]; try phi_auto | ]
  end end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac chain1 P :=
  lazymatch type of P with forall w, ?PINV w -> _ =>
  lazymatch goal with |- _ _ (_ ?w) =>
    let PW := fresh "PW" in
    enough (PW : PINV w); [eapply apost_mono; [| exact (P w PW eq_refl)]; try phi_auto | ]
  end end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Notation EWORLD := (mkW (mkIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (mkIC _ _ _ _ _ _ _ _ _ _ _) (mkIR _ _ _ _ _ _ _ _ _)) (only parsing).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac fin_apply lem a1 a2 H1 :=
  let PW := fresh "PW" in let HB := fresh "HB" in let F := fresh "F" in
  let w := open_constr:(mkW (mkIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (mkIC _ _ _ _ _ _ _ _ _ _ _) (mkIR _ _ _ _ _ _ _ _ _)) in
  eassert (PW : _); [ | eassert (HB : _); [ | pose proof (lem w a1 a2 PW eq_refl H1 HB) as F; wred in F; eapply apost_mono; [| exact F]; try phi_auto ] ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac fin_apply2 lem a1 a2 H1 :=
  let PW := fresh "PW" in let HB := fresh "HB" in let HB2 := fresh "HB2" in let F := fresh "F" in
  let w := open_constr:(mkW (mkIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (mkIC _ _ _ _ _ _ _ _ _ _ _) (mkIR _ _ _ _ _ _ _ _ _)) in
  eassert (PW : _); [ | eassert (HB : _); [ | eassert (HB2 : _); [ | pose proof (lem w a1 a2 PW eq_refl H1 HB HB2) as F; wred in F; eapply apost_mono; [| exact F]; try phi_auto ] ] ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac kinv_close := unfold cinv, cks; cbn [w_s w_c w_r is_mode is_wrap is_flags is_check is_hold is_bits ic_next_out ic_avail_in ic_avail_out
                                             ir_put ir_out ir_left ir_have ir_hold ir_bits].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(*         (E9z-model, (B'), r6): the WCL goal of a post state. Only the HEAD arm writes wbits (0 -> 15 / len), so either
   the post's wbits is not 0 (exfalso), or wbits, wrap and the window are the pre-state's and the pre-state's WCL (kept
   folded by wcl_open) gives wrap <> 0 and the window, and the mode is HEAD / BAD.. or the pre-mode contradicts it *)
End RtBudS.
Ltac wcl_close := unfold WCL; cbn [w_s is_wrap is_wbits is_mode is_window_blk].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac wcl_auto :=
  wcl_close;
  let Hb := fresh "Hb" in intros Hb;
  first [ (exfalso; clear - Hb; lia)
        | match goal with W : WCL _ |- _ =>
            let Ww := fresh "Ww" in let Wm := fresh "Wm" in let Wb := fresh "Wb" in
            destruct (W Hb) as (Ww & Wm & Wb); cbn [is_wrap is_mode is_window_blk] in Ww, Wm, Wb;
            split; [first [exact Ww | assumption | (clear - Ww; lia)]
                   | split; [first [exact Wm | (left; reflexivity) | (right; clear; mlia) | (exfalso; clear - Wm; mlia) | glia]
                            | first [exact Wb | assumption | reflexivity]]]
          end
        | (exfalso; glia) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac wclx_auto :=
  unfold WCLX; split; [first [assumption | wcl_auto]
                      | cbn [w_s w_r is_mode ir_out ir_left];
                        first [assumption | (let H := fresh in intros H; exfalso; clear - H; mlia) | (intros; glia)]].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac pinv_split :=
  unfold pinvc; cbn [w_s];
  split; [assumption|]; split; [apply LRNGq_mk; [srng_close | cinv_close | rinv_close | winv_close | cross_close] | split; [| split; [xinv_close | split; [binv_close | split; [kinv_close | wcl_close]]]]].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac pinv0_split :=
  unfold UB.ZlibSpec.zmodel.InflateInv.pinv0; cbn [w_s];
  split; [assumption|]; split; [apply LRNGq_mk; [srng_close | cinv_close | rinv_close | winv_close | cross_close] | split; [| split; [xinv_close | split; [kinv_close | wcl_close]]]].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma wrap64_idem : forall x, wrap64 (wrap64 x) = wrap64 x.
Proof. intros x. apply wrap64_id. apply wrap64_range. Qed.

Lemma wrap64_add_eq : forall a b k, wrap64 a = wrap64 b -> wrap64 (a + k) = wrap64 (b + k).
Proof.
  intros a b k H. rewrite !wrap64_mod in *. rewrite <- (Zplus_mod_idemp_l a), <- (Zplus_mod_idemp_l b). rewrite H. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End RtBudS.
Ltac binv_use :=
  match goal with H : bcnt _ |- _ => unfold bcnt in H; cbn [w_s w_r ir_bits ir_next] in H | _ => idtac end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(** bcnt's two bounds: each a linear fact of the bits and the input read *)
(** a decode's exit bound (for bcnt's bits <= 39): the bits after a decode are the entry bits, or below the need of the
    code read 8 bits earlier (HN bounds every need). Hd: decode_arun's [b = _ \/ (_ + 8 <= b /\ b - 8 < need ..)] *)
End RtBudS.
Ltac dec_bound HN Hd B :=
  let X0 := fresh "X0" in let X := fresh "X" in
  assert B by (destruct Hd as [X | [X0 X]];
                [liaq | match type of X with context [htrunc ?h ?n] =>
                          pose proof (HN (htrunc h n) (htrunc_nonneg h n ltac:(lia))) end; cbv beta in *; liaq]).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac binv_auto :=
  first [ assumption | (split; glia)
        | (binv_use; repeat match goal with RI : RINV _ _ _ |- _ => rinv_open RI; clear RI end; split; glia)
        | idtac ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac konly := repeat match goal with H : _ |- _ => clear H end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac ck_solve :=
  let Hm := fresh "Hm" in let Hw := fresh "Hw" in let Hf := fresh "Hf" in
  intros Hm Hw Hf;
  first [ apply ck_adl_init | apply ck_adl_crc0 | apply ck_adl_upd
        | (apply ck_adl_UPD; first [exact Hf | reflexivity | assumption])
        | (exfalso; clear - Hm; mlia)
        | match reverse goal with Y : _ -> _ -> _ -> ck_adl _ |- _ => apply Y; solve [assumption | (konly; mlia) | (atrim; mlia)] end
        | (exfalso; lazymatch type of Hw with Z.land ?wr _ <> 0 =>
                      match goal with E : wr = _ |- _ => rewrite E in Hw; cbv in Hw; lia end end)
        | (exfalso; lazymatch type of Hf with ?fl = 0 =>
                      match goal with E : fl = _ |- _ => rewrite E in Hf; cbv in Hf; lia end end)
        | (exfalso; clear - Hm Hw Hf; first [(cbv in Hw; lia) | (cbv in Hf; lia)])
        | (exfalso; glia)
        | idtac ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac kinv_auto :=
  split; [ ck_solve
  | split; [ first [ assumption | (let Hm := fresh in intros Hm; exfalso; clear - Hm; mlia) | (intros; glia) | idtac ]
  | split; [ first [ assumption | (let Hm := fresh in intros Hm; exfalso; clear - Hm; mlia)
                   | (intros; repeat split; first [assumption | reflexivity | glia]) | idtac ]
  | split; [ first [ assumption | ck_solve ]
  | first [ (split; glia) | idtac ] ]]]].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac pinv_auto :=
  pinv_split;
  [ conj_solve | conj_solve | conj_solve
  | first [assumption | (winv_close; conj_solve)]
  | first [assumption | idtac]
  | try sinv_easy
  | try xinv_auto
  | try binv_auto
  | first [assumption | kinv_auto]
  | first [assumption | wcl_auto] ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac pinv0_auto :=
  pinv0_split;
  [ conj_solve | conj_solve | conj_solve
  | first [assumption | (winv_close; conj_solve)]
  | first [assumption | idtac]
  | try sinv_easy
  | try xinv_auto
  | first [assumption | kinv_auto]
  | first [assumption | wcl_auto] ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
(* [comment removed for export] *)
End RtBudS.
Ltac arun_post := split; [pinv_auto | try phi_auto].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac bsaved_close := unfold binv_saved; pend_red.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac cks_close := unfold cks; cbn [is_mode is_wrap is_flags is_check]; ck_solve.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac lrng_auto :=
  apply LRNGq_mk; [ first [assumption | (srng_close; conj_solve)] | first [assumption | (cinv_close; conj_solve)]
                  | first [assumption | (match goal with RI : RINV _ _ ?r |- RINV _ _ ?r' => rinv_open RI end; rinv_close; conj_solve) | (rinv_close; conj_solve)]
                  | winv_close; first [assumption | conj_solve] | cross_close; first [assumption | glia | idtac] ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac leave_post :=
  split; [first [assumption | lrng_auto] |
  split; [first [assumption | sinv_easy]
         | first [ (split; [binv_close; binv_auto | split; [(split; reflexivity) | split; [first [assumption | cks_close] | first [assumption | wclx_auto]]]])
                 | (split; [binv_close; binv_auto | split; [first [assumption | cks_close] | first [assumption | wclx_auto]]]) ] ] ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac leave_post5 :=
  split; [first [assumption | lrng_auto] |
  split; [first [assumption | sinv_easy]
  | split; [binv_close; binv_auto
  | split; [first [assumption | cks_close]
  | split; [try xinv_auto | split; [kinv_close; kinv_auto | first [assumption | wcl_auto]]]]]] ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac chain_tail P :=
  eapply apost_mono; [| apply P; [| first [reflexivity | (left; reflexivity) | (right; reflexivity)]]; pinv_auto]; try phi_auto.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
(* [comment removed for export] *)
End RtBudS.
Ltac chain_both P :=
  lazymatch goal with |- _ = true /\ _ _ (_ ?wm) =>
    let G := fresh "G" in let A := fresh "A" in
    unshelve epose proof (P wm _ ltac:(first [reflexivity | (left; reflexivity) | (right; reflexivity)])) as [G A];
      [| split; [exact G | eapply apost_mono; [| exact A]; try phi_auto]]; pinv_auto
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac chain_tail2 P :=
  lazymatch goal with |- _ _ (_ ?wm) =>
    let A := fresh "A" in
    eapply apost_mono; [| unshelve epose proof (P wm _ ltac:(first [reflexivity | (left; reflexivity) | (right; reflexivity)])) as [_ A]; [| exact A]; pinv_auto]; try phi_auto
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition plain_mode (m : Z) : Prop :=
  codes_live m = false /\ m <> LENLENS /\ m <> CODELENS /\ m <> LENEXT /\ m <> DIST /\ m <> DISTEXT /\ m <> MATCH /\ m <> COPY_ /\ m <> COPY.

Lemma sinv_plain : forall s m, sinv s -> plain_mode m -> sinv (iset_mode s m).
Proof.
  intros s m SI (P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8). destruct SI as (W1 & W2 & AL & _). destruct s.
  unfold sinv in *. cbn -[Z.shiftl tables_ok ctab_ok tables_rep ctab_rep arr_get] in *. rewrite P0. split; [exact W1|]. split; [exact W2|]. split; [exact AL|].
  repeat match goal with |- _ /\ _ => split end; intros; try (exfalso; mlia); try discriminate; mlia.
Qed.

Lemma plain_modes : plain_mode HEAD /\ plain_mode FLAGS /\ plain_mode TIME /\ plain_mode OS /\ plain_mode EXLEN
  /\ plain_mode EXTRA /\ plain_mode NAME /\ plain_mode COMMENT /\ plain_mode HCRC /\ plain_mode DICTID /\ plain_mode DICT
  /\ plain_mode TYPE /\ plain_mode TYPEDO /\ plain_mode STORED /\ plain_mode TABLE /\ plain_mode CHECK /\ plain_mode LENGTH
  /\ plain_mode DONE /\ plain_mode BAD /\ plain_mode MEM /\ plain_mode SYNC.
Proof. unfold plain_mode; repeat split; try reflexivity; discriminate. Qed.

(* [comment removed for export] *)
Lemma sinv_to_LEN : forall s, sinv s -> codes_live (is_mode s) = true -> sinv (iset_mode s LEN).
Proof.
  intros s SI L. destruct SI as (W1 & W2 & AL & T & _ & _ & _ & _ & _ & _ & _ & TR & _). specialize (T L). specialize (TR L). destruct s.
  unfold sinv, tables_ok, tables_rep in *. cbn -[Z.shiftl tables_okf ctab_ok rep_ok ctab_rep cat arr_get arr_len] in *. split; [exact W1|]. split; [exact W2|]. split; [exact AL|].
  split; [intros _; exact T|].
  repeat match goal with |- _ /\ _ => split end; intros; try (exfalso; mlia); try exact TR; try (destruct TR; assumption); mlia.
Qed.

End RtBudS.
