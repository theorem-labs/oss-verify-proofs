(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvKit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 42 of its 474 lines of code are new or changed and 21 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import InflateInv InflateInvRun InflateInvW.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InflateInvKit () := KReplay.lz_vm "##O|K47Corelib4Init5Logic3and01I!sA<0!sA82eq!s@49Datatypes4bool00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only5zspec6zmodel:InflateInv:codes_live!t8w<!t8&State4HEADK!ufA2C!vc8not!vG,7Numbers7BinNums1Z!vEy!u307LENLENS!t7~!t7%8CODE!t8~!t8,6LENEXT!xf~!xf&DIS!t4~!t4&7DIST!uE~!uE+5MATCH!t5~!t5&COPY_!wc~!wc&COPY!uC~!uC&FLAG!{8~!{8&4TIME!t4~!t4%2O!u@~!u@&5EXLEN!t5~!t5+TRA!w^~!w^&NA!w^~!w^'7COMMEN!#5#~!#5#%HCRC!#7E~!#7E$DICTID!#7E~!#7E&C!vR~!vR'TYP!xq~!xq&6TYPEDO!t6~!t6&STORE!wb~!wb&5TABL!vU~!vU&5CHECK!vT~!vT&LENGT!#<%~!#<%$4DON!vS~!vS&3BA!xo~!xo&3MEM!vN~!vN&SYNCK!#Ki:1!#Ha76eq_ind!#LG75False!#LJ-!#I%28positive!#M194True00K!sB=!td99!tH$_ind!vSw=!vS&InvKit:plain_mode".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Lemma ck_adl_init : ck_adl iadler32_init. Proof. exact I. Qed.
Lemma ck_adl_crc0 : ck_adl icrc32_init. Proof. exact I. Qed.
Lemma ck_adl_upd : forall a bs, ck_adl (iadler32_upd a bs). Proof. intros a bs. exact I. Qed.
Lemma ck_adl_UPD : forall s ck bs, is_flags s = 0 -> ck_adl (UPDATE_CHECK_bytes s ck bs).
Proof. intros s ck bs H. exact I. Qed.

Global Opaque bkv sbv tab_ok tables_okf ctab_okf cat icrc32_upd iadler32_upd UPDATE_CHECK_bytes ZSWAP32 crc32_model adler32_model.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition apost (NI NO WN TOT0 : Z) (w : iw) (a : ares unit) : Prop :=
  match a with
  | ARun _ w' => pinv NI NO WN TOT0 w' /\ PHI w' < PHI w
  | ALeave w' => LRNGq NI NO WN TOT0 w' /\ sinv (w_s w') /\ binv w' /\ cks (w_s w') /\ WCLX w'
  | ARet _ w' => LRNGq NI NO WN TOT0 w' /\ sinv (w_s w') /\ binv w'
                 /\ (is_hold (w_s w') = ir_hold (w_r w') /\ is_bits (w_s w') = ir_bits (w_r w')) /\ cks (w_s w') /\ WCLX w'
  end.

Definition wle (w w' : iw) : Prop :=
  ir_left (w_r w') <= ir_left (w_r w) /\ ir_bits (w_r w') + 8 * ir_have (w_r w') <= ir_bits (w_r w) + 8 * ir_have (w_r w).
Lemma wle_refl : forall w, wle w w.
Proof. intros w. unfold wle. lia. Qed.
Lemma wle_trans : forall w1 w2 w3, wle w1 w2 -> wle w2 w3 -> wle w1 w3.
Proof. intros w1 w2 w3 [A B] [C D]. unfold wle. lia. Qed.
Lemma PHI_wle : forall w w', wle w w' -> PHI w' - mrank (is_mode (w_s w')) <= PHI w - mrank (is_mode (w_s w)).
Proof. intros w w' [A B]. unfold PHI. lia. Qed.

Lemma apost_mono : forall NI NO WN TOT0 wm w a,
  PHI wm <= PHI w -> apost NI NO WN TOT0 wm a -> apost NI NO WN TOT0 w a.
Proof. intros NI NO WN TOT0 wm w [u w'|w'|rc w'] H A; cbn [apost] in *; [| exact A | exact A]. destruct A as [P M]. split; [exact P | lia]. Qed.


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
Ltac bsimp := cbn [andb orb negb xorb Z.eqb Z.ltb Z.leb Z.compare Pos.compare Pos.compare_cont Pos.eqb].
Ltac wred := wred0; bsimp.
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

Lemma mode_consts : HEAD = 16180 /\ FLAGS = 16181 /\ TIME = 16182 /\ OS = 16183 /\ EXLEN = 16184 /\ EXTRA = 16185
  /\ NAME = 16186 /\ COMMENT = 16187 /\ HCRC = 16188 /\ DICTID = 16189 /\ DICT = 16190 /\ TYPE = 16191 /\ TYPEDO = 16192
  /\ STORED = 16193 /\ COPY_ = 16194 /\ COPY = 16195 /\ TABLE = 16196 /\ LENLENS = 16197 /\ CODELENS = 16198
  /\ LEN_ = 16199 /\ LEN = 16200 /\ LENEXT = 16201 /\ DIST = 16202 /\ DISTEXT = 16203 /\ MATCH = 16204 /\ LIT = 16205
  /\ CHECK = 16206 /\ LENGTH = 16207 /\ DONE = 16208 /\ BAD = 16209 /\ MEM = 16210 /\ SYNC = 16211.
Proof. repeat split; reflexivity. Qed.
Ltac mlia := cbv delta [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE
                        LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC
                        Z_OK Z_STREAM_END Z_NEED_DICT Z_ERRNO Z_STREAM_ERROR Z_DATA_ERROR Z_MEM_ERROR Z_BUF_ERROR] in *; lia.

Ltac dworld w :=
  let s := fresh "s" in let c := fresh "c" in let r := fresh "r" in
  destruct w as [s c r];
  destruct s as [f_mode f_last f_wrap f_havedict f_flags f_dmax f_check f_total f_head f_wbits f_wsize f_whave f_wnext
                 f_window f_window_blk f_hold f_bits f_length f_offset f_extra f_lencode f_distcode f_lenbits f_distbits
                 f_ncode f_nlen f_ndist f_have f_next f_lens f_work f_codes f_sane f_back f_was f_self_blk];
  destruct c as [c_input c_next_in c_avail_in c_outbuf c_next_out c_avail_out c_total_in c_total_out c_adler c_data_type c_msg];
  destruct r as [r_next r_have r_put r_left r_hold r_bits r_in r_out r_ret].

Ltac sinv_open SI :=
  unfold sinv in SI;
  cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk] in SI;
  destruct SI as (?Wh & ?Wn & (?Alens & ?Awork & ?Acodes) & ?Qtab & ?Qlenlens & ?Qcodelens & ?Qlenext & ?Qdist & ?Qdistext & ?Qmatch & ?Qcopy & ?Qrep & ?Qcrep).
Ltac konly0 := repeat match goal with H : _ |- _ => clear H end.
Ltac triage_dec Q :=
  lazymatch type of Q with ?P -> _ =>
    first [ specialize (Q ltac:(konly0; mlia)) | (assert_succeeds (assert (~ P) by (konly0; mlia)); clear Q) | idtac ] end.
Ltac triage1 Q :=
  first [ specialize (Q eq_refl)
        | specialize (Q (or_introl eq_refl))
        | specialize (Q (or_intror eq_refl))
        | clear Q ].
Ltac pend_red_in H :=
  cbn [PEND Z.eqb Pos.eqb orb w_s w_r ir_bits ir_hold is_mode is_wrap is_flags is_extra is_have is_nlen is_ndist is_hold is_bits
       HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS
       LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC] in H.
Ltac pend_red :=
  cbn [PEND Z.eqb Pos.eqb orb w_s w_r ir_bits ir_hold is_mode is_wrap is_flags is_extra is_have is_nlen is_ndist is_hold is_bits
       HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS
       LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC].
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
  match goal with Q : _ <= DICT -> _ = _ |- _ => triage_dec Q | _ => idtac end;
  match goal with Q : MEM <= _ -> _ /\ _ |- _ => triage_dec Q | _ => idtac end.

(* pinv's appended last conjunct WCL (w_s w), opened over the record's fields *)
Ltac wcl_open WC := cbn [w_s] in WC.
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
Ltac pinv_open PI :=
  let B := fresh "B" in let LR := fresh "LR" in let SI := fresh "SI" in let XI := fresh "XI" in let BI := fresh "BI" in
  let KI := fresh "KI" in let WC := fresh "WC" in
  destruct PI as (B & LR & SI & XI & BI & KI & WC);
  pinv_open_rest B LR SI XI KI; wcl_open WC.
Ltac pinv0_open PI :=
  let B := fresh "B" in let LR := fresh "LR" in let SI := fresh "SI" in let XI := fresh "XI" in
  let KI := fresh "KI" in let WC := fresh "WC" in
  destruct PI as (B & LR & SI & XI & KI & WC);
  pinv_open_rest B LR SI XI KI; wcl_open WC.

Ltac conj_split :=
  repeat (lazymatch goal with
          | |- _ <= _ < _ => fail | |- _ <= _ <= _ => fail | |- _ < _ <= _ => fail | |- _ < _ < _ => fail
          | |- _ /\ _ => split
          end).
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
Ltac liaq_prune_logic :=
  repeat match goal with
         | H : _ -> _ |- _ => clear H
         | H : _ \/ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : exists _, _ |- _ => clear H
         | H : forall _, _ |- _ => clear H
         end.
Ltac liaq_nonlit e := lazymatch isZcst e with true => fail | _ => idtac end.
Ltac liaq_prune_nl :=
  repeat match goal with
         | H : context [Z.modulo _ ?e] |- _ => liaq_nonlit e; clear H
         | H : context [Z.div _ ?e] |- _ => liaq_nonlit e; clear H
         | H : context [Z.pow _ ?e] |- _ => liaq_nonlit e; clear H
         | H : context [Z.shiftl _ _] |- _ => clear H
         | H : context [Z.shiftr _ _] |- _ => clear H
         end.
Ltac liaq := first [ solve [liaq_prune_logic; liaq_prune_nl; lia] | solve [liaq_prune_logic; lia] | lia ].
Ltac niaq := first [ solve [liaq_prune_logic; liaq_prune_nl; nia] | solve [liaq_prune_logic; nia] | nia ].
Ltac glia := atrim; first [ solve [liaq_prune_logic; lia] | lia ].
Ltac phi_red :=
  unfold PHI, mrank; wred0;
  cbv beta iota delta [Z.eqb Pos.eqb orb
       HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS
       LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC].
Ltac phi_auto := phi_red; glia.
Lemma hold64 : forall h b, 0 <= b < 64 -> 0 <= h < 2 ^ b -> 0 <= h < 2 ^ 64.
Proof. intros h b Hb Hh. pose proof (Z.pow_lt_mono_r 2 b 64 ltac:(lia) ltac:(lia)). lia. Qed.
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
Ltac arrb_solve := lazymatch goal with |- ARRB _ _ _ => first [ assumption | (apply ARRB_lens_set; [assumption | first [apply wrap16_range | (clear; lia)]]) | idtac ] end.
Ltac conj_solve := conj_split; first [assumption | arrb_solve | glia | range_fact | auto].
Ltac srng_close := unfold SRNGq; cbn [w_s w_c w_r is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk].
Ltac cinv_close := unfold CINV; cbn [w_s w_c w_r ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
Ltac rinv_close := unfold RINV; cbn [w_s w_c w_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
Ltac winv_close := unfold WINV; cbn [w_s w_c w_r is_window is_wbits is_window_blk is_wsize].
Ltac cross_close := unfold CROSS; cbn [w_s w_c w_r ic_total_out ir_out ir_left ir_put].
Ltac xinv_close := unfold xinv; cbn [w_s w_c w_r ir_ret is_mode ic_next_out ir_put ir_out ir_left].
Ltac binv_close := unfold binv; pend_red.

Ltac rsimp_in H := cbv beta iota delta [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
                        irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret] in H.
Ltac rinv_open H :=
  let H' := fresh in pose proof H as H';
  unfold RINV in H'; rsimp_in H';
  destruct H' as (?Qnx & ?Qhv & ?Qnh & ?Qpt & ?Qlf & ?Qpl & ?Qin & ?Qout & ?Qol & ?Qbits & ?Qhold).

Ltac needbits_run n RI NI32 NO32 ClNI Cinb :=
  match goal with |- context [NEEDBITS n (mkW ?s ?c ?r)] =>
    let NB := fresh "NB" in
    pose proof (NEEDBITS_run _ _ NI32 NO32 n s c r RI ltac:(liaq) ClNI Cinb) as NB;
    destruct (NEEDBITS n (mkW s c r)) as [? ?w1|?w1|? ?w1]; [ | | destruct NB]
  end.
Ltac dropbits n RI RI' NI32 NO32 :=
  let Hd := fresh "Hd" in let EW := fresh "EW" in
  lazymatch type of RI with RINV _ _ (mkIR _ _ _ _ ?h ?b _ _ _) =>
    assert (Hd : 0 <= n <= b) by glia;
    pose proof (RINV_drop _ _ NI32 NO32 _ n RI Hd) as [EW RI']; rsimp_in EW; rsimp_in RI';
    rewrite ?EW in *; clear Hd
  end.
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
Ltac decode_arun DC r1 RI1 Hhere Hneed :=
  let S5 := fresh "S" in let E := fresh "E" in let Htc := fresh "Htc" in let Hdhv := fresh "Hdhv" in
  let Hdpre := fresh "Hdpre" in let Hdle := fresh "Hdle" in let Hdmin := fresh "Hdmin" in
  destruct DC as (r1 & E & RI1 & S5 & Htc & Hhere & Hneed & Hdhv & Hdpre & Hdle & Hdmin); match type of E with ?x = _ => subst x end;
  destruct r1 as [?n1 ?h1 ?p1 ?l1 ?ho1 ?b1 ?i1 ?o1 ?rt1];
  unfold same5 in S5; unfold tcons in Htc; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in S5, Htc, Hhere, Hneed, Hdhv, Hdpre, Hdle, Hdmin;
  destruct S5 as (-> & -> & -> & -> & ->).
Ltac decode_aleave DC r1 RI1 :=
  let S5 := fresh "S" in let E := fresh "E" in let Htc := fresh "Htc" in let Hz := fresh "Hz" in
  let Hdlt := fresh "Hdlt" in let Hdpre := fresh "Hdpre" in let Hdle := fresh "Hdle" in
  destruct DC as (r1 & E & RI1 & S5 & Htc & Hz & Hdlt & Hdpre & Hdle); match type of E with ?x = _ => subst x end;
  destruct r1 as [?n1 ?h1 ?p1 ?l1 ?ho1 ?b1 ?i1 ?o1 ?rt1];
  unfold same5 in S5; unfold tcons in Htc; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in S5, Htc, Hz, Hdlt, Hdpre, Hdle;
  destruct S5 as (-> & -> & -> & -> & ->).
Ltac auxstep := first [rewrite add_back_eq | rewrite set_back_eq]; wred.
Ltac needbits_arun NB r1 RI1 :=
  let S5 := fresh "S" in let E := fresh "E" in let Htc := fresh "Htc" in
  let Hnb := fresh "Hnb" in let Hnor := fresh "Hnor" in let Hnhv := fresh "Hnhv" in
  let Hnpre := fresh "Hnpre" in let Hnle := fresh "Hnle" in
  destruct NB as (r1 & E & RI1 & S5 & Htc & Hnb & Hnor & Hnhv & Hnpre & Hnle); match type of E with ?x = _ => subst x end;
  destruct r1 as [?n1 ?h1 ?p1 ?l1 ?ho1 ?b1 ?i1 ?o1 ?rt1];
  unfold same5 in S5; unfold tcons in Htc; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in S5, Htc, Hnb, Hnor, Hnhv, Hnpre, Hnle;
  destruct S5 as (-> & -> & -> & -> & ->).
Ltac needbits_aleave NB r1 RI1 :=
  let S5 := fresh "S" in let E := fresh "E" in let Htc := fresh "Htc" in let Hz := fresh "Hz" in
  let Hnlt := fresh "Hnlt" in let Hnpre := fresh "Hnpre" in let Hnle := fresh "Hnle" in
  destruct NB as (r1 & E & RI1 & S5 & Htc & Hz & Hnlt & Hnpre & Hnle); match type of E with ?x = _ => subst x end;
  destruct r1 as [?n1 ?h1 ?p1 ?l1 ?ho1 ?b1 ?i1 ?o1 ?rt1];
  unfold same5 in S5; unfold tcons in Htc; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in S5, Htc, Hz, Hnlt, Hnpre, Hnle;
  destruct S5 as (-> & -> & -> & -> & ->).
Ltac same5_rw H :=
  unfold same5 in H; cbn [ir_put ir_left ir_in ir_out ir_ret] in H;
  destruct H as (?E1 & ?E2 & ?E3 & ?E4 & ?E5); rewrite ?E1, ?E2, ?E3, ?E4, ?E5 in *.
Ltac sinv_goal :=
  unfold sinv;
  cbn [w_s w_c w_r is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk].
Ltac vacuous := let Hx := fresh in intros Hx; exfalso; clear -Hx; cbv -[Z.le Z.lt Z.ge Z.gt Z.add Z.sub Z.mul Z.pow] in Hx;
  first [discriminate Hx | (destruct Hx as [Hx|Hx]; discriminate Hx)].
Ltac arith_goal :=
  lazymatch goal with
  | |- (_ <= _)%Z => idtac | |- (_ < _)%Z => idtac | |- (_ >= _)%Z => idtac | |- (_ > _)%Z => idtac | |- @eq Z _ _ => idtac
  | |- (_ <= _ <= _)%Z => idtac | |- (_ <= _ < _)%Z => idtac | |- (_ < _ <= _)%Z => idtac | |- (_ < _ < _)%Z => idtac
  | |- not _ => idtac | |- _ \/ _ => idtac | |- False => idtac | |- forall _, _ => idtac
  end.
Ltac sinv_easy :=
  sinv_goal; conj_split;
  try first [ assumption
            | (intros; assumption)
            | vacuous
            | arith_goal; glia
            | (intros; conj_split; solve [assumption | arith_goal; glia]) ].
Ltac xinv_auto :=
  let X := fresh "Xa" in let Y := fresh "Ya" in
  xinv_close;
  split; [ first [ assumption | (left; assumption) | (left; reflexivity) | (right; reflexivity)
                 | match goal with Xret : _ = Z_OK \/ _ = BAD |- _ =>
                     destruct Xret as [X|X]; [left; exact X | exfalso; atrim; mlia] end ] |];
  split; [ glia |];
  try match goal with Xol : _ - _ = _ \/ (_ = _ /\ CHECK <= _) |- _ => destruct Xol as [X|[X Y]] end;
  first [ assumption | (left; glia) | (right; split; [glia | mlia]) | (exfalso; mlia) ].

Ltac chain2 P :=
  lazymatch type of P with forall w, ?PINV w -> _ =>
  lazymatch goal with |- _ _ (_ ?w) =>
    let PW := fresh "PW" in
    enough (PW : PINV w); [eapply apost_mono; [| exact (proj2 (P w PW eq_refl))]; try phi_auto | ]
  end end.
Ltac chain1 P :=
  lazymatch type of P with forall w, ?PINV w -> _ =>
  lazymatch goal with |- _ _ (_ ?w) =>
    let PW := fresh "PW" in
    enough (PW : PINV w); [eapply apost_mono; [| exact (P w PW eq_refl)]; try phi_auto | ]
  end end.
Notation EWORLD := (mkW (mkIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (mkIC _ _ _ _ _ _ _ _ _ _ _) (mkIR _ _ _ _ _ _ _ _ _)) (only parsing).
Ltac fin_apply lem a1 a2 H1 :=
  let PW := fresh "PW" in let HB := fresh "HB" in let F := fresh "F" in
  let w := open_constr:(mkW (mkIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (mkIC _ _ _ _ _ _ _ _ _ _ _) (mkIR _ _ _ _ _ _ _ _ _)) in
  eassert (PW : _); [ | eassert (HB : _); [ | pose proof (lem w a1 a2 PW eq_refl H1 HB) as F; wred in F; eapply apost_mono; [| exact F]; try phi_auto ] ].
Ltac fin_apply2 lem a1 a2 H1 :=
  let PW := fresh "PW" in let HB := fresh "HB" in let HB2 := fresh "HB2" in let F := fresh "F" in
  let w := open_constr:(mkW (mkIS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (mkIC _ _ _ _ _ _ _ _ _ _ _) (mkIR _ _ _ _ _ _ _ _ _)) in
  eassert (PW : _); [ | eassert (HB : _); [ | eassert (HB2 : _); [ | pose proof (lem w a1 a2 PW eq_refl H1 HB HB2) as F; wred in F; eapply apost_mono; [| exact F]; try phi_auto ] ] ].
Ltac kinv_close := unfold cinv, cks; cbn [w_s w_c w_r is_mode is_wrap is_flags is_check is_hold is_bits ic_next_out ic_avail_in ic_avail_out
                                             ir_put ir_out ir_left ir_have ir_hold ir_bits].
(* the WCL goal of a post state. Only the HEAD arm writes wbits (0 -> 15 / len), so either
   the post's wbits is not 0 (exfalso), or wbits, wrap and the window are the pre-state's and the pre-state's WCL (kept
   folded by wcl_open) gives wrap <> 0 and the window, and the mode is HEAD / BAD.. or the pre-mode contradicts it *)
Ltac wcl_close := unfold WCL; cbn [w_s is_wrap is_wbits is_mode is_window_blk].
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
Ltac wclx_auto :=
  unfold WCLX; split; [first [assumption | wcl_auto]
                      | cbn [w_s w_r is_mode ir_out ir_left];
                        first [assumption | (let H := fresh in intros H; exfalso; clear - H; mlia) | (intros; glia)]].
Ltac pinv_split :=
  unfold InflateInv.pinv; cbn [w_s];
  split; [assumption|]; split; [apply LRNGq_mk; [srng_close | cinv_close | rinv_close | winv_close | cross_close] | split; [| split; [xinv_close | split; [binv_close | split; [kinv_close | wcl_close]]]]].
Ltac pinv0_split :=
  unfold InflateInv.pinv0; cbn [w_s];
  split; [assumption|]; split; [apply LRNGq_mk; [srng_close | cinv_close | rinv_close | winv_close | cross_close] | split; [| split; [xinv_close | split; [kinv_close | wcl_close]]]].

Lemma wrap64_idem : forall x, wrap64 (wrap64 x) = wrap64 x.
Proof. intros x. apply wrap64_id. apply wrap64_range. Qed.

Lemma wrap64_add_eq : forall a b k, wrap64 a = wrap64 b -> wrap64 (a + k) = wrap64 (b + k).
Proof.
  intros a b k H. rewrite !wrap64_mod in *. rewrite <- (Zplus_mod_idemp_l a), <- (Zplus_mod_idemp_l b). rewrite H. reflexivity.
Qed.

Ltac binv_use :=
  match goal with H : binv _ |- _ => unfold binv in H; cbn [w_s w_r ir_bits ir_hold is_mode] in H; pend_red_in H | _ => idtac end.
Ltac binv_auto :=
  first [ left; glia
        | right; first [exact I | glia | assumption]
        | binv_use; first [ left; glia | right; first [glia | assumption] ]
        | idtac ].
Ltac konly := repeat match goal with H : _ |- _ => clear H end.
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
Ltac kinv_auto :=
  split; [ ck_solve
  | split; [ first [ assumption | (let Hm := fresh in intros Hm; exfalso; clear - Hm; mlia) | (intros; glia) | idtac ]
  | split; [ first [ assumption | (let Hm := fresh in intros Hm; exfalso; clear - Hm; mlia)
                   | (intros; repeat split; first [assumption | reflexivity | glia]) | idtac ]
  | split; [ first [ assumption | ck_solve ]
  | first [ (split; glia) | idtac ] ]]]].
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
Ltac pinv0_auto :=
  pinv0_split;
  [ conj_solve | conj_solve | conj_solve
  | first [assumption | (winv_close; conj_solve)]
  | first [assumption | idtac]
  | try sinv_easy
  | try xinv_auto
  | first [assumption | kinv_auto]
  | first [assumption | wcl_auto] ].
Ltac arun_post := split; [pinv_auto | try phi_auto].
Ltac bsaved_close := unfold binv_saved; pend_red.
Ltac cks_close := unfold cks; cbn [is_mode is_wrap is_flags is_check]; ck_solve.
Ltac lrng_auto :=
  apply LRNGq_mk; [ first [assumption | (srng_close; conj_solve)] | first [assumption | (cinv_close; conj_solve)]
                  | first [assumption | (match goal with RI : RINV _ _ ?r |- RINV _ _ ?r' => rinv_open RI end; rinv_close; conj_solve) | (rinv_close; conj_solve)]
                  | winv_close; first [assumption | conj_solve] | cross_close; first [assumption | glia | idtac] ].
Ltac leave_post :=
  split; [first [assumption | lrng_auto] |
  split; [first [assumption | sinv_easy]
         | first [ (split; [binv_close; binv_auto | split; [(split; reflexivity) | split; [first [assumption | cks_close] | first [assumption | wclx_auto]]]])
                 | (split; [binv_close; binv_auto | split; [first [assumption | cks_close] | first [assumption | wclx_auto]]]) ] ] ].
Ltac leave_post5 :=
  split; [first [assumption | lrng_auto] |
  split; [first [assumption | sinv_easy]
  | split; [binv_close; binv_auto
  | split; [first [assumption | cks_close]
  | split; [try xinv_auto | split; [kinv_close; kinv_auto | first [assumption | wcl_auto]]]]]] ].
Ltac chain_tail P :=
  eapply apost_mono; [| apply P; [| first [reflexivity | (left; reflexivity) | (right; reflexivity)]]; pinv_auto]; try phi_auto.
Ltac chain_both P :=
  lazymatch goal with |- _ = true /\ _ _ (_ ?wm) =>
    let G := fresh "G" in let A := fresh "A" in
    unshelve epose proof (P wm _ ltac:(first [reflexivity | (left; reflexivity) | (right; reflexivity)])) as [G A];
      [| split; [exact G | eapply apost_mono; [| exact A]; try phi_auto]]; pinv_auto
  end.
Ltac chain_tail2 P :=
  lazymatch goal with |- _ _ (_ ?wm) =>
    let A := fresh "A" in
    eapply apost_mono; [| unshelve epose proof (P wm _ ltac:(first [reflexivity | (left; reflexivity) | (right; reflexivity)])) as [_ A]; [| exact A]; pinv_auto]; try phi_auto
  end.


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
Proof. ltac2:(KReplay.run1z (kr_t_InflateInvKit ()) [] "#%Q?p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000KS11g000fS12g001@S13g001`S14g003JS15O1g0050S16O3S17Q!sX$5PS18Q!s[$5iS19Q15g006GS1:O3S1;O1S1<Q11Q!sL$Q!sG'80S1=O3S1>O1S1?!sG59ZS1@O3S1AO1S1B!sG5;BS1CO3S1DO1S1E!sG5<hS1FO3S1GO1S1H!sG5>QS1IO3S1JO1S1K!sG5@8S1LO3S1MO1S1N!sD2A_S1OO3S1PO1S1QO2S1RO2S1SO2S1TO2S1UO2S1VO2S1WO2S1XO2!t2$1!sl$3Q!vx$CES1YO1Q!vs%Z!tS1YQ!vd%[O1S1\!sB4!v_$]O1S1^!sB4!vZ$_O1S1`!sB4!vU$aO1S1b!sB4!vP$cO1S1d!sB4!vK$eO1S1f!sB4!vF$gO1S1h!s?1!vA$iO1S1jO2S1kO2S1lO2S1mO2S1nO2S1oO2S1pO2S1qO2S1r!vD5DlS1s!vD+t!tL1s!vD&uO1S1v!sB4!vD$wO1S1x!sB4!vD$yO1S1z!sB4!vD${O1S1|!sB4!vD$}O1S1~!sB4IO3S20O1S21!sB4LO3S22O1S23!s?1OO3S24O1S25O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=!vD5FRS2>!vD'2!|c12>!vD%2@O1S2A!sB4=O3S2BO1S2C!sB4@O3S2DO1S2E!sB4CO3S2FO1S2G!sB4FO3S2HO1S2I!sB4!vD$JO1S2K!sB4!vD$LO1S2M!s?1!vD$NO1S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2W!vD5H6S2X!vD+Y!tL1X!vD&ZO1S2[!sB4!vD$\O1S2]!sB4!vD$^O1S2_!sB4!vD$`O1S2a!sB4!vD$bO1S2c!sB4!vD$dO1S2e!sB4!vD$fO1S2g!s?1!vD$hO1S2iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2q!vD5I]S2r!vD+s!tL1r!vD&tO1S2u!sB4!vD$vO1S2w!sB4!vD$xO1S2y!sB4!vD$zO1S2{!sB4!vD$|O1S2}!sB4!vD$~O1S30!sB4LO3S31O1S32!s?1OO3S33O1S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<!vD5KDS3=!vD'3>!tL03=!vD%3?O1S3@!sB4=O3S3AO1S3B!sB4@O3S3CO1S3D!sB4CO3S3EO1S3F!sB4FO3S3GO1S3H!sB4IO3S3IO1S3J!sB4!vD$KO1S3L!s?1!vD$MO1S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3V!vD5LjS3W!vD+X!tL1W!vD&YO1S3Z!sB4!vD$[O1S3\!sB4!vD$]O1S3^!sB4!vD$_O1S3`!sB4!vD$aO1S3b!sB4!vD$cO1S3d!sB4!vD$eO1S3f!s?1!vD$gO1S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3p!vD5NSS3q!vD+r!tL1q!vD&sO1S3t!sB4!vD$uO1S3v!sB4!vD$wO1S3x!sB4!vD$yO1S3z!sB4!vD${O1S3|!sB4!vD$}O1S3~!sB4LO3S40O1S4!s?2OO3S42O1S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;!vD5P9S4<!vD'4=!tL04<!vD%4>O1S4?!sB4=O3S4@O1S4A!sB4@O3S4BO1S4C!sB4CO3S4DO1S4E!sB4FO3S4FO1S4G!sB4IO3S4HO1S4I!sB4!vD$JO1S4K!s?1!vD$LO1S4MO2S4NO2S4OO2S4PO2S4QO2S4RO2S4SO2S4TO2S4U!vD5QaS4V!vD+W!tL1V!vD&XO1S4Y!sB4!vD$ZO1S4[!sB4!vD$\O1S4]!sB4!vD$^O1S4_!sB4!vD$`O1S4a!sB4!vD$bO1S4c!sB4!vD$dO1S4e!s?1!vD$fO1S4gO2S4hO2S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4o!vD5SGS4p!vD+q!tL1p!vD&rO1S4s!sB4!vD$tO1S4u!sB4!vD$vO1S4w!sB4!vD$xO1S4y!sB4!vD$zO1S4{!sB4!vD$|O1S4}!sB4!vD$~O1S50!s?1OO3S51O1S52O2S53O2S54O2S55O2S56O2S57O2S58O2S59O2S5:!vD5TmS5;!vD'5!#O205;!vD%5=O1S5>!sB4=O3S5?O1S5@!sB4@O3S5AO1S5B!sB4CO3S5CO1S5D!sB4FO3S5EO1S5F!sB4IO3S5GO1S5H!sB4LO3S5IO1S5J!s?1!vD$KO1S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5T!vD5VUS5U!vD+V!tL1U!vD&WO1S5X!sB4!vD$YO1S5Z!sB4!vD$[O1S5\!sB4!vD$]O1S5^!sB4!vD$_O1S5`!sB4!vD$aO1S5b!sB4!vD$cO1S5d!s?1!vD$eO1S5fO2S5gO2S5hO2S5iO2S5jO2S5kO2S5lO2S5mO2S5n!vD5X=S5o!vD+p!tL1o!vD&qO1S5r!sB4!vD$sO1S5t!sB4!vD$uO1S5v!sB4!vD$wO1S5x!sB4!vD$yO1S5z!sB4!vD${O1S5|!sB4!vD$}O1S5~!s?1OO3S60O1S61O2S62O2S63O2S64O2S65O2S66O2S67O2S68O2S69!vD5YdS6:!vD'6;!tL06:!vD%6<O1S6=!sB4=O3S6>O1S6?!sB4@O3S6@O1S6A!sB4CO3S6BO1S6C!sB4FO3S6DO1S6E!sB4IO3S6FO1S6G!sB4LO3S6HO1S6I!s?1!vD$JO1S6KO2S6LO2S6MO2S6NO2S6OO2S6PO2S6QO2S6RO2S6S!vD5[KS6T!vD+U!tL1T!vD&VO1S6W!sB4!vD$XO1S6Y!sB4!vD$ZO1S6[!sB4!vD$\O1S6]!sB4!vD$^O1S6_!sB4!vD$`O1S6a!sB4!vD$bO1S6c!s?1!vD$dO1S6eO2S6fO2S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6m!vD5]3S6n!vD+o!tL1n!vD&pO1S6q!sB4!vD$rO1S6s!sB4!vD$tO1S6u!sB4!vD$vO1S6w!sB4!vD$xO1S6y!sB4!vD$zO1S6{!sB4!vD$|O1S6}!s?1!vD$~O1S70O2S71O2S72O2S73O2S74O2S75O2S76O2S77O2S78!vD5^YS79!vD'7:!tL079!vD%7;O1S7<!sB4=O3S7=O1S7>!sB4@O3S7?O1S7@!sB4CO3S7AO1S7B!sB4FO3S7CO1S7D!sB4IO3S7EO1S7F!sB4LO3S7GO1S7H!s?1OO3S7IO1S7JO2S7KO2S7LO2S7MO2S7NO2S7OO2S7PO2S7QO2S7R!vD5`>S7S!vD+T!tL1S!vD&UO1S7V!sB4!vD$WO1S7X!sB4!vD$YO1S7Z!sB4!vD$[O1S7\!sB4!vD$]O1S7^!sB4!vD$_O1S7`!sB4!vD$aO1S7b!s?1!vD$cO1S7dO2S7eO2S7fO2S7gO2S7hO2S7iO2S7jO2S7kO2S7l!vA2acS7m!vA+n!tI1m!vA&oO1S7p!sB4!vA$qO1S7r!sB4!vA$sO1S7t!sB4!vA$uO1S7v!sB4!vA$wO1S7x!sB4!vA$yO1S7z!sB4!vA${O1S7|!s?1!vA$}O1S7~O2S80O2S81O2S82O2S83O2S84O2S85O2S86O2S87O2S88O2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8BO2S8CO2S8DO2S8EO2S8FO2S8GO2S8HO2S8IO2Q10Q17Q1Xg00cI!wM$!tC$J!s?$<Q1WQ1;g00ccS8KQ19Q15!s+$9p-0f0g00d?S8Lg00d\S8M!s;$Q!s6$eAS8NQ8Li201pn01120000310000!s'$00S8O!sG$11z!sG$10003001012!s'%i221epB0122S8Pg00e]S8QQ1:f0O6!t5%f9Q8Lf!vd$Ri232H0pB2123i241H!sa$4Q1<e!uD$?Q1VQ1>Q!u?6Q8LQ!u5,Q!tg$!u'/!t`'00S8S!sB'!t~4!ty'TQ8QQ1=!tt&Q8R!tb%!t]'?!t]%BQ1UQ1A!t],8P!s^$@!s^;B!s^%EQ1TQ1D!s^-!t>%C!s^;E!s^%HQ1SQ1G!t>4F!s^;H!s^%KQ1RQ1J!vUG!s16O!s4$!vk<U!sB>V!sB<!wHDW!uP$I!uP;K!uP%NQ1QQ1M!vh4L!s^;NeQ1P!v_4O!sU;QeO4!s$1!tE$rQ8I!s/$ZQ1qQ!|y&\Q1pQ1[!t''Y!w+;M!s9HN!w<5!}-/X!w<>Y!wwAZ!sB>[!sa?!wzBQ!~7/!vh4\!ww%^Q1oQ1]!vC<X!y/D\!}QA^!t6%`Q1nQ1_!t6<Z!t6D]!~%A`!t6%bQ1mQ1a!t6,!tn&!~%<b!s^%dQ1lQ1c!tn<U!tnD^!~YAd!t6%fQ1kQ1e!tn4!|g<f!s^%hQ1jQ1g!s^4!|g<heQ1i!sU-^!|gAj!|g82=Q8H!tN$tQ2<!|g'vQ2;Q1u!t''s!}l'!z&<v!u:%xQ2:Q1w!s^,1!#5MCZ!|IA_!|&`!zr<x!t~%zQ29Q1y!u^4!zB<z!s^%|Q28Q1{!u^OX!u^A`!sB>a!zXDb!{hA|!u+%~Q27Q1}!ud4!{8<~!s^$21Q26Q20!ud<Y!tnDc!{h@21!t6%3Q25Q22!tn-b!{h@23eQ24!uE4!{h;25!{h9WQ8G!s/$?Q2V!{h&2AQ2UQ2@!t'&2>!uj3`!ujDd!|@@2A!uj%CQ2TQ2B!t6,!#6lA2C!s^%EQ2SQ2D!s^-d!zx@2!#@_$2GQ2RQ2F!t>4!yR;2G!s^%IQ2QQ2H!v-<!{M'`!{MAe!vUDf!zQ@2I!t]%KQ2PQ2J!u=4!yy<!#@L$2MQ2OQ2L!s^4!yy<MeQ2N!sU-f!yyAO!yy9qQ8F!s/$YQ2p!yy'[Q2oQ2Z!t''X!#6cB2[!u:%]Q2nQ2\!s^-!#Gb@2]!s^%_Q2mQ2^!t>4!yI<_!s^%aQ2lQ2`!t>4!yI<a!s^%cQ2kQ2b!t>4!xJ<c!s^%eQ2jQ2d!s^,!#6[<S!z%>g!z%Dh!yIAe!t]%gQ2iQ2f!uu4!yI<geQ2h!ul4!yI<i!yI83<Q8E!tN$sQ3;!yI'uQ3:Q2t!t''r!v9;S!}<Ai!v9Dj!zHAu!v9%wQ39Q2v!t],!#4kBw!s^%yQ38Q2x!u=D!xX-a!#>F>!#>b_!{e<y!t{%{Q37Q2z!u[4!{e<{!s^%}Q36Q2|!s^-!#Dn@2}!s^$30Q35Q2~!t>4!zf;30!s^%2Q34Q31!s^4!zf;32eQ33!tm4!zf;34!zf9VQ8D!s/$>Q3U!zf&3@Q3TQ3?!t'&3=!#51B3@!u:%BQ3SQ3A!s^,!y/2V!zwDk!z?@3!#Ue$3DQ3RQ3C!tn4!xz;3D!s^%FQ3QQ3E!tn<!#C~5a!z^?S8l!zz`!zB;3F!t~%HQ3PQ3G!u^4!zB;3!#We$3JQ3OQ3I!s^-!#CH@3J!s^%LQ3NQ3K!v><[!uKG!zo<LeQ3M!uB4!zo<N!zo9pQ8C!s/$XQ3o!zo'ZQ3nQ3Y!t''WQ!#CEA3Z!ug%\Q3mQ3[!s^-!#5X@3!#TC$3^Q3lQ3]!t>4!z?<!#Sk$3`Q3kQ3_!t>4!xw<!#S;$3bQ3jQ3a!s^,!zw:l!zl?!x'G!yp<!#T4$3dQ3iQ3c!u74!yp<!#S\$3fQ3hQ3e!s^4!yC<feQ3g!uf<_!uBG!yp<h!yp84;Q8B!t{$rQ4:!yp'tQ49Q3s!tX'q!#5aCt!ug%vQ48Q3u!s^-!#Cl@3!#T1$3xQ47Q3w!t>4!yp<!#Ri$3zQ46Q3y!t>4!yp<!#Ri$3|Q45Q3{!t>4!xw<!#QC$3~Q44Q3}!s^,!#6IDLQ!#J^+!#6I5m!zw`!z?<!#Rc$41Q43Q40!v>4!z?;41eQ42!v54!yj;43!yj9UQ8A!s/$=Q4T!yj&4?Q4SQ4!#k[&4<!vZ3l!ugG!z?;4!#k1$4AQ4RQ4@!t3,!#51A4!#R0$4CQ4QQ4B!s^-!#`f@4!#R0$4EQ4PQ4D!t>4!z?;4!#R0$4GQ4OQ4F!s^-!#BF@4!#R0$4IQ4NQ4H!t>4!xw;4!#Q1$4KQ4MQ4J!s^4!xw<KeQ4L!tm4!xw<M!xw9oQ8@!s/$WQ4n!xw'YQ4mQ4X!t''V!#3cB4Y!u:%[Q4lQ4Z!s^,!yW2m!#BFCn!xzA!#Qa$4]Q4kQ4\!tn4!xz<!#Qa$4_Q4jQ4^!s^-!#]x@4!#Qa$4aQ4iQ4`!t>4!xz<!#Qa$4cQ4hQ4b!s^-!#@~@4!#Qa$4eQ4gQ4d!tv4!xz<eeQ4f!tm4!xz<g!xz85:Q8?!tN$qQ59!xz'sQ58Q4r!t''p!#@QB4s!u:%uQ57Q4t!s^-!~FB!#Oc$4wQ56Q4v!t>4!xJ<!#Oc$4yQ55Q4x!t>4!xJ<!#NF$4{Q54Q4z!s^-!#[q@4!#NF$4}Q53Q4|!t>4!xJ<!#NF$50Q52Q4~!s^4!xJ;50eQ51!tm4!xJ;52!xJ9TQ8>!s/$<Q5S!xJ&5>Q5RQ5=!t'&5;!~FC5>!u:%@Q5QQ5?!s^-!#?'@5!#NF$5BQ5PQ5A!t>4!xJ;5!#Mn$5DQ5OQ5C!t>4!xJ;5!#Mn$5FQ5NQ5E!t>4!xJ;5!#LN$5HQ5MQ5G!s^-!#Zr@5!#LN$5JQ5LQ5I!tv4!xJ<JeQ5K!tm4!xJ<L!xJ9nQ8=!s/$VQ5m!xJ'XQ5lQ5W!t''UQ!#YsA5X!u:%ZQ5kQ5Y!s^-!}nA5!#Ky$5\Q5jQ5[!s^,!#BW9g!s4$!#B0XS8o!yFA!#Lu$5^Q5iQ5]!u:4!yF<!#Lu$5`Q5hQ5_!s^-!#>2@5!#Lu$5bQ5gQ5a!t>4!yF<!#K|$5dQ5fQ5c!s^4!yF<deQ5e!tm4!yF<f!yF869Q8<!tN$pQ68!yF'rQ67Q5q!t''o!~jDr!u:%tQ66Q5s!s^-!~jB!#KO$5vQ65Q5u!t>4!xJ<!#KO$5xQ64Q5w!t>4!xJ<!#KO$5zQ63Q5y!t>4!xJ<!#KO$5|Q62Q5{!s^-!$-O@5!#KO$5~Q61Q5}!tv4!xJ<~eQ60!tm4!xJ;61!xJ9SQ8;!s/$;Q6R!xJ&6=Q6QQ6<!t'&6:!xJC6=!u:$6?Q6PQ6>!s^-!#B~@6!#IZ$6AQ6OQ6@!t>4!xJ;6!#IZ$6CQ6NQ6B!s^-!#B~@6!#IZ$6EQ6MQ6D!t>4!xJ;6!#IZ$6GQ6LQ6F!s^-!#B~@6!#IZ$6IQ6KQ6H!tv4!xJ;6IeQ6J!tm4!xJ<K!xJ9mQ8:!s/$UQ6l!xJ'WQ6kQ6V!t''T!#B~B6W!u:%YQ6jQ6X!s^-!#86@6!#IZ$6[Q6iQ6Z!t>4!xJ<!#I&$6]Q6hQ6\!t>4!xJ<!#I&$6_Q6gQ6^!s^-!#B~@6!#I&$6aQ6fQ6`!t>4!xJ<!#I&$6cQ6eQ6b!s^4!xJ<ceQ6d!tm4!xJ<e!xJ878Q89!tN$oQ77!xJ'qQ76Q6p!t''n!}nDq!u:%sQ75Q6r!s^-!#7:@6!#I&$6uQ74Q6t!t>4!xJ<!#I&$6wQ73Q6v!t>4!xJ<!#I&$6yQ72Q6x!t>4!xJ<!#I&$6{Q71Q6z!s^-!#B~@6!#I&$6}Q70Q6|!tv4!xJ<}eQ6~!tm4!xJ;70!xJ9RQ88!s/$:Q7Q!xJ&7<Q7PQ7;!t'&79!#B~B7!$Fx$7>Q7OQ7=!s^-!}nA7!#I&$7@Q7NQ7?!s^-!#B&@7!#I&$7BQ7MQ7A!t>4!xJ;7!#I&$7DQ7LQ7C!s^-!#B&@7!#I&$7FQ7KQ7E!t>4!xJ;7!#I&$7HQ7JQ7G!s^4!xJ;7HeQ7I!tm4!xJ<J!xJ9lQ87!s/$TQ7k!xJ'VQ7jQ7U!t''S!}nC7V!u:%XQ7iQ7W!s^-!#s~@7!#I&$7ZQ7hQ7Y!t>4!xJ<!#I&$7\Q7gQ7[!s^,!#d[<i!#sWw7!#I#$7^Q7fQ7]!u74!yC<!#I#$7`Q7eQ7_!s^-!#=W@7!#I#$7bQ7dQ7a!uoG!#~s5Y!v&?!#gp=p!vb`!{/<beQ7c!vY4!{/<d!{/9nQ86!z~'pQ85Q7o!sz'm!#?:B7p!vu%rQ84Q7q!s^-!#4JA!#Jb$7tQ83Q7s!t>4!z~<!#Jb$7vQ82Q7u!t>4!z,<!#Jb$7xQ81Q7w!s^,!xm:i!x>?!#te^7!#K[$7zQ80Q7y!u74!z~<!#K[$7|Q7~Q7{!s^4!y:<|eQ7}!ufDp!ufc!z3<~!z34!s$K!%M1$fXS8qQ15O1Q11Q8qQ!%I_$!s1%s!s1+!%C9$!s1%X!s1,r!s1+!%9X$!s1%W!s1,q!s1+!%/w$!s1%V!s1,p!s1+!$~>$!s1%U!s1,o!s1+!$t]$!s1%T!s1,n!s1+!$j|$!s1%SO!s-%mO1O2!s$Ieo").
Qed.

Lemma sinv_to_LEN : forall s, sinv s -> codes_live (is_mode s) = true -> sinv (iset_mode s LEN).
Proof.
  intros s SI L. destruct SI as (W1 & W2 & AL & T & _ & _ & _ & _ & _ & _ & _ & TR & _). specialize (T L). specialize (TR L). destruct s.
  unfold sinv, tables_ok, tables_rep in *. cbn -[Z.shiftl tables_okf ctab_ok rep_ok ctab_rep cat arr_get arr_len] in *. split; [exact W1|]. split; [exact W2|]. split; [exact AL|].
  split; [intros _; exact T|].
  repeat match goal with |- _ /\ _ => split end; intros; try (exfalso; mlia); try exact TR; try (destruct TR; assumption); mlia.
Qed.

