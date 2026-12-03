(*                copy of               md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A) phase (b): the inflate arms of the two models commute with the
   translation, arm by arm, by walking the two arm texts in lockstep (tactic [amr]). This file: the variant record, the
   lockstep tactic, and the arms that call neither inflate_fast nor inflate_table nor the adler update. *)

From Stdlib Require Import ZArith List Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrCk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLoop
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.
Module ZF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast.
Module SF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.
Open Scope Z_scope.
Local Opaque ZS.icrc32_upd SS.icrc32_upd ZC.crc32_model SC.crc32_model ZC.adler32_model SC.adler32_model.

(** the variant: spec/zmodel's has iv_16 (off for every Z/ variant) *)
Definition trIV (iv : ZS.ivariant) : SS.ivariant :=
  SS.mkIV (ZS.iv_fast iv) (ZS.iv_flush_exits iv) (ZS.iv_aux iv) (trLay (ZS.iv_lay iv)) false.
Lemma tr_iv_fast : forall iv, SS.iv_fast (trIV iv) = ZS.iv_fast iv. Proof. reflexivity. Qed.
Lemma tr_iv_flush_exits : forall iv, SS.iv_flush_exits (trIV iv) = ZS.iv_flush_exits iv. Proof. reflexivity. Qed.
Lemma tr_iv_aux : forall iv, SS.iv_aux (trIV iv) = ZS.iv_aux iv. Proof. reflexivity. Qed.
Lemma tr_iv_16 : forall iv, SS.iv_16 (trIV iv) = false. Proof. reflexivity. Qed.
Lemma tr_ivar_ref : trIV ZS.ivar_ref = SS.ivar_ref. Proof. reflexivity. Qed.
#[global] Hint Rewrite tr_iv_fast tr_iv_flush_exits tr_iv_aux tr_iv_16 : tr.

Definition trFP (f : ZF.fromptr) : SF.fromptr := match f with ZF.FWin i => SF.FWin i | ZF.FOut i => SF.FOut i end.
#[global] Instance TrC_FP : TrC ZF.fromptr SF.fromptr := trFP.
#[global] Instance TrC_pair {A A' B B'} `{TrC A A'} `{TrC B B'} : TrC (A * B) (A' * B') := fun p => (tr (fst p), tr (snd p)).
#[global] Instance TrC_opt {A A'} `{TrC A A'} : TrC (option A) (option A') := fun o => option_map tr o.

Ltac trv := cbv beta delta [tr TrC_Z TrC_unit TrC_bool TrC_IS TrC_IC TrC_IR TrC_W TrC_CP TrC_FP TrC_pair TrC_opt].
Ltac lf := intros; trv; cbv beta; autorewrite with tr trf; reflexivity.

Ltac head_of t := lazymatch t with ?f _ => head_of f | _ => t end.

(* the arm lemmas proved so far, tried before unfolding *)
Ltac amr_known := fail.

Ltac amr :=
  lazymatch goal with
  | |- AMR _ (ZS.abind _ _) (SS.abind _ _) =>
      refine (AMR_bind tr _ _ _ _ _ _ _); [ amr | let a := fresh "a" in intro a; trv; cbv beta; amr ]
  | |- AMR _ (ZS.aret _) (SS.aret _) => apply AMR_ret; lf
  | |- AMR _ (if _ then _ else _) (if _ then _ else _) => apply AMR_if; [ lf | amr | amr ]
  | |- AMR _ ZS.aleave SS.aleave => apply AMR_leave
  | |- AMR _ (ZS.areturn _) (SS.areturn _) => apply AMR_return; lf
  | |- AMR _ ZS.aget SS.aget => exact AMR_get
  | |- AMR _ (ZS.gs _) (SS.gs _) => apply AMR_gs; lf
  | |- AMR _ (ZS.gc _) (SS.gc _) => apply AMR_gc; lf
  | |- AMR _ (ZS.gr _) (SS.gr _) => apply AMR_gr; lf
  | |- AMR _ (ZS.us _) (SS.us _) => apply AMR_us; lf
  | |- AMR _ (ZS.uc _) (SS.uc _) => apply AMR_uc; lf
  | |- AMR _ (ZS.ur _) (SS.ur _) => apply AMR_ur; lf
  | |- AMR _ (ZS.amodify _) (SS.amodify _) => apply AMR_modify; lf
  | |- AMR _ (ZS.agets _) (SS.agets _) => apply AMR_gets; lf
  | |- AMR _ (match ?x with _ => _ end) _ =>
      destruct x; cbv beta iota zeta delta [option_map fst snd trFP]; amr
  | |- AMR _ ?m ?m' =>
      first [ solve [ amr_known ]
            | let h := head_of m in let h' := head_of m' in unfold h, h'; cbv beta zeta; amr ]
  end.

Local Notation idu := (fun x : unit => x).

Lemma tr_aux : forall iv f f', (forall s, trIS (f s) = f' (trIS s)) -> AMR idu (ZA.aux iv f) (SA.aux (trIV iv) f').
Proof. intros iv f f' E. unfold ZA.aux, SA.aux. apply AMR_if; [lf| apply AMR_us; exact E| apply AMR_ret; reflexivity]. Qed.

Lemma tr_set_back : forall iv v, AMR idu (ZA.set_back iv v) (SA.set_back (trIV iv) v).
Proof. intros iv v. apply tr_aux. lf. Qed.

Lemma tr_add_back : forall iv v, AMR idu (ZA.add_back iv v) (SA.add_back (trIV iv) v).
Proof. intros iv v. apply tr_aux. lf. Qed.

Lemma tr_RESTORE : forall w, trW (ZS.RESTORE w) = SS.RESTORE (trW w).
Proof. intros [s c r]. reflexivity. Qed.
Lemma tr_LOAD : forall w, trW (ZS.LOAD w) = SS.LOAD (trW w).
Proof. intros [s c r]. reflexivity. Qed.
#[global] Hint Rewrite tr_RESTORE tr_LOAD : tr.

Ltac amr_known ::= first [ exact tr_PULLBYTE | apply tr_NEEDBITS | apply tr_NEEDBITS_k | apply tr_BITS | exact tr_HOLD
  | apply tr_DROPBITS | exact tr_INITBITS | exact tr_BYTEBITS | apply tr_set_mode | apply tr_set_msg | apply tr_go_bad
  | apply tr_set_adler_check | apply tr_CRC2 | apply tr_CRC4 | apply tr_crc_input | apply tr_set_back | apply tr_add_back ].

Lemma tr_arm_DONE : AMR idu ZA.arm_DONE SA.arm_DONE.
Proof. amr. Qed.

Lemma tr_arm_BAD : AMR idu ZA.arm_BAD SA.arm_BAD.
Proof. amr. Qed.

Lemma tr_arm_MEM : AMR idu ZA.arm_MEM SA.arm_MEM.
Proof. amr. Qed.

Lemma tr_arm_SYNC : AMR idu ZA.arm_SYNC SA.arm_SYNC.
Proof. amr. Qed.

Lemma tr_arm_LENGTH : AMR idu ZA.arm_LENGTH SA.arm_LENGTH.
Proof. amr. Qed.

Lemma tr_arm_LIT : AMR idu ZA.arm_LIT SA.arm_LIT.
Proof. amr. Qed.

Lemma tr_arm_COPY : AMR idu ZA.arm_COPY SA.arm_COPY.
Proof. amr. Qed.
