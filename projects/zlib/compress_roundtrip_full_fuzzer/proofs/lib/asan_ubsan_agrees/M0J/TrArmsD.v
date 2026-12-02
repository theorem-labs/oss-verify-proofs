(* unit-d           , M0 inflate / route (A) phase (b), batch 4: the arms that call inflate_fast (LEN) and
   inflate_table (TABLE, LENLENS, CODELENS). *)

From Stdlib Require Import ZArith List Bool FunctionalExtensionality.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrCk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLoop
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms1
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArmsB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArmsC
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrFastF OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrTrees.
Open Scope Z_scope.
Local Opaque ZS.icrc32_upd SS.icrc32_upd ZC.crc32_model SC.crc32_model ZC.adler32_model SC.adler32_model.

Local Notation idu := (fun x : unit => x).

(** inflate_table at the three code types, as function equalities (spec -> Z/) *)
Lemma f_table_LENS : ST.inflate_table SS.LENS = ZT.inflate_table ZS.LENS.
Proof. do 7 (apply functional_extensionality; intro). exact (t_inflate_table ZS.LENS _ _ _ _ _ _ _). Qed.
Lemma f_table_DISTS : ST.inflate_table SS.DISTS = ZT.inflate_table ZS.DISTS.
Proof. do 7 (apply functional_extensionality; intro). exact (t_inflate_table ZS.DISTS _ _ _ _ _ _ _). Qed.
Lemma f_table_CODES : ST.inflate_table SS.CODES = ZT.inflate_table ZS.CODES.
Proof. do 7 (apply functional_extensionality; intro). exact (t_inflate_table ZS.CODES _ _ _ _ _ _ _). Qed.
Lemma h_order_a : SS.order_a = ZS.order_a. Proof. reflexivity. Qed.
#[global] Hint Rewrite f_table_LENS f_table_DISTS f_table_CODES h_order_a : trinf.

(** inflate_fast inside LEN's amodify *)
Lemma tr_fast_modify :
  AMR idu (ZS.amodify (fun w => ZS.LOAD (ZF.inflate_fast (ZS.RESTORE w))))
          (SS.amodify (fun w => SS.LOAD (SF.inflate_fast (SS.RESTORE w)))).
Proof. apply AMR_modify. intros w. rewrite tr_LOAD, <- s_inflate_fast, tr_RESTORE. reflexivity. Qed.
#[global] Hint Extern 1 (AMR _ (ZS.amodify (fun w => ZS.LOAD (ZF.inflate_fast (ZS.RESTORE w)))) _) =>
  exact tr_fast_modify : amrdb.

(* the lockstep tactic once more: known lemmas before the amodify case; a match's scrutinee normalized first *)
Ltac amr ::=
  lazymatch goal with
  | |- AMR _ _ (if SS.iv_16 (trIV _) then _ else _) => rewrite tr_iv_16; cbv iota; amr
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
  | |- AMR _ (ZS.amodify _) (SS.amodify _) => first [ solve [ amr_known ] | apply AMR_modify; lf ]
  | |- AMR _ (ZS.agets _) (SS.agets _) => apply AMR_gets; lf
  | |- AMR _ (match ?x with _ => _ end) _ =>
      autorewrite with tr trinf; destruct x; cbv beta iota zeta delta [option_map fst snd trFP]; amr
  | |- AMR _ ?m ?m' =>
      first [ solve [ amr_known ]
            | let h := head_of m in let h' := head_of m' in unfold h, h'; cbv beta zeta; amr ]
  end.

Lemma tr_arm_LEN : forall iv, AMR idu (ZA.arm_LEN iv) (SA.arm_LEN (trIV iv)).
Proof. intros iv. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_LEN _) _) => apply tr_arm_LEN : amrdb.

Lemma tr_arm_LEN_ : forall iv, AMR idu (ZA.arm_LEN_ iv) (SA.arm_LEN_ (trIV iv)).
Proof. intros iv. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_LEN_ _) _) => apply tr_arm_LEN_ : amrdb.

Lemma tr_arm_CODELENS : forall iv flush, AMR idu (ZA.arm_CODELENS iv flush) (SA.arm_CODELENS (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_CODELENS _ _) _) => apply tr_arm_CODELENS : amrdb.

Lemma tr_arm_LENLENS : forall iv flush, AMR idu (ZA.arm_LENLENS iv flush) (SA.arm_LENLENS (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_LENLENS _ _) _) => apply tr_arm_LENLENS : amrdb.

Lemma tr_arm_TABLE : forall iv flush, AMR idu (ZA.arm_TABLE iv flush) (SA.arm_TABLE (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_TABLE _ _) _) => apply tr_arm_TABLE : amrdb.
