(*                copy of               md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A) phase (b), batch 3: HEAD (spec/zmodel's iv_16 branch, off at every Z/
   variant), the distance / match arms (match_copy), the code-length loops. *)

From Stdlib Require Import ZArith List Bool FunctionalExtensionality.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrCk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLoop
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms1
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArmsB.
Open Scope Z_scope.
Local Opaque ZS.icrc32_upd SS.icrc32_upd ZC.crc32_model SC.crc32_model ZC.adler32_model SC.adler32_model.

Local Notation idu := (fun x : unit => x).
Local Notation idz := (fun x : Z => x).
Local Notation idb := (fun x : bool => x).

(* one more lockstep case: spec/zmodel's HEAD has an iv_16 branch the Z/ text has not; at trIV it is off *)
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
  | |- AMR _ (ZS.amodify _) (SS.amodify _) => apply AMR_modify; lf
  | |- AMR _ (ZS.agets _) (SS.agets _) => apply AMR_gets; lf
  | |- AMR _ (match ?x with _ => _ end) _ =>
      destruct x; cbv beta iota zeta delta [option_map fst snd trFP]; amr
  | |- AMR _ ?m ?m' =>
      first [ solve [ amr_known ]
            | let h := head_of m in let h' := head_of m' in unfold h, h'; cbv beta zeta; amr ]
  end.

Lemma tr_arm_HEAD : forall iv, AMR idu (ZA.arm_HEAD iv) (SA.arm_HEAD (trIV iv)).
Proof. intros iv. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_HEAD _) _) => apply tr_arm_HEAD : amrdb.

(** match_copy, unpacked: the copy loop of the two models agrees, its from-pointer translated *)
Lemma tr_from_succ : forall f, trFP (ZF.from_succ f) = SF.from_succ (trFP f).
Proof. intros [i|i]; reflexivity. Qed.

Definition trMC (st : ZI.arr * Z * ZF.fromptr * Z) : SI.arr * Z * SF.fromptr * Z :=
  let '(ob, put, from, copy) := st in (ob, put, trFP from, copy).

Lemma tr_match_copy0 : forall win st, SA.match_copy win (trMC st) = trMC (ZA.match_copy win st).
Proof.
  intros win [[[ob put] from] copy]. unfold ZA.match_copy, SA.match_copy.
  change (snd (trMC (ob, put, from, copy))) with copy. change (snd (ob, put, from, copy)) with copy.
  symmetry. apply (tr_loopZ trMC).
  intros [[[ob1 put1] from1] copy1]. destruct from1 as [i|i]; split; reflexivity.
Qed.

Lemma tr_match_copy : forall win ob put from copy,
  SA.match_copy win (ob, put, trFP from, copy) = trMC (ZA.match_copy win (ob, put, from, copy)).
Proof. intros win ob put from copy. exact (tr_match_copy0 win (ob, put, from, copy)). Qed.

Lemma tr_arm_MATCH : forall iv, AMR idu (ZA.arm_MATCH iv) (SA.arm_MATCH (trIV iv)).
Proof.
  intros iv. unfold ZA.arm_MATCH, SA.arm_MATCH.
  refine (AMR_bind tr _ _ _ _ _ _ _); [amr| intros r; trv; cbv beta].
  apply AMR_if; [lf| amr|].
  refine (AMR_bind tr _ _ _ _ _ _ _); [amr| intros s; trv; cbv beta zeta].
  refine (AMR_bind tr _ _ _ _ _ _ _).
  { apply AMR_if; [lf| |amr]. cbv zeta.
    apply AMR_if; [lf| amr|].
    (* let '(copy, from) := if c then .. else .. : the same test on both sides, then each branch *)
    lazymatch goal with
    | |- AMR _ ?m ?m' =>
        lazymatch m with context [if ?c then _ else _] =>
          lazymatch m' with context [if ?c' then _ else _] =>
            let E := fresh "E" in assert (E : c' = c) by lf; rewrite E; destruct c; cbv beta iota zeta; amr
          end
        end
    end. }
  intros fc; trv; cbv beta.
  destruct fc as [[from copy]|]; cbv beta iota zeta delta [option_map fst snd]; [| amr].
  refine (AMR_bind tr _ _ _ _ _ _ _); [amr| intros []; trv; cbv beta].
  refine (AMR_bind tr _ _ _ _ _ _ _); [amr| intros []; trv; cbv beta].
  refine (AMR_bind tr _ _ _ _ _ _ _).
  { apply AMR_raw. intros [s1 c1 r1]. cbn [ZS.w_s ZS.w_c ZS.w_r trW SS.w_s SS.w_c SS.w_r].
    rewrite tr_ic_outbuf, tr_ir_put, tr_is_window, tr_match_copy.
    destruct (ZA.match_copy _ _) as [[[ob' put'] from'] copy']. cbn [trMC]. reflexivity. }
  intros []; trv; cbv beta. amr.
Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_MATCH _) _) => apply tr_arm_MATCH : amrdb.

Lemma tr_arm_DISTEXT : forall iv, AMR idu (ZA.arm_DISTEXT iv) (SA.arm_DISTEXT (trIV iv)).
Proof. intros iv. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_DISTEXT _) _) => apply tr_arm_DISTEXT : amrdb.

Lemma tr_arm_DIST : forall iv, AMR idu (ZA.arm_DIST iv) (SA.arm_DIST (trIV iv)).
Proof. intros iv. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_DIST _) _) => apply tr_arm_DIST : amrdb.

Lemma tr_arm_LENEXT : forall iv, AMR idu (ZA.arm_LENEXT iv) (SA.arm_LENEXT (trIV iv)).
Proof. intros iv. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.arm_LENEXT _) _) => apply tr_arm_LENEXT : amrdb.

Lemma tr_lens_repeat : forall copy len, AMR idu (ZA.lens_repeat copy len) (SA.lens_repeat copy len).
Proof.
  intros copy len. apply AMR_us. intros s. cbv beta.
  lazymatch goal with |- context [ZI.loopZ ?n ?st ?a] => lazymatch goal with |- context [SI.loopZ ?n' ?st' ?a'] =>
    assert (E : SI.loopZ n' st' a' = ZI.loopZ n st a)
      by (symmetry; apply (tr_loopZ (fun x : ZI.arr * Z * Z => x)); intros [[l h] c']; cbv beta;
          destruct (negb (c' =? 0)); split; reflexivity) end end.
  rewrite E. destruct (ZI.loopZ _ _ _) as [[lens have] c]. autorewrite with tr. reflexivity.
Qed.
#[global] Hint Extern 1 (AMR _ (ZA.lens_repeat _ _) _) => apply tr_lens_repeat : amrdb.

Lemma tr_codelens_body : AMR idb ZA.codelens_body SA.codelens_body.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ZA.codelens_body _) => exact tr_codelens_body : amrdb.

Lemma tr_codelens_while : forall k, AMR idu (ZA.codelens_while k) (SA.codelens_while k).
Proof. induction k as [|k IH]; cbn [ZA.codelens_while SA.codelens_while]; [amr|]. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.codelens_while _) _) => apply tr_codelens_while : amrdb.

Lemma tr_lenlens_while1 : forall k, AMR idu (ZA.lenlens_while1 k) (SA.lenlens_while1 k).
Proof. induction k as [|k IH]; cbn [ZA.lenlens_while1 SA.lenlens_while1]; [amr|]. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.lenlens_while1 _) _) => apply tr_lenlens_while1 : amrdb.

Lemma tr_lenlens_while2 : forall k, AMR idu (ZA.lenlens_while2 k) (SA.lenlens_while2 k).
Proof. induction k as [|k IH]; cbn [ZA.lenlens_while2 SA.lenlens_while2]; [amr|]. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ZA.lenlens_while2 _) _) => apply tr_lenlens_while2 : amrdb.
