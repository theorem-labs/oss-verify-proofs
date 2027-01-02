(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                copy of               md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A) phase (b), batch 3: HEAD (spec/zmodel's iv_16 branch, off at every Z/
   variant), the distance / match arms (match_copy), the code-length loops. *)

From Stdlib Require Import ZArith List Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM Core.M0J.TrCk
  Core.M0J.TrLoop Core.M0J.TrArms0 Core.M0J.TrArms1 Core.M0J.TrArmsB.
Open Scope Z_scope.
Local Opaque ubsan_halts.Z.InflateState.icrc32_upd ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_upd
  ubsan_halts.Z.ZChecksum.crc32_model ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc32_model
  ubsan_halts.Z.ZChecksum.adler32_model ubsan_halts.ZlibSpec.zmodel.ZChecksum.adler32_model.

Local Notation idu := (fun x : unit => x).
Local Notation idz := (fun x : Z => x).
Local Notation idb := (fun x : bool => x).

(* one more lockstep case: spec/zmodel's HEAD has an iv_16 branch the Z/ text has not; at trIV it is off *)
Ltac amr ::=
  lazymatch goal with
  | |- AMR _ _ (if ubsan_halts.ZlibSpec.zmodel.InflateState.iv_16 (trIV _) then _ else _) => rewrite tr_iv_16; cbv iota;
    amr
  | |- AMR _ (ubsan_halts.Z.InflateState.abind _ _) (ubsan_halts.ZlibSpec.zmodel.InflateState.abind _ _) =>
      refine (AMR_bind tr _ _ _ _ _ _ _); [ amr | let a := fresh "a" in intro a; trv; cbv beta; amr ]
  | |- AMR _ (ubsan_halts.Z.InflateState.aret _) (ubsan_halts.ZlibSpec.zmodel.InflateState.aret _) => apply AMR_ret; lf
  | |- AMR _ (if _ then _ else _) (if _ then _ else _) => apply AMR_if; [ lf | amr | amr ]
  | |- AMR _ ubsan_halts.Z.InflateState.aleave ubsan_halts.ZlibSpec.zmodel.InflateState.aleave => apply AMR_leave
  | |- AMR _ (ubsan_halts.Z.InflateState.areturn _) (ubsan_halts.ZlibSpec.zmodel.InflateState.areturn _) => apply
    AMR_return; lf
  | |- AMR _ ubsan_halts.Z.InflateState.aget ubsan_halts.ZlibSpec.zmodel.InflateState.aget => exact AMR_get
  | |- AMR _ (ubsan_halts.Z.InflateState.gs _) (ubsan_halts.ZlibSpec.zmodel.InflateState.gs _) => apply AMR_gs; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.gc _) (ubsan_halts.ZlibSpec.zmodel.InflateState.gc _) => apply AMR_gc; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.gr _) (ubsan_halts.ZlibSpec.zmodel.InflateState.gr _) => apply AMR_gr; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.us _) (ubsan_halts.ZlibSpec.zmodel.InflateState.us _) => apply AMR_us; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.uc _) (ubsan_halts.ZlibSpec.zmodel.InflateState.uc _) => apply AMR_uc; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.ur _) (ubsan_halts.ZlibSpec.zmodel.InflateState.ur _) => apply AMR_ur; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.amodify _) (ubsan_halts.ZlibSpec.zmodel.InflateState.amodify _) => apply
    AMR_modify; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.agets _) (ubsan_halts.ZlibSpec.zmodel.InflateState.agets _) => apply AMR_gets;
    lf
  | |- AMR _ (match ?x with _ => _ end) _ =>
      destruct x; cbv beta iota zeta delta [option_map fst snd trFP]; amr
  | |- AMR _ ?m ?m' =>
      first [ solve [ amr_known ]
            | let h := head_of m in let h' := head_of m' in unfold h, h'; cbv beta zeta; amr ]
  end.

Lemma tr_arm_HEAD : forall iv, AMR idu (ubsan_halts.Z.InflateArms.arm_HEAD iv)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_HEAD (trIV iv)).
Proof. intros iv. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_HEAD _) _) => apply tr_arm_HEAD : amrdb.

(** match_copy, unpacked: the copy loop of the two models agrees, its from-pointer translated *)
Lemma tr_from_succ : forall f, trFP (ubsan_halts.Z.InflateFast.from_succ f) =
  ubsan_halts.ZlibSpec.zmodel.InflateFast.from_succ (trFP f).
Proof. intros [i|i]; reflexivity. Qed.

Definition trMC (st : ubsan_halts.Z.ZIface.arr * Z * ubsan_halts.Z.InflateFast.fromptr * Z) :
  ubsan_halts.ZlibSpec.zmodel.ZIface.arr * Z * ubsan_halts.ZlibSpec.zmodel.InflateFast.fromptr * Z :=
  let '(ob, put, from, copy) := st in (ob, put, trFP from, copy).

Lemma tr_match_copy0 : forall win st, ubsan_halts.ZlibSpec.zmodel.InflateArms.match_copy win (trMC st) = trMC
  (ubsan_halts.Z.InflateArms.match_copy win st).
Proof.
  intros win [[[ob put] from] copy]. unfold ubsan_halts.Z.InflateArms.match_copy,
    ubsan_halts.ZlibSpec.zmodel.InflateArms.match_copy.
  change (snd (trMC (ob, put, from, copy))) with copy. change (snd (ob, put, from, copy)) with copy.
  symmetry. apply (tr_loopZ trMC).
  intros [[[ob1 put1] from1] copy1]. destruct from1 as [i|i]; split; reflexivity.
Qed.

Lemma tr_match_copy : forall win ob put from copy,
  ubsan_halts.ZlibSpec.zmodel.InflateArms.match_copy win (ob, put, trFP from, copy) = trMC
    (ubsan_halts.Z.InflateArms.match_copy win (ob, put, from, copy)).
Proof. intros win ob put from copy. exact (tr_match_copy0 win (ob, put, from, copy)). Qed.

Lemma tr_arm_MATCH : forall iv, AMR idu (ubsan_halts.Z.InflateArms.arm_MATCH iv)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_MATCH (trIV iv)).
Proof.
  intros iv. unfold ubsan_halts.Z.InflateArms.arm_MATCH, ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_MATCH.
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
  { apply AMR_raw. intros [s1 c1 r1]. cbn [ubsan_halts.Z.InflateState.w_s ubsan_halts.Z.InflateState.w_c
    ubsan_halts.Z.InflateState.w_r trW ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_c ubsan_halts.ZlibSpec.zmodel.InflateState.w_r].
    rewrite tr_ic_outbuf, tr_ir_put, tr_is_window, tr_match_copy.
    destruct (ubsan_halts.Z.InflateArms.match_copy _ _) as [[[ob' put'] from'] copy']. cbn [trMC]. reflexivity. }
  intros []; trv; cbv beta. amr.
Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_MATCH _) _) => apply tr_arm_MATCH : amrdb.

Lemma tr_arm_DISTEXT : forall iv, AMR idu (ubsan_halts.Z.InflateArms.arm_DISTEXT iv)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_DISTEXT (trIV iv)).
Proof. intros iv. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_DISTEXT _) _) => apply tr_arm_DISTEXT : amrdb.

Lemma tr_arm_DIST : forall iv, AMR idu (ubsan_halts.Z.InflateArms.arm_DIST iv)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_DIST (trIV iv)).
Proof. intros iv. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_DIST _) _) => apply tr_arm_DIST : amrdb.

Lemma tr_arm_LENEXT : forall iv, AMR idu (ubsan_halts.Z.InflateArms.arm_LENEXT iv)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_LENEXT (trIV iv)).
Proof. intros iv. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_LENEXT _) _) => apply tr_arm_LENEXT : amrdb.

Lemma tr_lens_repeat : forall copy len, AMR idu (ubsan_halts.Z.InflateArms.lens_repeat copy len)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.lens_repeat copy len).
Proof.
  intros copy len. apply AMR_us. intros s. cbv beta.
  lazymatch goal with |- context [ubsan_halts.Z.ZIface.loopZ ?n ?st ?a] => lazymatch goal with |- context
    [ubsan_halts.ZlibSpec.zmodel.ZIface.loopZ ?n' ?st' ?a'] =>
    assert (E : ubsan_halts.ZlibSpec.zmodel.ZIface.loopZ n' st' a' = ubsan_halts.Z.ZIface.loopZ n st a)
      by (symmetry; apply (tr_loopZ (fun x : ubsan_halts.Z.ZIface.arr * Z * Z => x)); intros [[l h] c']; cbv beta;
          destruct (negb (c' =? 0)); split; reflexivity) end end.
  rewrite E. destruct (ubsan_halts.Z.ZIface.loopZ _ _ _) as [[lens have] c]. autorewrite with tr. reflexivity.
Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.lens_repeat _ _) _) => apply tr_lens_repeat : amrdb.

Lemma tr_codelens_body : AMR idb ubsan_halts.Z.InflateArms.codelens_body
  ubsan_halts.ZlibSpec.zmodel.InflateArms.codelens_body.
Proof. amr. Qed.
#[global] Hint Extern 1 (AMR _ ubsan_halts.Z.InflateArms.codelens_body _) => exact tr_codelens_body : amrdb.

Lemma tr_codelens_while : forall k, AMR idu (ubsan_halts.Z.InflateArms.codelens_while k)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.codelens_while k).
Proof. induction k as [|k IH]; cbn [ubsan_halts.Z.InflateArms.codelens_while
  ubsan_halts.ZlibSpec.zmodel.InflateArms.codelens_while]; [amr|]. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.codelens_while _) _) => apply tr_codelens_while : amrdb.

Lemma tr_lenlens_while1 : forall k, AMR idu (ubsan_halts.Z.InflateArms.lenlens_while1 k)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.lenlens_while1 k).
Proof. induction k as [|k IH]; cbn [ubsan_halts.Z.InflateArms.lenlens_while1
  ubsan_halts.ZlibSpec.zmodel.InflateArms.lenlens_while1]; [amr|]. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.lenlens_while1 _) _) => apply tr_lenlens_while1 : amrdb.

Lemma tr_lenlens_while2 : forall k, AMR idu (ubsan_halts.Z.InflateArms.lenlens_while2 k)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.lenlens_while2 k).
Proof. induction k as [|k IH]; cbn [ubsan_halts.Z.InflateArms.lenlens_while2
  ubsan_halts.ZlibSpec.zmodel.InflateArms.lenlens_while2]; [amr|]. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.lenlens_while2 _) _) => apply tr_lenlens_while2 : amrdb.
