(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d           , M0 inflate / route (A) phase (b), batch 4: the arms that call inflate_fast (LEN) and
   inflate_table (TABLE, LENLENS, CODELENS). *)

From Stdlib Require Import ZArith List Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM Core.M0J.TrCk
  Core.M0J.TrLoop Core.M0J.TrArms0 Core.M0J.TrArms1 Core.M0J.TrArmsB Core.M0J.TrArmsC Core.M0J.TrFastF
  Core.M0J.TrTrees.
Open Scope Z_scope.
Local Opaque ubsan_halts.Z.InflateState.icrc32_upd ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_upd
  ubsan_halts.Z.ZChecksum.crc32_model ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc32_model
  ubsan_halts.Z.ZChecksum.adler32_model ubsan_halts.ZlibSpec.zmodel.ZChecksum.adler32_model.

Local Notation idu := (fun x : unit => x).

(** inflate_table at the three code types, as function equalities (spec -> Z/) *)
Lemma f_table_LENS : ubsan_halts.ZlibSpec.zmodel.Inftrees.inflate_table ubsan_halts.ZlibSpec.zmodel.InflateState.LENS =
  ubsan_halts.Z.Inftrees.inflate_table ubsan_halts.Z.InflateState.LENS.
Proof. do 7 (apply functional_extensionality; intro). exact (t_inflate_table ubsan_halts.Z.InflateState.LENS _ _ _ _ _ _
  _). Qed.
Lemma f_table_DISTS : ubsan_halts.ZlibSpec.zmodel.Inftrees.inflate_table ubsan_halts.ZlibSpec.zmodel.InflateState.DISTS
  = ubsan_halts.Z.Inftrees.inflate_table ubsan_halts.Z.InflateState.DISTS.
Proof. do 7 (apply functional_extensionality; intro). exact (t_inflate_table ubsan_halts.Z.InflateState.DISTS _ _ _ _ _
  _ _). Qed.
Lemma f_table_CODES : ubsan_halts.ZlibSpec.zmodel.Inftrees.inflate_table ubsan_halts.ZlibSpec.zmodel.InflateState.CODES
  = ubsan_halts.Z.Inftrees.inflate_table ubsan_halts.Z.InflateState.CODES.
Proof. do 7 (apply functional_extensionality; intro). exact (t_inflate_table ubsan_halts.Z.InflateState.CODES _ _ _ _ _
  _ _). Qed.
Lemma h_order_a : ubsan_halts.ZlibSpec.zmodel.InflateState.order_a = ubsan_halts.Z.InflateState.order_a. Proof.
  reflexivity. Qed.
#[global] Hint Rewrite f_table_LENS f_table_DISTS f_table_CODES h_order_a : trinf.

(** inflate_fast inside LEN's amodify *)
Lemma tr_fast_modify :
  AMR idu (ubsan_halts.Z.InflateState.amodify (fun w => ubsan_halts.Z.InflateState.LOAD
    (ubsan_halts.Z.InflateFast.inflate_fast (ubsan_halts.Z.InflateState.RESTORE w))))
          (ubsan_halts.ZlibSpec.zmodel.InflateState.amodify (fun w => ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD
            (ubsan_halts.ZlibSpec.zmodel.InflateFast.inflate_fast (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE
            w)))).
Proof. apply AMR_modify. intros w. rewrite tr_LOAD, <- s_inflate_fast, tr_RESTORE. reflexivity. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateState.amodify (fun w => ubsan_halts.Z.InflateState.LOAD
  (ubsan_halts.Z.InflateFast.inflate_fast (ubsan_halts.Z.InflateState.RESTORE w)))) _) =>
  exact tr_fast_modify : amrdb.

(* the lockstep tactic once more: known lemmas before the amodify case; a match's scrutinee normalized first *)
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
  | |- AMR _ (ubsan_halts.Z.InflateState.amodify _) (ubsan_halts.ZlibSpec.zmodel.InflateState.amodify _) => first [
    solve [ amr_known ] | apply AMR_modify; lf ]
  | |- AMR _ (ubsan_halts.Z.InflateState.agets _) (ubsan_halts.ZlibSpec.zmodel.InflateState.agets _) => apply AMR_gets;
    lf
  | |- AMR _ (match ?x with _ => _ end) _ =>
      autorewrite with tr trinf; destruct x; cbv beta iota zeta delta [option_map fst snd trFP]; amr
  | |- AMR _ ?m ?m' =>
      first [ solve [ amr_known ]
            | let h := head_of m in let h' := head_of m' in unfold h, h'; cbv beta zeta; amr ]
  end.

Lemma tr_arm_LEN : forall iv, AMR idu (ubsan_halts.Z.InflateArms.arm_LEN iv)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_LEN (trIV iv)).
Proof. intros iv. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_LEN _) _) => apply tr_arm_LEN : amrdb.

Lemma tr_arm_LEN_ : forall iv, AMR idu (ubsan_halts.Z.InflateArms.arm_LEN_ iv)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_LEN_ (trIV iv)).
Proof. intros iv. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_LEN_ _) _) => apply tr_arm_LEN_ : amrdb.

Lemma tr_arm_CODELENS : forall iv flush, AMR idu (ubsan_halts.Z.InflateArms.arm_CODELENS iv flush)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_CODELENS (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_CODELENS _ _) _) => apply tr_arm_CODELENS : amrdb.

Lemma tr_arm_LENLENS : forall iv flush, AMR idu (ubsan_halts.Z.InflateArms.arm_LENLENS iv flush)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_LENLENS (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_LENLENS _ _) _) => apply tr_arm_LENLENS : amrdb.

Lemma tr_arm_TABLE : forall iv flush, AMR idu (ubsan_halts.Z.InflateArms.arm_TABLE iv flush)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_TABLE (trIV iv) flush).
Proof. intros iv flush. amr. Qed.
#[global] Hint Extern 1 (AMR _ (ubsan_halts.Z.InflateArms.arm_TABLE _ _) _) => apply tr_arm_TABLE : amrdb.
