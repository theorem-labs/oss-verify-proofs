(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(*                           (round B of the 1.4 top, TrArms route P): rt14 REPLACE; LL_ctx is the 1.4 LENLENS arm
   text (distcode set with lencode), as rt14 spec/zmodel/InflateArms has it.  Edit marked [14]. *)
(** * R2.Z5Split — where the ref machine's trip leaves the slow machine's (pc-inflate,           ; Z1's 5c)

    The two variants differ only in [iv_fast], which arm_LEN reads.  A trip reaches arm_LEN from five modes: LEN,
    LEN_ (arm_LEN_), and CODELENS, LENLENS, TABLE (the inline chain TABLE -> LENLENS -> CODELENS -> LEN_).
    [dispatch_split]: one trip of the two machines from the same state is the same trip, or both reach arm_LEN at one
    state [wm] in mode LEN; for the inline chain, [wm] is the state where the same trip with flush Z_TREES leaves
    (mode LEN_), with its mode set to LEN.

    [HOLEM Y C]: the context [C] never reaches its hole, or reaches it at one state, in mode [Y]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Definition HOLEM (Y : Z) (C : AM unit -> AM unit) : Prop :=
  forall w, (forall k1 k2, C k1 w = C k2 w) \/ exists w', is_mode (w_s w') = Y /\ forall k, C k w = k w'.

Lemma app_eq : forall {A} (m1 m2 : AM A) w, m1 = m2 -> m1 w = m2 w.
Proof. intros A m1 m2 w H. rewrite H. reflexivity. Qed.

Lemma HOLEM_const : forall Y m, HOLEM Y (fun _ => m).
Proof. intros Y m w. left. intros k1 k2. reflexivity. Qed.

Lemma HOLEM_setmode : forall Y, HOLEM Y (fun k => abind (set_mode Y) (fun _ => k)).
Proof.
  intros Y w. right. exists (wset_s w (iset_mode (w_s w) Y)). split; [reflexivity|].
  intros k. rewrite abind_run. reflexivity.
Qed.

Lemma HOLEM_bind : forall {A} Y (m : AM A) (C : A -> AM unit -> AM unit), (forall x, HOLEM Y (C x)) ->
  HOLEM Y (fun k => abind m (fun x => C x k)).
Proof.
  intros A Y m C H w. destruct (m w) as [x w1 | w1 | rc w1] eqn:E.
  - destruct (H x w1) as [L | (w' & M & R)].
    + left. intros k1 k2. rewrite !abind_run, E. apply L.
    + right. exists w'. split; [exact M|]. intros k. rewrite abind_run, E. apply R.
  - left. intros k1 k2. rewrite !abind_run, E. reflexivity.
  - left. intros k1 k2. rewrite !abind_run, E. reflexivity.
Qed.

Lemma HOLEM_comp : forall Y1 Y2 C1 C2, HOLEM Y1 C1 -> HOLEM Y2 C2 -> HOLEM Y2 (fun k => C1 (C2 k)).
Proof.
  intros Y1 Y2 C1 C2 H1 H2 w. destruct (H1 w) as [L | (w' & _ & R)].
  - left. intros k1 k2. apply L.
  - destruct (H2 w') as [L2 | (w2 & M2 & R2)].
    + left. intros k1 k2. rewrite !R. apply L2.
    + right. exists w2. split; [exact M2|]. intros k. rewrite R. apply R2.
Qed.

Ltac hole_step :=
  lazymatch goal with
  | |- HOLEM _ (fun _ => ?m) => apply HOLEM_const
  | |- HOLEM ?Y (fun k => abind (set_mode ?Y) (fun _ => k)) => apply HOLEM_setmode
  | |- HOLEM _ (fun k => abind _ _) => apply HOLEM_bind; intros ?x; cbv beta iota zeta
  | |- HOLEM _ (fun k => match ?t with _ => _ end) => destruct t; cbv beta iota zeta
  end.
Ltac hole := repeat hole_step.

(** ** The three contexts of the inline chain: the arms' text with the last call as the hole *)

Definition CL_ctx (k : AM unit) : AM unit :=
    codelens_while 321%nat ;;
    do s <- gs (fun s => s) ;
    if is_mode s =? BAD then aret tt
    else if arr_get (is_lens s) 256 =? 0 then go_bad MSG_invalid_code_missing_end_of_block
    else
      let '(ret, tbl, next, lenbits, work) :=
        inflate_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s) in
      us (fun s => iset_work (iset_lenbits (iset_next (iset_lencode (iset_codes s tbl) (CDyn 0)) next) lenbits) work) ;;
      ur (fun r => irset_ret r ret) ;;
      if negb (ret =? 0) then go_bad MSG_invalid_literal_lengths_set
      else
        do s <- gs (fun s => s) ;
        let '(ret, tbl, next, distbits, work) :=
          inflate_table DISTS (is_lens s) (is_nlen s) (is_ndist s) (is_codes s) (is_next s) 6 (is_work s) in
        us (fun s => iset_work (iset_distbits (iset_next (iset_distcode (iset_codes s tbl) (CDyn (is_next s))) next) distbits) work) ;;
        ur (fun r => irset_ret r ret) ;;
        if negb (ret =? 0) then go_bad MSG_invalid_distances_set
        else
          set_mode LEN_ ;; k.

Definition LL_ctx (k : AM unit) : AM unit :=
    lenlens_while1 19%nat ;;
    lenlens_while2 19%nat ;;
    do s <- gs (fun s => s) ;
    let '(ret, tbl, next, lenbits, work) :=
      inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s) in
    (* [14] the 1.4 LENLENS arm (spec/zmodel/InflateArms rt14): distcode is set with lencode *)
    us (fun s => iset_work (iset_lenbits (iset_next (iset_lencode (iset_distcode (iset_codes s tbl) (CDyn 0)) (CDyn 0)) next) lenbits) work) ;;
    ur (fun r => irset_ret r ret) ;;
    if negb (ret =? 0) then go_bad MSG_invalid_code_lengths_set
    else
      us (fun s => iset_have s 0) ;;
      set_mode CODELENS ;; k.

Definition TB_ctx (k : AM unit) : AM unit :=
    NEEDBITS 14 ;;
    do v <- BITS 5 ; us (fun s => iset_nlen s (v + 257)) ;; DROPBITS 5 ;;
    do v <- BITS 5 ; us (fun s => iset_ndist s (v + 1)) ;; DROPBITS 5 ;;
    do v <- BITS 4 ; us (fun s => iset_ncode s (v + 4)) ;; DROPBITS 4 ;;
    do s <- gs (fun s => s) ;
    if (286 <? is_nlen s) || (30 <? is_ndist s) then go_bad MSG_too_many_length_or_distance_symbols
    else
      us (fun s => iset_have s 0) ;;
      set_mode LENLENS ;; k.

Check 1001%nat.
Lemma HOLE_CL : HOLEM LEN_ CL_ctx.
Proof. unfold CL_ctx. hole. Qed.
Lemma HOLE_LL : HOLEM CODELENS LL_ctx.
Proof. unfold LL_ctx. hole. Qed.
Lemma HOLE_TB : HOLEM LENLENS TB_ctx.
Proof. unfold TB_ctx. hole. Qed.

Definition KF (iv : ivariant) (fl : Z) : AM unit := if iv_flush_exits iv && (fl =? Z_TREES) then aleave else arm_LEN_ iv.

Check 1002%nat.
Lemma CL_eq : forall iv fl, arm_CODELENS iv fl = CL_ctx (KF iv fl).
Proof. intros. reflexivity. Qed.
Lemma LL_eq : forall iv fl, arm_LENLENS iv fl = LL_ctx (CL_ctx (KF iv fl)).
Proof. intros. reflexivity. Qed.
Lemma TB_eq : forall iv fl, arm_TABLE iv fl = TB_ctx (LL_ctx (CL_ctx (KF iv fl))).
Proof. intros. reflexivity. Qed.

(** ** One trip *)

Definition setLEN (w : iw) : iw := wset_s w (iset_mode (w_s w) LEN).

Check 1003%nat.
Lemma LEN__eq : forall iv w, arm_LEN_ iv w = arm_LEN iv (setLEN w).
Proof. intros iv w. unfold arm_LEN_. rewrite abind_run. reflexivity. Qed.

Lemma KF_NF : forall iv w, iv_flush_exits iv = true -> KF iv Z_NO_FLUSH w = arm_LEN iv (setLEN w).
Proof.
  intros iv w H. unfold KF. rewrite H. change (true && (Z_NO_FLUSH =? Z_TREES)) with false. cbv beta iota.
  apply LEN__eq.
Qed.

Lemma KF_TREES : forall iv w, iv_flush_exits iv = true -> KF iv Z_TREES w = ALeave w.
Proof. intros iv w H. unfold KF. rewrite H. reflexivity. Qed.

(** Where the fast path may start: the trip's own state (LEN), that state in mode LEN (LEN_), or the leave of the same
    trip with flush Z_TREES, in mode LEN (the inline chain). *)
Definition WMID (w wm : iw) : Prop :=
  (is_mode (w_s w) = LEN /\ wm = w)
  \/ (is_mode (w_s w) = LEN_ /\ wm = setLEN w)
  \/ (exists w2, is_mode (w_s w2) = LEN_ /\ dispatch ivar_ref Z_TREES w = ALeave w2 /\ wm = setLEN w2).

Check 1004%nat.
Lemma dispatch_at : forall iv fl w X, is_mode (w_s w) = X ->
  dispatch iv fl w = (if X =? HEAD then arm_HEAD iv else if X =? FLAGS then arm_FLAGS
    else if X =? TIME then arm_TIME else if X =? OS then arm_OS else if X =? EXLEN then arm_EXLEN
    else if X =? EXTRA then arm_EXTRA else if X =? NAME then arm_NAME else if X =? COMMENT then arm_COMMENT
    else if X =? HCRC then arm_HCRC else if X =? DICTID then arm_DICTID iv fl else if X =? DICT then arm_DICT iv fl
    else if X =? TYPE then arm_TYPE iv fl else if X =? TYPEDO then arm_TYPEDO iv fl
    else if X =? STORED then arm_STORED iv fl else if X =? COPY_ then arm_COPY_ else if X =? COPY then arm_COPY
    else if X =? TABLE then arm_TABLE iv fl else if X =? LENLENS then arm_LENLENS iv fl
    else if X =? CODELENS then arm_CODELENS iv fl else if X =? LEN_ then arm_LEN_ iv
    else if X =? LEN then arm_LEN iv else if X =? LENEXT then arm_LENEXT iv else if X =? DIST then arm_DIST iv
    else if X =? DISTEXT then arm_DISTEXT iv else if X =? MATCH then arm_MATCH iv else if X =? LIT then arm_LIT
    else if X =? CHECK then arm_CHECK else if X =? LENGTH then arm_LENGTH else if X =? DONE then arm_DONE
    else if X =? BAD then arm_BAD else if X =? MEM then arm_MEM else arm_SYNC) w.
Proof. intros iv fl w X M. unfold dispatch. rewrite abind_run. cbn [gs]. cbv beta zeta. rewrite M. reflexivity. Qed.

(** The family's dispatch, compared as programs (not applied to the state: the unifier would run them). *)
Ltac disp_fam := intros iv fl w M; rewrite (dispatch_at iv fl w _ M); apply app_eq;
  reflexivity.
Check 1005%nat.
Lemma dispatch_TABLE : forall iv fl w, is_mode (w_s w) = TABLE -> dispatch iv fl w = arm_TABLE iv fl w.
Proof. disp_fam. Qed.
Lemma dispatch_LENLENS : forall iv fl w, is_mode (w_s w) = LENLENS -> dispatch iv fl w = arm_LENLENS iv fl w.
Proof. disp_fam. Qed.
Lemma dispatch_CODELENS : forall iv fl w, is_mode (w_s w) = CODELENS -> dispatch iv fl w = arm_CODELENS iv fl w.
Proof. disp_fam. Qed.
Lemma dispatch_LEN_ : forall iv fl w, is_mode (w_s w) = LEN_ -> dispatch iv fl w = arm_LEN_ iv w.
Proof. disp_fam. Qed.
Lemma dispatch_LEN : forall iv fl w, is_mode (w_s w) = LEN -> dispatch iv fl w = arm_LEN iv w.
Proof. disp_fam. Qed.

Check 1006%nat.
Theorem dispatch_split : forall w,
  dispatch ivar_ref Z_NO_FLUSH w = dispatch ivar_slow Z_NO_FLUSH w
  \/ exists wm, is_mode (w_s wm) = LEN /\ WMID w wm
       /\ dispatch ivar_ref Z_NO_FLUSH w = arm_LEN ivar_ref wm /\ dispatch ivar_slow Z_NO_FLUSH w = arm_LEN ivar_slow wm.
Proof.
  intros w. destruct (Z.eq_dec (is_mode (w_s w)) TABLE) as [ET|NT].
  { rewrite !(dispatch_TABLE _ _ w ET), !TB_eq.
    destruct (HOLEM_comp _ _ _ _ HOLE_TB (HOLEM_comp _ _ _ _ HOLE_LL HOLE_CL) w) as [L | (w2 & M2 & R)];
      cbv beta in *.
    - left. apply L.
    - right. exists (setLEN w2). split; [reflexivity|]. split.
      + right; right. exists w2. split; [exact M2|]. split; [| reflexivity].
        rewrite (dispatch_TABLE _ _ w ET), TB_eq, R. apply KF_TREES. reflexivity.
      + rewrite !R. split; apply KF_NF; reflexivity. }
  idtac "DS-1". destruct (Z.eq_dec (is_mode (w_s w)) LENLENS) as [EL|NL].
  { rewrite !(dispatch_LENLENS _ _ w EL), !LL_eq.
    destruct (HOLEM_comp _ _ _ _ HOLE_LL HOLE_CL w) as [L | (w2 & M2 & R)]; cbv beta in *.
    - left. apply L.
    - right. exists (setLEN w2). split; [reflexivity|]. split.
      + right; right. exists w2. split; [exact M2|]. split; [| reflexivity].
        rewrite (dispatch_LENLENS _ _ w EL), LL_eq, R. apply KF_TREES. reflexivity.
      + rewrite !R. split; apply KF_NF; reflexivity. }
  idtac "DS-2". destruct (Z.eq_dec (is_mode (w_s w)) CODELENS) as [EC|NC].
  { rewrite !(dispatch_CODELENS _ _ w EC), !CL_eq.
    destruct (HOLE_CL w) as [L | (w2 & M2 & R)]; cbv beta in *.
    - left. apply L.
    - right. exists (setLEN w2). split; [reflexivity|]. split.
      + right; right. exists w2. split; [exact M2|]. split; [| reflexivity].
        rewrite (dispatch_CODELENS _ _ w EC), CL_eq, R. apply KF_TREES. reflexivity.
      + rewrite !R. split; apply KF_NF; reflexivity. }
  idtac "DS-3". destruct (Z.eq_dec (is_mode (w_s w)) LEN_) as [E_|N_].
  { rewrite !(dispatch_LEN_ _ _ w E_). right. exists (setLEN w). split; [reflexivity|].
    split; [right; left; split; [exact E_ | reflexivity]|]. split; apply LEN__eq. }
  idtac "DS-4". destruct (Z.eq_dec (is_mode (w_s w)) LEN) as [EN|NN].
  { rewrite !(dispatch_LEN _ _ w EN). right. exists w. split; [exact EN|].
    split; [left; split; [exact EN | reflexivity]|]. split; reflexivity. }
  idtac "DS-5". left. unfold dispatch. rewrite !abind_run. cbn [gs]. cbv beta zeta.
  idtac "DS-7". repeat match goal with
  | |- (if is_mode (w_s w) =? ?Y then _ else _) w = (if is_mode (w_s w) =? ?Y then _ else _) w =>
      idtac "DSY" Y; let H := fresh "H" in destruct (is_mode (w_s w) =? Y) eqn:H; cbv beta iota;
      [ apply Z.eqb_eq in H; first [ exfalso; congruence | apply app_eq; reflexivity ] | ]
  end.
  apply app_eq. reflexivity.
Qed.
