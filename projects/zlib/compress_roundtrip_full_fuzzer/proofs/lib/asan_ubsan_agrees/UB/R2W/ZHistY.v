(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of             (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZHistY — layer 2: DIST runs into DISTEXT and MATCH (pc-inflate,           ; Z1's S2) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistTM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistUM.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition QL3 (here : Z) (a b : Z) (y u : iw) : Prop :=
  QDIST a b y u /\ exists maxb, term_ok DISTS maxb here = true.

(** After the decode: a valid leaf goes to DISTEXT with the facts QDX needs. *)
Lemma LockR_DIST_tail : forall fl here,
  LockR (QL3 here) fl
    (DROPBITS (code_bits here) ;;
     add_back ivar_slow (code_bits here) ;;
     if negb (Z.land (code_op here) 64 =? 0) then go_bad MSG_invalid_distance_code
     else
       us (fun s => iset_extra (iset_offset s (code_val here)) (Z.land (code_op here) 15)) ;;
       set_mode DISTEXT ;; arm_DISTEXT ivar_slow).
Proof.
  intros fl here.
  apply (LockR_bind _ (fun _ => QL3 here)).
  { apply LockH_DROPBITS. }
  { intros a b y u x y' u' (Q & T) R Ey Eu R'. split; [|exact T].
    unfold DROPBITS, ur in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-. exact Q. }
  intros _. apply (LockR_bind _ (fun _ => QL3 here)).
  { unfold add_back, aux. cbn [iv_aux ivar_slow]. apply LockH_us. usok_tac. }
  { intros a b y u x y' u' (Q & T) R Ey Eu R'. split; [|exact T].
    unfold add_back, aux, us in Ey, Eu. cbn [iv_aux ivar_slow] in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    apply QDIST_back. exact Q. }
  intros _. destruct (negb (Z.land (code_op here) 64 =? 0)) eqn:Ei.
  { apply LockR_of_LockH, LockH_go_bad. }
  apply negb_false_iff, Z.eqb_eq in Ei.
  apply (LockR_bind _ (fun _ a b y u => QDX a b (wset_s y (iset_mode (w_s y) DISTEXT))
                                          (wset_s u (iset_mode (w_s u) DISTEXT)))).
  { apply LockH_us. usok_tac. }
  { intros a b y u x y' u' (Q & maxb & T) R Ey Eu R'. unfold us in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    destruct (term_ok_DISTS _ _ T) as (_ & [(O1 & V1 & V2 & O2) | (I & _ & _)]); [| contradiction].
    destruct (op_base_tests _ O1) as (_ & _ & _ & _ & E15 & _).
    rewrite Z.shiftl_1_l in V2.
    destruct Q as (Hm & _ & Hw & Hsn & HL & HL2 & Hc & Hp & Hout & Hwn & Hwh & Hlen & Hou & Hwnu & Hwhu & Hpu).
    set (v := code_val here) in *. set (e := Z.land (code_op here) 15) in *.
    assert (F1 : forall s0, is_offset (iset_mode (iset_extra (iset_offset s0 v) e) DISTEXT) = v) by reflexivity.
    assert (F2 : forall s0, is_extra (iset_mode (iset_extra (iset_offset s0 v) e) DISTEXT) = e) by reflexivity.
    assert (F3 : forall s0, is_mode (iset_mode (iset_extra (iset_offset s0 v) e) DISTEXT) = DISTEXT) by reflexivity.
    assert (F4 : forall s0, is_wsize (iset_mode (iset_extra (iset_offset s0 v) e) DISTEXT) = is_wsize s0) by reflexivity.
    assert (F5 : forall s0, is_whave (iset_mode (iset_extra (iset_offset s0 v) e) DISTEXT) = is_whave s0) by reflexivity.
    assert (F6 : forall s0, is_wnext (iset_mode (iset_extra (iset_offset s0 v) e) DISTEXT) = is_wnext s0) by reflexivity.
    assert (F7 : forall s0, is_sane (iset_mode (iset_extra (iset_offset s0 v) e) DISTEXT) = is_sane s0) by reflexivity.
    assert (F8 : forall s0, is_length (iset_mode (iset_extra (iset_offset s0 v) e) DISTEXT) = is_length s0) by reflexivity.
    unfold QDX. cbn [w_s w_c w_r wset_s]. rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8.
    assert (Ee : e = code_op here - 16) by (unfold e; exact E15).
    rewrite Ee. repeat split; try lia; try tauto. }
  intros _. apply (LockR_bind _ (fun _ => QDX)).
  { apply LockH_set_mode. }
  { intros a b y u x y' u' Q R Ey Eu R'. unfold set_mode, us in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    exact Q. }
  intros _. apply LockR_DISTEXT.
Qed.

(** The link step: from a root entry, the block ends at a leaf of the table; the frames are bit-buffer steps and a
    [back] update. *)
Lemma dist_block_post : forall s ext here i y y' x,
  tab_ok DISTS (fun i => cat (is_codes s) (is_distcode s) i) (is_distbits s) ext = true ->
  0 <= i < 2 ^ is_distbits s -> here = cat (is_codes s) (is_distcode s) i ->
  (forall i, code_at (w_s y) (is_distcode s) i = cat (is_codes s) (is_distcode s) i) ->
  (if Z.land (code_op here) 240 =? 0 then
     let last := here in
     do here <- DECODE2 (is_distcode s) last ;
     DROPBITS (code_bits last) ;;
     add_back ivar_slow (code_bits last) ;;
     aret here
   else aret here) y = ARun x y' ->
  (exists maxb, term_ok DISTS maxb x = true)
  /\ (exists y3 v, BFr y y3 /\ y' = wset_s y3 (iset_back (w_s y3) v)) \/ (x = here /\ y' = y
      /\ exists maxb, term_ok DISTS maxb x = true).
Proof.
  intros s ext here i y y' x Ts Hi Eh Hc Ey.
  destruct (tab_root_entry DISTS _ _ ext i Ts Hi) as (HB & Hr & Hext & CASES).
  cbv beta in HB, CASES. rewrite <- Eh in HB, CASES.
  destruct (Z.eqb_spec (Z.land (code_op here) 240) 0) as [Lk|NLk].
  - destruct CASES as [(NL & TM) | (L1 & BB & V & X & SUB)].
    { exfalso. destruct (term_ok_DISTS _ _ TM) as (_ & [(O1 & _) | (I & _)]).
      - destruct (op_base_tests _ O1) as (_ & _ & _ & E240 & _). lia.
      - exact (land64_240 _ I Lk). }
    left. cbv zeta in Ey. cbv [abind] in Ey.
    destruct (DECODE2 (is_distcode s) here y) as [h2 y2 | y2 | rc y2] eqn:E2; try discriminate Ey.
    destruct (dist_sub_entry s y here h2 y2 Hc ltac:(lia) ltac:(lia) E2) as (F2 & j & Hj & Ej).
    cbv [DROPBITS ur add_back aux us aret] in Ey. cbn [iv_aux ivar_slow] in Ey. injection Ey as <- <-.
    split.
    + destruct (SUB j Hj) as (_ & TM). exists (15 - is_distbits s). rewrite Ej. exact TM.
    + exists (wset_r y2 (irset_bits (irset_hold (w_r y2) (Z.shiftr (ir_hold (w_r y2)) (code_bits here)))
                                    (wrap32 (ir_bits (w_r y2) - code_bits here)))).
      eexists. split; [|reflexivity].
      apply (BFr_trans y y2); [exact F2|]. unfold BFr. cbn. repeat split.
  - right. cbv [aret] in Ey. injection Ey as <- <-. split; [reflexivity | split; [reflexivity|]].
    destruct CASES as [(NL & TM) | (L1 & BB & V & X & SUB)]; [exists (is_distbits s); exact TM|].
    exfalso. destruct (op_link_tests (code_op here) ltac:(lia)) as (_ & _ & E240 & _). contradiction.
Qed.

Lemma QDIST_after : forall a b y u y' u',
  QDIST a b y u ->
  ((exists y3 v, BFr y y3 /\ y' = wset_s y3 (iset_back (w_s y3) v)) \/ y' = y) ->
  ((exists u3 v, BFr u u3 /\ u' = wset_s u3 (iset_back (w_s u3) v)) \/ u' = u) ->
  QDIST a b y' u'.
Proof.
  intros a b y u y' u' Q Hy Hu.
  destruct Hy as [(y3 & v & Fy & ->) | ->]; destruct Hu as [(u3 & v' & Fu & ->) | ->].
  - exact (QDIST_back a b y3 u3 v v' (QDIST_frame a b y u y3 u3 Q Fy Fu)).
  - pose proof (QDIST_frame a b y u y3 u Q Fy (BFr_refl u)) as Q3. exact Q3.
  - pose proof (QDIST_frame a b y u y u3 Q (BFr_refl y) Fu) as Q3. exact Q3.
  - exact Q.
Qed.

Theorem LockR_DIST : forall fl, LockR QDIST fl (arm_DIST ivar_slow).
Proof.
  intros fl. unfold arm_DIST. apply LockR_gs_dep; [intros s T; reflexivity|]. intros s.
  apply (LockR_bind _ (fun here a b y u => QDIST a b y u /\ w_s u = s /\
           exists i, 0 <= i < 2 ^ is_distbits s /\ here = cat (is_codes s) (is_distcode s) i)).
  { apply LockH_DECODE1. }
  { intros a b y u x y' u' (Q & Hus) R Ey Eu R'.
    destruct (tab_of a b y u s R Hus Q) as (ext & Ts).
    destruct (dist_root_entry s ext y x y' Ts (codes_y a b y u s R Hus) Ey) as (Fy & Hx).
    destruct (dist_root_entry s ext u x u' Ts (codes_u u s Hus) Eu) as (Fu & _).
    split; [exact (QDIST_frame a b y u y' u' Q Fy Fu)|].
    split; [destruct Fu as (F1 & _); rewrite F1; exact Hus | exact Hx]. }
  intros here.
  apply (LockR_bind _ (fun here' a b y u => QL3 here' a b y u)).
  { lockh. }
  { intros a b y u x y' u' (Q & Hus & i & Hi & Eh) R Ey Eu R'.
    destruct (tab_of a b y u s R Hus Q) as (ext & Ts).
    pose proof (dist_block_post s ext here i y y' x Ts Hi Eh (codes_y a b y u s R Hus) Ey) as PY.
    pose proof (dist_block_post s ext here i u u' x Ts Hi Eh (codes_u u s Hus) Eu) as PU.
    split.
    - apply (QDIST_after a b y u y' u' Q).
      + destruct PY as [(_ & Hy) | (_ & -> & _)]; [left; exact Hy | right; reflexivity].
      + destruct PU as [(_ & Hu') | (_ & -> & _)]; [left; exact Hu' | right; reflexivity].
    - destruct PY as [(T & _) | (_ & _ & T)]; exact T. }
  intros here'. apply LockR_DIST_tail.
Qed.

End RtBudS.
