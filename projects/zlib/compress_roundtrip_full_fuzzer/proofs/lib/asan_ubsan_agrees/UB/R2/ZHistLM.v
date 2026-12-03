(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistLM — layer 2: LEN on the slow machine runs into LENEXT ... MATCH (pc-inflate,           ; Z1's S2) *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistTG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistWG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistYG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistLX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistLN.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition QLENG (a b : Z) (y u : iw) : Prop :=
  let s := w_s y in let r := w_r y in
  is_mode s = LEN
  /\ (exists ext, tab_ok LENS (fun i => cat (is_codes s) (is_lencode s) i) (is_lenbits s) ext = true)
  /\ (exists ext, tab_ok DISTS (fun i => cat (is_codes s) (is_distcode s) i) (is_distbits s) ext = true)
  /\ (32768 <= is_wsize s \/ (b = 0 /\ is_whave (w_s u) <= is_wsize s)) /\ is_sane s <> 0
  /\ 0 <= ir_left r
  /\ ir_out r - ir_left r = ir_put r /\ 0 <= ir_put r /\ ir_out r < 2 ^ 64
  /\ 0 <= is_wnext s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32
  /\ ir_put r + ir_left r <= arr_len (ic_outbuf (w_c y))
  /\ ir_out (w_r u) < 2 ^ 64 /\ 0 <= is_wnext (w_s u) < 2 ^ 32 /\ 0 <= is_whave (w_s u) < 2 ^ 32
  /\ ir_put (w_r u) < 2 ^ 64.

Lemma QLENG_frame : forall a b y u y' u', QLENG a b y u -> BFr y y' -> BFr u u' -> QLENG a b y' u'.
Proof.
  intros a b y u y' u' Q (Y1 & Y2 & Y3 & Y4 & Y5) (U1 & U2 & U3 & U4 & U5).
  unfold QLENG in *. rewrite Y1, Y2, Y3, Y4, Y5, U1, U3, U5. exact Q.
Qed.

Lemma QLENG_after : forall a b y u y' u',
  QLENG a b y u ->
  ((exists y3 v, BFr y y3 /\ y' = wset_s y3 (iset_back (w_s y3) v)) \/ y' = y) ->
  ((exists u3 v, BFr u u3 /\ u' = wset_s u3 (iset_back (w_s u3) v)) \/ u' = u) ->
  QLENG a b y' u'.
Proof.
  intros a b y u y' u' Q Hy Hu.
  destruct Hy as [(y3 & v & Fy & ->) | ->]; destruct Hu as [(u3 & v' & Fu & ->) | ->].
  - exact (QLENG_frame a b y u y3 u3 Q Fy Fu).
  - exact (QLENG_frame a b y u y3 u Q Fy (BFr_refl u)).
  - exact (QLENG_frame a b y u y u3 Q (BFr_refl y) Fu).
  - exact Q.
Qed.

Lemma LockR_ext : forall Q fl (m m' : AM unit), (forall w, m w = m' w) -> LockR Q fl m' -> LockR Q fl m.
Proof. intros Q fl m m' E H a b y u R Qy. rewrite !E. exact (H a b y u R Qy). Qed.

Definition QLT (here : Z) (a b : Z) (y u : iw) : Prop := QLENG a b y u /\ exists maxb, term_ok LENS maxb here = true.

Lemma LockR_LEN_tail_g : forall fl here,
  LockR (QLT here) fl
    (DROPBITS (code_bits here) ;;
     add_back ivar_slow (code_bits here) ;;
     us (fun s => iset_length s (code_val here)) ;;
     if code_op here =? 0 then set_mode LIT
     else if negb (Z.land (code_op here) 32 =? 0) then set_back ivar_slow (-1) ;; set_mode TYPE
     else if negb (Z.land (code_op here) 64 =? 0) then go_bad MSG_invalid_literal_length_code
     else
       us (fun s => iset_extra s (Z.land (code_op here) 15)) ;;
       set_mode LENEXT ;; arm_LENEXT ivar_slow).
Proof.
  intros fl here.
  apply (LockR_bind _ (fun _ => QLT here)).
  { apply LockH_DROPBITS. }
  { intros a b y u x y' u' (Q & T) R Ey Eu R'. split; [|exact T].
    unfold DROPBITS, ur in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-. exact Q. }
  intros _. apply (LockR_bind _ (fun _ => QLT here)).
  { unfold add_back, aux. cbn [iv_aux ivar_slow]. apply LockH_us. usok_tac. }
  { intros a b y u x y' u' (Q & T) R Ey Eu R'. split; [|exact T].
    unfold add_back, aux, us in Ey, Eu. cbn [iv_aux ivar_slow] in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    exact Q. }
  intros _. apply (LockR_bind _ (fun _ a b y u => QLT here a b y u /\ is_length (w_s y) = code_val here)).
  { apply LockH_us. usok_tac. }
  { intros a b y u x y' u' (Q & T) R Ey Eu R'. unfold us in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    split; [split; [exact Q | exact T] | reflexivity]. }
  intros _. destruct (code_op here =? 0) eqn:E0.
  { apply LockR_of_LockH, LockH_set_mode. }
  destruct (negb (Z.land (code_op here) 32 =? 0)) eqn:E32.
  { apply LockR_of_LockH. unfold set_back, aux. cbn [iv_aux ivar_slow]. lockh. }
  destruct (negb (Z.land (code_op here) 64 =? 0)) eqn:E64.
  { apply LockR_of_LockH, LockH_go_bad. }
  apply Z.eqb_neq in E0. apply negb_false_iff, Z.eqb_eq in E64.
  apply (LockR_bind _ (fun _ a b y u => QLENEXTG a b (wset_s y (iset_mode (w_s y) LENEXT))
                                             (wset_s u (iset_mode (w_s u) LENEXT)))).
  { apply LockH_us. usok_tac. }
  { intros a b y u x y' u' ((Q & maxb & T) & HLv) R Ey Eu R'. unfold us in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    destruct (term_ok_LENS _ _ T) as (_ & [(O0 & _) | [(O1 & V1 & V2 & O2) | (I & _)]]); [contradiction | | contradiction].
    destruct (op_base_tests _ O1) as (_ & _ & _ & _ & E15 & _).
    rewrite Z.shiftl_1_l in V2.
    destruct Q as (Hm & TL & TD & Hw & Hsn & Hl & Hc & Hp & Hout & Hwn & Hwh & Hlen & Hou & Hwnu & Hwhu & Hpu).
    set (e := Z.land (code_op here) 15) in *.
    assert (Ee : e = code_op here - 16) by (unfold e; exact E15).
    unfold QLENEXTG. cbn [w_s w_c w_r wset_s].
    change (is_mode (iset_mode (iset_extra (w_s y) e) LENEXT)) with LENEXT.
    change (is_codes (iset_mode (iset_extra (w_s y) e) LENEXT)) with (is_codes (w_s y)).
    change (is_distcode (iset_mode (iset_extra (w_s y) e) LENEXT)) with (is_distcode (w_s y)).
    change (is_distbits (iset_mode (iset_extra (w_s y) e) LENEXT)) with (is_distbits (w_s y)).
    change (is_length (iset_mode (iset_extra (w_s y) e) LENEXT)) with (is_length (w_s y)).
    change (is_extra (iset_mode (iset_extra (w_s y) e) LENEXT)) with e.
    change (is_wsize (iset_mode (iset_extra (w_s y) e) LENEXT)) with (is_wsize (w_s y)).
    change (is_whave (iset_mode (iset_extra (w_s y) e) LENEXT)) with (is_whave (w_s y)).
    change (is_wnext (iset_mode (iset_extra (w_s y) e) LENEXT)) with (is_wnext (w_s y)).
    change (is_sane (iset_mode (iset_extra (w_s y) e) LENEXT)) with (is_sane (w_s y)).
    change (is_whave (iset_mode (iset_extra (w_s u) e) LENEXT)) with (is_whave (w_s u)).
    change (is_wnext (iset_mode (iset_extra (w_s u) e) LENEXT)) with (is_wnext (w_s u)).
    rewrite HLv, Ee. split; [reflexivity|]. split; [exact TD|]. repeat split; try lia; try tauto. }
  intros _. apply (LockR_bind _ (fun _ => QLENEXTG)).
  { apply LockH_set_mode. }
  { intros a b y u x y' u' Q R Ey Eu R'. unfold set_mode, us in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    exact Q. }
  intros _. apply LockR_LENEXT_g.
Qed.

Lemma ltab_of : forall a b y u s, RelH a b y u -> w_s u = s -> QLENG a b y u ->
  exists ext, tab_ok LENS (fun i => cat (is_codes s) (is_lencode s) i) (is_lenbits s) ext = true.
Proof.
  intros a b y u s R Hus Q. destruct Q as (_ & (ext & T) & _). exists ext.
  rewrite (rh_s _ _ _ _ R) in T. rewrite <- Hus. exact T.
Qed.

Lemma lcodes_y : forall a b y u s, RelH a b y u -> w_s u = s ->
  forall i, code_at (w_s y) (is_lencode s) i = cat (is_codes s) (is_lencode s) i.
Proof. intros a b y u s R Hus i. rewrite code_at_cat, (rh_s _ _ _ _ R), <- Hus. reflexivity. Qed.

Lemma lcodes_u : forall u s, w_s u = s -> forall i, code_at (w_s u) (is_lencode s) i = cat (is_codes s) (is_lencode s) i.
Proof. intros u s Hus i. rewrite code_at_cat, Hus. reflexivity. Qed.

Theorem LockR_LEN_s_g : forall fl, LockR QLENG fl (arm_LEN ivar_slow).
Proof.
  intros fl. apply (LockR_ext _ _ _ arm_LEN_s arm_LEN_slow). unfold arm_LEN_s.
  apply (LockR_bind _ (fun _ => QLENG)).
  { unfold set_back, aux. cbn [iv_aux ivar_slow]. apply LockH_us. usok_tac. }
  { intros a b y u x y' u' Q R Ey Eu R'.
    unfold set_back, aux, us in Ey, Eu. cbn [iv_aux ivar_slow] in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    exact Q. }
  intros _. apply LockR_gs_dep; [intros s T; reflexivity|]. intros s.
  apply (LockR_bind _ (fun here a b y u => QLENG a b y u /\ w_s u = s /\
           exists i, 0 <= i < 2 ^ is_lenbits s /\ here = cat (is_codes s) (is_lencode s) i)).
  { apply LockH_DECODE1. }
  { intros a b y u x y' u' (Q & Hus) R Ey Eu R'.
    destruct (ltab_of a b y u s R Hus Q) as (ext & Ts).
    destruct (len_root_entry s ext y x y' Ts (lcodes_y a b y u s R Hus) Ey) as (Fy & Hx).
    destruct (len_root_entry s ext u x u' Ts (lcodes_u u s Hus) Eu) as (Fu & _).
    split; [exact (QLENG_frame a b y u y' u' Q Fy Fu)|].
    split; [destruct Fu as (F1 & _); rewrite F1; exact Hus | exact Hx]. }
  intros here.
  apply (LockR_bind _ (fun here' a b y u => QLT here' a b y u)).
  { lockh. }
  { intros a b y u x y' u' (Q & Hus & i & Hi & Eh) R Ey Eu R'.
    destruct (ltab_of a b y u s R Hus Q) as (ext & Ts).
    destruct (len_block_post s ext here i y y' x Ts Hi Eh (lcodes_y a b y u s R Hus) Ey) as (T & Hy).
    destruct (len_block_post s ext here i u u' x Ts Hi Eh (lcodes_u u s Hus) Eu) as (_ & Hu).
    split; [exact (QLENG_after a b y u y' u' Q Hy Hu) | exact T]. }
  intros here'. apply LockR_LEN_tail_g.
Qed.

End RtBudS.
