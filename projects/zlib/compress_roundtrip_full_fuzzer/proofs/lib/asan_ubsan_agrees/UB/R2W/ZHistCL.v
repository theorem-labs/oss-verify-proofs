(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of              (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZHistCL — layer 2: CODELENS builds the tables and runs into LEN_ / LEN (pc-inflate,           ; Z1's S2)

    [QCL]: the code-length facts ([CLI]) and the array lengths at CODELENS, with the room facts ([RoomG]) that LEN
    needs. The tables built inside the trip get        's [tab_ok] by [cl_tables], so LEN starts at [QLENG]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistLM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZCodeLens.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistUM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition RoomG (D a b : Z) (y u : iw) : Prop :=
  let s := w_s y in let r := w_r y in
  (D <= is_wsize s \/ (b = 0 /\ is_whave (w_s u) <= is_wsize s)) /\ is_sane s <> 0
  /\ 0 <= ir_left r
  /\ ir_out r - ir_left r = ir_put r /\ 0 <= ir_put r /\ ir_out r < 2 ^ 64
  /\ 0 <= is_wnext s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32
  /\ ir_put r + ir_left r <= arr_len (ic_outbuf (w_c y))
  /\ ir_out (w_r u) < 2 ^ 64 /\ 0 <= is_wnext (w_s u) < 2 ^ 32 /\ 0 <= is_whave (w_s u) < 2 ^ 32
  /\ ir_put (w_r u) < 2 ^ 64.

Lemma RoomG_FR : forall D a b y u y' u', RoomG D a b y u -> FR y y' -> FR u u' -> RoomG D a b y' u'.
Proof.
  intros D a b y u y' u' Q (Y1 & Y2 & Y3 & Y4 & _ & _ & _ & _ & Y9 & Y10 & Y11 & Y12)
    (_ & _ & U3 & U4 & _ & _ & _ & _ & U9 & U10 & _ & _).
  unfold RoomG in *. cbv zeta in Q |- *.
  rewrite Y1, Y2, Y3, Y4, Y9, Y10, Y11, Y12, U3, U4, U9, U10. exact Q.
Qed.

Lemma QLENG_of : forall D a b y u, is_mode (w_s y) = LEN ->
  (exists ext, tab_ok LENS (fun i => cat (is_codes (w_s y)) (is_lencode (w_s y)) i) (is_lenbits (w_s y)) ext = true) ->
  (exists ext, tab_ok DISTS (fun i => cat (is_codes (w_s y)) (is_distcode (w_s y)) i) (is_distbits (w_s y)) ext
                 = true) ->
  RoomG D a b y u -> QLENG D a b y u.
Proof. intros D a b y u H1 H2 H3 H4. exact (conj H1 (conj H2 (conj H3 H4))). Qed.

Lemma LockR_pre : forall Q fl m (P : Prop), (forall a b y u, RelH a b y u -> Q a b y u -> P) ->
  (P -> LockR Q fl m) -> LockR Q fl m.
Proof. intros Q fl m P H1 H2 a b y u R Qy. exact (H2 (H1 a b y u R Qy) a b y u R Qy). Qed.

Definition QCL (D a b : Z) (y u : iw) : Prop :=
  is_mode (w_s y) = CODELENS /\ CLI (w_s y) /\ arr_len (is_codes (w_s y)) = 1444 /\ arr_len (is_work (w_s y)) = 288
  /\ RoomG D a b y u.

Definition clT1 (s : inflate_state) tbl1 next1 lb1 work1 :=
  iset_work (iset_lenbits (iset_next (iset_lencode (iset_codes s tbl1) (CDyn 0)) next1) lb1) work1.
Definition clT2 (s : inflate_state) tbl2 next2 db2 work2 :=
  iset_work (iset_distbits (iset_next (iset_distcode (iset_codes s tbl2) (CDyn (is_next s))) next2) db2) work2.

Theorem LockR_CODELENS_g : forall D fl, LockRD D (QCL D) fl (arm_CODELENS ivar_slow fl).
Proof.
  intros D fl. unfold arm_CODELENS.
  apply (LockRD_bind D _ (fun _ a b y u => (is_mode (w_s y) = BAD \/ (is_mode (w_s y) = CODELENS /\ CLI (w_s y)
            /\ is_have (w_s y) = is_nlen (w_s y) + is_ndist (w_s y)))
          /\ arr_len (is_codes (w_s y)) = 1444 /\ arr_len (is_work (w_s y)) = 288 /\ RoomG D a b y u)).
  { apply LockH_codelens_while. }
  { intros a b y u x y' u' (Hm & C & Ac & Aw & Rm) R Ey Eu R'. destruct x.
    assert (Cu : CLI (w_s u)) by (rewrite (rh_s _ _ _ _ R) in C; exact C).
    assert (Hmu : is_mode (w_s u) = CODELENS) by (rewrite (rh_s _ _ _ _ R) in Hm; exact Hm).
    destruct (CLI_while 321 y y' C Hm Ey) as (Fy & Ry).
    destruct (CLI_while 321 u u' Cu Hmu Eu) as (Fu & _).
    pose proof Fy as (_ & _ & _ & _ & A5 & A6 & N1 & D1 & _).
    split; [| split; [rewrite A5; exact Ac | split; [rewrite A6; exact Aw | exact (RoomG_FR D a b y u y' u' Rm Fy Fu)]]].
    change (Z.of_nat 321) with 321 in Ry.
    destruct Ry as [Ry | (M2 & C2 & [R2 | R2])]; [left; exact Ry | right | exfalso].
    - split; [exact M2|]. split; [exact C2|]. destruct C2 as (_ & _ & H2 & _). lia.
    - destruct C2 as (N2 & D2 & H2 & _). destruct C as (_ & _ & H0 & _). lia. }
  intros _. apply LockRD_gs_dep; [intros s T; reflexivity|]. intros s.
  destruct (is_mode s =? BAD) eqn:EB.
  { apply LockRD_of_LockR, LockR_of_LockH, LockH_ret. }
  apply (LockRD_pre D _ _ _ (CLI s /\ is_have s = is_nlen s + is_ndist s /\ arr_len (is_codes s) = 1444
                          /\ arr_len (is_work s) = 288)).
  { intros a b y u R ((Hm & Ac & Aw & _) & Hus). subst s.
    rewrite (rh_s _ _ _ _ R) in Hm, Ac, Aw.
    destruct Hm as [Hm | (Hm & C & HV)].
    - exfalso. change (is_mode (patch (w_s u) (w_s y))) with (is_mode (w_s u)) in Hm. rewrite Hm in EB.
      discriminate EB.
    - exact (conj C (conj HV (conj Ac Aw))). }
  intros (C & HV & Ac & Aw).
  destruct (arr_get (is_lens s) 256 =? 0) eqn:E256.
  { apply LockRD_of_LockR, LockR_of_LockH, LockH_go_bad. }
  destruct (inflate_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s))
    as [[[[ret1 tbl1] next1] lb1] work1] eqn:IT1.
  cbv beta iota.
  apply (LockRD_bind D _ (fun _ a b y u => RoomG D a b y u /\ w_s u = clT1 s tbl1 next1 lb1 work1)).
  { apply LockH_us. usok_tac. }
  { intros a b y u x y' u' ((_ & _ & _ & Rm) & Hus) R Ey Eu R'. unfold us in Ey, Eu.
    injection Ey as _ <-. injection Eu as _ <-.
    split; [exact Rm | cbn [w_s wset_s]; rewrite Hus; reflexivity]. }
  intros _. apply (LockRD_bind D _ (fun _ a b y u => RoomG D a b y u /\ w_s u = clT1 s tbl1 next1 lb1 work1)).
  { apply LockH_set_ret. }
  { intros a b y u x y' u' (Rm & Hus) R Ey Eu R'. unfold ur in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    split; [exact Rm | exact Hus]. }
  intros _. destruct (negb (ret1 =? 0)) eqn:ER1.
  { apply LockRD_of_LockR, LockR_of_LockH, LockH_go_bad. }
  apply negb_false_iff, Z.eqb_eq in ER1.
  apply LockRD_gs_dep; [intros s0 T; reflexivity|]. intros s2.
  apply (LockRD_pre D _ _ _ (s2 = clT1 s tbl1 next1 lb1 work1)).
  { intros a b y u R ((_ & Hus) & Hus2). rewrite <- Hus2, Hus. reflexivity. }
  intros ->.
  match goal with |- context [inflate_table DISTS ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7] =>
    destruct (inflate_table DISTS a1 a2 a3 a4 a5 a6 a7) as [[[[ret2 tbl2] next2] db2] work2] eqn:IT2 end.
  cbv beta iota.
  apply (LockRD_bind D _ (fun _ a b y u => RoomG D a b y u
                         /\ w_s u = clT2 (clT1 s tbl1 next1 lb1 work1) tbl2 next2 db2 work2)).
  { apply LockH_us. usok_tac. }
  { intros a b y u x y' u' ((Rm & _) & Hus) R Ey Eu R'. unfold us in Ey, Eu.
    injection Ey as _ <-. injection Eu as _ <-.
    split; [exact Rm | cbn [w_s wset_s]; rewrite Hus; reflexivity]. }
  intros _. apply (LockRD_bind D _ (fun _ a b y u => RoomG D a b y u
                                   /\ w_s u = clT2 (clT1 s tbl1 next1 lb1 work1) tbl2 next2 db2 work2)).
  { apply LockH_set_ret. }
  { intros a b y u x y' u' (Rm & Hus) R Ey Eu R'. unfold ur in Ey, Eu. injection Ey as _ <-. injection Eu as _ <-.
    split; [exact Rm | exact Hus]. }
  intros _. destruct (negb (ret2 =? 0)) eqn:ER2.
  { apply LockRD_of_LockR, LockR_of_LockH, LockH_go_bad. }
  apply negb_false_iff, Z.eqb_eq in ER2.
  apply (LockRD_bind D _ (fun _ a b y u => RoomG D a b y u
                         /\ w_s u = iset_mode (clT2 (clT1 s tbl1 next1 lb1 work1) tbl2 next2 db2 work2) LEN_)).
  { apply LockH_set_mode. }
  { intros a b y u x y' u' (Rm & Hus) R Ey Eu R'. unfold set_mode, us in Ey, Eu.
    injection Ey as _ <-. injection Eu as _ <-.
    split; [exact Rm | cbn [w_s wset_s]; rewrite Hus; reflexivity]. }
  intros _. destruct (iv_flush_exits ivar_slow && (fl =? Z_TREES)).
  { apply LockRD_of_LockR, LockR_of_LockH, LockH_leave. }
  unfold arm_LEN_.
  apply (LockRD_bind D _ (fun _ => QLENG D)).
  { apply LockH_set_mode. }
  { intros a b y u x y' u' (Rm & Hus) R Ey Eu R'. unfold set_mode, us in Ey, Eu.
    injection Ey as _ <-. injection Eu as _ <-.
    destruct (cl_tables s ret1 tbl1 next1 lb1 work1 ret2 tbl2 next2 db2 work2 C HV Ac Aw IT1 ER1 IT2 ER2) as (TL & TD).
    assert (Sy : w_s y = patch (iset_mode (clT2 (clT1 s tbl1 next1 lb1 work1) tbl2 next2 db2 work2) LEN_) (w_s y)).
    { rewrite <- Hus. exact (rh_s _ _ _ _ R). }
    apply QLENG_of; [reflexivity | | | exact Rm].
    - exists next1. rewrite Sy. exact TL.
    - exists (next2 - next1). rewrite Sy. exact TD. }
  intros _. apply LockR_LEN_s_g.
Qed.

End RtBudS.
