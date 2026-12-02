(*                           (round B of the 1.4 top, TrArms route P,           s3): rt14 REPLACE; the proof meets
   the 1.4 arms of rt14 spec/zmodel/InflateArms (LEN's fast path needs bits < 8).  Edits marked [14]. *)
(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z1fHist — layer 2 at every format: CHECK at zlib and raw, and the dictionary modes (pc-inflate,           ;
            , Z1 at zlib / raw / auto handles, step 2). NEW.

    R2/UB.R2.ZHistCK.LockX_CHECK asks [PCK]: wrap <> 0 and "b = 0 or flags <> 0", since it composes the check across the
    session's split with CRC-32's update. R2W/UB.R2W.ZHistDisp.QH excludes DICTID / DICT. This file covers the rest:
    - the adler32 composition ([iadler32_upd_app]): on a canonical adler value (AdlerModel.adler_canon) and bytes, two
      updates are one. The exact model ([iadler32_upd], the C's adler32_z) does not compose on a non-canonical value,
      so [PCKz] asks the canonical value of the big call's check at zlib (flags 0); a session keeps its check canonical
      past the zlib header (it starts at 1 and every update of a canonical value is canonical:
      [iadler32_upd_canon_pres]);
    - [LockX_CHECKz]: CHECK with a trailer at every flags value; [LockH_CHECK0]: raw CHECK (wrap 0), which reads
      nothing and runs through LENGTH into DONE's leave, keeping [RelH];
    - [LockH_DICTID0] / [LockH_DICT0]: the dictionary modes, where call k has written nothing ([B0]);
    - [DOut_CHECKa], [DOut_DICTID], [DOut_DICT]: the dispatch-level forms                                   's twin takes. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflAdlerExact.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** InflateInvKit (loaded through R2W/ZHistDisp) makes the checksum models Global Opaque; this file reasons about them. *)
Local Transparent adler32_model iadler32_upd icrc32_upd UPDATE_CHECK_bytes.

(** ** adler32: two updates of a canonical value are one *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma adl_app : forall A B s1 s2, adl (A ++ B) s1 s2 = (let (u, v) := adl A s1 s2 in adl B u v).
Proof. induction A as [|x A IH]; intros B s1 s2; cbn [app adl]; [reflexivity | apply IH]. Qed.

Lemma model_pack : forall u v B, 0 <= u < ABASE -> 0 <= v < ABASE ->
  adler32_model (Z.lxor (Z.shiftl v 16) u) B = (let (a, b) := adl B u v in Z.lxor (Z.shiftl b 16) a).
Proof.
  intros u v B Hu Hv. unfold ABASE in Hu, Hv.
  assert (E : Z.lxor (Z.shiftl v 16) u = u + v * 2 ^ 16).
  { rewrite <- Z.add_nocarry_lxor.
    - rewrite Z.shiftl_mul_pow2 by lia. lia.
    - rewrite Z.land_comm. apply land_shiftl_disj; [change (2 ^ 16) with 65536; lia | lia | lia]. }
  unfold adler32_model. rewrite E.
  assert (L1 : Z.land (u + v * 2 ^ 16) 65535 = u).
  { change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (L2 : Z.land (Z.shiftr (u + v * 2 ^ 16) 16) 65535 = v).
  { change 65535 with (Z.ones 16). rewrite Z.land_ones, Z.shiftr_div_pow2 by lia.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia. apply Z.mod_small. lia. }
  rewrite L1, L2. rewrite (Z.mod_small u ABASE), (Z.mod_small v ABASE) by (unfold ABASE; lia). reflexivity.
Qed.

Lemma adler32_model_app : forall c A B, adler32_model (adler32_model c A) B = adler32_model c (A ++ B).
Proof.
  intros c A B. unfold adler32_model at 2 3. cbv zeta. rewrite adl_app.
  pose proof (adl_canon A (Z.land c 65535 mod ABASE) (Z.land (Z.shiftr c 16) 65535 mod ABASE)
                (Z.mod_pos_bound _ ABASE ltac:(unfold ABASE; lia))
                (Z.mod_pos_bound _ ABASE ltac:(unfold ABASE; lia))) as Hc.
  destruct (adl A (Z.land c 65535 mod ABASE) (Z.land (Z.shiftr c 16) 65535 mod ABASE)) as [u v].
  cbn [fst snd] in Hc. destruct Hc as [Hu Hv]. apply model_pack; assumption.
Qed.

Lemma iadler32_upd_app : forall c A B, adler_canon c -> Forall (fun x => 0 <= x < 256) A ->
  Forall (fun x => 0 <= x < 256) B -> iadler32_upd (iadler32_upd c A) B = iadler32_upd c (A ++ B).
Proof.
  intros c A B Hc HA HB. rewrite (iadler32_upd_canon c A Hc HA).
  rewrite (iadler32_upd_canon _ B (adler32_model_canon c A) HB).
  rewrite (iadler32_upd_canon c (A ++ B) Hc (proj2 (Forall_app _ A B) (conj HA HB))).
  apply adler32_model_app.
Qed.

Lemma iadler32_upd_canon_pres : forall c A, adler_canon c -> Forall (fun x => 0 <= x < 256) A ->
  adler_canon (iadler32_upd c A).
Proof. intros c A Hc HA. rewrite (iadler32_upd_canon c A Hc HA). apply adler32_model_canon. Qed.

Lemma upd_adl : forall s c bs, is_flags s = 0 -> UPDATE_CHECK_bytes s c bs = iadler32_upd c bs.
Proof. intros s c bs F. unfold UPDATE_CHECK_bytes. rewrite F. reflexivity. Qed.

(** ** CHECK with a trailer, at every flags value *)

Lemma ckv_rel_z : forall a b y u, RelH a b y u ->
  ir_out (w_r y) - ir_left (w_r y) = ir_put (w_r y) -> ir_put (w_r u) < 2 ^ 64 ->
  (b = 0 \/ is_flags (w_s y) <> 0 \/ adler_canon (is_check (w_s u))) ->
  (forall i, 0 <= i < ir_put (w_r u) -> 0 <= arr_get (ic_outbuf (w_c u)) i < 256) ->
  ckv y = ckv u.
Proof.
  intros a b y u R Hoy Hpu Hfl OB.
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  assert (Ey : (ir_out (w_r y) - ir_left (w_r y)) = ir_put (w_r y)).
  { rewrite Hoy. try apply wrap32_id. lia. }
  assert (Eu : (ir_out (w_r u) - ir_left (w_r u)) = ir_put (w_r u)).
  { replace (ir_out (w_r u) - ir_left (w_r u)) with (ir_put (w_r u)) by lia. try apply wrap32_id. lia. }
  assert (Wr : is_wrap (w_s y) = is_wrap (w_s u)) by (rewrite Rs; reflexivity).
  assert (Fl : is_flags (w_s y) = is_flags (w_s u)) by (rewrite Rs; reflexivity).
  unfold ckv. rewrite Ey, Eu, !Z.sub_diag, Wr, (upd_flags (w_s y) (w_s u) _ _ Fl). rewrite Rck.
  destruct (negb (Z.land (is_wrap (w_s u)) 4 =? 0)) eqn:W4; cbn [andb]; [| reflexivity].
  destruct (Z.eqb_spec b 0) as [B0|B0].
  - subst b. cbn [negb].
    assert (Ep : ir_put (w_r u) = ir_put (w_r y)) by lia. rewrite Ep.
    rewrite (slice_shift (ic_outbuf (w_c y)) (ic_outbuf (w_c u)) 0 0 (ir_put (w_r y))) by (try exact Rob; lia).
    reflexivity.
  - cbn [negb].
    destruct (Z.eqb_spec (ir_put (w_r u)) 0) as [P0|P0]; [lia|]. cbn [negb].
    destruct (Z.eqb_spec (is_flags (w_s u)) 0) as [F0|F1].
    + destruct Hfl as [Hfl | [Hfl | Hc]]; [contradiction | rewrite Fl in Hfl; contradiction |].
      rewrite !(upd_adl (w_s u) _ _ F0).
      destruct (Z.eqb_spec (ir_put (w_r y)) 0) as [Q0|Q0]; cbn [negb].
      * replace (ir_put (w_r u)) with b by lia. reflexivity.
      * rewrite (slice_shift (ic_outbuf (w_c y)) (ic_outbuf (w_c u)) b 0 (ir_put (w_r y))) by (try exact Rob; lia).
        rewrite iadler32_upd_app.
        -- rewrite <- slice_split by lia. f_equal. f_equal. lia.
        -- exact Hc.
        -- apply Forall_forall. apply slice_bytes; [lia|]. intros i Hi. apply OB. lia.
        -- apply Forall_forall. apply slice_bytes; [lia|]. intros i Hi. apply OB. lia.
    + rewrite !(upd_crc (w_s u) _ _ F1).
      destruct (Z.eqb_spec (ir_put (w_r y)) 0) as [Q0|Q0]; cbn [negb].
      * replace (ir_put (w_r u)) with b by lia. reflexivity.
      * rewrite icrc32_upd_app.
        2: { apply slice_bytes; [lia|]. intros i Hi. apply OB. lia. }
        rewrite (slice_shift (ic_outbuf (w_c y)) (ic_outbuf (w_c u)) b 0 (ir_put (w_r y))) by (try exact Rob; lia).
        rewrite Z.add_0_l, <- slice_split by lia. f_equal. f_equal. lia.
Qed.

Lemma acct_rel_z : forall a b y u, RelH a b y u ->
  ir_out (w_r y) - ir_left (w_r y) = ir_put (w_r y) -> ir_put (w_r u) < 2 ^ 64 ->
  (b = 0 \/ is_flags (w_s y) <> 0 \/ adler_canon (is_check (w_s u))) ->
  (forall i, 0 <= i < ir_put (w_r u) -> 0 <= arr_get (ic_outbuf (w_c u)) i < 256) ->
  RelHC a b (acct_st y) (acct_st u).
Proof.
  intros a b y u R Hoy Hpu Hfl OB.
  pose proof (ckv_rel_z a b y u R Hoy Hpu Hfl OB) as CK.
  destruct (acct_fields y) as (Sy & Ry & Iy & Oy & My & Ty).
  destruct (acct_fields u) as (Su & Ru & Iu & Ou & Mu & Tu).
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  assert (Ey : (ir_out (w_r y) - ir_left (w_r y)) = ir_put (w_r y)).
  { rewrite Hoy. try apply wrap32_id. lia. }
  assert (Eu : (ir_out (w_r u) - ir_left (w_r u)) = ir_put (w_r u)).
  { replace (ir_out (w_r u) - ir_left (w_r u)) with (ir_put (w_r u)) by lia. try apply wrap32_id. lia. }
  rewrite Ey in Sy, Ry, Ty. rewrite Eu in Su, Ru, Tu.
  constructor.
  - rewrite Sy, Su. rewrite Rs at 1. apply patch_tc_gen.
  - rewrite Ry, Ru. exact Rnx.
  - rewrite Ry, Ru. exact Rhv.
  - rewrite Ry, Ru. exact Rpt.
  - rewrite Ry, Ru. exact Rlf.
  - rewrite Ry, Ru. exact Rhd.
  - rewrite Ry, Ru. exact Rbt.
  - rewrite Ry, Ru. exact Rin.
  - rewrite Ry, Ru. exact Rlf.
  - rewrite Ry, Ru. exact Rrt.
  - rewrite Ry, Iy, Iu. exact Rip.
  - rewrite Oy, Ou. exact Rob.
  - rewrite Oy, Ou. exact Rol.
  - rewrite My, Mu. exact Rms.
  - rewrite Sy, Su, !ic_check_set. exact CK.
  - rewrite Sy, Su, !ic_total_set, Rtt, wrap64_add_l. f_equal. lia.
  - rewrite Ty, Tu, !wrap64_idem_ck, Rto, wrap64_add_l. f_equal. lia.
  - exact Ra.
  - rewrite Ru. exact Rb.
  - (* U twin: RelH (untwinned         ) keeps have below 2^32; RelHC asks 2^64 *)
    rewrite Ry. cbn [ir_next ir_have ir_left irset_out]. destruct Rnh as (N1 & N2 & N3). lia.
Qed.

(** [PCK] with the zlib disjunct, and the output bytes up to the big call's put. *)
Definition PCKz (a b : Z) (y u : iw) : Prop :=
  is_wrap (w_s y) <> 0 /\ ir_out (w_r y) - ir_left (w_r y) = ir_put (w_r y) /\ ir_put (w_r u) < 2 ^ 64
  /\ (b = 0 \/ is_flags (w_s y) <> 0 \/ adler_canon (is_check (w_s u)))
  /\ (forall i, 0 <= i < ir_put (w_r u) -> 0 <= arr_get (ic_outbuf (w_c u)) i < 256).

Theorem LockX_CHECKz : forall a b y u, RelH a b y u -> PCKz a b y u ->
  (forall y1, arm_CHECK y = ARun tt y1 -> exists u1, arm_CHECK u = ARun tt u1 /\ RX a b y1 u1)
  /\ (forall rc y1, arm_CHECK y = ARet rc y1 -> exists u1, arm_CHECK u = ARet rc u1 /\ RX a b y1 u1)
  /\ (forall y1, arm_CHECK y = ALeave y1 -> exists u1, arm_CHECK u = ALeave u1 /\ RX a b y1 u1).
Proof.
  intros a b y u R (Hw & Hoy & Hpu & Hfl & OB).
  assert (Wr : is_wrap (w_s y) = is_wrap (w_s u)) by (rewrite (rh_s _ _ _ _ R); reflexivity).
  rewrite !arm_CHECK_eq, <- Wr.
  destruct (Z.eqb_spec (is_wrap (w_s y)) 0) as [W0|W0]; [contradiction|]. cbn [negb].
  destruct (LockH_NEEDBITS 32 a b y u R I) as (N1 & N2 & N3).
  rewrite !chk_run.
  destruct (NEEDBITS 32 y) as [x y1 | y1 | rc y1] eqn:Ny.
  - destruct (N1 x y1 eq_refl) as (u1 & Nu & R1). rewrite Nu.
    pose proof (needbits_frame _ _ _ _ _ Ny) as (Fs & Fc & Fp & Fl & Fo).
    pose proof (needbits_frame _ _ _ _ _ Nu) as (Gs & Gc & Gp & Gl & Go).
    assert (HC : RelHC a b (acct_st y1) (acct_st u1)).
    { apply (acct_rel_z a b y1 u1 R1).
      - rewrite Fo, Fl, Fp. exact Hoy.
      - rewrite Gp. exact Hpu.
      - rewrite Fs, Gs. exact Hfl.
      - rewrite Gc, Gp. exact OB. }
    destruct (LockHC_ck_rest a b _ _ HC I) as (C1 & C2 & C3).
    destruct (ck_rest (acct_st y1)) as [ok y2 | y2 | rc y2] eqn:Cy.
    + destruct (C1 ok y2 eq_refl) as (u2 & Cu & R2). rewrite Cu.
      destruct (LockHC_Kck ok a b y2 u2 R2 I) as (K1 & K2 & K3).
      split; [| split].
      * intros y3 E. destruct (K1 tt y3 E) as (u3 & Eu & R3). exists u3. split; [exact Eu | right; exact R3].
      * intros rc y3 E. destruct (K2 rc y3 E) as (u3 & Eu & R3). exists u3. split; [exact Eu | right; exact R3].
      * intros y3 E. destruct (K3 y3 E) as (u3 & Eu & R3). exists u3. split; [exact Eu | right; exact R3].
    + destruct (C3 y2 eq_refl) as (u2 & Cu & R2). rewrite Cu.
      split; [| split]; [intros y3 E; discriminate E | intros rc y3 E; discriminate E |].
      intros y3 E. injection E as <-. exists u2. split; [reflexivity | right; exact R2].
    + destruct (C2 rc y2 eq_refl) as (u2 & Cu & R2). rewrite Cu.
      split; [| split]; [intros y3 E; discriminate E | | intros y3 E; discriminate E].
      intros rc' y3 E. injection E as <- <-. exists u2. split; [reflexivity | right; exact R2].
  - destruct (N3 y1 eq_refl) as (u1 & Nu & R1). rewrite Nu.
    split; [| split]; [intros y3 E; discriminate E | intros rc y3 E; discriminate E |].
    intros y3 E. injection E as <-. exists u1. split; [reflexivity | left; exact R1].
  - destruct (N2 rc y1 eq_refl) as (u1 & Nu & R1). rewrite Nu.
    split; [| split]; [intros y3 E; discriminate E | | intros y3 E; discriminate E].
    intros rc' y3 E. injection E as <- <-. exists u1. split; [reflexivity | left; exact R1].
Qed.

(** ** Raw CHECK: nothing read, LENGTH, then DONE's leave *)

Definition W0 : Z -> Z -> iw -> Prop := fun _ _ y => is_wrap (w_s y) = 0.

Lemma gsb : forall {A B} (f : inflate_state -> A) (k : A -> AM B) w, abind (gs f) k w = k (f (w_s w)) w.
Proof. reflexivity. Qed.

Lemma LockH_LENGTH0 : LockH W0 arm_LENGTH.
Proof.
  intros a b y u R Py. unfold W0 in Py.
  assert (Wu : is_wrap (w_s y) = is_wrap (w_s u)) by (rewrite (rh_s _ _ _ _ R); reflexivity).
  assert (Ey : arm_LENGTH y = abind (set_mode DONE) (fun _ => arm_DONE) y).
  { unfold arm_LENGTH. rewrite gsb. cbv beta. rewrite Py. reflexivity. }
  assert (Eu : arm_LENGTH u = abind (set_mode DONE) (fun _ => arm_DONE) u).
  { unfold arm_LENGTH. rewrite gsb. cbv beta. rewrite <- Wu, Py. reflexivity. }
  rewrite Ey, Eu.
  exact (LockH_bind T3 (set_mode DONE) (fun _ => arm_DONE) (LockH_set_mode DONE) (fun _ _ _ _ _ H _ => H)
           (fun _ => LockH_DONE) a b y u R I).
Qed.

Lemma LockH_CHECK0 : LockH W0 arm_CHECK.
Proof.
  intros a b y u R Py. unfold W0 in Py.
  assert (Wu : is_wrap (w_s y) = is_wrap (w_s u)) by (rewrite (rh_s _ _ _ _ R); reflexivity).
  assert (Ey : arm_CHECK y = abind (set_mode LENGTH) (fun _ => arm_LENGTH) y).
  { rewrite arm_CHECK_eq, Py. reflexivity. }
  assert (Eu : arm_CHECK u = abind (set_mode LENGTH) (fun _ => arm_LENGTH) u).
  { rewrite arm_CHECK_eq, <- Wu, Py. reflexivity. }
  rewrite Ey, Eu.
  refine (LockH_bind W0 (set_mode LENGTH) (fun _ => arm_LENGTH)
            (LockH_weak T3 W0 _ (fun _ _ _ _ => I) (LockH_set_mode LENGTH)) _ (fun _ => LockH_LENGTH0) a b y u R Py).
  intros a' b' y' x y1 H E. cbv [set_mode us] in E. injection E as _ <-. exact H.
Qed.

(** ** The dictionary modes, before any output *)

Lemma patch_hb_gen : forall su sy h1 b1 h2 b2,
  iset_bits (iset_hold (patch su sy) h1) b1 = patch (iset_bits (iset_hold su h2) b2) (iset_bits (iset_hold sy h1) b1).
Proof. intros su sy h1 b1 h2 b2. destruct su, sy. reflexivity. Qed.

Lemma LockH_RESTORE : forall P, LockH P (amodify RESTORE).
Proof.
  intros P a b y u R _. unfold amodify. split; [| split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  destruct y as [sy cy ry], u as [su cu ru].
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  cbn [w_s w_c w_r] in *. unfold RESTORE. cbn [w_s w_c w_r].
  constructor; cbn [w_s w_c w_r]; try assumption.
  rewrite Rs at 1. apply patch_hb_gen.
Qed.

Lemma LockH_DICT0 : forall fl, LockH B0 (arm_DICT ivar_slow fl).
Proof.
  intros fl. unfold arm_DICT. apply LockH_gs_dep0; [gsd0_side | intros s].
  apply LockH_if.
  - (* [14] zlib 1.4 DICT: RESTORE, then total_in += in - avail_in, then Z_NEED_DICT.  gr hands back registers RelH
       lets differ, so the three steps are taken as one: RelH holds after RESTORE (LockH_RESTORE) and has no
       total_in field, so the total_in write keeps it *)
    intros a b y u R Py.
    destruct (LockH_RESTORE B0 a b y u R Py) as (HR & _ & _).
    destruct (HR tt (RESTORE y) eq_refl) as (u1 & Eu & R1).
    cbv [amodify] in Eu. injection Eu as <-.
    split; [| split].
    + intros x y1 E. cbv [abind amodify gr uc areturn] in E. discriminate E.
    + intros rc y1 E. cbv [abind amodify gr uc areturn] in E. injection E as <- <-.
      eexists. split; [cbv [abind amodify gr uc areturn]; reflexivity|].
      destruct R1. constructor; assumption.
    + intros y1 E. cbv [abind amodify gr uc areturn] in E. discriminate E.
  - apply LockH_bind0; [apply LockH_set_adler_check0 | intros _].
    apply LockH_bind0; [apply B0_of_T3, LockH_set_mode | intros _]. apply B0_of_T3, LockH_TYPE.
Qed.

Lemma LockH_DICTID0 : forall fl, LockH B0 (arm_DICTID ivar_slow fl).
Proof.
  intros fl. unfold arm_DICTID.
  apply LockH_bind0; [apply B0_of_T3, LockH_NEEDBITS | intros _].
  apply LockH_bind0; [apply B0_of_T3, LockH_HOLD | intros h].
  apply LockH_bind0; [apply LockH_set_adler_check0 | intros _].
  apply LockH_bind0; [apply B0_of_T3, LockH_INITBITS | intros _].
  apply LockH_bind0; [apply B0_of_T3, LockH_set_mode | intros _]. apply LockH_DICT0.
Qed.

(** ** The dispatch-level forms *)

Lemma DOut_CHECKa : forall fl a b y u, RelH a b y u -> W0 a b y \/ PCKz a b y u -> DOut fl a b arm_CHECK y u.
Proof.
  intros fl a b y u R [P | P].
  - exact (DOut_LockH W0 fl _ a b y u LockH_CHECK0 R P).
  - destruct (LockX_CHECKz a b y u R P) as (H1 & H2 & H3). split; [|split].
    + intros y1 E. destruct (H1 y1 E) as (u1 & Eu & [R1 | R1]); exists u1; split; try exact Eu.
      * left. apply Rel2_of, R1.
      * right. exact R1.
    + exact H2.
    + exact H3.
Qed.

Lemma DOut_DICTID : forall fl a b y u, RelH a b y u -> b = 0 -> DOut fl a b (arm_DICTID ivar_slow fl) y u.
Proof. intros fl a b y u R Hb. exact (DOut_LockH B0 fl _ a b y u (LockH_DICTID0 fl) R Hb). Qed.

Lemma DOut_DICT : forall fl a b y u, RelH a b y u -> b = 0 -> DOut fl a b (arm_DICT ivar_slow fl) y u.
Proof. intros fl a b y u R Hb. exact (DOut_LockH B0 fl _ a b y u (LockH_DICT0 fl) R Hb). Qed.

End RtBudS.
