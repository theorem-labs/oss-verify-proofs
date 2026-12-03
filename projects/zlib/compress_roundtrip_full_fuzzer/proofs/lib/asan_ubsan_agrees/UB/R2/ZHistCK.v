(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistCK — layer 2: CHECK's accounting takes [RelH] to [RelHC] (pc-inflate,           ; Z1's S2)

    - [acct_k K]: CHECK's middle up to [out := left], then [K]; [check_mid = acct_k ck_rest].
    - [acct_st w]: the state the accounting leaves; [acct_fields] lists it.
    - [ckv_rel]: both runs fold the same bytes into the check: [y]'s check already holds call k's [b] bytes, [u]
      folds them now (CRC-32 composition; a gzip stream has flags <> 0).
    - [acct_rel]: [RelH] before, [RelHC] after.
    - [LockX_CHECK]: the whole CHECK arm (it runs on into LENGTH and DONE): a leave in its NEEDBITS keeps [RelH],
      every other outcome ends in [RelHC]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZChecksum.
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
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** ** Arithmetic, slices, CRC-32 *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma wrap64_add_l : forall x y, wrap64 (wrap64 x + y) = wrap64 (x + y).
Proof. intros x y. rewrite !wrap64_mod. rewrite Zplus_mod_idemp_l. reflexivity. Qed.

Lemma wrap64_idem_ck : forall x, wrap64 (wrap64 x) = wrap64 x.
Proof. intros x. pose proof (wrap64_add_l x 0) as H. rewrite !Z.add_0_r in H. exact H. Qed.

Lemma icrc32_upd_app : forall c A B, (forall x, In x A -> 0 <= x < 256) ->
  icrc32_upd (icrc32_upd c A) B = icrc32_upd c (A ++ B).
Proof.
  intros c A B HA. unfold icrc32_upd, crc32_model, crc_fold. rewrite fold_left_app.
  assert (HM : 0 <= MASK32 < 4294967296) by (unfold MASK32; lia).
  assert (Hc : 0 <= Z.lxor (wrap32 c) MASK32 < 4294967296).
  { apply lxor_bound32; [| exact HM]. pose proof (wrap32_range c) as W. change (2 ^ 32) with 4294967296 in W. lia. }
  set (r := fold_left crc_step A (Z.lxor (wrap32 c) MASK32)).
  assert (Hr : 0 <= r < 4294967296).
  { unfold r. change (fold_left crc_step A (Z.lxor (wrap32 c) MASK32)) with (crc_fold (Z.lxor (wrap32 c) MASK32) A).
    apply crc_fold_range; [exact Hc | exact HA]. }
  pose proof (lxor_bound32 r MASK32 Hr HM) as Hx.
  rewrite ?(wrap32_id (Z.lxor r MASK32)) by (change (2 ^ 32) with 4294967296; lia).
  rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
Qed.

Lemma slice_nat_split : forall {A} (a : parr A) m n p,
  arr_slice_nat a p (m + n)%nat = arr_slice_nat a p m ++ arr_slice_nat a (p + Z.of_nat m) n.
Proof.
  intros A a m. induction m as [|m IH]; intros n p.
  - cbn [arr_slice_nat Nat.add app]. rewrite Z.add_0_r. reflexivity.
  - cbn [arr_slice_nat Nat.add app]. rewrite IH. replace (p + 1 + Z.of_nat m) with (p + Z.of_nat (S m)) by lia.
    reflexivity.
Qed.

Lemma slice_split : forall {A} (a : parr A) p m n, 0 <= m -> 0 <= n ->
  arr_slice a p (m + n) = arr_slice a p m ++ arr_slice a (p + m) n.
Proof.
  intros A a p m n Hm Hn. unfold arr_slice. rewrite Z2Nat.inj_add by lia. rewrite slice_nat_split.
  rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma slice_nat_shift : forall {A} (a b : parr A) d n p, (forall j, 0 <= j -> arr_get a j = arr_get b (j + d)) ->
  0 <= p -> arr_slice_nat a p n = arr_slice_nat b (p + d) n.
Proof.
  intros A a b d n. induction n as [|n IH]; intros p H Hp; cbn [arr_slice_nat]; [reflexivity|].
  rewrite (H p Hp), (IH (p + 1) H) by lia. replace (p + 1 + d) with (p + d + 1) by lia. reflexivity.
Qed.

Lemma slice_shift : forall {A} (a b : parr A) d p n, (forall j, 0 <= j -> arr_get a j = arr_get b (j + d)) ->
  0 <= p -> arr_slice a p n = arr_slice b (p + d) n.
Proof. intros A a b d p n H Hp. unfold arr_slice. apply slice_nat_shift; assumption. Qed.

Lemma slice_nat_bytes : forall (a : arr) n p, (forall i, p <= i < p + Z.of_nat n -> 0 <= arr_get a i < 256) ->
  forall x, In x (arr_slice_nat a p n) -> 0 <= x < 256.
Proof.
  intros a n. induction n as [|n IH]; intros p H x Hx; cbn [arr_slice_nat In] in Hx; [contradiction|].
  destruct Hx as [<- | Hx]; [apply H; lia|]. apply (IH (p + 1)); [| exact Hx]. intros i Hi. apply H. lia.
Qed.

Lemma slice_bytes : forall (a : arr) p n, 0 <= n -> (forall i, p <= i < p + n -> 0 <= arr_get a i < 256) ->
  forall x, In x (arr_slice a p n) -> 0 <= x < 256.
Proof. intros a p n Hn H. unfold arr_slice. apply slice_nat_bytes. intros i Hi. apply H. lia. Qed.

Lemma upd_flags : forall s s' c bs, is_flags s = is_flags s' -> UPDATE_CHECK_bytes s c bs = UPDATE_CHECK_bytes s' c bs.
Proof. intros s s' c bs E. unfold UPDATE_CHECK_bytes. rewrite E. reflexivity. Qed.

Lemma upd_crc : forall s c bs, is_flags s <> 0 -> UPDATE_CHECK_bytes s c bs = icrc32_upd c bs.
Proof.
  intros s c bs F. unfold UPDATE_CHECK_bytes. destruct (Z.eqb_spec (is_flags s) 0) as [X|X]; [contradiction | reflexivity].
Qed.

Lemma it_wrap : forall s v, is_wrap (iset_total s v) = is_wrap s. Proof. reflexivity. Qed.
Lemma ic_check_set : forall s c, is_check (iset_check s c) = c. Proof. reflexivity. Qed.
Lemma ic_total_set : forall s t c, is_total (iset_check (iset_total s t) c) = t. Proof. reflexivity. Qed.

Lemma patch_tc_gen : forall su sy t1 t2 c1 c2,
  iset_check (iset_total (patch su sy) t1) c1 = patch (iset_check (iset_total su t2) c2) (iset_check (iset_total sy t1) c1).
Proof. intros su sy t1 t2 c1 c2. destruct su, sy. reflexivity. Qed.

(** ** CHECK's middle, split at [out := left] *)

Definition acct_k (K : AM bool) : AM bool :=
  do r <- gr (fun r => r) ;
  let out := (ir_out r - ir_left r) in
  ur (fun r => irset_out r out) ;;
  uc (fun c => icset_total_out c (wrap64 (ic_total_out c + out))) ;;
  us (fun s => iset_total s (wrap64 (is_total s + out))) ;;
  do s <- gs (fun s => s) ;
  (if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
     do bytes <- (fun w => ARun (arr_slice (ic_outbuf (w_c w)) (ir_put (w_r w) - out) out) w) ;
     set_adler_check (UPDATE_CHECK_bytes s (is_check s) bytes)
   else aret tt) ;;
  ur (fun r => irset_out r (ir_left r)) ;;
  K.

Definition ck_rest : AM bool :=
  do hold <- HOLD ;
  do s <- gs (fun s => s) ;
  let v := if negb (is_flags s =? 0) then hold else ZSWAP32 hold in
  if negb (Z.land (is_wrap s) 4 =? 0) && negb (v =? is_check s)
  then go_bad MSG_incorrect_data_check ;; aret false
  else INITBITS ;; aret true.

Lemma check_mid_split : forall w, check_mid w = acct_k ck_rest w.
Proof. intros w. reflexivity. Qed.

Definition acct_st (w : iw) : iw :=
  match acct_k (aret true) w with ARun _ w' => w' | ALeave w' => w' | ARet _ w' => w' end.

Lemma acct_run : forall K w, acct_k K w = K (acct_st w).
Proof.
  intros K w. unfold acct_st, acct_k. cbv [abind gr ur uc us gs aret set_adler_check].
  destruct (negb _ && negb _); reflexivity.
Qed.

Definition ckv (w : iw) : Z :=
  if negb (Z.land (is_wrap (w_s w)) 4 =? 0) && negb ((ir_out (w_r w) - ir_left (w_r w)) =? 0)
  then UPDATE_CHECK_bytes (w_s w) (is_check (w_s w))
         (arr_slice (ic_outbuf (w_c w)) (ir_put (w_r w) - (ir_out (w_r w) - ir_left (w_r w)))
            ((ir_out (w_r w) - ir_left (w_r w))))
  else is_check (w_s w).

Lemma acct_fields : forall w,
  w_s (acct_st w) = iset_check (iset_total (w_s w) (wrap64 (is_total (w_s w) + (ir_out (w_r w) - ir_left (w_r w)))))
                      (ckv w)
  /\ w_r (acct_st w) = irset_out (irset_out (w_r w) ((ir_out (w_r w) - ir_left (w_r w)))) (ir_left (w_r w))
  /\ ic_input (w_c (acct_st w)) = ic_input (w_c w) /\ ic_outbuf (w_c (acct_st w)) = ic_outbuf (w_c w)
  /\ ic_msg (w_c (acct_st w)) = ic_msg (w_c w)
  /\ ic_total_out (w_c (acct_st w)) = wrap64 (ic_total_out (w_c w) + (ir_out (w_r w) - ir_left (w_r w))).
Proof.
  intros w. unfold acct_st, acct_k, ckv. cbv [abind gr ur uc us gs aret set_adler_check].
  cbn [w_s w_c w_r wset_s wset_c wset_r]. rewrite it_wrap.
  destruct (negb (Z.land (is_wrap (w_s w)) 4 =? 0) && negb ((ir_out (w_r w) - ir_left (w_r w)) =? 0));
    cbv beta iota; cbn [w_s w_c w_r wset_s wset_c wset_r].
  - repeat split.
  - split; [destruct (w_s w); reflexivity | repeat split].
Qed.

(** ** The check: both runs fold the same bytes *)

Lemma ckv_rel : forall a b y u, RelH a b y u ->
  ir_out (w_r y) - ir_left (w_r y) = ir_put (w_r y) -> ir_put (w_r u) < 2 ^ 64 ->
  (b = 0 \/ is_flags (w_s y) <> 0) ->
  (forall i, 0 <= i < b -> 0 <= arr_get (ic_outbuf (w_c u)) i < 256) ->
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
  - destruct Hfl as [Hfl | Hfl]; [contradiction|]. rewrite Fl in Hfl. cbn [negb].
    rewrite !(upd_crc (w_s u) _ _ Hfl).
    destruct (Z.eqb_spec (ir_put (w_r u)) 0) as [P0|P0]; [lia|]. cbn [negb].
    destruct (Z.eqb_spec (ir_put (w_r y)) 0) as [Q0|Q0]; cbn [negb].
    + replace (ir_put (w_r u)) with b by lia. reflexivity.
    + rewrite icrc32_upd_app.
      2: { apply slice_bytes; [lia|]. intros i Hi. apply OB. lia. }
      rewrite (slice_shift (ic_outbuf (w_c y)) (ic_outbuf (w_c u)) b 0 (ir_put (w_r y))) by (try exact Rob; lia).
      rewrite Z.add_0_l, <- slice_split by lia. f_equal. f_equal. lia.
Qed.

(** ** [RelH] before the accounting, [RelHC] after *)

Lemma acct_rel : forall a b y u, RelH a b y u ->
  ir_out (w_r y) - ir_left (w_r y) = ir_put (w_r y) -> ir_put (w_r u) < 2 ^ 64 ->
  (b = 0 \/ is_flags (w_s y) <> 0) ->
  (forall i, 0 <= i < b -> 0 <= arr_get (ic_outbuf (w_c u)) i < 256) ->
  RelHC a b (acct_st y) (acct_st u).
Proof.
  intros a b y u R Hoy Hpu Hfl OB.
  pose proof (ckv_rel a b y u R Hoy Hpu Hfl OB) as CK.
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

(** ** The rest of CHECK, after the accounting *)

Lemma LockHC_ck_rest : LockHC T3 ck_rest.
Proof.
  unfold ck_rest. apply LockHC_bindT; [apply LockHC_HOLD | intros hold].
  apply LockHC_gs_dep.
  - intros s T E1 E2. cbv beta. rewrite pt_check, E1. reflexivity.
  - intros s. cbv zeta. apply LockHC_if.
    + apply LockHC_bindT; [apply LockHC_go_bad | intros _; apply LockHC_ret].
    + apply LockHC_bindT; [apply LockHC_INITBITS | intros _; apply LockHC_ret].
Qed.

Definition Kck (ok : bool) : AM unit := if ok then set_mode LENGTH ;; arm_LENGTH else aret tt.

Lemma LockHC_Kck : forall ok, LockHC T3 (Kck ok).
Proof.
  intros ok. unfold Kck. apply LockHC_if; [| apply LockHC_ret].
  apply LockHC_bindT; [apply LockHC_set_mode | intros _; apply LockHC_LENGTH].
Qed.

Definition RX (a b : Z) (y u : iw) : Prop := RelH a b y u \/ RelHC a b y u.

Definition PCK (a b : Z) (y u : iw) : Prop :=
  is_wrap (w_s y) <> 0 /\ ir_out (w_r y) - ir_left (w_r y) = ir_put (w_r y) /\ ir_put (w_r u) < 2 ^ 64
  /\ (b = 0 \/ is_flags (w_s y) <> 0)
  /\ (forall i, 0 <= i < b -> 0 <= arr_get (ic_outbuf (w_c u)) i < 256).

Lemma arm_CHECK_eq : forall w, arm_CHECK w =
  abind (if negb (is_wrap (w_s w) =? 0) then (NEEDBITS 32 ;; check_mid) else aret true) Kck w.
Proof. intros w. reflexivity. Qed.

Lemma chk_run : forall w, abind (NEEDBITS 32 ;; check_mid) Kck w =
  match NEEDBITS 32 w with
  | ARun _ w1 => match ck_rest (acct_st w1) with ARun ok w2 => Kck ok w2 | ALeave w2 => ALeave w2
                 | ARet rc w2 => ARet rc w2 end
  | ALeave w1 => ALeave w1
  | ARet rc w1 => ARet rc w1
  end.
Proof.
  intros w. unfold abind. cbv beta. destruct (NEEDBITS 32 w) as [x w1 | w1 | rc w1]; [| reflexivity | reflexivity].
  rewrite check_mid_split, acct_run. reflexivity.
Qed.

Theorem LockX_CHECK : forall a b y u, RelH a b y u -> PCK a b y u ->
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
    { apply (acct_rel a b y1 u1 R1).
      - rewrite Fo, Fl, Fp. exact Hoy.
      - rewrite Gp. exact Hpu.
      - rewrite Fs. exact Hfl.
      - rewrite Gc. exact OB. }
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

End RtBudS.
