(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel MRelU MRelO MRelW MRelL MRelR MRelRA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* The invariant between calls and the calls' frames                         *)
(* ------------------------------------------------------------------------- *)

(** gzopen's handle (gz_reset): no seek request and no input (lps-gzio-model's A0). *)
Definition A0o {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop :=
  match f with Some g => g_seek g = 0 /\ s_ain (g_strm g) = 0 | None => True end.

Definition B0o {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop :=
  match f with
  | Some g => (g_seek g = 0 /\ s_ain (g_strm g) = 0) /\ in_user g = false /\ soff g = 0 /\ 0 <= g_size g
  | None => True
  end.

(** GzM/MRelWA's IOK (zlib 1.4), on a write handle: next_in points into [in] and the pending input lies in its
    first half ([ins]).  It does not name the error, so it survives gzclearerr. *)
Definition IOKo {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop :=
  match f with
  | Some g => g_mode g = GZ_WRITE -> in_user g = false /\ ins g
  | None => True
  end.

(** The invariants before the first and the second operation. *)
Definition INV1 {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop := RKo f /\ B0o f.
Definition INV2 {ptr DS IS} (f : option (gzst ptr DS IS)) : Prop := RKo f /\ IOKo f.
Arguments INV1 : simpl never.
Arguments INV2 : simpl never.

Lemma B0o_IOKo : forall {ptr DS IS} (f : option (gzst ptr DS IS)), B0o f -> IOKo f.
Proof.
  intros ptr DS IS [g|] A; cbn [B0o IOKo] in *; [|exact I].
  destruct A as [[_ Ea] (Eu & Eo & Hs)]. intros _. split; [exact Eu|]. unfold ins. rewrite Eo, Ea. lia.
Qed.

Lemma rd_IOKo : forall {ptr DS IS} (g : gzst ptr DS IS), g_mode g = GZ_READ -> IOKo (Some g).
Proof. intros ptr DS IS g E W. exfalso. rewrite E in W. unfold GZ_READ, GZ_WRITE in W. lia. Qed.

Lemma B0o_A0o : forall {ptr DS IS} (f : option (gzst ptr DS IS)), B0o f -> A0o f.
Proof. intros ptr DS IS [g|] A; cbn [B0o A0o] in *; [exact (proj1 A) | exact I]. Qed.

(** A write call's frame: the mode kept, and a read handle unchanged. *)
Definition HF {ptr DS IS} (f f' : option (gzst ptr DS IS)) : Prop :=
  match f, f' with
  | Some g, Some g' => g_mode g' = g_mode g /\ (g_mode g = GZ_READ -> g' = g)
  | None, Some _ => False
  | _, None => True
  end.

(** A lib call's frame: the mode kept, and a handle that is not a read handle keeps its stream. *)
Definition SF {ptr DS IS} (f f' : option (gzst ptr DS IS)) : Prop :=
  match f, f' with
  | Some g, Some g' => g_mode g' = g_mode g /\ (g_mode g <> GZ_READ -> g_strm g' = g_strm g)
  | None, Some _ => False
  | _, None => True
  end.

Lemma RKo_HF : forall {ptr DS IS} (f f' : option (gzst ptr DS IS)), RKo f -> HF f f' -> RKo f'.
Proof.
  intros ptr DS IS [g|] [g'|] K H; cbn in *; try exact I; try contradiction.
  destruct H as [Em Ei]. unfold RKm in *. intros Hm. rewrite Em in Hm. rewrite (Ei Hm). exact (K Hm).
Qed.

(** IOK after a lib or a read call as the first operation: a read handle owes none, any other keeps its stream. *)
Lemma IOKo_SF : forall {p1 p2 DS1 DS2 IS1 IS2} (RD : DS1 -> DS2 -> Prop) (RI : IS1 -> IS2 -> Prop)
  (f f' : option (gzst p1 DS1 IS1)) (f2' : option (gzst p2 DS2 IS2)),
  SF f f' -> B0o f -> Ropt (RG RD RI) f' f2' -> IOKo f'.
Proof.
  intros p1 p2 DS1 DS2 IS1 IS2 RD RI [g|] [g'|] f2' H A HR; cbn [SF B0o] in *; try exact I; try contradiction.
  destruct f2' as [g2'|]; cbn [Ropt] in HR; [|contradiction].
  destruct H as [Em Es]. destruct A as [[_ Ea] (Eu & Eo & _)].
  destruct (Z.eq_dec (g_mode g) GZ_READ) as [E|E].
  - apply rd_IOKo. congruence.
  - (* the stream is kept; the size is the result's, not negative by its WF *)
    pose proof (wf_size _ (rg_wf _ _ _ _ HR)) as Hs. specialize (Es E). cbn [IOKo]. intros _.
    unfold ins, in_user, soff in *. rewrite Es. split; [exact Eu | rewrite Eo, Ea; lia].
Qed.

Lemma IOKo_HR : forall {ptr DS IS} (f f' : option (gzst ptr DS IS)), HR f f' -> B0o f -> IOKo f'.
Proof.
  intros ptr DS IS [g|] [g'|] H A; cbn [HR] in *; try exact I; try contradiction.
  destruct H as [Em Ei]. destruct (Z.eq_dec (g_mode g) GZ_READ) as [E|E].
  - apply rd_IOKo. congruence.
  - rewrite (Ei E). exact (B0o_IOKo (Some g) A).
Qed.

Lemma INV2_None : forall {ptr DS IS}, @INV2 ptr DS IS None.
Proof. intros. split; exact I. Qed.

(** The operands the calls need bounded, as the decoder gives them. *)
Definition op_ok (o : gop) : Prop :=
  match o with
  | GRead sz => 0 <= sz
  | GFwrite sz n v => 1 <= sz <= 16 /\ 1 <= n <= 16 /\ v_size v = sz * n
  | GBuffer sz => sz < 2 ^ 30
  | _ => True
  end.

Lemma fw_len : forall sz n (s : list Z), 1 <= sz <= 16 -> 1 <= n <= 16 -> zlen s = sz * n ->
  (n * sz) mod 2 ^ 64 <= zlen s.
Proof.
  intros sz n s Hs Hn E. assert (B : 0 <= n * sz <= 256) by nia.
  rewrite Z.mod_small by (change (2 ^ 64) with 18446744073709551616; lia). nia.
Qed.

(** ... and at most 256 bytes, so below 2^31 (lps-gzio-model's R_gzfwrite premise). *)
Lemma fw_len31 : forall sz n, 1 <= sz <= 16 -> 1 <= n <= 16 -> (n * sz) mod 2 ^ 64 < 2 ^ 31.
Proof.
  intros sz n Hs Hn. assert (B : 0 <= n * sz <= 256) by nia.
  rewrite Z.mod_small by (change (2 ^ 64) with 18446744073709551616; lia). change (2 ^ 31) with 2147483648. lia.
Qed.

(** The decoder gives them, on an input of bytes. *)
Lemma byte_map_rest : forall (P : Z -> Prop) f dflt d, Forall P d -> Forall P (snd (byte_map f dflt d)).
Proof. intros P f dflt [|b d] H; cbn; [exact H | inversion H; assumption]. Qed.

Lemma byte_or_nonneg : forall dflt d, 0 <= dflt -> Forall (fun b => 0 <= b < 256) d -> 0 <= fst (byte_or dflt d).
Proof. intros dflt [|b d] Hd H; cbn; [exact Hd | inversion H as [|? ? Hb ?]; exact (proj1 Hb)]. Qed.

Lemma size16_or8_rng : forall d, 1 <= fst (size16_or8 d) <= 16.
Proof.
  intros [|b d]; cbn; [lia|]. change 15 with (Z.ones 4). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound b (2 ^ 4) ltac:(lia)). change (2 ^ 4) with 16 in *. lia.
Qed.

(** gzbuffer's decoded size, a byte with its low bit set, stays a byte (GzM/MHarness's lor1_byte), so it is below
    2^30. *)
Lemma lor1_byteH : forall x, 0 <= x < 256 -> 0 <= Z.lor x 1 < 256.
Proof.
  intros x Hx. assert (H0 : 0 <= Z.lor x 1) by (apply Z.lor_nonneg; lia). split; [exact H0|].
  destruct (Z.eq_dec (Z.lor x 1) 0) as [E|E]; [lia|].
  change 256 with (2 ^ 8). apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
  assert (Hl : Z.log2 x < 8).
  { destruct (Z.eq_dec x 0) as [->|Hne]; [reflexivity|]. apply Z.log2_lt_pow2; [lia| change (2 ^ 8) with 256; lia]. }
  change (Z.log2 1) with 0. lia.
Qed.

Lemma byte_map_lor1 : forall d, Forall (fun b => 0 <= b < 256) d ->
  fst (byte_map (fun b => Z.lor b 1) 128 d) < 2 ^ 30.
Proof.
  intros [|b d] H; cbn; [reflexivity|]. inversion H as [|? ? Hb ?]; subst.
  pose proof (lor1_byteH b Hb) as L. first [lia | (change (2 ^ 30) with 1073741824; lia)].
Qed.

Lemma dec_op_body_ok : forall sel d, Forall (fun b => 0 <= b < 256) d ->
  op_ok (fst (dec_op_body sel d)) /\ Forall (fun b => 0 <= b < 256) (snd (dec_op_body sel d)).
Proof.
  intros sel d Hd. unfold dec_op_body.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x eqn:? end; cbn [fst snd op_ok].
  all: repeat match goal with
         | H : byte_or ?f ?l = (_, _) |- _ =>
             let B := fresh "B" in let N := fresh "N" in
             pose proof (byte_map_rest (fun b => 0 <= b < 256) (fun b => b) f l) as B;
             pose proof (fun Hl => byte_or_nonneg f l ltac:(lia) Hl) as N; unfold byte_or in H, N;
             rewrite H in B, N; cbn [fst snd] in B, N; clear H
         | H : byte_map (fun b => Z.lor b 1) ?f ?l = (_, _) |- _ =>
             let B := fresh "B" in let L := fresh "L" in
             pose proof (byte_map_rest (fun b => 0 <= b < 256) (fun b => Z.lor b 1) f l) as B;
             pose proof (byte_map_lor1 l) as L; rewrite H in B, L; cbn [fst snd] in B, L; clear H
         | H : byte_map ?g ?f ?l = (_, _) |- _ =>
             let B := fresh "B" in
             pose proof (byte_map_rest (fun b => 0 <= b < 256) g f l) as B; rewrite H in B; cbn [snd] in B; clear H
         | H : size16_or8 ?l = (_, _) |- _ =>
             let B := fresh "B" in let R := fresh "R" in
             pose proof (byte_map_rest (fun b => 0 <= b < 256) (fun b => Z.land b 15 + 1) 8 l) as B;
             pose proof (size16_or8_rng l) as R; unfold size16_or8 in H, R; rewrite H in B, R; cbn [fst snd] in B, R;
             clear H
         end.
  all: repeat match goal with H : Forall _ ?l -> _ |- _ => specialize (H ltac:(assumption)) end.
  all: first [ (split; [exact I | assumption])
             | (split; [cbn [v_size vla_peek]; lia | assumption])
             | (split; [assumption | assumption]) ].
Qed.

Lemma dec_plan_ok : forall d, Forall (fun b => 0 <= b < 256) d -> Forall op_ok (p_ops (dec_plan d)).
Proof.
  intros d Hd. unfold dec_plan.
  assert (Hm : Forall (fun b => 0 <= b < 256) (snd (dec_mode d))).
  { destruct d as [|b d']; cbn; [constructor | inversion Hd; assumption]. }
  destruct (dec_mode d) as [mv d1] eqn:Em. try rewrite Em in Hm. cbn [snd] in Hm.
  destruct d1 as [|b1 d1']; cbn [dec_op p_ops]; [constructor|].
  inversion Hm as [|? ? Hb1 Hd1']; subst.
  pose proof (dec_op_body_ok (b1 mod 26) d1' Hd1') as K1.
  destruct (dec_op_body (b1 mod 26) d1') as [o1 d2] eqn:E1. try rewrite E1 in K1. cbn [fst snd] in K1.
  destruct K1 as [Ok1 R1].
  destruct d2 as [|b2 d2']; cbn [dec_op p_ops]; [constructor; [exact Ok1 | constructor]|].
  inversion R1 as [|? ? Hb2 Hd2']; subst.
  pose proof (dec_op_body_ok (b2 mod 26) d2' Hd2') as K2.
  destruct (dec_op_body (b2 mod 26) d2') as [o2 d3] eqn:E2. try rewrite E2 in K2. cbn [fst snd p_ops] in *.
  destruct K2 as [Ok2 _].
  constructor; [exact Ok1 | constructor; [exact Ok2 | constructor]].
Qed.

(** At most two operations. *)
Lemma dec_plan_len : forall d, (length (p_ops (dec_plan d)) <= 2)%nat.
Proof.
  intros d. unfold dec_plan. destruct (dec_mode d) as [mv d1]. cbv beta iota.
  destruct (dec_op d1) as [[o1 d2]|]; cbv beta iota; [destruct (dec_op d2) as [[o2 d3]|]; cbv beta iota|];
    cbn [p_ops length]; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Tactics                                                                   *)
(* ------------------------------------------------------------------------- *)

(** next_in of gz_reset's result, through its source equation (the handle gz_open built points at the start of [in]). *)
Ltac rsrcH :=
  unfold in_user, soff;
  repeat match goal with H : s_src (g_strm ?a) = _ |- context [s_src (g_strm ?a)] => rewrite H end;
  try gsimp; cbn; first [reflexivity | lia].
Ltac rsizeH :=
  match goal with H : MRel.RG _ _ ?a _ |- 0 <= g_size ?a => exact (proj1 (wf_size _ (rg_wf _ _ _ _ H))) end.

(** [B0o] of gzopen's result: [A0o]'s two parts from gz_reset's post, next_in from its source, the size from WF. *)
Ltac ra0H :=
  lazymatch goal with
  | |- B0o _ =>
      cbn [B0o fst snd];
      first [ exact I
            | (split; [first [assumption | (split; assumption)]
                      | split; [rsrcH | split; [rsrcH | rsizeH]]]) ]
  end.

(** gz_reset keeps the stream's source: through the setters and gz_error's frame. *)
Ltac rsrceqH :=
  lazymatch goal with
  | |- s_src (g_strm _) = s_src (g_strm _) =>
      try gsimp;
      first [ reflexivity | assumption
            | (unfold efr, strm_eq in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
               repeat match goal with H : _ |- _ => progress gsimp_in H end; gsimp; congruence) ]
  end.

(** gz_reset's [seek = 0]: through the setters after it and gz_error's frame. *)
Ltac rseekH :=
  lazymatch goal with
  | |- g_seek _ = 0 =>
      try gsimp;
      first [ reflexivity | assumption
            | (match goal with H : g_seek ?a = _ |- g_seek ?a = 0 => rewrite H; try gsimp; reflexivity end) ]
  end.

(** [SF] of a result: the mode and the stream by computation or from gz_error's frame; in a read branch the second
    part is void.  Also its two parts, once the walker has unfolded it. *)
Ltac rstrmH :=
  let Hn := fresh "Hn" in intros Hn; gsimp;
  first [ reflexivity | assumption
        | (unfold efr, strm_eq in *; repeat match goal with H : _ /\ _ |- _ => destruct H end; gsimp; congruence)
        | (exfalso; apply Hn; rand; rtests; repeat match goal with H : _ |- _ => progress gsimp_in H end;
           first [ assumption | congruence | (apply not_reading_false; assumption) ]) ].
Ltac rsfH :=
  lazymatch goal with
  | |- SF _ _ => cbn [SF fst snd]; first [ exact I | (split; [rmodeEqA | rstrmH]) ]
  | |- g_mode _ = g_mode _ => rmodeEqA
  | |- g_mode _ <> GZ_READ -> g_strm _ = g_strm _ => rstrmH
  end.

(** [RK] of a state gz_open built (a record literal under setters: size 0, no zlib state, next_in in [in], LOOK). *)
Ltac rkLit :=
  unfold RK, ilen, olen, nodef, infsz, hsz; cbn; repeat split; intros;
  first [ lia | reflexivity | congruence | discriminate | contradiction ].

(** [INV1] of a result: from the hypotheses, or its two parts. *)
Ltac rinvL :=
  lazymatch goal with
  | |- INV1 _ => first [ assumption | (unfold INV1; split; [first [assumption | rkoA] | ra0H]) ]
  end.

(** [RKm] of a handle that is not a read handle (the mode kept from one that is not). *)
Ltac rnotreadH :=
  lazymatch goal with
  | |- RKm _ =>
      unfold RKm; let Hm' := fresh "Hm'" in intros Hm'; exfalso;
      unfold efr, strm_eq in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
      repeat match goal with H : _ |- _ => progress gsimp_in H end; gsimp;
      first [ congruence | (rtests; congruence) ]
  end.

(** The end of a lib walk. *)
(** x.pos = 0 after gz_reset; after gzrewind_st unless it failed. *)
Ltac rpos0H :=
  lazymatch goal with
  | |- _ <> -1 -> x_pos (g_x _) = 0 =>
      let Hn := fresh "Hn" in intros Hn;
      first [ assumption | (exfalso; apply Hn; reflexivity) | (try gsimp; first [reflexivity | assumption]) ]
  | |- x_pos (g_x _) = 0 => try gsimp; first [ reflexivity | assumption ]
  end.

Ltac rfinH := rtests; rmp; cbv beta; cbn [fst snd] in *;
  repeat match goal with |- _ /\ _ => split end;
  first [ rinvL | rsfH | ra0H | rseekH | rsrceqH | rpos0H | rkoA | (unfold RKm; intros ?; rkA) | rnotreadH | rfinR | rfinL ].

(* ------------------------------------------------------------------------- *)
(* The lib calls, with [RKo] and [SF]                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* gzseek64 from the absolute position on (zlib 1.4)                         *)
(* ------------------------------------------------------------------------- *)

Section SeekTail.
Context {M : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops M ptr DS IS.
Local Notation G := (gzst ptr DS IS).
Local Notation ret := (gret ops).
Local Notation "x <- m ;; k" := (gbind ops m (fun x => k))
  (at level 61, m at next level, right associativity).
Local Notation "' p <- m ;; k" := (gbind ops m (fun x => match x with p => k end))
  (at level 61, p pattern, m at next level, right associativity).

(** Gz/GzLib's gzseek64 after its tests on the position ([pos]: the absolute position asked for). *)
Definition gzsk_tail (g : G) (pos : Z) : M (option G * Z)%type :=
  if (g_mode g =? GZ_READ) && (g_how g =? COPY) then
    r <- c_lseek ops (g_fd g) (pos - x_pos (g_x g) - x_have (g_x g)) SEEK_CUR ;;
    match r with
    | inr _ => ret (Some g, -1)
    | inl _ =>
        g2 <- gz_error ops (set_skip14 0 (set_past 0 (set_eof 0 (set_have 0 g)))) Z_OK None ;;
        ret (Some (set_pos pos (set_ain 0 g2)), pos)
    end
  else
    '(g2, ok) <-
      (if pos <? x_pos (g_x g) then
         if negb (g_mode g =? GZ_READ) then ret (g, false)
         else '(g', r) <- gzrewind_st ops g ;; ret (g', negb (r =? -1))
       else ret (g, true)) ;;
    if negb ok then ret (Some g2, -1)
    else
      let off2 := pos - x_pos (g_x g2) in
      let '(g3, off3) :=
        if g_mode g2 =? GZ_READ then
          let n := if x_have (g_x g2) >? off2 then off2 else x_have (g_x g2) in
          (set_pos (x_pos (g_x g2) + n) (set_xnext (x_next (g_x g2) + n) (set_have (x_have (g_x g2) - n) g2)),
           off2 - n)
        else (g2, off2) in
      ret (Some (set_skip14 off3 g3), pos).

Lemma gzseek64_tail : forall f offset whence, gzseek64 ops f offset whence =
  match f with
  | None => ret (None, -1)
  | Some g =>
      if not_rw g then ret (Some g, -1)
      else if negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) then ret (Some g, -1)
      else if negb ((whence =? SEEK_SET) || (whence =? SEEK_CUR)) then ret (Some g, -1)
      else
        let pos0 := if whence =? SEEK_SET then 0
                    else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g) in
        if (0 <? pos0) && (offset >? GZ_OFF_MAX - pos0) then ret (Some g, -1)
        else if offset <? - pos0 then ret (Some g, -1)
        else if (x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + offset) then ret (Some g, -1)
        else gzsk_tail g (pos0 + offset)
  end.
Proof. reflexivity. Qed.

End SeekTail.

Arguments gzsk_tail : simpl never.

Section Harness.
Context {M1 M2 : Type -> Type} {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Context {ops1 : gz_ops M1 p1 DS1 IS1} {ops2 : gz_ops M2 p2 DS2 IS2}.
Context {RD : DS1 -> DS2 -> Prop} {RI : IS1 -> IS2 -> Prop}.
Context {RM : forall A B, (A -> B -> Prop) -> M1 A -> M2 B -> Prop}.
Arguments RM {A B}.
Variable RH : RelHyps ops1 ops2 RD RI (@RM).
Variable gfuel : nat.
Variables (hops1 : h_ops M1) (hops2 : h_ops M2).
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).
Local Notation RGo := (RGo RD RI).

Local Ltac rpremH := first [ assumption | rsideA | rkoA | rkA | (unfold RKm; intros ?; rkLit) ].

Local Ltac rcL :=
  let H := rh_of in
  first [ match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_kne RH); [rsideA | rsideA | rsideA | exact Hn]
          end
        | eapply (R_gz_error_kf RH); rsideA
        | eapply (R_c_open H); rsideA
        | apply (rh_fcntl _ _ _ _ _ H)
        | rcR0 ].

(** gz_reset's gz_error(state, Z_OK, NULL): its frame with the seek request kept. *)
Local Ltac rcLs := first [ eapply (R_gz_error_ks RH); rsideA | rcL ].

Lemma R_gz_reset_k : forall (g1 : G1) (g2 : G2), RG g1 g2 -> RKm g1 ->
  RM (fun h1 h2 => RG h1 h2 /\ RKm h1 /\ g_mode h1 = g_mode g1 /\ s_ain (g_strm h1) = 0 /\ g_seek h1 = 0
                   /\ s_src (g_strm h1) = s_src (g_strm g1) /\ x_pos (g_x h1) = 0)
     (gz_reset ops1 g1) (gz_reset ops2 g2).
Proof.
  intros g1 g2 H K. unfold gz_reset. cbv zeta. gsimp.
  try rewrite <- (rc_mode _ _ (rg_c _ _ _ _ H)).
  destruct (g_mode g1 =? GZ_READ) eqn:Em.
  - apply Z.eqb_eq in Em. pose proof (K Em) as K'. clear K. rwalk rcLs nrm0.
    all: try rfinH.
    all: rdbg.
  - apply Z.eqb_neq in Em. rwalk rcLs nrm0.
    all: try rfinH.
    all: rdbg.
Qed.

Local Ltac rcL2 := first [ eapply R_gz_reset_k; rpremH | rcL ].

Lemma R_gz_open_k : forall path fd mode, open_pathb path = true ->
  RM (fun f1 f2 => RGo f1 f2 /\ INV1 f1) (gz_open ops1 path fd mode) (gz_open ops2 path fd mode).
Proof.
  intros path fd mode Hpo. unfold gz_open. rwalk rcL2 nrm_L.
  all: try rfinH.
  all: rdbg.
Qed.

Lemma R_gzbuffer_k : forall (f1 : option G1) (f2 : option G2) size, RGo f1 f2 -> RKo f1 -> size < 2 ^ 30 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1) /\ SF f1 (fst r1)) (gzbuffer ops1 f1 size) (gzbuffer ops2 f2 size).
Proof.
  intros f1 f2 size H K Hsz. unfold gzbuffer. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K.
  all: rwalk rcL2 nrm_L; try rfinH; rdbg.
Qed.

Lemma R_gzrewind_st_k : forall (g1 : G1) (g2 : G2), RG g1 g2 -> RKm g1 ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ RKm (fst r1) /\ SF (Some g1) (Some (fst r1))
                   /\ (snd r1 <> -1 -> x_pos (g_x (fst r1)) = 0))
     (gzrewind_st ops1 g1) (gzrewind_st ops2 g2).
Proof.
  intros g1 g2 H K. unfold gzrewind_st. rwalk rcL2 nrm_L.
  all: try rfinH.
  all: rdbg.
Qed.

Local Ltac rcL3 := first [ rcL2 | eapply R_gzrewind_st_k; rpremH ].

Lemma R_gzrewind_k : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> RKo f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1) /\ SF f1 (fst r1)) (gzrewind ops1 f1) (gzrewind ops2 f2).
Proof.
  intros f1 f2 H K. unfold gzrewind. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K.
  all: rwalk rcL3 nrm_L; try rfinH; rdbg.
Qed.

Lemma R_gzsk_tail_k : forall (g1 : G1) (g2 : G2) pos, RG g1 g2 -> RKm g1 -> 0 <= pos ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1) /\ SF (Some g1) (fst r1)) (gzsk_tail ops1 g1 pos) (gzsk_tail ops2 g2 pos).
Proof.
  intros g1 g2 pos H K Hp. unfold gzsk_tail.
  rwalk rcL3 nrm_L; try rfinH; rdbg.
Qed.

Lemma R_gzseek64_k : forall (f1 : option G1) (f2 : option G2) off w, RGo f1 f2 -> RKo f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1) /\ SF f1 (fst r1)) (gzseek64 ops1 f1 off w) (gzseek64 ops2 f2 off w).
Proof.
  intros f1 f2 off w H K. rewrite (gzseek64_tail ops1), (gzseek64_tail ops2).
  destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K.
  - (* the head's tests: the same on both sides, cased by hand; they say nothing the result needs *)
    cbv beta iota zeta. unfold not_rw. rsync.
    set (pos0 := if w =? SEEK_SET then 0 else _). clearbody pos0.
    repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end.
    all: try match goal with E : (_ <? - _) = false |- _ => apply Z.ltb_ge in E end.
    all: repeat match goal with E : _ = true |- _ => clear E | E : _ = false |- _ => clear E end.
    all: first [ (eapply R_gzsk_tail_k; [assumption | assumption | lia]) | (rwalk rcL3 nrm_L; try rfinH; rdbg) ].
  - rwalk rcL3 nrm_L; try rfinH; rdbg.
Qed.

Lemma R_gzclearerr_k : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> RKo f1 ->
  RM (fun r1 r2 => RGo r1 r2 /\ RKo r1 /\ SF f1 r1) (gzclearerr ops1 f1) (gzclearerr ops2 f2).
Proof.
  intros f1 f2 H K. unfold gzclearerr. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K.
  - (* case the read test inside the state term first: both sides at once *)
    cbv zeta. try rewrite <- (rc_mode _ _ (rg_c _ _ _ _ H)).
    destruct (g_mode g1 =? GZ_READ) eqn:Em.
    all: rwalk rcL3 nrm_L; try rfinH; rdbg.
  - rwalk rcL3 nrm_L; try rfinH; rdbg.
Qed.

(* ------------------------------------------------------------------------- *)
(* The harness's effects and the write API (section hypotheses)              *)
(* ------------------------------------------------------------------------- *)

(** The harness's own effects: a zero-filled cell is the same on both sides (patch 03) and holds its size; the
    other cells are never read; the remove of "gzio.aef000" is related as a whole (its result is not read, and a
    refused unlinkat may answer a different injected errno on each side, so its EISDIR test is not per-node). *)
Hypothesis HH_REMOVE : RM (fun (_ : Z) (_ : Z) => True) (remove_path ops1 hops1 GZIO_NAME) (remove_path ops2 hops2 GZIO_NAME).
Hypothesis HH_ZERO : forall v,
  RM (fun s1 s2 => s1 = s2 /\ (1 <= v_size v -> zlen s1 = v_size v)) (h_vla_open hops1 (VZero v)) (h_vla_open hops2 (VZero v)).
Hypothesis HH_NONE : forall n, RM (fun _ _ => True) (h_vla_open hops1 (VNone n)) (h_vla_open hops2 (VNone n)).
Hypothesis HH_CLOSE : RM (fun (_ : unit) (_ : unit) => True) (h_vla_close hops1) (h_vla_close hops2).

(** The write API in GzM/MRelWA's shape: IOK in; IOK and the mode frame out. *)
Hypothesis R_gzputc : forall (f1 : option G1) (f2 : option G2) c, RGo f1 f2 -> IOKo f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOKo (fst r1) /\ HF f1 (fst r1)) (gzputc ops1 gfuel f1 c) (gzputc ops2 gfuel f2 c).
Hypothesis R_gzputs : forall (f1 : option G1) (f2 : option G2) s, RGo f1 f2 -> IOKo f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOKo (fst r1) /\ HF f1 (fst r1)) (gzputs ops1 gfuel f1 s) (gzputs ops2 gfuel f2 s).
Hypothesis R_gzfwrite : forall buf size nitems (f1 : option G1) (f2 : option G2), RGo f1 f2 -> IOKo f1 ->
  (nitems * size) mod 2 ^ 64 <= zlen buf -> (nitems * size) mod 2 ^ 64 < 2 ^ 31 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOKo (fst r1) /\ HF f1 (fst r1))
     (gzfwrite ops1 gfuel buf size nitems f1) (gzfwrite ops2 gfuel buf size nitems f2).
Hypothesis R_gzprintf : forall (f1 : option G1) (f2 : option G2) fmt args, RGo f1 f2 -> IOKo f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOKo (fst r1) /\ HF f1 (fst r1))
     (gzprintf ops1 gfuel f1 fmt args) (gzprintf ops2 gfuel f2 fmt args).
Hypothesis R_gzflush : forall (f1 : option G1) (f2 : option G2) fl, RGo f1 f2 -> IOKo f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ ((fl <> Z_FINISH \/ A0o f1) -> IOKo (fst r1)) /\ HF f1 (fst r1))
     (gzflush ops1 gfuel f1 fl) (gzflush ops2 gfuel f2 fl).
Hypothesis R_gzsetparams : forall (f1 : option G1) (f2 : option G2) l s, RGo f1 f2 -> IOKo f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ IOKo (fst r1) /\ HF f1 (fst r1))
     (gzsetparams ops1 gfuel f1 l s) (gzsetparams ops2 gfuel f2 l s).
Hypothesis R_gzclose_w : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 ->
  RM (Ro RG) (gzclose_w ops1 gfuel f1) (gzclose_w ops2 gfuel f2).

(* ------------------------------------------------------------------------- *)
(* Every call the harness makes: as the first operation (INV1 to INV2) and as *)
(* the second (INV2 to RKo)                                                   *)
(* ------------------------------------------------------------------------- *)

(** A read call: RKo from GzM/MRelRA; first operation: IOK through its frame. *)
Local Ltac rread1 R :=
  eapply (rh_mono _ _ _ _ _ RH); [apply R; assumption |];
  let a := fresh "a" in let b := fresh "b" in let Hab := fresh "Hab" in let Ka := fresh "Ka" in
  let Ha := fresh "Ha" in intros a b (Hab & Ka & Ha);
  split; [exact Hab | split; [exact Ka | eapply IOKo_HR; [exact Ha | assumption]]].
Local Ltac rread2 R :=
  eapply (rh_mono _ _ _ _ _ RH); [apply R; assumption |];
  let a := fresh "a" in let b := fresh "b" in let Hab := fresh "Hab" in let Ka := fresh "Ka" in
  intros a b (Hab & Ka & _); split; [exact Hab | exact Ka].

(** A write call: IOK from its result; RKo through its frame. *)
Local Ltac rwrite1 R :=
  eapply (rh_mono _ _ _ _ _ RH); [apply R; assumption |];
  let a := fresh "a" in let b := fresh "b" in let Hab := fresh "Hab" in let Ia := fresh "Ia" in
  let Ha := fresh "Ha" in intros a b (Hab & Ia & Ha);
  split; [exact Hab | split; [eapply RKo_HF; [eassumption | exact Ha] | exact Ia]].
Local Ltac rwrite2 R :=
  eapply (rh_mono _ _ _ _ _ RH); [apply R; assumption |];
  let a := fresh "a" in let b := fresh "b" in let Hab := fresh "Hab" in
  let Ha := fresh "Ha" in intros a b (Hab & _ & Ha);
  split; [exact Hab | eapply RKo_HF; [eassumption | exact Ha]].

(** A lib call: RKo from the walk above; first operation: IOK through its frame. *)
Local Ltac rlib1 R :=
  eapply (rh_mono _ _ _ _ _ RH); [apply R; assumption |];
  let a := fresh "a" in let b := fresh "b" in let Hab := fresh "Hab" in let Ka := fresh "Ka" in
  let Ha := fresh "Ha" in intros a b (Hab & Ka & Ha);
  split; [exact Hab | split; [exact Ka | eapply IOKo_SF; [exact Ha | assumption | first [exact (proj1 Hab) | exact Hab]]]].
Local Ltac rlib2 R :=
  eapply (rh_mono _ _ _ _ _ RH); [apply R; assumption |];
  let a := fresh "a" in let b := fresh "b" in let Hab := fresh "Hab" in let Ka := fresh "Ka" in
  intros a b (Hab & Ka & _); split; [exact Hab | exact Ka].

(** The first operation's calls, from [INV1] to [INV2]. *)
Lemma W1_gzread : forall (f1 : option G1) (f2 : option G2) len, RGo f1 f2 -> INV1 f1 -> 0 <= len ->
  RM (fun r1 r2 => Rprod (Ro RG) eq r1 r2 /\ INV2 (fst (fst r1))) (gzread ops1 gfuel f1 len) (gzread ops2 gfuel f2 len).
Proof. intros f1 f2 len H [K U] Hl. rread1 (R_gzread RH gfuel). Qed.
Lemma W1_gzfread : forall (f1 : option G1) (f2 : option G2) size nitems, RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => Rprod (Ro RG) eq r1 r2 /\ INV2 (fst (fst r1)))
     (gzfread ops1 gfuel size nitems f1) (gzfread ops2 gfuel size nitems f2).
Proof. intros f1 f2 size nitems H [K U]. rread1 (R_gzfread RH gfuel). Qed.
Lemma W1_gzgetc : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzgetc ops1 gfuel f1) (gzgetc ops2 gfuel f2).
Proof. intros f1 f2 H [K U]. rread1 (R_gzgetc RH gfuel). Qed.
Lemma W1_gzungetc : forall (f1 : option G1) (f2 : option G2) c, RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzungetc ops1 gfuel c f1) (gzungetc ops2 gfuel c f2).
Proof. intros f1 f2 c H [K U]. rread1 (R_gzungetc RH gfuel). Qed.
Lemma W1_gzgets : forall (f1 : option G1) (f2 : option G2) len, RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzgets ops1 gfuel f1 len) (gzgets ops2 gfuel f2 len).
Proof. intros f1 f2 len H [K U]. rread1 (R_gzgets RH gfuel). Qed.
Lemma W1_gzdirect : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzdirect ops1 gfuel f1) (gzdirect ops2 gfuel f2).
Proof. intros f1 f2 H [K U]. rread1 (R_gzdirect RH gfuel). Qed.
Lemma W1_gzputc : forall (f1 : option G1) (f2 : option G2) c, RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzputc ops1 gfuel f1 c) (gzputc ops2 gfuel f2 c).
Proof. intros f1 f2 c H [K U]. pose proof (B0o_IOKo f1 U) as I0. rwrite1 R_gzputc. Qed.
Lemma W1_gzputs : forall (f1 : option G1) (f2 : option G2) s, RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzputs ops1 gfuel f1 s) (gzputs ops2 gfuel f2 s).
Proof. intros f1 f2 s H [K U]. pose proof (B0o_IOKo f1 U) as I0. rwrite1 R_gzputs. Qed.
Lemma W1_gzfwrite : forall buf size nitems (f1 : option G1) (f2 : option G2), RGo f1 f2 -> INV1 f1 ->
  (nitems * size) mod 2 ^ 64 <= zlen buf -> (nitems * size) mod 2 ^ 64 < 2 ^ 31 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzfwrite ops1 gfuel buf size nitems f1) (gzfwrite ops2 gfuel buf size nitems f2).
Proof. intros buf size nitems f1 f2 H [K U] Hb Hb31. pose proof (B0o_IOKo f1 U) as I0. rwrite1 R_gzfwrite. Qed.
Lemma W1_gzprintf : forall (f1 : option G1) (f2 : option G2) fmt args, RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzprintf ops1 gfuel f1 fmt args) (gzprintf ops2 gfuel f2 fmt args).
Proof. intros f1 f2 fmt args H [K U]. pose proof (B0o_IOKo f1 U) as I0. rwrite1 R_gzprintf. Qed.
Lemma W1_gzflush : forall (f1 : option G1) (f2 : option G2) fl, RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzflush ops1 gfuel f1 fl) (gzflush ops2 gfuel f2 fl).
Proof.
  intros f1 f2 fl H [K U]. pose proof (B0o_IOKo f1 U) as I0.
  eapply (rh_mono _ _ _ _ _ RH); [apply R_gzflush; assumption |].
  intros a b (Hab & Ia & Ha).
  split; [exact Hab | split; [eapply RKo_HF; [exact K | exact Ha] | apply Ia; right; exact (B0o_A0o _ U)]].
Qed.
Lemma W1_gzsetparams : forall (f1 : option G1) (f2 : option G2) l s, RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzsetparams ops1 gfuel f1 l s) (gzsetparams ops2 gfuel f2 l s).
Proof. intros f1 f2 l s H [K U]. pose proof (B0o_IOKo f1 U) as I0. rwrite1 R_gzsetparams. Qed.
Lemma W1_gzbuffer : forall (f1 : option G1) (f2 : option G2) size, RGo f1 f2 -> INV1 f1 -> size < 2 ^ 30 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzbuffer ops1 f1 size) (gzbuffer ops2 f2 size).
Proof. intros f1 f2 size H [K U] Hsz. rlib1 R_gzbuffer_k. Qed.
Lemma W1_gzrewind : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzrewind ops1 f1) (gzrewind ops2 f2).
Proof. intros f1 f2 H [K U]. rlib1 R_gzrewind_k. Qed.
Lemma W1_gzseek : forall (f1 : option G1) (f2 : option G2) off w, RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (gzseek ops1 f1 off w) (gzseek ops2 f2 off w).
Proof. intros f1 f2 off w H [K U]. unfold gzseek. rlib1 R_gzseek64_k. Qed.
Lemma W1_gzclearerr : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> INV1 f1 ->
  RM (fun r1 r2 => RGo r1 r2 /\ INV2 r1) (gzclearerr ops1 f1) (gzclearerr ops2 f2).
Proof. intros f1 f2 H [K U]. rlib1 R_gzclearerr_k. Qed.

(** The second operation's calls, from [INV2] to [RKo]. *)
Lemma W2_gzread : forall (f1 : option G1) (f2 : option G2) len, RGo f1 f2 -> INV2 f1 -> 0 <= len ->
  RM (fun r1 r2 => Rprod (Ro RG) eq r1 r2 /\ RKo (fst (fst r1))) (gzread ops1 gfuel f1 len) (gzread ops2 gfuel f2 len).
Proof. intros f1 f2 len H [K I0] Hl. rread2 (R_gzread RH gfuel). Qed.
Lemma W2_gzfread : forall (f1 : option G1) (f2 : option G2) size nitems, RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => Rprod (Ro RG) eq r1 r2 /\ RKo (fst (fst r1)))
     (gzfread ops1 gfuel size nitems f1) (gzfread ops2 gfuel size nitems f2).
Proof. intros f1 f2 size nitems H [K I0]. rread2 (R_gzfread RH gfuel). Qed.
Lemma W2_gzgetc : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzgetc ops1 gfuel f1) (gzgetc ops2 gfuel f2).
Proof. intros f1 f2 H [K I0]. rread2 (R_gzgetc RH gfuel). Qed.
Lemma W2_gzungetc : forall (f1 : option G1) (f2 : option G2) c, RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzungetc ops1 gfuel c f1) (gzungetc ops2 gfuel c f2).
Proof. intros f1 f2 c H [K I0]. rread2 (R_gzungetc RH gfuel). Qed.
Lemma W2_gzgets : forall (f1 : option G1) (f2 : option G2) len, RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzgets ops1 gfuel f1 len) (gzgets ops2 gfuel f2 len).
Proof. intros f1 f2 len H [K I0]. rread2 (R_gzgets RH gfuel). Qed.
Lemma W2_gzdirect : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzdirect ops1 gfuel f1) (gzdirect ops2 gfuel f2).
Proof. intros f1 f2 H [K I0]. rread2 (R_gzdirect RH gfuel). Qed.
Lemma W2_gzputc : forall (f1 : option G1) (f2 : option G2) c, RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzputc ops1 gfuel f1 c) (gzputc ops2 gfuel f2 c).
Proof. intros f1 f2 c H [K I0]. rwrite2 R_gzputc. Qed.
Lemma W2_gzputs : forall (f1 : option G1) (f2 : option G2) s, RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzputs ops1 gfuel f1 s) (gzputs ops2 gfuel f2 s).
Proof. intros f1 f2 s H [K I0]. rwrite2 R_gzputs. Qed.
Lemma W2_gzfwrite : forall buf size nitems (f1 : option G1) (f2 : option G2), RGo f1 f2 -> INV2 f1 ->
  (nitems * size) mod 2 ^ 64 <= zlen buf -> (nitems * size) mod 2 ^ 64 < 2 ^ 31 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzfwrite ops1 gfuel buf size nitems f1) (gzfwrite ops2 gfuel buf size nitems f2).
Proof. intros buf size nitems f1 f2 H [K I0] Hb Hb31. rwrite2 R_gzfwrite. Qed.
Lemma W2_gzprintf : forall (f1 : option G1) (f2 : option G2) fmt args, RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzprintf ops1 gfuel f1 fmt args) (gzprintf ops2 gfuel f2 fmt args).
Proof. intros f1 f2 fmt args H [K I0]. rwrite2 R_gzprintf. Qed.
Lemma W2_gzflush : forall (f1 : option G1) (f2 : option G2) fl, RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzflush ops1 gfuel f1 fl) (gzflush ops2 gfuel f2 fl).
Proof. intros f1 f2 fl H [K I0]. rwrite2 R_gzflush. Qed.
Lemma W2_gzsetparams : forall (f1 : option G1) (f2 : option G2) l s, RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzsetparams ops1 gfuel f1 l s) (gzsetparams ops2 gfuel f2 l s).
Proof. intros f1 f2 l s H [K I0]. rwrite2 R_gzsetparams. Qed.
Lemma W2_gzbuffer : forall (f1 : option G1) (f2 : option G2) size, RGo f1 f2 -> INV2 f1 -> size < 2 ^ 30 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzbuffer ops1 f1 size) (gzbuffer ops2 f2 size).
Proof. intros f1 f2 size H [K I0] Hsz. rlib2 R_gzbuffer_k. Qed.
Lemma W2_gzrewind : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzrewind ops1 f1) (gzrewind ops2 f2).
Proof. intros f1 f2 H [K I0]. rlib2 R_gzrewind_k. Qed.
Lemma W2_gzseek : forall (f1 : option G1) (f2 : option G2) off w, RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (gzseek ops1 f1 off w) (gzseek ops2 f2 off w).
Proof. intros f1 f2 off w H [K I0]. unfold gzseek. rlib2 R_gzseek64_k. Qed.
Lemma W2_gzclearerr : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> INV2 f1 ->
  RM (fun r1 r2 => RGo r1 r2 /\ RKo r1) (gzclearerr ops1 f1) (gzclearerr ops2 f2).
Proof. intros f1 f2 H [K I0]. rlib2 R_gzclearerr_k. Qed.

(** Calls whose handle result the harness does not use, or that take no handle invariant. *)
Lemma W_gzoffset : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 ->
  RM eq (gzoffset ops1 f1) (gzoffset ops2 f2).
Proof. intros f1 f2 H. unfold gzoffset. exact (R_gzoffset64 RH f1 f2 H). Qed.

Lemma W_gzclose : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 -> RKo f1 ->
  RM (Ro RG) (gzclose ops1 gfuel f1) (gzclose ops2 gfuel f2).
Proof.
  intros f1 f2 H K. unfold gzclose. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H, K.
  - rewrite <- (rc_mode _ _ (rg_c _ _ _ _ H)). destruct (g_mode g1 =? GZ_READ).
    + eapply (rh_mono _ _ _ _ _ RH); [eapply (R_gzclose_r RH); [exact H | exact K] | intros a b [Ha _]; exact Ha].
    + apply R_gzclose_w; assumption.
  - rret. split; [exact I | reflexivity].
Qed.

Lemma W_gzopen : forall path mode, open_pathb path = true ->
  RM (fun f1 f2 => RGo f1 f2 /\ INV1 f1) (gzopen ops1 path mode) (gzopen ops2 path mode).
Proof. intros path mode Hpo. apply R_gz_open_k. exact Hpo. Qed.

(* ------------------------------------------------------------------------- *)
(* The harness                                                               *)
(* ------------------------------------------------------------------------- *)

(** The walker cases a handle the moment a relation on it is a hypothesis ([rhyp] on [RGo] / [Ropt]), and [simpl]
    would then unfold an API call on [Some g] into its body; the calls stay folded here, so the [W*] rules above
    apply to them. *)
#[local] Arguments gzread : simpl never.
#[local] Arguments gzfread : simpl never.
#[local] Arguments gzgetc : simpl never.
#[local] Arguments gzungetc : simpl never.
#[local] Arguments gzgets : simpl never.
#[local] Arguments gzdirect : simpl never.
#[local] Arguments gzputc : simpl never.
#[local] Arguments gzputs : simpl never.
#[local] Arguments gzfwrite : simpl never.
#[local] Arguments gzprintf : simpl never.
#[local] Arguments gzflush : simpl never.
#[local] Arguments gzsetparams : simpl never.
#[local] Arguments gzbuffer : simpl never.
#[local] Arguments gzrewind : simpl never.
#[local] Arguments gzseek : simpl never.
#[local] Arguments gzseek64 : simpl never.
#[local] Arguments gzclearerr : simpl never.
#[local] Arguments gzoffset : simpl never.
#[local] Arguments gzoffset64 : simpl never.
#[local] Arguments gzclose : simpl never.
#[local] Arguments gzopen : simpl never.
#[local] Arguments gz_open : simpl never.
#[local] Arguments remove_path : simpl never.

(** gzfwrite's buffer bound: the zero-filled cell holds sz * nitems bytes. *)
Local Ltac rfwH :=
  match goal with |- (?n * ?sz) mod 2 ^ 64 <= zlen ?s =>
    match goal with H : 1 <= v_size ?v -> zlen s = v_size ?v, Hv : v_size ?v = sz * n |- _ =>
      apply fw_len; [lia | lia | rewrite <- Hv; apply H; lia] end
  | |- (?n * ?sz) mod 2 ^ 64 < 2 ^ 31 => apply fw_len31; lia
  end.

(** A premise: also an invariant the walker split into its two parts. *)
Local Ltac rpremW :=
  first [ assumption | rfwH | exact I
        | (lazymatch goal with |- MRel.RGo _ _ _ _ => cbn; assumption end)
        | (lazymatch goal with |- INV1 _ => split; assumption | |- INV2 _ => split; assumption end)
        | (lazymatch goal with |- INV2 _ => split; [assumption | apply B0o_IOKo; assumption] end)
        | rpremH ].

Local Ltac rcHH :=
  first [ apply HH_REMOVE | apply HH_ZERO | apply HH_NONE | apply HH_CLOSE | (eapply W_gzopen; reflexivity)
        | eapply W_gzoffset; rpremW | eapply W_gzclose; rpremW ].

Local Ltac rcH1 :=
  first [ rcHH
        | eapply W1_gzread; rpremW | eapply W1_gzfread; rpremW | eapply W1_gzgetc; rpremW
        | eapply W1_gzungetc; rpremW | eapply W1_gzgets; rpremW | eapply W1_gzdirect; rpremW
        | eapply W1_gzputc; rpremW | eapply W1_gzputs; rpremW | eapply W1_gzfwrite; rpremW
        | eapply W1_gzprintf; rpremW | eapply W1_gzflush; rpremW | eapply W1_gzsetparams; rpremW
        | eapply W1_gzbuffer; rpremW | eapply W1_gzrewind; rpremW | eapply W1_gzseek; rpremW
        | eapply W1_gzclearerr; rpremW
        | rcL ].

Local Ltac rcH2 :=
  first [ rcHH
        | eapply W2_gzread; rpremW | eapply W2_gzfread; rpremW | eapply W2_gzgetc; rpremW
        | eapply W2_gzungetc; rpremW | eapply W2_gzgets; rpremW | eapply W2_gzdirect; rpremW
        | eapply W2_gzputc; rpremW | eapply W2_gzputs; rpremW | eapply W2_gzfwrite; rpremW
        | eapply W2_gzprintf; rpremW | eapply W2_gzflush; rpremW | eapply W2_gzsetparams; rpremW
        | eapply W2_gzbuffer; rpremW | eapply W2_gzrewind; rpremW | eapply W2_gzseek; rpremW
        | eapply W2_gzclearerr; rpremW
        | rcL ].

(** The end of a harness walk: the invariant from the hypotheses (or of [None]), or the weaker one. *)
Ltac rinvH :=
  lazymatch goal with
  | |- INV2 _ => first [ assumption | apply INV2_None | (split; assumption)
                       | (split; [assumption | apply B0o_IOKo; assumption]) ]
  | |- RKo _ => first [ assumption | exact I | (match goal with H : INV2 ?f |- RKo ?f => exact (proj1 H) end) ]
  | |- RKm ?g => first [ assumption | (match goal with H : INV2 (Some g) |- _ => exact (proj1 H) end) ]
  | |- Ro _ _ _ => unfold Ro; cbn [fst snd Ropt]; split; [first [assumption | exact I] | reflexivity]
  end.

Ltac rfinHH := rtests; rmp; cbv beta; cbn [fst snd] in *;
  repeat match goal with |- _ /\ _ => split end;
  first [ rinvH | rfinR | rfinL ].

Local Ltac rop_cases o Hok :=
  destruct o; cbn [op_ok] in Hok; cbn [run_op_p run_op];
  repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end.

(** The first operation, from [INV1] to [INV2]. *)
Lemma R_run_op_p1 : forall (f1 : option G1) (f2 : option G2) o, RGo f1 f2 -> INV1 f1 -> op_ok o ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ INV2 (fst r1)) (run_op_p ops1 hops1 gfuel f1 o) (run_op_p ops2 hops2 gfuel f2 o).
Proof.
  intros f1 f2 o H K Hok. pose proof K as K2. destruct K2 as [K2 U2].
  assert (I2 : INV2 f1) by (split; [exact K2 | apply B0o_IOKo; exact U2]).
  rop_cases o Hok.
  all: rwalk rcH1 nrm0.
  all: try rfinHH.
  all: rdbg.
Qed.

(** The second operation, from [INV2] to [RKo]. *)
Lemma R_run_op_p2 : forall (f1 : option G1) (f2 : option G2) o, RGo f1 f2 -> INV2 f1 -> op_ok o ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (run_op_p ops1 hops1 gfuel f1 o) (run_op_p ops2 hops2 gfuel f2 o).
Proof.
  intros f1 f2 o H K Hok. pose proof (proj1 K) as K1.
  rop_cases o Hok.
  all: rwalk rcH2 nrm0.
  all: try rfinHH.
  all: rdbg.
Qed.

(** At most two operations. *)
Lemma R_run_ops_p : forall os (f1 : option G1) (f2 : option G2), RGo f1 f2 -> INV1 f1 -> Forall op_ok os ->
  (length os <= 2)%nat ->
  RM (fun r1 r2 => Ro RG r1 r2 /\ RKo (fst r1)) (run_ops_p ops1 hops1 gfuel f1 os) (run_ops_p ops2 hops2 gfuel f2 os).
Proof.
  intros os f1 f2 H K Hok Hn.
  destruct os as [|o1 [|o2 [|o3 os]]]; cbn [length] in Hn; [| | | lia]; cbn [run_ops_p].
  - rret. split; [split; [exact H | reflexivity] | exact (proj1 K)].
  - inversion Hok as [|o' os' Ho1 _]; subst.
    rwalk ltac:(first [eapply R_run_op_p1; rpremW]) nrm0.
    all: try rfinHH.
    all: rdbg.
  - inversion Hok as [|o' os' Ho1 Hos]; subst. inversion Hos as [|o'' os'' Ho2 _]; subst.
    rwalk ltac:(first [eapply R_run_op_p1; rpremW | eapply R_run_op_p2; rpremW]) nrm0.
    all: try rfinHH.
    all: rdbg.
Qed.

(** One patched harness call: the same result on both sides (patch 05: both mkstemps fail, and both calls return 0,
    or both create the same fd). *)
Lemma R_fuzz_one_p : forall d, Forall (fun b => 0 <= b < 256) d ->
  RM eq (fuzz_one_p ops1 hops1 gfuel d) (fuzz_one_p ops2 hops2 gfuel d).
Proof.
  intros d Hd. pose proof (dec_plan_ok d Hd) as Hok. pose proof (dec_plan_len d) as Hn.
  unfold fuzz_one_p, fuzz_rest_p. cbv zeta.
  rwalk ltac:(first [rcHH | eapply R_run_ops_p; rpremW | rcL]) nrm0.
  all: try rfinHH.
  all: rdbg.
Qed.

End Harness.
