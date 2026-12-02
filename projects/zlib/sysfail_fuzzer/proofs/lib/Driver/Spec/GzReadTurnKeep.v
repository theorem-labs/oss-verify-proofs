(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzReadSzPf.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Definition FP (g0 g : gzst) : Prop := gz_pos g = gz_pos g0 /\ gz_skip g = gz_skip g0.
Definition FS (g0 g : gzst) : Prop := gz_pos g = gz_pos g0 /\ gz_skip g = gz_skip g0 /\ gz_size g = gz_size g0.

Ltac ffin :=
  repeat match goal with
  | |- _ /\ _ => split
  | |- _ -> _ => intro
  | |- ~ _ => intro
  end;
  first [reflexivity | assumption | congruence | lia | (fire; first [assumption | congruence | lia])].

Ltac fcl :=
  repeat match goal with H : context [@pk] |- _ => clear H end;
  unfold FS, FP in *; cbn [fst snd] in *;
  repeat match goal with
         | H : context [match ?x with _ => _ end] |- _ => destruct x
         | |- context [match ?x with _ => _ end] => destruct x
         end;
  cbn in *; bnorm; prune; unfold LOOK, COPY, GZIP in *; ffin.

 
Lemma error_m_fs : forall g e msg al, FS g (gz_error_m g e msg al).
Proof.
  intros g e msg al. unfold FS, gz_error_m.
  destruct msg as [s|]; [destruct (e =? Z_MEM_ERROR); [| destruct al]|]; cbn; repeat split.
Qed.

Lemma error_m_pos : forall g e msg al, gz_pos (gz_error_m g e msg al) = gz_pos g.
Proof. intros g e msg al. exact (proj1 (error_m_fs g e msg al)). Qed.

Lemma er_fs : forall garb g e msg, pk (FS g) (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g e msg).
Proof.
  intros garb g e msg. unfold GzErrorS.gz_error_h. apply pk_bind_any. intros _.
  destruct msg as [s|]; [destruct (e =? Z_MEM_ERROR); [| apply pk_bind_any; intros ?] |]; apply pk_ret; apply error_m_fs.
Qed.

Lemma rb_er_fs : forall {B} garb g e msg (P2 : B -> Prop) (k : gzst -> SMG B),
  (forall g', FS g g' -> pk P2 (k g')) -> pk P2 (ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g e msg) k).
Proof. intros B garb g e msg P2 k Hk. exact (pk_bind _ _ _ _ (er_fs garb g e msg) Hk). Qed.

 
Lemma load_fs : forall (se : Z -> list Z) garb g len,
  pk (fun r => FS g (snd r)) (GzReadM.gz_load_m se gzerr (ZHooksS.hooksS garb) g len).
Proof.
  intros se garb g len. unfold GzReadM.gz_load_m.
  repeat (cbv beta iota zeta;
    match goal with
    | |- pk _ (ZIface.sret _) => apply pk_ret
    | |- pk _ (ZIface.sbind (GzErrorS.gz_error_h _ _ _ _) _) => apply rb_er_fs; intros ? ?
    | |- pk _ (ZIface.sbind _ _) => apply pk_bind_any; intros ?
    | |- pk _ (match ?x with _ => _ end) => dsc x
    end).
  all: fcl.
Qed.

Lemma rb_load_fs : forall {B} (se : Z -> list Z) garb g len (P2 : B -> Prop) k,
  (forall r, FS g (snd r) -> pk P2 (k r)) -> pk P2 (ZIface.sbind (GzReadM.gz_load_m se gzerr (ZHooksS.hooksS garb) g len) k).
Proof. intros B se garb g len P2 k Hk. exact (pk_bind _ _ _ _ (load_fs se garb g len) Hk). Qed.

Lemma avail_fs : forall (se : Z -> list Z) garb g,
  pk (fun r => FS g (snd r)) (GzReadM.gz_avail_m se gzerr (ZHooksS.hooksS garb) g).
Proof.
  intros se garb g. unfold GzReadM.gz_avail_m.
  repeat (cbv beta iota zeta;
    match goal with
    | |- pk _ (ZIface.sret _) => apply pk_ret
    | |- pk _ (ZIface.sbind (GzReadM.gz_load_m _ _ _ _ _) _) => apply rb_load_fs; intros ? ?
    | |- pk _ (match ?x with _ => _ end) => dsc x
    end).
  all: fcl.
Qed.

Lemma rb_avail_fs : forall {B} (se : Z -> list Z) garb g (P2 : B -> Prop) k,
  (forall r, FS g (snd r) -> pk P2 (k r)) -> pk P2 (ZIface.sbind (GzReadM.gz_avail_m se gzerr (ZHooksS.hooksS garb) g) k).
Proof. intros B se garb g P2 k Hk. exact (pk_bind _ _ _ _ (avail_fs se garb g) Hk). Qed.

Lemma ireset_fs : forall garb g, pk (FS g) (GzReadM.gz_inf_reset (ZHooksS.hooksS garb) g).
Proof.
  intros garb g. unfold GzReadM.gz_inf_reset.
  repeat (cbv beta iota zeta;
    match goal with
    | |- pk _ (ZIface.sret _) => apply pk_ret
    | |- pk _ (ZIface.sbind _ _) => apply pk_bind_any; intros ?
    | |- pk _ (match ?x with _ => _ end) => dsc x
    end).
  all: fcl.
Qed.

Lemma rb_ireset_fs : forall {B} garb g (P2 : B -> Prop) k,
  (forall g', FS g g' -> pk P2 (k g')) -> pk P2 (ZIface.sbind (GzReadM.gz_inf_reset (ZHooksS.hooksS garb) g) k).
Proof. intros B garb g P2 k Hk. exact (pk_bind _ _ _ _ (ireset_fs garb g) Hk). Qed.

Ltac fgo :=
  repeat (cbv beta iota zeta;
    match goal with
    | |- pk _ (ZIface.sret _) => apply pk_ret
    | |- pk _ (ZIface.sbind (ZIface.sret _) _) => apply pk_bind_ret
    | |- pk _ (ZIface.sbind (match ?x with _ => _ end) _) => dsc x
    | |- pk _ (ZIface.sbind (GzErrorS.gz_error_h _ _ _ _) _) => apply rb_er_fs; intros ? ?
    | |- pk _ (ZIface.sbind (GzReadM.gz_load_m _ _ _ _ _) _) => apply rb_load_fs; intros ? ?
    | |- pk _ (ZIface.sbind (GzReadM.gz_avail_m _ _ _ _) _) => apply rb_avail_fs; intros ? ?
    | |- pk _ (ZIface.sbind (GzReadM.gz_inf_reset _ _) _) => apply rb_ireset_fs; intros ? ?
    | |- pk _ (ZIface.sbind _ _) => apply pk_bind_any; intros ?
    | |- pk _ (match ?x with _ => _ end) => dsc x
    end).

 
Lemma decomp_loop_fs : forall (se : Z -> list Z) garb fuel had ret acc g,
  pk (fun r => FS g (snd r)) (GzReadM.gz_decomp_loop se gzerr (ZHooksS.hooksS garb) fuel had ret acc g).
Proof.
  intros se garb fuel. induction fuel as [|f IH]; intros had ret acc g; cbn [GzReadM.gz_decomp_loop]; [apply pk_ret; fcl|].
  fgo.
  1-8: first [(eapply pk_mono; [apply IH | intros ? ?; fcl]) | fcl].
  1: first [(eapply pk_mono; [apply IH | intros ? ?; fcl]) | fcl].
  1: first [(eapply pk_mono; [apply IH | intros ? ?; fcl]) | fcl].
  1: first [(eapply pk_mono; [apply IH | intros ? ?; fcl]) | fcl].
  1: first [(eapply pk_mono; [apply IH | intros ? ?; fcl]) | fcl].
  1: first [(eapply pk_mono; [apply IH | intros ? ?; fcl]) | fcl].
  1: first [(eapply pk_mono; [apply IH | intros ? ?; fcl]) | fcl].
  1: first [(eapply pk_mono; [apply IH | intros ? ?; fcl]) | fcl].
  all: first [(eapply pk_mono; [apply IH | intros ? ?; fcl]) | fcl].
Qed.

Lemma decomp_fs : forall (se : Z -> list Z) garb f g tgt n,
  pk (fun r => FS g (snd r) /\ (fst (fst r) = 0 \/ fst (fst r) = -1))
     (GzReadFuel.rd_decomp se f (ZHooksS.hooksS garb) g tgt n).
Proof.
  intros se garb f g tgt n. unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m. cbv beta.
  eapply pk_bind; [apply decomp_loop_fs | intros [[ret bytes] g1] F1]. cbn [snd] in F1.
  fgo. all: fcl.
Qed.

 
Lemma alloc_fp : forall garb g, pk (fun r => FP g (snd r)) (GzReadM.gz_look_alloc gzerr (ZHooksS.hooksS garb) g).
Proof.
  intros garb g. unfold GzReadM.gz_look_alloc.
  fgo. all: fcl.
Qed.

Lemma alloc_fs : forall garb g, 0 <= gz_size g -> 0 < gz_want g ->
  pk (fun r => gz_pos (snd r) = gz_pos g /\ gz_skip (snd r) = gz_skip g /\ (fst r = true -> 0 < gz_size (snd r)))
     (GzReadM.gz_look_alloc gzerr (ZHooksS.hooksS garb) g).
Proof.
  intros garb g S0 W. unfold GzReadM.gz_look_alloc.
  fgo. all: fcl.
Qed.

Lemma look_fp : forall (se : Z -> list Z) garb g,
  pk (fun r => FP g (snd r) /\ (fst r = 0 \/ fst r = -1)) (GzReadFuel.rd_look se (ZHooksS.hooksS garb) g).
Proof.
  intros se garb g. unfold GzReadFuel.rd_look, GzReadM.gz_look_m. cbv beta.
  eapply pk_bind; [apply alloc_fp | intros [ok g1] (P1 & K1)]. cbn [snd] in P1, K1.
  destruct ok; cbv beta iota zeta.
  - eapply pk_mono with (P := fun r => FS g1 (snd r) /\ (fst r = 0 \/ fst r = -1)).
    + fgo. all: fcl.
    + intros r ((Pr & Kr & _) & C). unfold FP. split; [split; congruence | exact C].
  - apply pk_ret. cbn [fst snd]. split; [exact (conj P1 K1) | right; reflexivity].
Qed.

Lemma look_fs : forall (se : Z -> list Z) garb g, 0 <= gz_size g -> 0 < gz_want g ->
  pk (fun r => (fst r = 0 \/ fst r = -1) /\ gz_pos (snd r) = gz_pos g /\ gz_skip (snd r) = gz_skip g
               /\ (fst r <> -1 -> 0 < gz_size (snd r)))
     (GzReadFuel.rd_look se (ZHooksS.hooksS garb) g).
Proof.
  intros se garb g S0 W. unfold GzReadFuel.rd_look, GzReadM.gz_look_m. cbv beta.
  eapply pk_bind; [apply alloc_fs; assumption | intros [ok g1] (P1 & K1 & Z1)]. cbn [fst snd] in P1, K1, Z1.
  destruct ok; cbv beta iota zeta.
  - specialize (Z1 eq_refl).
    eapply pk_mono with (P := fun r => FS g1 (snd r) /\ (fst r = 0 \/ fst r = -1)).
    + fgo. all: fcl.
    + intros r ((Pr & Kr & Sr) & C). split; [exact C | split; [congruence | split; [congruence | intros _; lia]]].
  - apply pk_ret. cbn [fst snd].
    split; [right; reflexivity | split; [exact P1 | split; [exact K1 | intros C; exfalso; apply C; reflexivity]]].
Qed.

 
Lemma error_h_pos : forall garb g e msg gh g1 gh1,
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g e msg gh = MRet (g1, gh1) -> gz_pos g1 = gz_pos g.
Proof. intros garb g e msg gh g1 gh1 E. exact (proj1 (er_fs garb g e msg gh g1 gh1 E)). Qed.

Lemma load_pos : forall (se : Z -> list Z) garb g len gh r gh1,
  GzReadM.gz_load_m se gzerr (ZHooksS.hooksS garb) g len gh = MRet (r, gh1) -> gz_pos (snd r) = gz_pos g.
Proof. intros se garb g len gh r gh1 E. exact (proj1 (load_fs se garb g len gh r gh1 E)). Qed.

Lemma avail_pos : forall (se : Z -> list Z) garb g gh r gh1,
  GzReadM.gz_avail_m se gzerr (ZHooksS.hooksS garb) g gh = MRet (r, gh1) -> gz_pos (snd r) = gz_pos g.
Proof. intros se garb g gh r gh1 E. exact (proj1 (avail_fs se garb g gh r gh1 E)). Qed.

Lemma look_pos : forall (se : Z -> list Z) garb g gh r gh1,
  GzReadFuel.rd_look se (ZHooksS.hooksS garb) g gh = MRet (r, gh1) -> gz_pos (snd r) = gz_pos g.
Proof. intros se garb g gh r gh1 E. exact (proj1 (proj1 (look_fp se garb g gh r gh1 E))). Qed.

Lemma decomp_pos : forall (se : Z -> list Z) garb f g tgt n gh r gh1,
  GzReadFuel.rd_decomp se f (ZHooksS.hooksS garb) g tgt n gh = MRet (r, gh1) -> gz_pos (snd r) = gz_pos g.
Proof. intros se garb f g tgt n gh r gh1 E. exact (proj1 (proj1 (decomp_fs se garb f g tgt n gh r gh1 E))). Qed.

 
Lemma rd_look_pos_size : forall (se : Z -> list Z) garb g gh r g1 gh1, 0 <= gz_size g -> 0 < gz_want g ->
  GzReadFuel.rd_look se (ZHooksS.hooksS garb) g gh = MRet ((r, g1), gh1) ->
  (r = 0 \/ r = -1) /\ gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ (r <> -1 -> 0 < gz_size g1).
Proof. intros se garb g gh r g1 gh1 S0 W E. exact (look_fs se garb g S0 W gh (r, g1) gh1 E). Qed.

Lemma rd_decomp_pos : forall (se : Z -> list Z) garb f g tgt n gh r bytes g1 gh1,
  GzReadFuel.rd_decomp se f (ZHooksS.hooksS garb) g tgt n gh = MRet ((r, bytes, g1), gh1) ->
  (r = 0 \/ r = -1) /\ gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ gz_size g1 = gz_size g.
Proof.
  intros se garb f g tgt n gh r bytes g1 gh1 E.
  destruct (decomp_fs se garb f g tgt n gh (r, bytes, g1) gh1 E) as ((P & K & S) & C). cbn [fst] in C.
  exact (conj C (conj P (conj K S))).
Qed.

Lemma rhinv_size_nonneg : forall g, GzReadM.gz_rhinv g -> 0 <= gz_size g.
Proof. intros g H. unfold GzReadM.gz_rhinv in H. destruct H as (_ & _ & [(S & _)|(S & _)] & _); lia. Qed.

 
Lemma turn_look_keep : forall (g : gzst) (gh : ZHooksS.zgS) (r : Z) (g1 : gzst) (gh1 : ZHooksS.zgS), GzReadM.gz_rinv g ->
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet ((r, g1), gh1) ->
  (r = 0 \/ r = -1)
  /\ gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ (r <> -1 -> gz_how g1 <> LOOK -> 0 < gz_size g1).
Proof.
  intros g gh r g1 gh1 (H & _) E.
  destruct (rd_look_pos_size StrError.strerror_m ZHooksD.G0 g gh r g1 gh1 (rhinv_size_nonneg g H) (rhinv_want g H) E)
    as (C & P & K & S).
  split; [exact C | split; [exact P | split; [exact K | intros R _; exact (S R)]]].
Qed.

Lemma turn_decomp_keep : forall (c : nat) (g : gzst) (gh : ZHooksS.zgS) (r : Z) (bytes : list Z) (g1 : gzst) (gh1 : ZHooksS.zgS),
  GzReadM.gz_rinv g -> gz_how g = GZIP ->
  GzReadFuel.rd_decomp StrError.strerror_m c (ZHooksS.hooksS ZHooksD.G0) g GzReadM.GzToOut (2 * gz_size g) gh
    = Prog.MRet ((r, bytes, g1), gh1) ->
  (r = 0 \/ r = -1) /\ gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ gz_size g1 = gz_size g.
Proof.
  intros c g gh r bytes g1 gh1 _ _ E.
  exact (rd_decomp_pos StrError.strerror_m ZHooksD.G0 c g GzReadM.GzToOut (2 * gz_size g) gh r bytes g1 gh1 E).
Qed.

Lemma turn_keep :
  (forall (g : gzst) (gh : ZHooksS.zgS) (r : Z) (g1 : gzst) (gh1 : ZHooksS.zgS), GzReadM.gz_rinv g ->
     GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet ((r, g1), gh1) ->
     (r = 0 \/ r = -1)
     /\ gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ (r <> -1 -> gz_how g1 <> LOOK -> 0 < gz_size g1))
  /\ (forall (c : nat) (g : gzst) (gh : ZHooksS.zgS) (r : Z) (bytes : list Z) (g1 : gzst) (gh1 : ZHooksS.zgS),
        GzReadM.gz_rinv g -> gz_how g = GZIP ->
        GzReadFuel.rd_decomp StrError.strerror_m c (ZHooksS.hooksS ZHooksD.G0) g GzReadM.GzToOut (2 * gz_size g) gh
          = Prog.MRet ((r, bytes, g1), gh1) ->
        (r = 0 \/ r = -1) /\ gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ gz_size g1 = gz_size g).
Proof. exact (conj turn_look_keep turn_decomp_keep). Qed.
