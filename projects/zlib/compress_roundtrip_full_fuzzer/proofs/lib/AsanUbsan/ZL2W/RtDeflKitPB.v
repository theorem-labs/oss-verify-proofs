(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtDeflKitPB.v from ZL2W/RtDeflKitP.v, stage md5                                  *)
(** * ZL2W.RtDeflKitPB — the AX deflate bridge's post kit (              ,           ; route (V)).  NEW.

    The donor's post keeps every client byte outside its write footprint [slow_W] (rt_pres_fp).  The K post needs
    bytes kept at five kinds of client address: a caller static, the stack above sp, a live chunk apart from the call's
    own six chunks, the held class-5 frame (outside the stream) and that frame's shadow.  [w3_out_*] puts each kind
    outside [slow_W] from the runtime's placement facts (art_facts), kept apart from the bridge's large context, where
    one lia over every hypothesis is slow.  [fp_in_A] is g-residue's RtDinitBXJK lemma, copied (that file is not in
    this twin). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtDeflKitB
  AsanUbsan.ZL2W.RtDeflKitB2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
#[local] Existing Instance harness_allocator.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).

(** ** 0. Lists *)
Lemma nodup_mid_neqA : forall {A : Type} (l1 l2 : list A) (a x : A), List.NoDup (l1 ++ a :: l2) -> In x (l1 ++ l2) -> x <> a.
Proof. intros A l1 l2 a x N H E. subst x. exact (List.NoDup_remove_2 l1 l2 a N H). Qed.

(** g-residue's RtDinitBXJK.fp_in_A (M0J/IBrRT.fp_in at any address map), copied *)
Lemma fp_in_A : forall {ptr : Type} (addr : ptr -> Z) (l : list (ptr * Z)) a, ~ outside (fp_of addr l) a ->
  exists q, In q l /\ addr (fst q) <= a < addr (fst q) + snd q.
Proof.
  intros ptr addr l a. unfold fp_of. induction l as [|q l IH]; cbn [map outside]; [tauto|].
  intros Hx.
  destruct (Z_le_gt_dec (addr (fst q)) a) as [H1|H1];
    [destruct (Z_lt_ge_dec a (addr (fst q) + snd q)) as [H2|H2]|].
  - exists q. split; [left; reflexivity| lia].
  - destruct IH as (q' & Hq' & Hr); [intros Ho; apply Hx; split; [lia| exact Ho]|].
    exists q'. split; [right; exact Hq'| exact Hr].
  - destruct IH as (q' & Hq' & Hr); [intros Ho; apply Hx; split; [lia| exact Ho]|].
    exists q'. split; [right; exact Hq'| exact Hr].
Qed.

(** the six heap chunks of the donor's footprint: the stream's five and the output block (the room lies in it) *)
Definition heap6 (L0 : Core.P.Z_drep.dlay) (WS HS LB gq kq : Z) (y : Z * Z) : Prop :=
  In y (ZG_drepG.dchunksAG L0 WS HS LB) \/ y = (gq, kq).

(** ** 1. outside slow_W from per-range facts *)
Lemma w3_out_gen : forall (L0 : Core.P.Z_drep.dlay) (P Q WS HS LB : Z) (rest0 : list byte) (lo sp a gq kq : Z),
  gq <= Q -> Q + Z.of_nat (length rest0) <= gq + kq ->
  (a < lo \/ sp <= a) -> (a < Core.P.Z_drep.dl_S L0 \/ Core.P.Z_drep.dl_S L0 + 112 <= a) ->
  (forall y, heap6 L0 WS HS LB gq kq y -> a < fst y \/ fst y + snd y <= a) ->
  outside (W5BC.G.Z_defl_iface.slow_W (RtDeflKitB.dl_ioA L0 P Q) WS HS LB rest0 lo sp) a.
Proof.
  intros L0 P Q WS HS LB rest0 lo sp a gq kq G1 G2 HL HSt HY.
  pose proof (HY (Core.P.Z_drep.dl_Ab L0, 4 * LB) (or_introl (or_introl eq_refl))) as Yb.
  pose proof (HY (Core.P.Z_drep.dl_Ah L0, 2 * HS) (or_introl (or_intror (or_introl eq_refl)))) as Yh.
  pose proof (HY (Core.P.Z_drep.dl_Ap L0, 2 * WS) (or_introl (or_intror (or_intror (or_introl eq_refl))))) as Yp.
  pose proof (HY (Core.P.Z_drep.dl_Aw L0, 2 * WS) (or_introl (or_intror (or_intror (or_intror (or_introl eq_refl))))))
    as Yw.
  pose proof (HY (Core.P.Z_drep.dl_As L0, 5968) (or_introl (or_intror (or_intror (or_intror (or_intror (or_introl
    eq_refl))))))) as Ys.
  pose proof (HY (gq, kq) (or_intror eq_refl)) as Yq.
  cbn [fst snd] in Yb, Yh, Yp, Yw, Ys, Yq.
  unfold W5BC.G.Z_defl_iface.slow_W, RtDeflKitB.dl_ioA. cbn [outside Core.P.Z_drep.dl_S Core.P.Z_drep.dl_As
    Core.P.Z_drep.dl_Aw Core.P.Z_drep.dl_Ap Core.P.Z_drep.dl_Ah Core.P.Z_drep.dl_Ab Core.P.Z_drep.dl_NO].
  clear HY. repeat split; lia.
Qed.

Section KitP.
Variable RT : AsanUbsan.W5B.A.RT_iface.rt_sig.
Hypothesis AF : AsanUbsan.W5B.A.RT_iface.art_facts RT.
Local Notation rts := (AsanUbsan.W5B.A.RT_iface.rts RT).

(** the call's placement: the six heap chunks live, the room in the output block, the stream inside the held class-5
    frame, lo between the runtime's stack floor and sp *)
Definition w3_geo (Σ : rts) (L0 : Core.P.Z_drep.dlay) (WS HS LB Q n gq kq f lo sp : Z) : Prop :=
  (forall y, In y (ZG_drepG.dchunksAG L0 WS HS LB) -> In y (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)) /\ In (gq, kq)
    (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)
  /\ gq <= Q /\ Q + n <= gq + kq
  /\ AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)] /\ f <= Core.P.Z_drep.dl_S L0 /\ Core.P.Z_drep.dl_S L0 + 112
    <= f + 2048
  /\ AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ - AsanUbsan.W5B.A.RT_iface.STACK_WIN <= lo /\ lo <= sp.

Lemma frame5A : forall (Σ : rts) (m : mem) f, AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> AsanUbsan.W5B.A.RT_iface.rt_frames
  RT Σ = [(f, 5%nat)] ->
  0 < f /\ f + 2048 <= AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ - AsanUbsan.W5B.A.RT_iface.STACK_WIN /\
    AsanUbsan.W5B.A.RT_iface.SEGTOP_A <= f
  /\ (forall p n, In (p, n) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) -> f + 2048 <= p \/ p + n <= f)
  /\ (forall p n, In (p, n) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) -> p + n <= shad f \/ shad (f + 2048) <= p)
  /\ (f + 2048 <= shad f \/ shad (f + 2048) <= f).
Proof.
  intros Σ m f HA EF.
  assert (IN : In (f, 5%nat) (AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ)) by (rewrite EF; left; reflexivity).
  pose proof (AsanUbsan.W5B.A.RT_iface.af_frames_range RT AF Σ m f 5%nat HA IN) as (F0 & F1 & _ & F2).
  pose proof (AsanUbsan.W5B.A.RT_iface.af_frames_align RT AF Σ m f 5%nat HA IN) as (_ & F3).
  pose proof (AsanUbsan.W5B.A.RT_iface.af_fshadow_apart RT AF Σ m f 5%nat HA IN) as (F4 & F5).
  pose proof (F5 f 5%nat IN) as F6.
  change (AsanUbsan.W5B.A.RT_iface.fs_size 5%nat) with 2048 in F1, F2, F4, F6.
  split; [exact F0|]. split; [exact F1|]. split; [exact F3|]. split; [exact F2|]. split; [exact F4| exact F6].
Qed.

Lemma heap6_live : forall (Σ : rts) L0 WS HS LB Q n gq kq f lo sp y,
  w3_geo Σ L0 WS HS LB Q n gq kq f lo sp -> heap6 L0 WS HS LB gq kq y -> In y (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ).
Proof.
  intros Σ L0 WS HS LB Q n gq kq f lo sp y (HC & HQ & _) [Hy| ->]; [exact (HC _ Hy)| exact HQ].
Qed.

(** ** 2. The five kinds of client address *)
Lemma w3_out_static : forall (Σ : rts) (m : mem) (L0 : Core.P.Z_drep.dlay) (P Q WS HS LB : Z) (rest0 : list byte)
    (lo sp f gq kq a : Z),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> w3_geo Σ L0 WS HS LB Q (Z.of_nat (length rest0)) gq kq f lo sp ->
  0x10000 <= a < AsanUbsan.W5B.A.RT_iface.SEGTOP_A ->
  outside (W5BC.G.Z_defl_iface.slow_W (RtDeflKitB.dl_ioA L0 P Q) WS HS LB rest0 lo sp) a.
Proof.
  intros Σ m L0 P Q WS HS LB rest0 lo sp f gq kq a HA G Ha.
  pose proof G as (_ & _ & G1 & G2 & EF & S1 & S2 & L1 & L2).
  pose proof (frame5A Σ m f HA EF) as (F0 & F1 & F3 & _).
  pose proof (AsanUbsan.W5B.A.RT_iface.af_sp0_range RT AF Σ m HA) as SP.
  apply (w3_out_gen L0 P Q WS HS LB rest0 lo sp a gq kq G1 G2).
  - left. clear - Ha L1 SP. unfold AsanUbsan.W5B.A.RT_iface.SEGTOP_A, AsanUbsan.W5B.A.RT_iface.STACK_WIN,
    AsanUbsan.W5B.A.RT_iface.USTACK_TOP in *. lia.
  - left. clear - Ha F3 S1. unfold AsanUbsan.W5B.A.RT_iface.SEGTOP_A in *. lia.
  - intros [y1 y2] Hy. pose proof (heap6_live Σ _ _ _ _ _ _ _ _ _ _ _ _ G Hy) as Hl.
    pose proof (AsanUbsan.W5B.A.RT_iface.af_live_range RT AF Σ m y1 y2 HA Hl) as (Y0 & Y1 & Y2). cbn [fst snd].
    clear - Ha Y2. unfold AsanUbsan.W5B.A.RT_iface.SEGTOP_A in *. lia.
Qed.

Lemma w3_out_stack : forall (Σ : rts) (m : mem) (L0 : Core.P.Z_drep.dlay) (P Q WS HS LB : Z) (rest0 : list byte)
    (lo sp f gq kq a : Z),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> w3_geo Σ L0 WS HS LB Q (Z.of_nat (length rest0)) gq kq f lo sp ->
  sp <= a ->
  outside (W5BC.G.Z_defl_iface.slow_W (RtDeflKitB.dl_ioA L0 P Q) WS HS LB rest0 lo sp) a.
Proof.
  intros Σ m L0 P Q WS HS LB rest0 lo sp f gq kq a HA G Ha.
  pose proof G as (_ & _ & G1 & G2 & EF & S1 & S2 & L1 & L2).
  pose proof (frame5A Σ m f HA EF) as (F0 & F1 & F3 & _).
  apply (w3_out_gen L0 P Q WS HS LB rest0 lo sp a gq kq G1 G2).
  - right. exact Ha.
  - right. clear - Ha S2 F1 L1 L2. lia.
  - intros [y1 y2] Hy. pose proof (heap6_live Σ _ _ _ _ _ _ _ _ _ _ _ _ G Hy) as Hl.
    pose proof (AsanUbsan.W5B.A.RT_iface.af_live_range RT AF Σ m y1 y2 HA Hl) as (Y0 & Y1 & Y2). cbn [fst snd].
    clear - Ha Y1 L1 L2. lia.
Qed.

Lemma w3_out_live : forall (Σ : rts) (m : mem) (L0 : Core.P.Z_drep.dlay) (P Q WS HS LB : Z) (rest0 : list byte)
    (lo sp f gq kq : Z) (x : Z * Z) (a : Z),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> w3_geo Σ L0 WS HS LB Q (Z.of_nat (length rest0)) gq kq f lo sp ->
  In x (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) -> fst x <= a < fst x + snd x ->
  (forall y, heap6 L0 WS HS LB gq kq y -> y <> x) ->
  outside (W5BC.G.Z_defl_iface.slow_W (RtDeflKitB.dl_ioA L0 P Q) WS HS LB rest0 lo sp) a.
Proof.
  intros Σ m L0 P Q WS HS LB rest0 lo sp f gq kq [p n] a HA G Hx Ha HN. cbn [fst snd] in Ha.
  pose proof G as (_ & _ & G1 & G2 & EF & S1 & S2 & L1 & L2).
  pose proof (frame5A Σ m f HA EF) as (F0 & F1 & F3 & FL & _).
  pose proof (AsanUbsan.W5B.A.RT_iface.af_live_range RT AF Σ m p n HA Hx) as (X0 & X1 & X2).
  pose proof (FL p n Hx) as XF.
  apply (w3_out_gen L0 P Q WS HS LB rest0 lo sp a gq kq G1 G2).
  - left. clear - Ha X1 L1. lia.
  - clear - Ha XF S1 S2. destruct XF as [XF|XF]; [right; lia| left; lia].
  - intros y Hy. pose proof (heap6_live Σ _ _ _ _ _ _ _ _ _ _ _ _ G Hy) as Hl.
    pose proof (RtDeflKitB2.live_apartA RT AF Σ m y (p, n) HA Hl Hx (HN y Hy)) as D.
    destruct y as [y1 y2]. cbn [fst snd] in D |- *. clear - Ha D. lia.
Qed.

Lemma w3_out_frame : forall (Σ : rts) (m : mem) (L0 : Core.P.Z_drep.dlay) (P Q WS HS LB : Z) (rest0 : list byte)
    (lo sp f gq kq a : Z),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> w3_geo Σ L0 WS HS LB Q (Z.of_nat (length rest0)) gq kq f lo sp ->
  f <= a < f + 2048 -> (a < Core.P.Z_drep.dl_S L0 \/ Core.P.Z_drep.dl_S L0 + 112 <= a) ->
  outside (W5BC.G.Z_defl_iface.slow_W (RtDeflKitB.dl_ioA L0 P Q) WS HS LB rest0 lo sp) a.
Proof.
  intros Σ m L0 P Q WS HS LB rest0 lo sp f gq kq a HA G Ha HSt.
  pose proof G as (_ & _ & G1 & G2 & EF & S1 & S2 & L1 & L2).
  pose proof (frame5A Σ m f HA EF) as (F0 & F1 & F3 & FL & _).
  apply (w3_out_gen L0 P Q WS HS LB rest0 lo sp a gq kq G1 G2).
  - left. clear - Ha F1 L1. lia.
  - exact HSt.
  - intros [y1 y2] Hy. pose proof (heap6_live Σ _ _ _ _ _ _ _ _ _ _ _ _ G Hy) as Hl.
    pose proof (FL y1 y2 Hl) as D. cbn [fst snd]. clear - Ha D. lia.
Qed.

Lemma w3_out_fshadow : forall (Σ : rts) (m : mem) (L0 : Core.P.Z_drep.dlay) (P Q WS HS LB : Z) (rest0 : list byte)
    (lo sp f gq kq a : Z),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> w3_geo Σ L0 WS HS LB Q (Z.of_nat (length rest0)) gq kq f lo sp ->
  shad f <= a < shad (f + 2048) ->
  outside (W5BC.G.Z_defl_iface.slow_W (RtDeflKitB.dl_ioA L0 P Q) WS HS LB rest0 lo sp) a.
Proof.
  intros Σ m L0 P Q WS HS LB rest0 lo sp f gq kq a HA G Ha.
  pose proof G as (_ & _ & G1 & G2 & EF & S1 & S2 & L1 & L2).
  pose proof (frame5A Σ m f HA EF) as (F0 & F1 & F3 & FL & FS & FF).
  pose proof (AsanUbsan.W5B.A.RT_iface.af_sp0_range RT AF Σ m HA) as SP. pose proof (AsanUbsan.W5B.A.RT_iface.af_sp0_win
    RT AF Σ m HA) as SW.
  assert (SH : shad (f + 2048) <= 2 ^ 44 + SHB).
  { unfold shad. assert (E : (f + 2048) / 8 <= 2 ^ 47 / 8).
    { apply Z.div_le_mono; [lia|]. clear - F1 SP. unfold AsanUbsan.W5B.A.RT_iface.USTACK_TOP,
      AsanUbsan.W5B.A.RT_iface.STACK_WIN in *. lia. }
    change (2 ^ 47 / 8) with (2 ^ 44) in E. lia. }
  apply (w3_out_gen L0 P Q WS HS LB rest0 lo sp a gq kq G1 G2).
  - left. clear - Ha SH L1 SW. unfold SHB, AsanUbsan.W5B.A.RT_iface.STACK_WIN in *. lia.
  - clear - Ha FF S1 S2. destruct FF as [FF|FF]; [right; lia| left; lia].
  - intros [y1 y2] Hy. pose proof (heap6_live Σ _ _ _ _ _ _ _ _ _ _ _ _ G Hy) as Hl.
    pose proof (FS y1 y2 Hl) as D. cbn [fst snd]. clear - Ha D. lia.
Qed.

(** ** 3. A client address of a kept live list (aclient), outside the stream *)
Lemma aclient_monoA : forall (Lk L : list (Z * Z)) fr sp a, incl Lk L -> AsanUbsan.W5B.A.RT_iface.aclient Lk fr sp a ->
  AsanUbsan.W5B.A.RT_iface.aclient L fr sp a.
Proof.
  intros Lk L fr sp a IL [H| [H| [(p & n & Hin & Hp)| H]]].
  - left. exact H.
  - right; left. exact H.
  - right; right; left. exists p, n. split; [exact (IL _ Hin)| exact Hp].
  - right; right; right. exact H.
Qed.

Lemma w3_out_aclient : forall (Σ : rts) (m : mem) (L0 : Core.P.Z_drep.dlay) (P Q WS HS LB : Z) (rest0 : list byte)
    (lo sp f gq kq : Z) (Lk : list (Z * Z)) (a : Z),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> w3_geo Σ L0 WS HS LB Q (Z.of_nat (length rest0)) gq kq f lo sp -> incl Lk
    (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) ->
  (forall x y, In x Lk -> heap6 L0 WS HS LB gq kq y -> y <> x) ->
  AsanUbsan.W5B.A.RT_iface.aclient Lk (AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ) sp a -> (a < Core.P.Z_drep.dl_S L0 \/
    Core.P.Z_drep.dl_S L0 + 112 <= a) ->
  outside (W5BC.G.Z_defl_iface.slow_W (RtDeflKitB.dl_ioA L0 P Q) WS HS LB rest0 lo sp) a.
Proof.
  intros Σ m L0 P Q WS HS LB rest0 lo sp f gq kq Lk a HA G IL HN HC HSt.
  pose proof G as (_ & _ & _ & _ & EF & _).
  destruct HC as [(H1 & _)| [H| [(p & n & Hin & Hp)| [(f' & k & Hin & Hf)| (f' & k & Hin & Hf)]]]].
  - exact (w3_out_stack Σ m L0 P Q WS HS LB rest0 lo sp f gq kq a HA G H1).
  - pose proof (AsanUbsan.W5B.A.D_clx.client_static_range a H) as R.
    exact (w3_out_static Σ m L0 P Q WS HS LB rest0 lo sp f gq kq a HA G R).
  - exact (w3_out_live Σ m L0 P Q WS HS LB rest0 lo sp f gq kq (p, n) a HA G (IL _ Hin) Hp
             (fun y Hy => HN (p, n) y Hin Hy)).
  - rewrite EF in Hin. destruct Hin as [E|[]]. injection E as E1 E2. subst f' k.
    change (AsanUbsan.W5B.A.RT_iface.fs_size 5%nat) with 2048 in Hf.
    apply (w3_out_frame Σ m L0 P Q WS HS LB rest0 lo sp f gq kq a HA G); [lia| exact HSt].
  - rewrite EF in Hin. destruct Hin as [E|[]]. injection E as E1 E2. subst f' k.
    change (AsanUbsan.W5B.A.RT_iface.fs_size 5%nat) with 2048 in Hf.
    exact (w3_out_fshadow Σ m L0 P Q WS HS LB rest0 lo sp f gq kq a HA G Hf).
Qed.
End KitP.
