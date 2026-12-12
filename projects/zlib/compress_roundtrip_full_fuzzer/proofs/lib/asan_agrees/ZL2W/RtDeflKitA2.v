(** * ZL2W.RtDeflKitA2 — the AX deflate bridge's environment kit (              ,           ; route (V), the BPRE
      environment pieces of ZL2W/RtDeflJKA).  NEW.

    - [za_env_AXk], [held_frames_AXk], [strm_ok_AXk]: g-residue's ZL2W/RtDinitAXJK lemmas (021fa887, section
      ZaEnvAX), restated here verbatim so this bridge does not load the deflateInit2 texts;
    - [denvAG_ofA]: W5AR/A/ZAr_envL's [denvAG] (the deflate body's environment at the walk's sizes) from W5A's
      za_env, the stream's five chunks live, the stream home (strm_ok: in a frame) and LIB_A;
    - [dlay_belowAG_ofA]: the five blocks and the stream below lo (denvAG_geom). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtShome.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface expanded *)
Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
(* kitfix4 alias stage: Module ZAK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit expanded *)
(* kitfix4 alias stage: Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA expanded *)
(* kitfix4 alias stage: Module ZGG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG expanded *)
(* kitfix4 alias stage: Module ZEL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL expanded *)
(* kitfix4 alias stage: Module PZD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep expanded *)
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section KitEnv.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sig.
Hypothesis AF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.art_facts RT.
Local Notation rts := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

Local Notation glX := (envAXS (St := St) addr rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).

(** ** 1. g-residue's RtDinitAXJK ZaEnvAX lemmas, verbatim *)
Lemma za_env_AXk : forall (Σ : rts) (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp : word) (lo : Z),
  glX Σ c s m O sp tp lo -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT Σ = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP ->
  lo + ZI.ZA_STACK <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ = [(rcX_ff c, 5%nat)] ->
  ZI.za_env RT Σ m sp lo.
Proof.
  intros Σ c s m O sp tp lo ENV CE LOS SPA FR.
  pose proof ENV as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_sp0_range RT AF Σ m ART0) as SP0R.
  unfold ZI.za_env. split; [exact ART0|]. split; [exact MI0|]. split; [exact STK0|].
  split; [unfold STACK_WIN_X, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN in *; lia|]. split; [exact LOS|].
  split; [unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP in *; lia|]. split; [exact SPA|]. split; [lia|].
  split; [rewrite FR; cbn [length]; unfold ZI.ZA_FRAMES, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.FRAMES_MAX; lia|].
  rewrite CE. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP, UTOP in *. lia.
Qed.

(**                the A-world frame list is fixed by memory only up to order, so the old frames-determinism
    hypothesis fails at RTC; the held-frame form below is all held_frames_AXk needs, and the old one implies it *)
Hypothesis ART_fr_held : forall (Σ Σ' : rts) (m : mem) (f : Z), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ' m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ' = [(f, 5%nat)] -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)].

Lemma held_frames_AXk : forall (Σ : rts) (c : rcX) (s : St) (m : mem) (A n : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m ->
  RtShome.shome (ffrAX (St := St)) (ffheldAX (St := St) rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) rt_flag5) c s m A n ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ = [(rcX_ff c, 5%nat)].
Proof.
  intros Σ c s m A n AR (FF & (EF & _) & (EF' & Σ0 & AR0 & FR0 & _) & _ & _). subst FF.
  exact (ART_fr_held Σ Σ0 m _ AR AR0 FR0).
Qed.

Lemma strm_ok_AXk : forall (Σ : rts) (c : rcX) (s : St) (m : mem) (S : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m ->
  RtShome.shome (ffrAX (St := St)) (ffheldAX (St := St) rts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT) rt_flag5) c s m S 112 ->
  S mod 8 = 0 -> acc psegs m S 112 ->
  ZI.strm_ok RT Σ m S.
Proof.
  intros Σ c s m S AR H S8 ACC. pose proof (held_frames_AXk Σ c s m S 112 AR H) as FR.
  destruct H as (FF & (EF & _) & _ & L1 & L2). subst FF.
  unfold ZI.strm_ok, ZI.ZS_SIZEOF. split; [exact S8|]. split; [| exact ACC].
  exists (rcX_ff c), 5%nat. rewrite FR. split; [left; reflexivity|].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.fs_size, rta_ff_size in *. change (Z.shiftl 64 (Z.of_nat 5)) with 2048. lia.
Qed.

(** ** 2. The deflate body's environment *)
Lemma denvAG_ofA : forall (Σ : rts) (m : mem) (L : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dlay) (WS HS LB : Z) (sp : word) (lo : Z),
  ZI.za_env RT Σ m sp lo ->
  (forall ch, In ch (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.dchunksAG L WS HS LB) -> In ch (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)) ->
  ZI.strm_ok RT Σ m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_S L) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.LIB_A m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.denvAG RT Σ m L WS HS LB (bv_unsigned sp) lo.
Proof.
  intros Σ m L WS HS LB sp lo (ART0 & MI0 & STK0 & LOW & LOS & TOP & AL & SPS0 & FRM & CEIL) LV
         (S8 & (f & k & INf & F1 & F2) & ACC) LIB.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FR1 & _ & _).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_sp0_range RT AF Σ m ART0) as SP0R.
  constructor.
  - exact ART0.
  - exact MI0.
  - exact STK0.
  - exact LOW.
  - exact TOP.
  - exact AL.
  - exact CEIL.
  - exact LV.
  - left. exists f, k. split; [exact INf|]. unfold ZI.ZS_SIZEOF in F2. lia.
  - unfold ZI.ZS_SIZEOF in F2, ACC. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP in FR1, SP0R.
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.zsh_of_acc; [exact S8| lia| change (8 * Z.of_nat 14) with 112; lia|].
    change (8 * Z.of_nat 14) with 112. exact ACC.
  - exact FRM.
  - exact LIB.
Qed.

(** the same straight from envAXS (no za_env: deflate's stack budget ZA_DEFL_STACK is below za_env's ZA_STACK) *)
Lemma denvAG_ofGLX : forall (Σ : rts) (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp : word) (lo : Z)
    (L : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dlay) (WS HS LB : Z),
  glX Σ c s m O sp tp lo -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_ceil RT Σ = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_frames RT Σ = [(rcX_ff c, 5%nat)] ->
  (forall ch, In ch (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.dchunksAG L WS HS LB) -> In ch (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ)) ->
  ZI.strm_ok RT Σ m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_S L) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.denvAG RT Σ m L WS HS LB (bv_unsigned sp) lo.
Proof.
  intros Σ c s m O sp tp lo L WS HS LB ENV CE SPA FR LV (S8 & (f & k & INf & F1 & F2) & ACC).
  pose proof ENV as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FR1 & _ & _).
  constructor.
  - exact ART0.
  - exact MI0.
  - exact STK0.
  - unfold STACK_WIN_X, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN in *. lia.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP in *. lia.
  - exact SPA.
  - rewrite CE. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP, UTOP in *. lia.
  - exact LV.
  - left. exists f, k. split; [exact INf|]. unfold ZI.ZS_SIZEOF in F2. lia.
  - unfold ZI.ZS_SIZEOF in F2, ACC. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.STACK_WIN, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP in FR1, SP0R.
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.zsh_of_acc; [exact S8| lia| change (8 * Z.of_nat 14) with 112; lia|].
    change (8 * Z.of_nat 14) with 112. exact ACC.
  - rewrite FR. cbn [length]. unfold ZI.ZA_FRAMES, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.FRAMES_MAX. lia.
  - exact LIBm.
Qed.

Lemma dlay_belowAG_ofA : forall (Σ : rts) (m : mem) (L : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dlay) (WS HS LB : Z) (sp : word) (lo : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.denvAG RT Σ m L WS HS LB (bv_unsigned sp) lo -> lo <= bv_unsigned sp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.dlay_belowAG L WS HS LB lo (bv_unsigned sp).
Proof.
  intros Σ m L WS HS LB sp lo D LS.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.denvAG_geom RT AF Σ m L WS HS LB (bv_unsigned sp) lo D) as G.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.dlay_belowAG. lia.
Qed.
End KitEnv.

(** ** 3. A writable range of the round trip's ASan image reads back as bytes (          's ZL2W/RtWrBytes at
    rta_psegs, by RtEnvA0.wview_mrdA0: every writable segment of this image is readable) *)
Definition rd_or0A (m : mem) (Q : Z) (i : nat) : byte :=
  match mrd psegs m (wa (Q + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end.

Lemma wr_at_bytesA : forall (m : mem) Q n, 0 <= n -> wr_at psegs m Q n ->
  exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at psegs m Q bs.
Proof.
  intros m Q n Hn (HQ & Hhi & HW).
  exists (map (rd_or0A m Q) (seq 0 (Z.to_nat n))).
  rewrite length_map, length_seq, Z2Nat.id by exact Hn. split; [reflexivity|].
  split; [exact HQ|]. split; [rewrite length_map, length_seq, Z2Nat.id by exact Hn; exact Hhi|].
  intros i Hi. rewrite length_map, length_seq in Hi.
  rewrite nth_error_map, (nth_error_nth' (seq 0 (Z.to_nat n)) 0%nat) by (rewrite length_seq; exact Hi).
  rewrite seq_nth by exact Hi. cbn [option_map]. rewrite Nat.add_0_l. unfold rd_or0A.
  destruct (wview_mrdA0 m (wa (Q + Z.of_nat i))) as [b Hb]; [apply HW; lia|].
  rewrite Hb. reflexivity.
Qed.

Lemma wr_at_u8arrA : forall (m : mem) Q n, 0 <= n -> wr_at psegs m Q n ->
  exists rest0 : list byte, Z.of_nat (length rest0) = n /\ u8arr psegs m Q rest0.
Proof.
  intros m Q n Hn HW. destruct (wr_at_bytesA m Q n Hn HW) as (bs & Hl & Hb).
  exists bs. split; [exact Hl|]. split; [exact Hb| rewrite Hl; exact HW].
Qed.

(** ** 4. Live chunks: two different ones are apart; two entries at different places of a NoDup list differ *)
Lemma nodup_app_neqA : forall {A : Type} (l1 l2 : list A) x y, List.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  intros A l1 l2 x y. induction l1 as [|a l1 IH]; intros N H1 H2 E; [destruct H1|].
  cbn [app] in N. apply List.NoDup_cons_iff in N. destruct N as (Na & N).
  destruct H1 as [<-|H1].
  - apply Na. apply in_or_app. right. rewrite E. exact H2.
  - exact (IH N H1 H2 E).
Qed.

Lemma nodup_app_lA : forall {A : Type} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l1.
Proof.
  intros A l1 l2. induction l1 as [|a l1 IH]; intros N; [constructor|].
  cbn [app] in N. apply List.NoDup_cons_iff in N. destruct N as (Na & N).
  constructor; [| exact (IH N)]. intros H. apply Na. apply in_or_app. left. exact H.
Qed.

Section KitLive.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_sig.
Hypothesis AF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.art_facts RT.

Lemma live_apartA : forall (Σ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rts RT) (m : mem) (x y : Z * Z), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.ART RT Σ m ->
  In x (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ) -> In y (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.rt_live RT Σ) -> x <> y ->
  fst x + snd x <= fst y \/ fst y + snd y <= fst x.
Proof.
  intros Σ m [p1 n1] [p2 n2] HA Hx Hy Hne. cbn [fst snd].
  destruct (in_split _ _ Hx) as (l1 & l2 & E).
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.af_live_disj RT AF Σ m p1 n1 p2 n2 l1 l2 HA E).
  rewrite E in Hy. apply in_app_or in Hy. apply in_or_app.
  destruct Hy as [H|[H|H]]; [left; exact H| exfalso; apply Hne; exact H| right; exact H].
Qed.
End KitLive.
