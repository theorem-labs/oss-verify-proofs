(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtDendBXJK.v from ZL2W/RtDendAXJK.v, stage md5                                  *)
(** * ZL2W.RtDendBXJK — the AX end twin's K bridge (g-residue,           ;           "init / end twins").  NEW.
    [rta_dend_AXJK]: RtM2ZDefsJKB.rta_dend_specJK at the AX instance (env envAX, link glk2, rep RtM0DRepB's dsrA /
    dsownA, cost ZA_END_COST), from ZL2W/RtDendJB r3's deflateEnd_JA by JM_mono, with the glue RtW5AGlueBX
    (frameAX_w5a at the post's live list, envAXS_w5a) and RtDinitBXJK's env facts (za_env_AX, strm_ok_AX).
    - the stream: dsrA's existential state [sa] and private stream [z] as the walk's ZApiInst stream [mkDZ sa z];
    - the chunks: dsownA's are dchunksAG (RtM0DRepB.dsownA_chunks), distinct and live, so the runtime's live list is a
      permutation of them and a rest [base] ([perm_split_of_incl]), r3's premise;
    - the answer: deflateEnd's [dend_rc sa] is RT's [rt_dend t] (M0J's status face dm0w_status; deflateStateCheck
      passes by DRebaseFaces.dm0w_inv), [dend_rc_AX].
    Named hypotheses: RtDendJB's (AF AXF FREEC MR_mat), the glue's (KCS KS KC K5 KSH,        at RTBA), ART_fr_det and
    and the instance's stack budget [ZSTK]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface
  AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtShomeB
  AsanUbsan.ZL2W.RtM2ZDefsB Core.ZL2W.RtM2ZDefs AsanUbsan.ZL2W.RtM2ZDefsJKB AsanUbsan.ZL2W.GzCallJB
  AsanUbsan.ZL2W.RtEnvBXLawsJK2 AsanUbsan.ZL2W.RtW5AGlueBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM0DRepB Core.ZL2W.RtM0DRepG
  AsanUbsan.ZL2W.RtDendJB AsanUbsan.ZL2W.RtDinitBXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zh_kit AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.D_clx AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.MallocCoreJ Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg Core.ZL2.DhRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZApiInst
  ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.RefDeflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DRebaseStmt Core.M0J.DRebaseFaces.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* the body that zify_convert_to_euclidean_division_equations_flag has here comes from ubsan_halts/Spec/ZInst.v *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
#[local] Transparent ubsan_halts.Spec.ZInst.the_zapi.

(** ** list facts *)
Lemma nodup_app_r : forall {A : Type} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof.
  intros A l1 l2. induction l1 as [|x l1 IH]; intros H; [exact H|].
  cbn [app] in H. apply List.NoDup_cons_iff in H. exact (IH (proj2 H)).
Qed.

Lemma nodup_app_disj : forall {A : Type} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  intros A l1 l2 x. induction l1 as [|y l1 IH]; intros H Hx; [destruct Hx|].
  cbn [app] in H. apply List.NoDup_cons_iff in H. destruct H as (Ny & H).
  destruct Hx as [<-|Hx]; [intros Hin; apply Ny; apply in_or_app; right; exact Hin| exact (IH H Hx)].
Qed.

Lemma perm_mid_front : forall {A : Type} (P D Q : list A), Permutation ((P ++ D) ++ Q) (D ++ (P ++ Q)).
Proof.
  intros A P D Q. rewrite app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

Lemma nodup_drop_mid : forall {A : Type} (P D Q : list A), List.NoDup ((P ++ D) ++ Q) -> List.NoDup (P ++ Q).
Proof.
  intros A P D Q H. apply (nodup_app_r D). exact (Stdlib.Sorting.Permutation.Permutation_NoDup (perm_mid_front P D Q) H).
Qed.

Lemma nodup_mid : forall {A : Type} (P D Q : list A), List.NoDup ((P ++ D) ++ Q) -> List.NoDup D.
Proof.
  intros A P D Q H. pose proof (Stdlib.Sorting.Permutation.Permutation_NoDup (perm_mid_front P D Q) H) as H'.
  clear H. induction D as [|x D IH]; [constructor|]. cbn [app] in H'. apply List.NoDup_cons_iff in H'.
  destruct H' as (Nx & H'). constructor; [| exact (IH H')]. intros Hx. apply Nx. apply in_or_app. left. exact Hx.
Qed.

Lemma nodup_mid_disj : forall {A : Type} (P D Q : list A) x, List.NoDup ((P ++ D) ++ Q) -> In x D -> ~ In x (P ++ Q).
Proof.
  intros A P D Q x H Hx. exact (nodup_app_disj D (P ++ Q) x (Stdlib.Sorting.Permutation.Permutation_NoDup (perm_mid_front P D Q) H) Hx).
Qed.

(** distinct chunks, all live in a distinct list: the list is a permutation of them and a rest *)
Lemma perm_split_of_incl : forall {A : Type} (ch l : list A), List.NoDup ch -> List.NoDup l -> incl ch l ->
  exists base, Permutation l (ch ++ base).
Proof.
  intros A ch. induction ch as [|x ch IH]; intros l N1 N2 I.
  - exists l. reflexivity.
  - assert (Hx : In x l) by (apply I; left; reflexivity).
    destruct (in_split _ _ Hx) as (l1 & l2 & E). subst l.
    apply List.NoDup_cons_iff in N1. destruct N1 as (Nx & N1).
    destruct (IH (l1 ++ l2) N1 (List.NoDup_remove_1 l1 l2 x N2)) as (base & P).
    + intros y Hy. assert (Hy' : In y (l1 ++ x :: l2)) by (apply I; right; exact Hy).
      apply in_app_iff in Hy'. apply in_app_iff. destruct Hy' as [H|[H|H]]; [left; exact H| | right; exact H].
      exfalso. apply Nx. rewrite H. exact Hy.
    + exists base. apply Permutation_sym. eapply perm_trans; [| apply Permutation_middle].
      cbn [app]. apply perm_skip. apply Permutation_sym. exact P.
Qed.

(** ** deflateEnd's answer is RT's: the status agrees (dm0w_status) and passes deflateStateCheck (dm0w_inv) *)
Lemma dend_rc_AX : forall (sa : ubsan_halts.Z.DeflateState.deflate_state) (z : ubsan_halts.Z.ZIface.zstrm) (t :
  PngModel.Deflate.DSt), DRebaseStmt.dm0w sa t ->
  ubsan_halts.Spec.ZApi.d_end ubsan_halts.Spec.ZInst.the_zapi (ubsan_halts.Z.ZApiInst.mkDZ sa z) <>
    ubsan_halts.Z.ZIface.Z_STREAM_ERROR
  /\ W5B.A.Zlib_iface.wint (ubsan_halts.Spec.ZApi.d_end ubsan_halts.Spec.ZInst.the_zapi (ubsan_halts.Z.ZApiInst.mkDZ sa
    z)) = RtM2ZDefs.rwint (DhRt.rt_dend t).
Proof.
  intros sa z t H.
  pose proof (DRebaseFaces.dm0w_inv sa t H) as ((DDs & _) & _). destruct DDs as (DW & _).
  pose proof (ubsan_halts.Z.RefDeflateRel.df_status _ DW) as CHK.
  pose proof (DRebaseStmt.dm0w_status sa t H) as EST.
  cbv [ubsan_halts.Spec.ZApi.d_end ubsan_halts.Spec.ZInst.the_zapi ubsan_halts.Z.ZApiInst.zinst]. cbn
    [ubsan_halts.Z.ZApiInst.dz_s]. unfold ubsan_halts.Z.HarnessSmall.dend_rc, DhRt.rt_dend. rewrite CHK, <- EST.
  split.
  - destruct (Z.eqb _ _); discriminate.
  - unfold W5B.A.Zlib_iface.wint, RtM2ZDefs.rwint. reflexivity.
Qed.

Lemma rt_dend_rangeA : forall t, - 2 ^ 31 <= DhRt.rt_dend t < 2 ^ 31.
Proof.
  intros t. unfold DhRt.rt_dend. destruct (Z.eqb _ _).
  - cbv. split; [discriminate| reflexivity].
  - cbv. split; [discriminate| reflexivity].
Qed.

Definition dend_costAX (Ob : list (Core.ZL2.RtMSpec.gptr * Z)) (ds : option Core.ZL2.RtMSpec.dblk *
  PngModel.Deflate.DSt) (S : Z) : Z := W5B.A.Zlib_iface.ZA_END_COST.

Section DendAXJK.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : AsanUbsan.W5B.A.RT_iface.rt_sig.
(** ZL2W/RtDendJB's hypotheses *)
Hypothesis AF : AsanUbsan.W5B.A.RT_iface.art_facts RT.
Hypothesis AXF : W5B.A.ZA_kit.art_xfacts RT.
Hypothesis FREEC : W5E.MallocCoreJ.free_coreJ step nexit silent MR RT ubsan_halts.Spec.Prog.ps_so RtMSpecA.a_free_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> Asan.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation rts := (AsanUbsan.W5B.A.RT_iface.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

(** RtW5AGlueBX's instance facts (       confirms each at RTBA) *)
Hypothesis KCS : forall a, rt_cstatic a -> AsanUbsan.W5B.A.RT_iface.client_static a.
Hypothesis KS : forall (Σ Σ' : rts) (m m' : mem) x,
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> AsanUbsan.W5B.A.RT_iface.ART RT Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ' = AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ -> AsanUbsan.W5B.A.RT_iface.rt_sp0
    RT Σ' = AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ -> AsanUbsan.W5B.A.RT_iface.rt_vsh RT Σ' =
    AsanUbsan.W5B.A.RT_iface.rt_vsh RT Σ ->
  ((AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ - AsanUbsan.W5B.A.RT_iface.STACK_WIN <= x <
    AsanUbsan.W5B.A.RT_iface.USTACK_TOP)
   \/ (exists p n, In (p, n) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) /\ In (p, n) (AsanUbsan.W5B.A.RT_iface.rt_live RT
     Σ') /\ p <= x < p + n)) ->
  m' (wa (shad x)) = m (wa (shad x)) /\ (wview psegs m (wa (shad x)) <> None -> wview psegs m' (wa (shad x)) <> None).
Hypothesis KC : forall (Σ Σ' : rts) (m m' : mem) f a,
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> AsanUbsan.W5B.A.RT_iface.ART RT Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)] -> AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ' =
    AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ ->
  (f + 2040 <= a < f + 2048 \/ a = rt_flag5 Σ f) ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
Hypothesis K5 : forall (Σ Σ' : rts) (m m' : mem),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> AsanUbsan.W5B.A.RT_iface.ART RT Σ' m' -> AsanUbsan.W5B.A.RT_iface.rt_frames RT
    Σ' = AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ -> AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ' =
    AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts) (m : mem), AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> sha_consts m.
(** RtEnvAXFs's frames fact and RtEnvBXLawsJK's slot placement *)
Hypothesis ART_fr_det : forall (Σ Σ' : rts) (m : mem), AsanUbsan.W5B.A.RT_iface.ART RT Σ m ->
  AsanUbsan.W5B.A.RT_iface.ART RT Σ' m -> AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = AsanUbsan.W5B.A.RT_iface.rt_frames
  RT Σ'.
(** live blocks lie apart from the held frame: AF's af_frames_range at the K entry's one frame (          ,
                   witness table option (a): one runtime premise fewer, and it holds at RTC as well) *)
Lemma live_ff_apart_AF : forall Σ m p n f, AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> In (p, n)
  (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) ->
  AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)] -> p + n <= f \/ f + rta_ff_cls <= p.
Proof.
  intros Σ m p n f AR Hp FR.
  assert (Hf : In (f, 5%nat) (AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ)) by (rewrite FR; left; reflexivity).
  pose proof (AsanUbsan.W5B.A.RT_iface.af_frames_range RT AF Σ m f 5%nat AR Hf) as (_ & _ & _ & FL).
  pose proof (FL p n Hp) as H. change (AsanUbsan.W5B.A.RT_iface.fs_size 5) with 2048 in H. unfold rta_ff_cls. lia.
Qed.
(** the instance's stack budget for deflateEnd *)
Variable zstk : RtM2ZDefs.rt_zcallee -> Z.
Hypothesis ZSTK : W5B.A.Zlib_iface.ZA_STACK <= zstk RtM2ZDefs.ZDEnd.

Local Notation envX := (envAX (St := ubsan_halts.Spec.Prog.PState) Core.ZL2.RtMSpec.gaddr rts
  (AsanUbsan.W5B.A.RT_iface.ART RT) (AsanUbsan.W5B.A.RT_iface.rt_live RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT)
  (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT)
                        (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glXP := (envAXS (St := ubsan_halts.Spec.Prog.PState) Core.ZL2.RtMSpec.gaddr rts
  (AsanUbsan.W5B.A.RT_iface.ART RT) (AsanUbsan.W5B.A.RT_iface.rt_live RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT)
  (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT)
                        (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvBXLawsJK2.glk2 (St := ubsan_halts.Spec.Prog.PState) RT Core.ZL2.RtMSpec.gaddr
  (AsanUbsan.W5B.A.RT_iface.ART RT) (AsanUbsan.W5B.A.RT_iface.rt_live RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT)
                          (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT) (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic
                            rt_flag5 rt_allowB).
Local Notation ffheldX := (ffheldAX (St := ubsan_halts.Spec.Prog.PState) rts (AsanUbsan.W5B.A.RT_iface.ART RT)
  (AsanUbsan.W5B.A.RT_iface.rt_frames RT) rt_flag5).

Theorem rta_dend_AXJK :
  @RtM2ZDefsJKB.rta_dend_specJK step nexit silent MR RT ubsan_halts.Spec.Prog.PState Core.ZL2.RtMSpec.gptr rcX
    (RtMSpecA.rzc_specA cu u2win) Core.ZL2.RtMSpec.gaddr
    envX (frameAX (St := ubsan_halts.Spec.Prog.PState)) (clientAX (St := ubsan_halts.Spec.Prog.PState)) zstk
      (RtM0DRepB.dsrA Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr)
    (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr) glk2X dend_costAX (ffrAX (St := ubsan_halts.Spec.Prog.PState)) ffheldX.
Proof.
  unfold RtM2ZDefsJKB.rta_dend_specJK, GzCallJB.call_contractJ2.
  intros kcr rrm Ob ds S COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  destruct PRE as (-> & DSR & (ni & ai & ti & no & ao & to & p1 & p2 & PUB) & S0 & (CLI & S8) & HOME & ACC).
  destruct ds as [ob tD].
  destruct (RtM0DRepB.dsrA_elim Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr ob tD m S DSR) as (b & L & sa & z & -> & HB
    & ES & DRQ & ZR & DM0).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof HOME as (FF & (EFF & _) & _ & HS1 & HS2). subst FF.
  pose proof (RtDinitBXJK.held_frames_AX RT rt_flag5 ART_fr_det Σ c s m S 112 ART0 HOME) as FR1.
  pose proof (RtDinitBXJK.za_env_AX Core.ZL2.RtMSpec.gaddr RT AF rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m _ sp tp
    lo GLX CE1
                ltac:(lia) SPA FR1) as ZAE.
  pose proof (RtDinitBXJK.strm_ok_AX RT rt_flag5 ART_fr_det Σ c s m S ART0 HOME S8 ACC) as STR.
  assert (TPE : tp = Z_to_bv 64 AsanUbsan.W5B.A.D_defs.TP_A) by (rewrite ETP; reflexivity).
  (* the stream's chunks, distinct and live *)
  set (ch := ZG_drepG.dchunksAG L (RtM0DRepG.gWS tD) (RtM0DRepG.gHS tD) (RtM0DRepG.gLB tD)).
  assert (CH : map (oblk Core.ZL2.RtMSpec.gaddr) (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr (Some b, tD)) = ch)
    by exact (RtM0DRepB.dsownA_chunks Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr b L tD HB).
  rewrite map_app, CH in ND, INCL.
  rewrite RtDinitBXJK.fp_of_app in APO. apply Forall_app in APO. destruct APO as (APO & _).
  assert (NDL : List.NoDup (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)).
  { apply RtDinitBXJK.nodup_of_fst. intros l1 p n l2 E. exact (@W5B.A.ZA_kit.xf_live_nodup RT AXF Σ m l1 p n l2 ART0 E).
    }
  assert (ICH : incl ch (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)).
  { intros x Hx. apply INCL. apply in_or_app. left. apply in_or_app. right. exact Hx. }
  destruct (perm_split_of_incl ch (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) (nodup_mid _ _ _ ND) NDL ICH) as (base & LVP).
  assert (INB : forall x, In x (map (oblk Core.ZL2.RtMSpec.gaddr) Ob ++ rcX_live c) -> In x base).
  { intros x Hx. assert (Hl : In x (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)).
    { apply INCL. apply in_app_iff in Hx. apply in_app_iff. destruct Hx as [H|H]; [left; apply in_or_app; left; exact H| right; exact H]. }
    pose proof (Permutation_in _ LVP Hl) as H. apply in_app_iff in H. destruct H as [H|H]; [| exact H].
    exfalso. exact (nodup_mid_disj _ _ _ x ND H Hx). }
  assert (IBS : forall x, In x base -> In x (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)).
  { intros x Hx. apply (Permutation_in _ (Permutation_sym LVP)). apply in_or_app. right. exact Hx. }
  assert (LIVE5 : length (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr (Some b, tD)) = 5%nat).
  { rewrite <- (length_map (oblk Core.ZL2.RtMSpec.gaddr)), CH. reflexivity. }
  (* deflateEnd's answer *)
  destruct (dend_rc_AX sa z tD DM0) as (DE & ERC).
  assert (CRED : W5B.A.Zlib_iface.ZA_END_COST <= AsanUbsan.W5B.A.RT_iface.rt_credit RT Σ) by (unfold dend_costAX in
    COST; lia).
  pose proof (RtDendJB.deflateEnd_JA RT AF AXF step nexit silent MR FREEC MR_mat cu u2win) as JA.
  unfold RtDendJB.dendJ_JMstmt in JA.
  specialize (JA Σ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
                 (Asan.Lib.Fcsr0.mkFc fc FRM0) m S ch base (ubsan_halts.Z.ZApiInst.mkDZ sa z) ni ai ti no ao to p1 p2 lo
                   L sa (RtM0DRepG.gWS tD) (RtM0DRepG.gHS tD)
                 (RtM0DRepG.gLB tD) b tD s eq_refl TPE PUB eq_refl ES DRQ eq_refl HB LVP DE STR ZAE CRED).
  eapply JM_mono; [exact JA|].
  intros r s' Σ' ms' POST.
  unfold RtDendJB.dendJ_post in POST.
  destruct POST as (ER & (m' & RET & AFT & PRES & CB112) & LVP' & EFR & ESP & EVS & ECR & ESO). subst r.
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
  destruct AFT as (ART' & MI' & STK').
  assert (IBS' : forall x, In x base -> In x (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ')).
  { intros x Hx. exact (Permutation_in _ (Permutation_sym LVP') Hx). }
  assert (SL : RTA_SEGTOP <= S) by (pose proof RtDinitBXJK.seg_le_shtop as Q; destruct FFR as [(F1 & _)| F2]; lia).
  assert (LIB' : W5B.A.L_libA.LIB_A m').
  { apply (W5B.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha. apply (PRES a).
    - right; left. exact (proj1 (AsanUbsan.W5B.A.D_clx.LIB_img _ Ha)).
    - pose proof (LIB_FP_mid _ Ha) as R. cbn [outside]. split; [| exact I]. lia. }
  assert (ENVS' : glXP Σ' c s' m' Ob sp tp lo).
  { apply (RtW5AGlueBX.envAXS_w5a Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s' m m'
             (Ob ++ RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr (Some b, tD)) Ob sp tp lo Σ Σ' GLX ART' MI' STK' EFR ESP
               EVS).
    - intros x Hx. apply IBS'. apply INB. exact Hx.
    - exact (nodup_drop_mid _ _ _ ND).
    - exact APO.
    - exact LIB'. }
  assert (FRAME : frameAX (St := ubsan_halts.Spec.Prog.PState) c s s' m m' sp [(S, S + 112)]).
  { apply (RtW5AGlueBX.frameAX_w5a Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB KCS KS KC c s s' m
    m'
             (Ob ++ RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr (Some b, tD)) sp tp lo Σ Σ' [(S, S + 112)] base GLX ART' MI'
               EFR ESP EVS FR1).
    - intros x Hx. apply INB. apply in_or_app. right. exact Hx.
    - exact IBS.
    - exact IBS'.
    - intros a HC Ho. exact (PRES a HC Ho).
    - intros a HC Ho W. unfold wview in *. rewrite (PRES a HC Ho). exact W. }
  assert (KEEP : keeps psegs (fp_of Core.ZL2.RtMSpec.gaddr Ob) m m').
  { intros xw Hx. destruct (RtDinitBXJK.fp_in_A Core.ZL2.RtMSpec.gaddr Ob (bv_unsigned xw) Hx) as (q & Hq & Hr).
    assert (Hl : In (oblk Core.ZL2.RtMSpec.gaddr q) base) by (apply INB; apply in_or_app; left; apply in_map; exact Hq).
    pose proof (live_ff_apart_AF Σ m _ _ (rcX_ff c) ART0 (IBS _ Hl) FR1) as AP.
    assert (EQ : m' xw = m xw).
    { apply (PRES xw).
      - right; right; left. exists (Core.ZL2.RtMSpec.gaddr (fst q)), (snd q). split; [exact Hl| lia].
      - cbn [outside]. split; [| exact I]. unfold W5B.A.Zlib_iface.ZS_SIZEOF, rta_ff_cls, rta_ff_size in *. lia. }
    split; [exact EQ|]. intros W. unfold wview in *. rewrite EQ. exact W. }
  unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem].
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact (Asan.Lib.Fcsr0.fc_ok fc')|].
    split; [exists Σ'; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    split; [exact ERC|]. split; [exact (rt_dend_rangeA tD)|]. exact CB112.
  - split; [split; [exact ENVS'| split]|].
    + unfold dend_costAX. lia.
    + rewrite (Permutation_length LVP'). pose proof (Permutation_length LVP) as LL. rewrite length_app in LL.
      rewrite length_app, LIVE5 in RM1. unfold ch, ZG_drepG.dchunksAG in LL. cbn [length] in LL. lia.
    + rewrite <- CE1. unfold AsanUbsan.W5B.A.RT_iface.rt_ceil. rewrite EVS. reflexivity.
Qed.
End DendAXJK.
