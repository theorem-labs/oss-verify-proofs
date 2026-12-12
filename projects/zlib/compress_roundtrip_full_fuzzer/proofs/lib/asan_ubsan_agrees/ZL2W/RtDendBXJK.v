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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtShomeB RtM2ZDefsB RtM2ZDefs RtM2ZDefsJKB GzCallJB RtEnvBXLawsJK2 RtW5AGlueBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM0DRepB RtM0DRepG RtDendJB RtDinitBXJK.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.DhRt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZApi OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.HarnessSmall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflateRel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseFaces.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Module ZHK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Module ZAK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Module DCX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Module ZGG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Module MCJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
Module AAc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Module DH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.DhRt.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module SZA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZApi.
Module ZIn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZInst.
Module RDf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.
Module ZAI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.
Module HSm := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.HarnessSmall.
Module ZIf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Module DSt := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Module DRel := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflateRel.
Module M0W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.
Module M0F := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseFaces.
Module RDA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.
Module RDG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.
Module GLU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.
Module DXJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDinitBXJK.
Module LFc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
#[local] Transparent ZIn.the_zapi.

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
Lemma dend_rc_AX : forall (sa : DSt.deflate_state) (z : ZIf.zstrm) (t : RDf.DSt), M0W.dm0w sa t ->
  SZA.d_end ZIn.the_zapi (ZAI.mkDZ sa z) <> ZIf.Z_STREAM_ERROR
  /\ ZI.wint (SZA.d_end ZIn.the_zapi (ZAI.mkDZ sa z)) = RtM2ZDefs.rwint (DH.rt_dend t).
Proof.
  intros sa z t H.
  pose proof (M0F.dm0w_inv sa t H) as ((DDs & _) & _). destruct DDs as (DW & _).
  pose proof (DRel.df_status _ DW) as CHK.
  pose proof (M0W.dm0w_status sa t H) as EST.
  cbv [SZA.d_end ZIn.the_zapi ZAI.zinst]. cbn [ZAI.dz_s]. unfold HSm.dend_rc, DH.rt_dend. rewrite CHK, <- EST.
  split.
  - destruct (Z.eqb _ _); discriminate.
  - unfold ZI.wint, RtM2ZDefs.rwint. reflexivity.
Qed.

Lemma rt_dend_rangeA : forall t, - 2 ^ 31 <= DH.rt_dend t < 2 ^ 31.
Proof.
  intros t. unfold DH.rt_dend. destruct (Z.eqb _ _).
  - cbv. split; [discriminate| reflexivity].
  - cbv. split; [discriminate| reflexivity].
Qed.

Definition dend_costAX (Ob : list (RMSp.gptr * Z)) (ds : option RMSp.dblk * RDf.DSt) (S : Z) : Z := ZI.ZA_END_COST.

Section DendAXJK.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RI.rt_sig.
(** ZL2W/RtDendJB's hypotheses *)
Hypothesis AF : RI.art_facts RT.
Hypothesis AXF : ZAK.art_xfacts RT.
Hypothesis FREEC : MCJ.free_coreJ step nexit silent MR RT PRG.ps_so RMSA.a_free_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> AAc.same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation rts := (RI.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

(** RtW5AGlueBX's instance facts (       confirms each at RTBA) *)
Hypothesis KCS : forall a, rt_cstatic a -> RI.client_static a.
Hypothesis KS : forall (Σ Σ' : rts) (m m' : mem) x,
  RI.ART RT Σ m -> RI.ART RT Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  RI.rt_frames RT Σ' = RI.rt_frames RT Σ -> RI.rt_sp0 RT Σ' = RI.rt_sp0 RT Σ -> RI.rt_vsh RT Σ' = RI.rt_vsh RT Σ ->
  ((RI.rt_sp0 RT Σ - RI.STACK_WIN <= x < RI.USTACK_TOP)
   \/ (exists p n, In (p, n) (RI.rt_live RT Σ) /\ In (p, n) (RI.rt_live RT Σ') /\ p <= x < p + n)) ->
  m' (wa (shad x)) = m (wa (shad x)) /\ (wview psegs m (wa (shad x)) <> None -> wview psegs m' (wa (shad x)) <> None).
Hypothesis KC : forall (Σ Σ' : rts) (m m' : mem) f a,
  RI.ART RT Σ m -> RI.ART RT Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  RI.rt_frames RT Σ = [(f, 5%nat)] -> RI.rt_frames RT Σ' = RI.rt_frames RT Σ ->
  (f + 2040 <= a < f + 2048 \/ a = rt_flag5 Σ f) ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
Hypothesis K5 : forall (Σ Σ' : rts) (m m' : mem),
  RI.ART RT Σ m -> RI.ART RT Σ' m' -> RI.rt_frames RT Σ' = RI.rt_frames RT Σ -> RI.rt_sp0 RT Σ' = RI.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts) (m : mem), RI.ART RT Σ m -> sha_consts m.
(** RtEnvAXFs's frames fact and RtEnvBXLawsJK's slot placement *)
Hypothesis ART_fr_det : forall (Σ Σ' : rts) (m : mem), RI.ART RT Σ m -> RI.ART RT Σ' m -> RI.rt_frames RT Σ = RI.rt_frames RT Σ'.
(** live blocks lie apart from the held frame: AF's af_frames_range at the K entry's one frame (          ,
                   witness table option (a): one runtime premise fewer, and it holds at RTC as well) *)
Lemma live_ff_apart_AF : forall Σ m p n f, RI.ART RT Σ m -> In (p, n) (RI.rt_live RT Σ) ->
  RI.rt_frames RT Σ = [(f, 5%nat)] -> p + n <= f \/ f + rta_ff_cls <= p.
Proof.
  intros Σ m p n f AR Hp FR.
  assert (Hf : In (f, 5%nat) (RI.rt_frames RT Σ)) by (rewrite FR; left; reflexivity).
  pose proof (RI.af_frames_range RT AF Σ m f 5%nat AR Hf) as (_ & _ & _ & FL).
  pose proof (FL p n Hp) as H. change (RI.fs_size 5) with 2048 in H. unfold rta_ff_cls. lia.
Qed.
(** the instance's stack budget for deflateEnd *)
Variable zstk : RtM2ZDefs.rt_zcallee -> Z.
Hypothesis ZSTK : ZI.ZA_STACK <= zstk RtM2ZDefs.ZDEnd.

Local Notation envX := (envAX (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glXP := (envAXS (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvBXLawsJK2.glk2 (St := PRG.PState) RT RMSp.gaddr (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT)
                          (RI.rt_sp0 RT) (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation ffheldX := (ffheldAX (St := PRG.PState) rts (RI.ART RT) (RI.rt_frames RT) rt_flag5).

Theorem rta_dend_AXJK :
  @RtM2ZDefsJKB.rta_dend_specJK step nexit silent MR RT PRG.PState RMSp.gptr rcX (RMSA.rzc_specA cu u2win) RMSp.gaddr
    envX (frameAX (St := PRG.PState)) (clientAX (St := PRG.PState)) zstk (RDA.dsrA RMSp.gptr RMSp.gaddr)
    (RDA.dsownA RMSp.gptr) glk2X dend_costAX (ffrAX (St := PRG.PState)) ffheldX.
Proof.
  unfold RtM2ZDefsJKB.rta_dend_specJK, GzCallJB.call_contractJ2.
  intros kcr rrm Ob ds S COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  destruct PRE as (-> & DSR & (ni & ai & ti & no & ao & to & p1 & p2 & PUB) & S0 & (CLI & S8) & HOME & ACC).
  destruct ds as [ob tD].
  destruct (RDA.dsrA_elim RMSp.gptr RMSp.gaddr ob tD m S DSR) as (b & L & sa & z & -> & HB & ES & DRQ & ZR & DM0).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof HOME as (FF & (EFF & _) & _ & HS1 & HS2). subst FF.
  pose proof (DXJ.held_frames_AX RT rt_flag5 ART_fr_det Σ c s m S 112 ART0 HOME) as FR1.
  pose proof (DXJ.za_env_AX RMSp.gaddr RT AF rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m _ sp tp lo GLX CE1
                ltac:(lia) SPA FR1) as ZAE.
  pose proof (DXJ.strm_ok_AX RT rt_flag5 ART_fr_det Σ c s m S ART0 HOME S8 ACC) as STR.
  assert (TPE : tp = Z_to_bv 64 DDF.TP_A) by (rewrite ETP; reflexivity).
  (* the stream's chunks, distinct and live *)
  set (ch := ZGG.dchunksAG L (RDG.gWS tD) (RDG.gHS tD) (RDG.gLB tD)).
  assert (CH : map (oblk RMSp.gaddr) (RDA.dsownA RMSp.gptr (Some b, tD)) = ch)
    by exact (RDA.dsownA_chunks RMSp.gptr RMSp.gaddr b L tD HB).
  rewrite map_app, CH in ND, INCL.
  rewrite DXJ.fp_of_app in APO. apply Forall_app in APO. destruct APO as (APO & _).
  assert (NDL : List.NoDup (RI.rt_live RT Σ)).
  { apply DXJ.nodup_of_fst. intros l1 p n l2 E. exact (@ZAK.xf_live_nodup RT AXF Σ m l1 p n l2 ART0 E). }
  assert (ICH : incl ch (RI.rt_live RT Σ)).
  { intros x Hx. apply INCL. apply in_or_app. left. apply in_or_app. right. exact Hx. }
  destruct (perm_split_of_incl ch (RI.rt_live RT Σ) (nodup_mid _ _ _ ND) NDL ICH) as (base & LVP).
  assert (INB : forall x, In x (map (oblk RMSp.gaddr) Ob ++ rcX_live c) -> In x base).
  { intros x Hx. assert (Hl : In x (RI.rt_live RT Σ)).
    { apply INCL. apply in_app_iff in Hx. apply in_app_iff. destruct Hx as [H|H]; [left; apply in_or_app; left; exact H| right; exact H]. }
    pose proof (Permutation_in _ LVP Hl) as H. apply in_app_iff in H. destruct H as [H|H]; [| exact H].
    exfalso. exact (nodup_mid_disj _ _ _ x ND H Hx). }
  assert (IBS : forall x, In x base -> In x (RI.rt_live RT Σ)).
  { intros x Hx. apply (Permutation_in _ (Permutation_sym LVP)). apply in_or_app. right. exact Hx. }
  assert (LIVE5 : length (RDA.dsownA RMSp.gptr (Some b, tD)) = 5%nat).
  { rewrite <- (length_map (oblk RMSp.gaddr)), CH. reflexivity. }
  (* deflateEnd's answer *)
  destruct (dend_rc_AX sa z tD DM0) as (DE & ERC).
  assert (CRED : ZI.ZA_END_COST <= RI.rt_credit RT Σ) by (unfold dend_costAX in COST; lia).
  pose proof (RtDendJB.deflateEnd_JA RT AF AXF step nexit silent MR FREEC MR_mat cu u2win) as JA.
  unfold RtDendJB.dendJ_JMstmt in JA.
  specialize (JA Σ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
                 (LFc.mkFc fc FRM0) m S ch base (ZAI.mkDZ sa z) ni ai ti no ao to p1 p2 lo L sa (RDG.gWS tD) (RDG.gHS tD)
                 (RDG.gLB tD) b tD s eq_refl TPE PUB eq_refl ES DRQ eq_refl HB LVP DE STR ZAE CRED).
  eapply JM_mono; [exact JA|].
  intros r s' Σ' ms' POST.
  unfold RtDendJB.dendJ_post in POST.
  destruct POST as (ER & (m' & RET & AFT & PRES & CB112) & LVP' & EFR & ESP & EVS & ECR & ESO). subst r.
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
  destruct AFT as (ART' & MI' & STK').
  assert (IBS' : forall x, In x base -> In x (RI.rt_live RT Σ')).
  { intros x Hx. exact (Permutation_in _ (Permutation_sym LVP') Hx). }
  assert (SL : RTA_SEGTOP <= S) by (pose proof DXJ.seg_le_shtop as Q; destruct FFR as [(F1 & _)| F2]; lia).
  assert (LIB' : LLA.LIB_A m').
  { apply (LLA.LIB_A_loc m m' LIBm). intros a Ha. apply (PRES a).
    - right; left. exact (proj1 (DCX.LIB_img _ Ha)).
    - pose proof (LIB_FP_mid _ Ha) as R. cbn [outside]. split; [| exact I]. lia. }
  assert (ENVS' : glXP Σ' c s' m' Ob sp tp lo).
  { apply (GLU.envAXS_w5a RMSp.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s' m m'
             (Ob ++ RDA.dsownA RMSp.gptr (Some b, tD)) Ob sp tp lo Σ Σ' GLX ART' MI' STK' EFR ESP EVS).
    - intros x Hx. apply IBS'. apply INB. exact Hx.
    - exact (nodup_drop_mid _ _ _ ND).
    - exact APO.
    - exact LIB'. }
  assert (FRAME : frameAX (St := PRG.PState) c s s' m m' sp [(S, S + 112)]).
  { apply (GLU.frameAX_w5a RMSp.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB KCS KS KC c s s' m m'
             (Ob ++ RDA.dsownA RMSp.gptr (Some b, tD)) sp tp lo Σ Σ' [(S, S + 112)] base GLX ART' MI' EFR ESP EVS FR1).
    - intros x Hx. apply INB. apply in_or_app. right. exact Hx.
    - exact IBS.
    - exact IBS'.
    - intros a HC Ho. exact (PRES a HC Ho).
    - intros a HC Ho W. unfold wview in *. rewrite (PRES a HC Ho). exact W. }
  assert (KEEP : keeps psegs (fp_of RMSp.gaddr Ob) m m').
  { intros xw Hx. destruct (DXJ.fp_in_A RMSp.gaddr Ob (bv_unsigned xw) Hx) as (q & Hq & Hr).
    assert (Hl : In (oblk RMSp.gaddr q) base) by (apply INB; apply in_or_app; left; apply in_map; exact Hq).
    pose proof (live_ff_apart_AF Σ m _ _ (rcX_ff c) ART0 (IBS _ Hl) FR1) as AP.
    assert (EQ : m' xw = m xw).
    { apply (PRES xw).
      - right; right; left. exists (RMSp.gaddr (fst q)), (snd q). split; [exact Hl| lia].
      - cbn [outside]. split; [| exact I]. unfold ZI.ZS_SIZEOF, rta_ff_cls, rta_ff_size in *. lia. }
    split; [exact EQ|]. intros W. unfold wview in *. rewrite EQ. exact W. }
  unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem].
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact (LFc.fc_ok fc')|].
    split; [exists Σ'; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    split; [exact ERC|]. split; [exact (rt_dend_rangeA tD)|]. exact CB112.
  - split; [split; [exact ENVS'| split]|].
    + unfold dend_costAX. lia.
    + rewrite (Permutation_length LVP'). pose proof (Permutation_length LVP) as LL. rewrite length_app in LL.
      rewrite length_app, LIVE5 in RM1. unfold ch, ZGG.dchunksAG in LL. cbn [length] in LL. lia.
    + rewrite <- CE1. unfold RI.rt_ceil. rewrite EVS. reflexivity.
Qed.
End DendAXJK.
