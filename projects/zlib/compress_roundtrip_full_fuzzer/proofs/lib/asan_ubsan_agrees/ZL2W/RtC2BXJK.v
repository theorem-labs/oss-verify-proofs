(* B bridge (            ,           ;           s3):             's carry c4b-out ZL2W/RtC2AXJK.v md5                                  as ZL2W.RtC2BXJK, its J statement at B (RtC2JSB;               ) *)
(*               (          ): ZL2W/RtC2AXJK.v from ZL2W/RtC2AXJK.v, stage md5                                  *)
(** * ZL2W.RtC2AXJK — compress2's K spec at the AX instance (       ,           ;                          s1 piece 2).
      NEW.
    [rta_compress2_AXJK]: ZL2W/RtM2DefsJKB.rta_compress2_specJK at the AX instance (env envAX, frame frameAX, client
    clientAX, link RtEnvBXLawsJK2.glk2, cin := RtDeflInpBX.cinpAX, cost ZC2J_COST, need 5), from               's J
    contract ZL2W/RtC2JS.compress2_JStmt (proved by ZL2W/RtC2J; a Section hypothesis here), as ZL2W/RtIendBXJK /
    RtDinitBXJK lift theirs:
    - the K pre gives the J pre: the destination is the owned block (p, bound) (apart from the shadow: its apart_shA),
      the length cell L in the held slot (r-cf7's last conjunct; RtC2JS's zlen_cell), the source the client's chunk or
      empty (cinpAX; RtC2JS d588fcac's disjunct), the c14 env [zhc_env] from envAXS and the call's stack facts;
    - the J post gives gz_post: the live list up to permutation, so the same owned list; frameAX by RtW5AGlueBX
      .frameAX_w5a over the caller's blocks (they lie apart from the destination and the length cell); the owned
      blocks other than the destination kept; the result and the bytes as the K post states them.
    r2 (       ,           ;           s3,        s1): stated at the KFIX stage's RtM2DefsJKB.rta_compress2_specJK
    (        's r-cf7 held-slot form, which is r1's local copy RtC2SpecH.rta_compress2_specJKh token for token);
    the local copy's import is dropped and the two names re-pointed, nothing else. The cost stays ZC2J_COST, need 5:
                          (RtC2JS / RtC2J do not change under F4), g-residue        (it fits        's WSITE
    budget CT_CALL = 2^30). r2b: no Require of RtDinitBXJK / RtDendBXJK (they read the F4-replaced leaf spec);
    their two helper lemmas used here are copied word for word. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2Defs RtM2DefsB GzCallJB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLawsJK2 RtW5AGlueBX RtDeflInpBX RtM2DefsJKB RtC2JSB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (        applier): winner P/Z_dkit.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Module ZC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_iface.
Module ZAK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Module DCX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Module AAc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RLp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module GLU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.
Module RIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.
Module DJK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2DefsJKB.
Module C2S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtC2JSB.
Module LZB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Module LTc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Module LFc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation wz := (Z_to_bv 64).


(** two helper lemmas, word for word ZL2W/RtDinitBXJK's fp_in_A / wint_wz (r2b: copied, so this bridge does not
    Require the deflateInit / deflateEnd bridges, which read the F4-replaced leaf spec) *)
Lemma c2_wint_wz : forall x, Z_to_bv 64 x = ZI.wint x.
Proof. intros x. unfold ZI.wint. symmetry. apply LZB.Z_to_bv_mod64. Qed.

Lemma c2_fp_in_A : forall {ptr : Type} (addr : ptr -> Z) (l : list (ptr * Z)) a, ~ outside (fp_of addr l) a ->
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

(** ** compress2 at the AX instance *)
Definition c2_costAX {ptr : Type} (O1 O2 : list (ptr * Z)) (p : ptr) (bound L Src level : Z) (data : list Z) : Z :=
  C2S.ZC2J_COST.
Definition c2_needAX {ptr : Type} (O1 O2 : list (ptr * Z)) (p : ptr) (bound L Src level : Z) (data : list Z) : Z := 5.

Section C2AXJK.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RI.rt_sig.
Hypothesis AF : RI.art_facts RT.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RMSA.rzc_specA cu u2win).
(**               's J contract (ZL2W/RtC2J proves it) *)
Hypothesis HC2J : C2S.compress2_JStmt step nexit silent MR RT cu u2win.
Local Notation rts := (RI.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.
(** RtW5AGlueBX's instance facts (       confirms each at RTBA), word for word RtIendBXJK's *)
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
(** RtEnvAXFs's frames fact and RtEnvBXLawsJK's placement fact, word for word RtDinitBXJK's *)
Hypothesis ART_fr_det : forall (Σ Σ' : rts) (m : mem), RI.ART RT Σ m -> RI.ART RT Σ' m -> RI.rt_frames RT Σ = RI.rt_frames RT Σ'.
Hypothesis ART_live_place : forall Σ m p n, RI.ART RT Σ m -> In (p, n) (RI.rt_live RT Σ) ->
  RTA_SEGTOP <= p /\ p + n <= RI.rt_sp0 RT Σ - STACK_WIN_X /\ apart_shA (p, p + n).
(** the instance's stack budget for compress2 (c14's wrapper room) *)
Variable cstk : rt_callee -> Z.
Hypothesis ZSTK : C2S.ZC2J_STACK <= cstk RCCompress2.

Local Notation envX := (envAX (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glXP := (envAXS (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvBXLawsJK2.glk2 (St := PRG.PState) RT RMSp.gaddr (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT)
                          (RI.rt_sp0 RT) (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation ffheldX := (ffheldAX (St := PRG.PState) rts (RI.ART RT) (RI.rt_frames RT) rt_flag5).

(** the held slot is the call's one frame *)
Lemma held_frames_C2 : forall (Σ : rts) (c : rcX) (s : PRG.PState) (m : mem),
  RI.ART RT Σ m -> (exists FF, ffrAX (St := PRG.PState) c s FF /\ ffheldX c s m FF) ->
  RI.rt_frames RT Σ = [(rcX_ff c, 5%nat)].
Proof.
  intros Σ c s m AR (FF & (EF & _) & (EF' & Σ0 & AR0 & FR0 & _)). subst FF.
  rewrite (ART_fr_det Σ Σ0 m AR AR0). exact FR0.
Qed.

(** ** apartness of the caller's memory and the call's blocks *)
Lemma nodup_neq_mid : forall {A : Type} (l1 l2 : list A) x y, List.NoDup (l1 ++ x :: l2) -> In y (l1 ++ l2) -> y <> x.
Proof. intros A l1 l2 x y ND Hy E. subst y. exact (NoDup_remove_2 l1 l2 x ND Hy). Qed.

(** two different live blocks do not overlap (RT_iface's af_live_disj) *)
Lemma live_apart : forall (Σ : rts) (m : mem) (P Q : Z * Z), RI.ART RT Σ m -> In P (RI.rt_live RT Σ) ->
  In Q (RI.rt_live RT Σ) -> Q <> P -> fst P + snd P <= fst Q \/ fst Q + snd Q <= fst P.
Proof.
  intros Σ m [p1 n1] [p2 n2] AR HP HQ NE. cbn [fst snd].
  destruct (in_split _ _ HP) as (l1 & l2 & E).
  rewrite E in HQ. apply in_app_or in HQ. destruct HQ as [HQ | [HQ | HQ]].
  - exact (RI.af_live_disj RT AF Σ m p1 n1 p2 n2 l1 l2 AR E (in_or_app _ _ _ (or_introl HQ))).
  - exfalso. apply NE. symmetry. exact HQ.
  - exact (RI.af_live_disj RT AF Σ m p1 n1 p2 n2 l1 l2 AR E (in_or_app _ _ _ (or_intror HQ))).
Qed.

(** a byte the caller keeps (aclient over its own blocks) lies outside a live block that is not one of them *)
Lemma aclient_apart_live : forall (Σ : rts) (m : mem) (Lk : list (Z * Z)) (sp : Z) (P : Z * Z) (a : Z),
  RI.ART RT Σ m -> incl Lk (RI.rt_live RT Σ) -> In P (RI.rt_live RT Σ) -> (forall Q, In Q Lk -> Q <> P) ->
  RI.rt_sp0 RT Σ - RI.STACK_WIN <= sp ->
  RI.aclient Lk (RI.rt_frames RT Σ) sp a -> a < fst P \/ fst P + snd P <= a.
Proof.
  intros Σ m Lk sp [p n] a AR IL HP NQ SPL K. cbn [fst snd].
  pose proof (RI.af_live_range RT AF Σ m p n AR HP) as (P0 & PT & PS).
  destruct K as [Hs | [CS | [(q & k & Hq & Hr) | [(f & k & Hf & Hr) | (f & k & Hf & Hr)]]]].
  - right. lia.
  - pose proof (DCX.client_static_range a CS) as R. destruct PS as [PS | PS]; [right | left]; lia.
  - destruct (live_apart Σ m (p, n) (q, k) AR HP (IL _ Hq) (NQ _ Hq)) as [H | H]; cbn [fst snd] in H; lia.
  - pose proof (RI.af_frames_range RT AF Σ m f k AR Hf) as (_ & _ & _ & FL). destruct (FL p n HP) as [H | H]; lia.
  - pose proof (proj1 (RI.af_fshadow_apart RT AF Σ m f k AR Hf) p n HP) as H. lia.
Qed.

(** the client's 8-byte cell (clientAX at the held slot) lies outside an owned live block *)
Lemma client8_apart_owned : forall (Σ : rts) (c : rcX) (s : PRG.PState) (m : mem) (sp : word) (lo L : Z) (Q : Z * Z),
  RI.ART RT Σ m -> RI.rt_frames RT Σ = [(rcX_ff c, 5%nat)] -> incl (rcX_live c) (RI.rt_live RT Σ) ->
  RI.rt_sp0 RT Σ - STACK_WIN_X <= lo -> lo <= bv_unsigned sp ->
  In Q (RI.rt_live RT Σ) -> (forall Q', In Q' (rcX_live c) -> Q' <> Q) ->
  clientAX (St := PRG.PState) c s sp L 8 -> L + 8 <= fst Q \/ fst Q + snd Q <= L.
Proof.
  intros Σ c s m sp lo L [p n] AR FR IL SPL LS HQ NQ CL. cbn [fst snd].
  destruct (ART_live_place Σ m p n AR HQ) as (P1 & P2 & _).
  destruct CL as ([H1 | [(q & k & Hq & H2 & H3) | [H4 | (H5 & _)]]] & _ & _).
  - right. lia.
  - destruct (live_apart Σ m (p, n) (q, k) AR HQ (IL _ Hq) (NQ _ Hq)) as [H | H]; cbn [fst snd] in H; lia.
  - assert (Hf : In (rcX_ff c, 5%nat) (RI.rt_frames RT Σ)) by (rewrite FR; left; reflexivity).
    pose proof (RI.af_frames_range RT AF Σ m (rcX_ff c) 5%nat AR Hf) as (_ & _ & _ & FL).
    destruct (FL p n HQ) as [H | H]; change (RI.fs_size 5) with 2048 in H; unfold rta_ff_size in H4; lia.
  - lia.
Qed.

Lemma nodup_app_neq : forall {A : Type} (l1 l2 : list A) x y, List.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  intros A l1 l2 x y ND Hx Hy <-. revert ND Hx.
  induction l1 as [|a l IH]; intros ND Hx; [destruct Hx|].
  inversion ND as [|a' l' Hn ND' EQ]; subst.
  destruct Hx as [<- | Hx].
  - apply Hn. apply in_or_app. right. exact Hy.
  - exact (IH ND' Hx).
Qed.

Theorem rta_compress2_AXJK :
  @DJK.rta_compress2_specJK step nexit silent MR RT PRG.PState RMSp.gptr rcX zA RMSp.gaddr envX (frameAX (St := PRG.PState))
    (clientAX (St := PRG.PState)) cstk glk2X c2_costAX c2_needAX RIA.cinpAX (ffrAX (St := PRG.PState)) ffheldX.
Proof.
  unfold DJK.rta_compress2_specJK, GzCallJB.call_contractJ2.
  intros kcr rrm O1 O2 p bound L Src level data COST NEED.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  cbv beta in PRE.
  destruct PRE as (EA0 & EA1 & EA2 & EA3 & EA4 & CL & (L0 & LAP) & L8 & CLI & BY & FD & (CLS & SRS) & CIN & LV & BND & DL
                   & EB & WR & (bs & BL & BBY) & ACL & ACS & ACP & HELD).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  (* r-cf7: the slot is held and destLen lies in it *)
  destruct HELD as (FF & HFR & HHD & HL1 & HL2).
  pose proof (held_frames_C2 Σ c s m ART0 (ex_intro _ FF (conj HFR HHD))) as FR1.
  destruct HFR as (EFF & _). subst FF.
  pose proof (RI.af_sp0_range RT AF Σ m ART0) as SP0R.
  assert (TPE : tp = Z_to_bv 64 DDF.TP_A) by (rewrite ETP; reflexivity).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  set (n := Z.of_nat (length data)) in *.
  set (C := RMSp.gaddr p) in *.
  (* the destination: an owned live block *)
  assert (HLC : In (C, bound) (RI.rt_live RT Σ)).
  { apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  destruct (ART_live_place Σ m C bound ART0 HLC) as (CSEG & CTOP & CAP).
  (* the J pre, piece by piece *)
  assert (C0 : 0 < C) by (unfold RTA_SEGTOP in CSEG; lia).
  assert (ETB : ZI.to_bytes (map (fun b : byte => bv_unsigned b) bs) = bs).
  { unfold ZI.to_bytes. rewrite map_map. rewrite <- (map_id bs) at 2. apply map_ext. intros b. apply definitions.Z_to_bv_bv_unsigned. }
  assert (BYC : bytes_at psegs m C (ZI.to_bytes (map (fun b : byte => bv_unsigned b) bs))) by (rewrite ETB; exact BBY).
  assert (ZLC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength (map (fun b : byte => bv_unsigned b) bs) = bound).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength. rewrite length_map. exact BL. }
  assert (ZLS : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength data = n) by reflexivity.
  destruct CLS as (CLS1 & S0 & STOP).
  assert (NCAP : 0 <= n <= RLp.RT_INPUT_CAP) by (unfold RLp.RT_INPUT_CAP; lia).
  assert (SW : RI.STACK_WIN = STACK_WIN_X) by reflexivity.
  assert (ZHE : ZC.zhc_env RT Σ m sp lo C2S.ZC2J_STACK).
  { unfold ZC.zhc_env. split; [exact ART0|]. split; [exact MI0|]. split; [exact STK0|].
    split; [rewrite SW; lia|]. split; [lia|].
    split; [unfold RI.USTACK_TOP in *; lia|]. split; [exact SPA|]. split; [lia|].
    split; [rewrite FR1; cbn [length]; lia|]. rewrite CE1. lia. }
  (* the caller's blocks are not the call's owned blocks *)
  assert (ILC : incl (rcX_live c) (RI.rt_live RT Σ)) by (intros x Hx; apply INCL; apply in_or_app; right; exact Hx).
  pose proof ND as NDm. rewrite map_app in NDm. cbn [map] in NDm. rewrite <- app_assoc in NDm. cbn [app] in NDm.
  assert (NQC : forall Q, In Q (rcX_live c) -> Q <> (C, bound)).
  { intros Q HQ. apply (nodup_neq_mid _ _ _ _ NDm). apply in_or_app. right. apply in_or_app. right. exact HQ. }
  (* the source lies apart from the destination *)
  assert (SAP : Src + n <= C \/ C + bound <= Src).
  { destruct CIN as [(q & k & Hq & H1 & H2) | (N0 & H1 & H2)].
    - destruct (live_apart Σ m (C, bound) (q, k) ART0 HLC (ILC _ Hq) (NQC _ Hq)) as [H | H]; cbn [fst snd] in H; lia.
    - left. unfold RTA_SEGTOP in *. lia. }
  assert (LIVE5 : Z.of_nat (length (RI.rt_live RT Σ)) + 5 <= RI.LIVE_MAX) by (unfold c2_needAX in NEED; lia).
  assert (CRED : C2S.ZC2J_COST <= RI.rt_credit RT Σ) by (unfold c2_costAX in COST; lia).
  (* the length cell: in the held slot (r-cf7's last conjunct, the census: FR + 416) *)
  assert (ZLN : ZC.zlen_cell RT Σ m L bound).
  { unfold ZC.zlen_cell. split; [exact CL|]. split; [exact L8|]. split; [exact ACL|].
    exists (rcX_ff c), 5%nat. rewrite FR1. split; [left; reflexivity|].
    change (RI.fs_size 5) with 2048. lia. }
  (* the           caller's chunk, or empty (RtC2JS d588fcac's disjunct, cinpAX's image case) *)
  assert (INC : ZI.in_chunk (RI.rt_live RT Σ) Src n \/ (n = 0 /\ Src < 2 ^ 64)).
  { destruct CIN as [(q & k & Hq & H1 & H2) | (N0 & H1 & H2)].
    - left. exists q, k. split; [exact (ILC _ Hq)| lia].
    - right. split; [exact N0| unfold RTA_SEGTOP in H2; lia]. }
  (* RtC2JS cbcb0f2c: the destination apart from the shadow (the live block's apart_shA) *)
  assert (ADS : C + bound <= shad 0 \/ shad 0x800000000000 <= C) by exact CAP.
  pose proof (HC2J Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
                (LFc.mkFc fc FRM0) m C bound L Src n level data (map (fun b : byte => bv_unsigned b) bs) lo s
                EA0 EA1 EA2 EA3 EA4 TPE BYC ZLC C0 HLC ADS ZLN BY FD ZLS S0 INC SAP NCAP EB LV ZHE LIBm LIVE5 CRED) as JA.
  eapply JM_mono; [exact JA|].
  intros r s' Σ' ms' POST.
  unfold C2S.c2J_post in POST.
  destruct POST as ((m' & RET & AFT & PRES & RES & WR' & BS' & LIB') & LVP & EFR & ESP & EVS & ECR & ESO).
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
  destruct AFT as (ART' & MI' & STK').
  (* the post: same owned list, the live list up to permutation *)
  assert (IBS' : forall x, In x (RI.rt_live RT Σ) -> In x (RI.rt_live RT Σ')).
  { intros x Hx. exact (Permutation_in _ (Permutation_sym LVP) Hx). }
  assert (INCL' : incl (map (oblk RMSp.gaddr) (O1 ++ (p, bound) :: O2) ++ rcX_live c) (RI.rt_live RT Σ')).
  { intros x Hx. apply IBS'. apply INCL. exact Hx. }
  assert (ENVS' : glXP Σ' c s' m' (O1 ++ (p, bound) :: O2) sp tp lo).
  { exact (GLU.envAXS_w5a RMSp.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s' m m'
             (O1 ++ (p, bound) :: O2) (O1 ++ (p, bound) :: O2) sp tp lo Σ Σ' GLX ART' MI' STK' EFR ESP EVS INCL' ND APO LIB'). }
  assert (SPL : RI.rt_sp0 RT Σ - RI.STACK_WIN <= bv_unsigned sp) by (rewrite SW; lia).
  (* frameAX over the caller's blocks: the destination is none of them, the length cell is X *)
  assert (FRAME : frameAX (St := PRG.PState) c s s' m m' sp [(L, L + 8)]).
  { apply (GLU.frameAX_w5a RMSp.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB KCS KS KC c s s' m m'
             (O1 ++ (p, bound) :: O2) sp tp lo Σ Σ' [(L, L + 8)] (rcX_live c) GLX ART' MI' EFR ESP EVS FR1).
    - intros x Hx. exact Hx.
    - exact ILC.
    - intros x Hx. apply IBS'. exact (ILC _ Hx).
    - intros a HC Ho. apply PRES.
      + destruct HC as [H | [H | [(q & k & Hq & Hr) | H]]]; [left; exact H| right; left; exact H| |right; right; right; exact H].
        right; right; left. exists q, k. split; [exact (ILC _ Hq)| exact Hr].
      + pose proof (aclient_apart_live Σ m (rcX_live c) (bv_unsigned sp) (C, bound) (bv_unsigned a) ART0 ILC HLC NQC SPL HC) as H.
        cbn [fst snd] in H. cbn [outside] in Ho |- *. destruct Ho as (Ho & _). split; [lia| split; [exact Ho| exact I]].
    - intros a HC Ho W. unfold wview in *.
      assert (HC' : RI.aclient (RI.rt_live RT Σ) (RI.rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a)).
      { destruct HC as [H | [H | [(q & k & Hq & Hr) | H]]]; [left; exact H| right; left; exact H| |right; right; right; exact H].
        right; right; left. exists q, k. split; [exact (ILC _ Hq)| exact Hr]. }
      pose proof (aclient_apart_live Σ m (rcX_live c) (bv_unsigned sp) (C, bound) (bv_unsigned a) ART0 ILC HLC NQC SPL HC) as H.
      cbn [fst snd] in H. cbn [outside] in Ho. destruct Ho as (Ho & _).
      rewrite (PRES a HC' ltac:(cbn [outside]; split; [lia| split; [exact Ho| exact I]])). exact W. }
  (* the owned blocks other than the destination: apart from the destination and from the length cell *)
  assert (KEEP : keeps psegs (fp_of RMSp.gaddr (O1 ++ O2)) m m').
  { intros xw Hx. destruct (c2_fp_in_A RMSp.gaddr (O1 ++ O2) (bv_unsigned xw) Hx) as (q & Hq & Hr).
    assert (Hm : In (oblk RMSp.gaddr q) (map (oblk RMSp.gaddr) O1 ++ map (oblk RMSp.gaddr) O2))
      by (rewrite <- map_app; apply in_map; exact Hq).
    assert (Hl : In (oblk RMSp.gaddr q) (RI.rt_live RT Σ)).
    { apply INCL. apply in_or_app. left. rewrite map_app. cbn [map].
      apply in_app_or in Hm. destruct Hm as [Hm | Hm]; apply in_or_app; [left; exact Hm| right; right; exact Hm]. }
    assert (NQ1 : oblk RMSp.gaddr q <> (C, bound)).
    { apply (nodup_neq_mid _ _ _ _ NDm).
      apply in_app_or in Hm. destruct Hm as [Hm | Hm]; apply in_or_app; [left; exact Hm| right; apply in_or_app; left; exact Hm]. }
    assert (NQ2 : forall Q', In Q' (rcX_live c) -> Q' <> oblk RMSp.gaddr q).
    { intros Q' HQ' E. subst Q'. pose proof (NoDup_remove_1 _ _ _ NDm) as ND2. rewrite app_assoc in ND2.
      exact (nodup_app_neq _ _ _ _ ND2 Hm HQ' eq_refl). }
    pose proof (live_apart Σ m (C, bound) (oblk RMSp.gaddr q) ART0 HLC Hl NQ1) as AP1.
    pose proof (client8_apart_owned Σ c s m sp lo L (oblk RMSp.gaddr q) ART0 FR1 ILC SP0LO LOSP Hl NQ2 CLI) as AP2.
    unfold oblk in AP1, AP2. cbn [fst snd] in AP1, AP2.
    assert (EQ : m' xw = m xw).
    { apply PRES.
      - right; right; left. exists (RMSp.gaddr (fst q)), (snd q). split; [exact Hl| lia].
      - cbn [outside]. split; [lia| split; [lia| exact I]]. }
    split; [exact EQ|]. intros W. unfold wview in *. rewrite EQ. exact W. }
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact (LFc.fc_ok fc')|].
    split; [exists Σ'; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    destruct r as [cret cb]. cbn [fst snd] in RES |- *.
    split; [symmetry; apply c2_wint_wz|].
    split.
    + intros E0. destruct (RES E0) as (B1 & B2 & B3 & B4).
      split; [exact B1|]. split; [exact B2|]. split; [exact B3| exact B4].
    + split; [exact WR'| exact BS'].
  - split; [split; [exact ENVS'| split]|].
    + unfold c2_costAX. lia.
    + rewrite (Permutation_length LVP). exact RM1.
    + rewrite <- CE1. unfold RI.rt_ceil. rewrite EVS. reflexivity.
Qed.
End C2AXJK.
