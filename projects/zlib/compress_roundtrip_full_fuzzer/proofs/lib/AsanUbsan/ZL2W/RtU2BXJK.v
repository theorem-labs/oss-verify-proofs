(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (B 1.4,           s3;        's table: RtU2BXJK is        's, twin of my              
   RtU2AXJK         ): b7's RtU2BXJK with my 1.4 RtU2AXJK delta (F's room UIC : in_chunk, for RtU2JSB 1.4's dest
   premise), and without b7's slia pin line (its winner W5N/P/Z_infl_defs.slia_W5N_P_Z_infl_defs does not exist:
   b7's red at l.42;        's applier pins after). *)
(* B bridge (            ,           ;           s3):             's carry c4b-out ZL2W/RtU2AXJK.v md5                                  as ZL2W.RtU2BXJK, its J statements at B (RtU2JSB, RtU2SpecHB;               ) *)
(*               (          ): ZL2W/RtU2AXJK.v from ZL2W/RtU2AXJK.v, stage md5                                  *)
(** * ZL2W.RtU2AXJK — uncompress2's K spec at the AX instance (pc-inflate,           ;           s2 /        s6).  NEW.
    [rta_uncompress2_AXJK]: uncompress2's K spec (        's ZL2W/RtM2DefsJKB.rta_uncompress2_specJK: r-cf2's caller-frame
    fact cf_u2, r-cf7's held slot holding both length cells) at the AX instance (env envAX, frame frameAX, client clientAX,
    link RtEnvBXLawsJK2.glk2, cost ZHC_U2_COSTn k (length cb) at the effective room k (          s4), need 3), from
           's J contract for EVERY destLen (RtU2J0.uncompress2_JMstmtF; a Section hypothesis here, which
    RtU2J0.uncompress2_JAF proves), as        's ZL2W/RtC2AXJK lifts compress2's:
    - the K pre gives the J pre: the destination = the owned block (q, k) (k = n, or 1 at n = 0: then the J pre reads no
      byte of it), the source = the owned block (p, bound), destLen's and sourceLen's cells in the held slot (zlen_cell
      at the slot's frame), cf_u2 gives the return address and za_chain, the c14 env [zhc_env] from envAXS;
    - the J post gives gz_post: the same live list; frameAX by RtW5AGlueBX.frameAX_w5a over the caller's blocks (they lie
      apart from the destination and the two cells); the owned blocks other than the destination kept; the result, the
      bytes and the two cells as the K post states them (at uret = 0).
    DEV (      ): the K spec is         's form as the local copy ZL2W/RtU2SpecH, until          lands it in
    RtM2DefsJKB (renames only). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.SliaPin.S_W5R_P_Z_dkitG.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs
  AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.GzCallJB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface
  AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvBXLawsJK2
  AsanUbsan.ZL2W.RtW5AGlueBX AsanUbsan.ZL2W.RtM2DefsJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtDinitBXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.D_clx AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog ubsan_halts.Spec.Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtU2JSB AsanUbsan.ZL2W.RtU2SpecHB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5A.P.Z_deflate.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.SliaPin.S_W5R_P_Z_dkitG.slia_W5R_P_Z_dkitG. (*
  slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation wz := (Z_to_bv 64).

(** ** uncompress2 at the AX instance *)
(* [          s4,         note-0038] the cost at the effective room k (= if n =? 0 then 1 else n: at n = 0 the run
   inflates into uncompress2's 1-byte buf), as RtU2J0's F states it (u2_room) *)
Definition u2_costAX {ptr : Type} (O1 O2 O3 : list (ptr * Z)) (q p : ptr) (k bound n L1 L2 : Z) (cb : list Z) : Z :=
  RtU2JSB.ZHC_U2_COSTn k (Z.of_nat (length cb)).
Definition u2_needAX {ptr : Type} (O1 O2 O3 : list (ptr * Z)) (q p : ptr) (k bound n L1 L2 : Z) (cb : list Z) : Z := 3.

Section U2AXJK.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : AsanUbsan.W5B.A.RT_iface.rt_sig.
Hypothesis AF : AsanUbsan.W5B.A.RT_iface.art_facts RT.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RtMSpecA.rzc_specA cu u2win).
Local Notation rts := (AsanUbsan.W5B.A.RT_iface.rts RT).

(**        's J contract for every destLen (RtU2J0.uncompress2_JAF proves it, at RtU2J0's Section premises) *)
Hypothesis HU2J : RtU2JSB.uncompress2_JMstmtF step nexit silent MR RT cu u2win.
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.
(** RtW5AGlueBX's instance facts (       confirms each at RTBA), word for word RtC2AXJK's / RtIendBXJK's *)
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
(** RtEnvAXFs's frames fact and RtEnvBXLawsJK's placement fact, word for word RtC2AXJK's *)
Hypothesis ART_fr_det : forall (Σ Σ' : rts) (m : mem), AsanUbsan.W5B.A.RT_iface.ART RT Σ m ->
  AsanUbsan.W5B.A.RT_iface.ART RT Σ' m -> AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = AsanUbsan.W5B.A.RT_iface.rt_frames
  RT Σ'.
Hypothesis ART_live_place : forall Σ m p n, AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> In (p, n)
  (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) ->
  RTA_SEGTOP <= p /\ p + n <= AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X /\ apart_shA (p, p + n).
(** the instance's stack budget for uncompress2 (c14's wrapper room) *)
Variable cstk : rt_callee -> Z.
Hypothesis ZSTK : W5B.A.Zc_iface.ZHC_WRAP_STACK <= cstk RCUncompress2.
(** [pc-inflate FIT GAP 3,              s3] the instance's virtual shadow is empty at every state: RtU2J's u2J_post has
    no `rt_vsh RT Σ' = rt_vsh RT Σ` (compress2's and inflateEnd's J posts do), and the K post needs it for envAXS_w5a /
    frameAX_w5a and glk2's ceiling.  At RTBA / RTCA rt_vsh is `l_vsh (lay (fst B))` and ART carries the layout link
    `lay (fst B) = LAY /\ .. /\ l_vsh LAY = []` (W5D/RtbArA l.53 / l.63, W5D/RtcArA l.33-37) *)
Hypothesis ART_vsh0 : forall (Σ : rts) (m : mem), AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> AsanUbsan.W5B.A.RT_iface.rt_vsh
  RT Σ = [].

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

(** the held slot is the call's one frame (RtC2AXJK's held_frames_C2) *)
Lemma held_frames_U2 : forall (Σ : rts) (c : rcX) (s : ubsan_halts.Spec.Prog.PState) (m : mem),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> (exists FF, ffrAX (St := ubsan_halts.Spec.Prog.PState) c s FF /\ ffheldX c s m
    FF) ->
  AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = [(rcX_ff c, 5%nat)].
Proof.
  intros Σ c s m AR (FF & (EF & _) & (EF' & Σ0 & AR0 & FR0 & _)). subst FF.
  rewrite (ART_fr_det Σ Σ0 m AR AR0). exact FR0.
Qed.

(** a length cell inside the held slot is a zlen_cell (c14's frame-slot form) *)
Lemma held_zlen_cell : forall (Σ : rts) (c : rcX) (m : mem) (L v : Z),
  AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = [(rcX_ff c, 5%nat)] -> rw_cells psegs m L [C8 (wz v)] -> L mod 8 = 0 -> acc
    psegs m L 8 ->
  rcX_ff c <= L -> L + 8 <= rcX_ff c + 1408 -> W5B.A.Zc_iface.zlen_cell RT Σ m L v.
Proof.
  intros Σ c m L v FR CL L8 AC H1 H2. unfold W5B.A.Zc_iface.zlen_cell. split; [exact CL|]. split; [exact L8|]. split;
    [exact AC|].
  exists (rcX_ff c), 5%nat. rewrite FR. split; [left; reflexivity|]. change (AsanUbsan.W5B.A.RT_iface.fs_size 5) with
    2048. lia.
Qed.

(** ** apartness of the caller's memory and the call's blocks (RtC2AXJK's, word for word) *)
Lemma nodup_neq_mid : forall {A : Type} (l1 l2 : list A) x y, List.NoDup (l1 ++ x :: l2) -> In y (l1 ++ l2) -> y <> x.
Proof. intros A l1 l2 x y ND Hy E. subst y. exact (NoDup_remove_2 l1 l2 x ND Hy). Qed.

Lemma live_apart : forall (Σ : rts) (m : mem) (P Q : Z * Z), AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> In P
  (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) ->
  In Q (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) -> Q <> P -> fst P + snd P <= fst Q \/ fst Q + snd Q <= fst P.
Proof.
  intros Σ m [p1 n1] [p2 n2] AR HP HQ NE. cbn [fst snd].
  destruct (in_split _ _ HP) as (l1 & l2 & E).
  rewrite E in HQ. apply in_app_or in HQ. destruct HQ as [HQ | [HQ | HQ]].
  - exact (AsanUbsan.W5B.A.RT_iface.af_live_disj RT AF Σ m p1 n1 p2 n2 l1 l2 AR E (in_or_app _ _ _ (or_introl HQ))).
  - exfalso. apply NE. symmetry. exact HQ.
  - exact (AsanUbsan.W5B.A.RT_iface.af_live_disj RT AF Σ m p1 n1 p2 n2 l1 l2 AR E (in_or_app _ _ _ (or_intror HQ))).
Qed.

Lemma aclient_apart_live : forall (Σ : rts) (m : mem) (Lk : list (Z * Z)) (sp : Z) (P : Z * Z) (a : Z),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> incl Lk (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) -> In P
    (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) -> (forall Q, In Q Lk -> Q <> P) ->
  AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ - AsanUbsan.W5B.A.RT_iface.STACK_WIN <= sp ->
  AsanUbsan.W5B.A.RT_iface.aclient Lk (AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ) sp a -> a < fst P \/ fst P + snd P <= a.
Proof.
  intros Σ m Lk sp [p n] a AR IL HP NQ SPL K. cbn [fst snd].
  pose proof (AsanUbsan.W5B.A.RT_iface.af_live_range RT AF Σ m p n AR HP) as (P0 & PT & PS).
  destruct K as [Hs | [CS | [(q & k & Hq & Hr) | [(f & k & Hf & Hr) | (f & k & Hf & Hr)]]]].
  - right. lia.
  - pose proof (AsanUbsan.W5B.A.D_clx.client_static_range a CS) as R. destruct PS as [PS | PS]; [right | left]; lia.
  - destruct (live_apart Σ m (p, n) (q, k) AR HP (IL _ Hq) (NQ _ Hq)) as [H | H]; cbn [fst snd] in H; lia.
  - pose proof (AsanUbsan.W5B.A.RT_iface.af_frames_range RT AF Σ m f k AR Hf) as (_ & _ & _ & FL). destruct (FL p n HP)
    as [H | H]; lia.
  - pose proof (proj1 (AsanUbsan.W5B.A.RT_iface.af_fshadow_apart RT AF Σ m f k AR Hf) p n HP) as H. lia.
Qed.

Lemma client8_apart_owned : forall (Σ : rts) (c : rcX) (s : ubsan_halts.Spec.Prog.PState) (m : mem) (sp : word) (lo L :
  Z) (Q : Z * Z),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = [(rcX_ff c, 5%nat)] -> incl (rcX_live
    c) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) ->
  AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X <= lo -> lo <= bv_unsigned sp ->
  In Q (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) -> (forall Q', In Q' (rcX_live c) -> Q' <> Q) ->
  clientAX (St := ubsan_halts.Spec.Prog.PState) c s sp L 8 -> L + 8 <= fst Q \/ fst Q + snd Q <= L.
Proof.
  intros Σ c s m sp lo L [p n] AR FR IL SPL LS HQ NQ CL. cbn [fst snd].
  destruct (ART_live_place Σ m p n AR HQ) as (P1 & P2 & _).
  destruct CL as ([H1 | [(q & k & Hq & H2 & H3) | [H4 | (H5 & _)]]] & _ & _).
  - right. lia.
  - destruct (live_apart Σ m (p, n) (q, k) AR HQ (IL _ Hq) (NQ _ Hq)) as [H | H]; cbn [fst snd] in H; lia.
  - assert (Hf : In (rcX_ff c, 5%nat) (AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ)) by (rewrite FR; left; reflexivity).
    pose proof (AsanUbsan.W5B.A.RT_iface.af_frames_range RT AF Σ m (rcX_ff c) 5%nat AR Hf) as (_ & _ & _ & FL).
    destruct (FL p n HQ) as [H | H]; change (AsanUbsan.W5B.A.RT_iface.fs_size 5) with 2048 in H; unfold rta_ff_size in
      H4; lia.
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

Theorem rta_uncompress2_AXJK :
  @RtU2SpecHB.rta_uncompress2_specJKh step nexit silent MR RT ubsan_halts.Spec.Prog.PState Core.ZL2.RtMSpec.gptr rcX zA
    Core.ZL2.RtMSpec.gaddr envX (frameAX (St := ubsan_halts.Spec.Prog.PState))
    (clientAX (St := ubsan_halts.Spec.Prog.PState)) cstk glk2X u2_costAX u2_needAX (ffrAX (St :=
      ubsan_halts.Spec.Prog.PState)) ffheldX.
Proof.
  unfold RtU2SpecHB.rta_uncompress2_specJKh, GzCallJB.call_contractJ2c.
  intros kcr rrm O1 O2 O3 q p k bound n L1 L2 cb COST NEED.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE CF LOS SPA FRM0.
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  cbv beta in PRE.
  destruct PRE as (EA0 & EA1 & EA2 & EA3 & CL1 & CL2 & L1P & L2P & L18 & L28 & CLI1 & CLI2 & SBY & SF & SLB & NB & EK
                   & AC1 & AC2 & ACQ & ACP & L12 & BB & (WRQ & (bq & BQL & BQB)) & (WRP & _) & HELD).
  destruct CF as (ERA & UWC).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  (* r-cf7: the slot is held and both length cells lie in it *)
  destruct HELD as (FF & HFR & HHD & H11 & H12 & H21 & H22).
  pose proof (held_frames_U2 Σ c s m ART0 (ex_intro _ FF (conj HFR HHD))) as FR1.
  destruct HFR as (EFF & _). subst FF.
  pose proof (AsanUbsan.W5B.A.RT_iface.af_sp0_range RT AF Σ m ART0) as SP0R.
  assert (TPE : tp = Z_to_bv 64 AsanUbsan.W5B.A.D_defs.TP_A) by (rewrite ETP; reflexivity).
  (* r-cf2: the caller is the harness's oneshot call *)
  assert (RAE : ra = Z_to_bv 64 W5B.A.Zc_iface.ZHC_UNC_RA) by (rewrite <- (definitions.Z_to_bv_bv_unsigned 64 ra), ERA;
    reflexivity).
  assert (ZCH : W5B.A.Zlib_iface.za_chain m sp s0 [W5B.A.Zc_iface.ZHC_RET_FUZZ]) by (split; [discriminate| exact UWC]).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  change (2 ^ 28) with 268435456 in NB. change (2 ^ 30) with 1073741824 in BB.
  set (U := Core.ZL2.RtMSpec.gaddr q) in *.
  set (C := Core.ZL2.RtMSpec.gaddr p) in *.
  (* the two owned blocks: live, placed, distinct *)
  assert (HLQ : In (U, k) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)).
  { apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  assert (HLC : In (C, bound) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)).
  { apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. right. right.
    rewrite map_app. apply in_or_app. right. left. reflexivity. }
  destruct (ART_live_place Σ m U k ART0 HLQ) as (USEG & UTOP & UAP).
  destruct (ART_live_place Σ m C bound ART0 HLC) as (CSEG & CTOP & CAP).
  assert (U0 : 0 < U) by (unfold RTA_SEGTOP in USEG; lia).
  assert (C0 : 0 < C) by (unfold RTA_SEGTOP in CSEG; lia).
  pose proof ND as NDm. rewrite map_app in NDm. cbn [map] in NDm. rewrite <- app_assoc in NDm. cbn [app] in NDm.
  assert (NQP : (C, bound) <> oblk Core.ZL2.RtMSpec.gaddr (q, k)).
  { apply (nodup_neq_mid _ _ _ _ NDm). apply in_or_app. right. apply in_or_app. left.
    apply in_map_iff. exists (p, bound). split; [reflexivity|]. apply in_or_app. right. left. reflexivity. }
  assert (ILC : incl (rcX_live c) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)) by (intros x Hx; apply INCL; apply in_or_app;
    right; exact Hx).
  assert (HMQ : In (U, k) (map (oblk Core.ZL2.RtMSpec.gaddr) (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3))).
  { apply in_map_iff. exists (q, k). split; [reflexivity|]. apply in_or_app. right. left. reflexivity. }
  assert (NQC : forall Q, In Q (rcX_live c) -> Q <> (U, k)).
  { intros Q HQ E. subst Q. exact (nodup_app_neq _ _ _ _ ND HMQ HQ eq_refl). }
  (* destLen: k = n, or 1 at n = 0 *)
  assert (KN : n <= k) by (rewrite EK; destruct (Z.eqb_spec n 0); cbv beta iota; lia).
  assert (EKn : 0 < n -> k = n) by (intros Hn; rewrite EK; destruct (Z.eqb_spec n 0); cbv beta iota; lia).
  assert (ULV : 0 < n -> In (U, n) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)) by (intros Hn; rewrite <- (EKn Hn); exact
    HLQ).
  (* the source lies apart from the destination *)
  assert (SAP : C + Z.of_nat (length cb) <= U \/ U + n <= C).
  { destruct (live_apart Σ m (U, k) (C, bound) ART0 HLQ HLC NQP) as [H | H]; cbn [fst snd] in H; [right| left]; lia. }
  (* the destination's first n bytes (n <= k) *)
  set (uc := map (fun b : byte => bv_unsigned b) (firstn (Z.to_nat n) bq)).
  assert (ETB : W5B.A.Zlib_iface.to_bytes uc = firstn (Z.to_nat n) bq).
  { unfold uc, W5B.A.Zlib_iface.to_bytes. rewrite map_map. rewrite <- (map_id (firstn (Z.to_nat n) bq)) at 2. apply
    map_ext.
    intros b. apply definitions.Z_to_bv_bv_unsigned. }
  assert (UBY : bytes_at psegs m U (W5B.A.Zlib_iface.to_bytes uc)).
  { rewrite ETB. rewrite <- (firstn_skipn (Z.to_nat n) bq) in BQB. apply bytes_at_app in BQB. exact (proj1 BQB). }
  assert (UZL : ubsan_halts.Spec.Prelim.zlength uc = n).
  { unfold ubsan_halts.Spec.Prelim.zlength, uc. rewrite length_map, length_firstn. lia. }
  (* the length cells: in the held slot (r-cf7's last conjunct) *)
  assert (ZL1 : W5B.A.Zc_iface.zlen_cell RT Σ m L1 n) by exact (held_zlen_cell Σ c m L1 n FR1 CL1 L18 AC1 H11 H12).
  assert (ZL2 : W5B.A.Zc_iface.zlen_cell RT Σ m L2 (Z.of_nat (length cb)))
    by exact (held_zlen_cell Σ c m L2 (Z.of_nat (length cb)) FR1 CL2 L28 AC2 H21 H22).
  assert (INC : W5B.A.Zlib_iface.in_chunk (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) C (Z.of_nat (length cb))) by (exists
    C, bound; split; [exact HLC| lia]).
  assert (SW : AsanUbsan.W5B.A.RT_iface.STACK_WIN = STACK_WIN_X) by reflexivity.
  assert (ZHE : W5B.A.Zc_iface.zhc_env RT Σ m sp lo W5B.A.Zc_iface.ZHC_WRAP_STACK).
  { unfold W5B.A.Zc_iface.zhc_env. split; [exact ART0|]. split; [exact MI0|]. split; [exact STK0|].
    split; [rewrite SW; lia|]. split; [lia|].
    split; [unfold AsanUbsan.W5B.A.RT_iface.USTACK_TOP in *; lia|]. split; [exact SPA|]. split; [lia|].
    split; [rewrite FR1; cbn [length]; lia|]. rewrite CE1. lia. }
  assert (LIVE3 : Z.of_nat (length (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)) + 3 <= AsanUbsan.W5B.A.RT_iface.LIVE_MAX) by
    (unfold u2_needAX in NEED; lia).
  assert (EKR : k = RtU2JSB.u2_room n) by (rewrite EK; reflexivity).
  assert (CRED : RtU2JSB.ZHC_U2_COSTn (RtU2JSB.u2_room n) (Z.of_nat (length cb)) <= AsanUbsan.W5B.A.RT_iface.rt_credit
    RT Σ)
    by (rewrite <- EKR; unfold u2_costAX in COST; lia).
  clearbody uc.
  (* [        ASan 1.4,           s1 (B)] F's room: dest's live chunk (U, k), k = u2_room n >= n, contains
     [U, U + n) at every n (at n = 0 too) *)
  assert (UIC : W5B.A.Zlib_iface.in_chunk (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) U n) by (exists U, k; split; [exact
    HLQ| lia]).
  pose proof (HU2J Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
                (Asan.Lib.Fcsr0.mkFc fc FRM0) m U n L1 C (Z.of_nat (length cb)) L2 cb uc lo s
                EA0 EA1 EA2 EA3 TPE RAE UBY UZL U0 UIC ZL1 SBY SF eq_refl C0 INC SAP ZL2 L12 ltac:(lia) ltac:(lia)
                ZHE ZCH LIVE3 CRED) as JA.
  eapply JM_mono; [exact JA|].
  intros r s' Σ' ms' POST.
  destruct r as [[uret outb] slen'].
  unfold RtU2JSB.u2J_postR in POST. cbv beta iota in POST.
  destruct POST as ((m' & RET & AFT & PRES & OBY & OLEN & OF & (v & PLC & PLV) & PSC) & ELV & EFR & ESP & ECR & ESO).
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
  destruct AFT as (ART' & MI' & STK').
  (* FIT GAP 3: the vsh at both ends is the instance's empty one *)
  assert (EVS : AsanUbsan.W5B.A.RT_iface.rt_vsh RT Σ' = AsanUbsan.W5B.A.RT_iface.rt_vsh RT Σ) by (rewrite (ART_vsh0 Σ'
    m' ART'), (ART_vsh0 Σ m ART0); reflexivity).
  assert (SPL : AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ - AsanUbsan.W5B.A.RT_iface.STACK_WIN <= bv_unsigned sp) by (rewrite
    SW; lia).
  assert (SLF : RTA_SEGTOP <= rcX_ff c) by (pose proof RtDinitBXJK.seg_le_shtop as Q; destruct FFR as [(F1 & _)| F2];
    lia).
  (* the libc cells at the post: client statics, below every written range *)
  assert (LIB' : W5B.A.L_libA.LIB_A m').
  { apply (W5B.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha. apply (PRES a).
    - right; left. exact (proj1 (AsanUbsan.W5B.A.D_clx.LIB_img _ Ha)).
    - pose proof (LIB_FP_mid _ Ha) as R. cbn [outside]. split; [lia| split; [lia| split; [lia| exact I]]]. }
  assert (INCL' : incl (map (oblk Core.ZL2.RtMSpec.gaddr) (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3) ++ rcX_live c)
    (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ'))
    by (rewrite ELV; exact INCL).
  assert (ENVS' : glXP Σ' c s' m' (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3) sp tp lo).
  { exact (RtW5AGlueBX.envAXS_w5a Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s' m m'
             (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3) (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3) sp tp lo Σ Σ'
             GLX ART' MI' STK' EFR ESP EVS INCL' ND APO LIB'). }
  (* frameAX over the caller's blocks: the destination is none of them, the two length cells are X *)
  assert (FRAME : frameAX (St := ubsan_halts.Spec.Prog.PState) c s s' m m' sp [(L1, L1 + 8); (L2, L2 + 8)]).
  { apply (RtW5AGlueBX.frameAX_w5a Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB KCS KS KC c s s' m
    m'
             (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3) sp tp lo Σ Σ' [(L1, L1 + 8); (L2, L2 + 8)] (rcX_live c)
             GLX ART' MI' EFR ESP EVS FR1).
    - intros x Hx. exact Hx.
    - exact ILC.
    - rewrite ELV. exact ILC.
    - intros a HC Ho. apply PRES.
      + destruct HC as [H | [H | [(q' & k' & Hq & Hr) | H]]]; [left; exact H| right; left; exact H| |right; right; right; exact H].
        right; right; left. exists q', k'. split; [exact (ILC _ Hq)| exact Hr].
      + pose proof (aclient_apart_live Σ m (rcX_live c) (bv_unsigned sp) (U, k) (bv_unsigned a) ART0 ILC HLQ NQC SPL HC) as H.
        cbn [fst snd] in H. cbn [outside] in Ho |- *. destruct Ho as (Ho1 & Ho2 & _).
        split; [lia| split; [exact Ho1| split; [exact Ho2| exact I]]].
    - intros a HC Ho W. unfold wview in *.
      assert (HC' : AsanUbsan.W5B.A.RT_iface.aclient (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)
        (AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a)).
      { destruct HC as [H | [H | [(q' & k' & Hq & Hr) | H]]]; [left; exact H| right; left; exact H| |right; right; right; exact H].
        right; right; left. exists q', k'. split; [exact (ILC _ Hq)| exact Hr]. }
      pose proof (aclient_apart_live Σ m (rcX_live c) (bv_unsigned sp) (U, k) (bv_unsigned a) ART0 ILC HLQ NQC SPL HC) as H.
      cbn [fst snd] in H. cbn [outside] in Ho. destruct Ho as (Ho1 & Ho2 & _).
      rewrite (PRES a HC' ltac:(cbn [outside]; split; [lia| split; [exact Ho1| split; [exact Ho2| exact I]]])). exact W. }
  (* the owned blocks other than the destination: apart from it and from both length cells *)
  assert (KEEP : keeps psegs (fp_of Core.ZL2.RtMSpec.gaddr (O1 ++ O2 ++ (p, bound) :: O3)) m m').
  { intros xw Hx. destruct (RtDinitBXJK.fp_in_A Core.ZL2.RtMSpec.gaddr (O1 ++ O2 ++ (p, bound) :: O3) (bv_unsigned xw)
    Hx) as (q' & Hq & Hr).
    assert (HO : In q' (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)).
    { apply in_app_or in Hq. apply in_or_app. destruct Hq as [Hq | Hq]; [left; exact Hq| right; right; exact Hq]. }
    assert (Hm : In (oblk Core.ZL2.RtMSpec.gaddr q') (map (oblk Core.ZL2.RtMSpec.gaddr) (O1 ++ (q, k) :: O2 ++ (p,
      bound) :: O3)))
      by (apply in_map; exact HO).
    assert (Hl : In (oblk Core.ZL2.RtMSpec.gaddr q') (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)) by (apply INCL; apply
      in_or_app; left; exact Hm).
    assert (NQ1 : oblk Core.ZL2.RtMSpec.gaddr q' <> oblk Core.ZL2.RtMSpec.gaddr (q, k)).
    { apply (nodup_neq_mid _ _ _ _ NDm). apply in_app_or in Hq. destruct Hq as [Hq | Hq].
      - apply in_or_app. left. apply in_map. exact Hq.
      - apply in_or_app. right. apply in_or_app. left. apply in_map. exact Hq. }
    assert (NQ2 : forall Q', In Q' (rcX_live c) -> Q' <> oblk Core.ZL2.RtMSpec.gaddr q').
    { intros Q' HQ' E. subst Q'. exact (nodup_app_neq _ _ _ _ ND Hm HQ' eq_refl). }
    pose proof (live_apart Σ m (U, k) (oblk Core.ZL2.RtMSpec.gaddr q') ART0 HLQ Hl NQ1) as AP0.
    pose proof (client8_apart_owned Σ c s m sp lo L1 (oblk Core.ZL2.RtMSpec.gaddr q') ART0 FR1 ILC SP0LO LOSP Hl NQ2
      CLI1) as AP1.
    pose proof (client8_apart_owned Σ c s m sp lo L2 (oblk Core.ZL2.RtMSpec.gaddr q') ART0 FR1 ILC SP0LO LOSP Hl NQ2
      CLI2) as AP2.
    unfold oblk in AP0, AP1, AP2. cbn [fst snd] in AP0, AP1, AP2.
    assert (EQ : m' xw = m xw).
    { apply PRES.
      - right; right; left. exists (Core.ZL2.RtMSpec.gaddr (fst q')), (snd q'). split; [exact Hl| lia].
      - cbn [outside]. split; [lia| split; [lia| split; [lia| exact I]]]. }
    split; [exact EQ|]. intros W. unfold wview in *. rewrite EQ. exact W. }
  unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem].
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact (Asan.Lib.Fcsr0.fc_ok fc')|].
    split; [exists Σ'; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    cbv beta iota.
    split; [symmetry; apply RtDinitBXJK.wint_wz|].
    intros E0.
    assert (LO : (length outb <= length uc)%nat) by (unfold ubsan_halts.Spec.Prelim.zlength in UZL, OLEN; lia).
    pose proof (W5A.P.Z_deflate.zstore_split outb [] uc LO) as EZ. cbn [app length Z.of_nat] in EZ.
    rewrite EZ in OBY. unfold W5B.A.Zlib_iface.to_bytes in OBY. rewrite map_app in OBY. apply bytes_at_app in OBY.
    destruct OBY as (OBY & _).
    split; [exact OBY|].
    split; [exact (OF E0)|].
    split; [unfold ubsan_halts.Spec.Prelim.zlength in OLEN; lia|].
    split; [rewrite (PLV E0) in PLC; exact PLC| exact PSC].
  - split; [split; [exact ENVS'| split]|].
    + (* RtU2J0 states its cost with its own copy of RtU2J's ZHC_U2_COSTn (the same body) *)
      assert (EC : RtU2JSB.ZHC_U2_COSTn (RtU2JSB.u2_room n) (Z.of_nat (length cb))
                   = RtU2JSB.ZHC_U2_COSTn (RtU2JSB.u2_room n) (Z.of_nat (length cb))) by reflexivity.
      unfold u2_costAX. rewrite EKR. lia.
    + rewrite ELV. exact RM1.
    + rewrite <- CE1. unfold AsanUbsan.W5B.A.RT_iface.rt_ceil. rewrite EVS. reflexivity.
Qed.
End U2AXJK.
