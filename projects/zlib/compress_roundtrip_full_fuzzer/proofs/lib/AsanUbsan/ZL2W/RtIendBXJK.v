(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [B14]                         DEV d1: ISR_ENDA at the 1.4 inflate_state: the window pointer is at state + 88 (1.3.1: + 72), as B RtIendJB 1.4's pre reads it (As + 88); the ASan twin is unit-d's a14 RtIendAXJK. *)
(*               (          ): ZL2W/RtIendBXJK.v from ZL2W/RtIendAXJK.v, stage md5                                  *)
(** * ZL2W.RtIendBXJK — the AX inflate end twin's K bridge (g-residue,           ;           "init / end twins").  NEW.
    [rta_iend_AXJK]: RtM2ZDefsJKB.rta_iend_specJK at the AX instance (env envAX, link glk2, cost 0: inflateEnd only
    frees), from ZL2W/RtIendJB's two arms (inflateEnd_JWA with a window, inflateEnd_J0A without) by JM_mono, with the
    glue RtW5AGlueBX (frameAX_w5a at the post's live list, envAXS_w5a) and RtDinitBXJK's env facts, as RtDendBXJK.
    - the chunks: the stream's owned blocks are distinct and live, so the runtime's live list is a permutation of them
      and a rest [base] (RtDendBXJK.perm_split_of_incl), RtIendJB's Permutation premise;
    - the answer: inflateEnd's model result is Z_OK, the register's [wint Z_OK] is [rwint 0].
    The inflate stream rep is ABSTRACT here, as in RtIinitBXJK: [isr] / [isown] are section variables, and this arm
    reads one named fact, [ISR_ENDA], an elimination of [isr] into RtIendJB's premises (the stream's 112 bytes with its
    state pointer, the state's first 12 bytes and its window field, and the owned blocks up to order).  The AX rep
    (g-residue's, after pc-inflate's e2 lock) discharges it with ISR_INITA / ISOWN_A.
    Other named hypotheses: RtIendJB's (AF AXF FREEC MR_mat), the glue's (KCS KS KC K5 KSH), ART_fr_det,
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtIendJB
  AsanUbsan.ZL2W.RtDinitBXJK AsanUbsan.ZL2W.RtDendBXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zh_kit AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.D_clx AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.GzIA.IB_EndR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.MallocCoreJ Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* the body that zify_convert_to_euclidean_division_equations_flag has here comes from ubsan_halts/Spec/ZInst.v *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** inflateEnd only frees: the caller pays nothing *)
Definition iend_costAX {I : Type} (Ob : list (Core.ZL2.RtMSpec.gptr * Z)) (is : I) (S : Z) : Z := 0.

Section IendAXJK.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : AsanUbsan.W5B.A.RT_iface.rt_sig.
(** ZL2W/RtIendJB's hypotheses *)
Hypothesis AF : AsanUbsan.W5B.A.RT_iface.art_facts RT.
Hypothesis AXF : W5B.A.ZA_kit.art_xfacts RT.
Hypothesis FREEC : W5E.MallocCoreJ.free_coreJ step nexit silent MR RT ubsan_halts.Spec.Prog.ps_so RtMSpecA.a_free_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> Asan.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RtMSpecA.rzc_specA cu u2win).
Local Notation rts := (AsanUbsan.W5B.A.RT_iface.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

(** the inflate stream rep, abstract, with the one fact this arm reads: [isr] gives RtIendJB's premises.  The stream's
    112 bytes hold its state pointer; the state block starts with the stream pointer and the mode (a live mode, 16180
    to 16211) and holds the window pointer at +72; the owned blocks are the state (7160 bytes) and, when the model's
    stream has a window, the window, in either order. *)
Variable isr : RtMProg.zIS zA -> mem -> Z -> Prop.
Variable isown : RtMProg.zIS zA -> list (Core.ZL2.RtMSpec.gptr * Z).
(** r2 (g-residue           ,         s2): the stream's public 48 bytes come from the K pre (its zpub), not from isr *)
Hypothesis ISR_ENDA : forall (is : RtMProg.zIS zA) (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte), isr is m S
  ->
  rw_cells psegs m S (W5B.A.Zlib_iface.zs_pub ni ai ti no ao to p1 p2) ->
  exists (msgp adl md : Z) (jdt jrs : list byte) (ps : Core.ZL2.RtMSpec.gptr),
    IRealS.ii_s is = ps
    /\ rw_cells psegs m S (IB_EndR.ibr_strmF ni ai ti no ao to p1 p2 msgp (Core.ZL2.RtMSpec.gaddr ps) jdt adl jrs)
    /\ rw_cells psegs m (Core.ZL2.RtMSpec.gaddr ps) [C8 (Z_to_bv 64 S); C4 (Z_to_bv 64 md)] /\ 16180 <= md <= 16211
    /\ Core.ZL2.RtMSpec.gaddr ps mod 8 = 0
    /\ ((exists (pw : Core.ZL2.RtMSpec.gptr) (nw : Z), IRealS.ii_w is = Some pw
           /\ rw_cells psegs m (Core.ZL2.RtMSpec.gaddr ps + 88) [C8 (Z_to_bv 64 (Core.ZL2.RtMSpec.gaddr pw))] /\ 0 <= nw
           /\ Permutation (map (oblk Core.ZL2.RtMSpec.gaddr) (isown is)) [(Core.ZL2.RtMSpec.gaddr pw, nw);
             (Core.ZL2.RtMSpec.gaddr ps, 7176)])
        \/ (IRealS.ii_w is = None /\ rw_cells psegs m (Core.ZL2.RtMSpec.gaddr ps + 88) [C8 (Z_to_bv 64 0)]
           /\ Permutation (map (oblk Core.ZL2.RtMSpec.gaddr) (isown is)) [(Core.ZL2.RtMSpec.gaddr ps, 7176)])).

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
(** the instance's stack budget for inflateEnd (its 64-byte frame and the free's) *)
Variable zstk : RtM2ZDefs.rt_zcallee -> Z.
Hypothesis ZSTK : 64 + AsanUbsan.W5B.A.RT_iface.RT_STACK <= zstk RtM2ZDefs.ZIEnd.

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

Theorem rta_iend_AXJK :
  @RtM2ZDefsJKB.rta_iend_specJK step nexit silent MR RT ubsan_halts.Spec.Prog.PState Core.ZL2.RtMSpec.gptr rcX zA
    Core.ZL2.RtMSpec.gaddr
    envX (frameAX (St := ubsan_halts.Spec.Prog.PState)) (clientAX (St := ubsan_halts.Spec.Prog.PState)) zstk isr isown
      glk2X iend_costAX
    (ffrAX (St := ubsan_halts.Spec.Prog.PState)) ffheldX.
Proof.
  unfold RtM2ZDefsJKB.rta_iend_specJK, GzCallJB.call_contractJ2.
  intros kcr rrm Ob is S COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  destruct PRE as (-> & ISR & (ni & ai & ti & no & ao & to & p1 & p2 & PUBX) & S0 & (CLI & S8) & HOME & ACC).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof HOME as (FF & (EFF & _) & _ & HS1 & HS2). subst FF.
  pose proof (RtDinitBXJK.held_frames_AX RT rt_flag5 ART_fr_det Σ c s m S 112 ART0 HOME) as FR1.
  pose proof (AsanUbsan.W5B.A.RT_iface.af_sp0_range RT AF Σ m ART0) as SP0R.
  assert (TPE : tp = Z_to_bv 64 AsanUbsan.W5B.A.D_defs.TP_A) by (rewrite ETP; reflexivity).
  assert (ING : In (rcX_ff c, 5%nat) (AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ)) by (rewrite FR1; left; reflexivity).
  assert (FS5 : AsanUbsan.W5B.A.RT_iface.fs_size 5 = 2048) by reflexivity.
  (* the stream's chunks, distinct and live *)
  rewrite map_app in ND, INCL.
  set (ch := map (oblk Core.ZL2.RtMSpec.gaddr) (isown is)) in *.
  rewrite RtDinitBXJK.fp_of_app in APO. apply Forall_app in APO. destruct APO as (APO & _).
  assert (NDL : List.NoDup (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)).
  { apply RtDinitBXJK.nodup_of_fst. intros l1 p n l2 E. exact (@W5B.A.ZA_kit.xf_live_nodup RT AXF Σ m l1 p n l2 ART0 E).
    }
  assert (ICH : incl ch (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)).
  { intros x Hx. apply INCL. apply in_or_app. left. apply in_or_app. right. exact Hx. }
  destruct (RtDendBXJK.perm_split_of_incl ch (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) (RtDendBXJK.nodup_mid _ _ _ ND) NDL
    ICH) as (base & LVP).
  assert (INB : forall x, In x (map (oblk Core.ZL2.RtMSpec.gaddr) Ob ++ rcX_live c) -> In x base).
  { intros x Hx. assert (Hl : In x (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)).
    { apply INCL. apply in_app_iff in Hx. apply in_app_iff. destruct Hx as [H|H]; [left; apply in_or_app; left; exact H| right; exact H]. }
    pose proof (Permutation_in _ LVP Hl) as H. apply in_app_iff in H. destruct H as [H|H]; [| exact H].
    exfalso. exact (RtDendBXJK.nodup_mid_disj _ _ _ x ND H Hx). }
  assert (IBS : forall x, In x base -> In x (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)).
  { intros x Hx. apply (Permutation_in _ (Permutation_sym LVP)). apply in_or_app. right. exact Hx. }
  (* the rep's end facts, and RtIendJB's walk at either arm *)
  destruct (ISR_ENDA is m S ni ai ti no ao to p1 p2 ISR PUBX) as (msgp & adl & md & jdt & jrs & ps & EPS
                                       & CELLS & GA & MD & A8 & ARM).
  eapply JM_mono with (Q := RtIendJB.iendJ_post RT Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo m S base
                              ni ai ti no ao to p1 p2 s).
  { destruct ARM as [(pw & nw & IW & GW & NW & PCH) | (IW & GW & PCH)].
    - assert (LV : Permutation (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) ([(Core.ZL2.RtMSpec.gaddr pw, nw);
      (Core.ZL2.RtMSpec.gaddr ps, 7176)] ++ base))
        by (eapply perm_trans; [exact LVP| apply Permutation_app_tail; exact PCH]).
      exact (RtIendJB.inflateEnd_JWA step nexit silent MR RT AF AXF FREEC MR_mat cu u2win
               Σ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               S (Core.ZL2.RtMSpec.gaddr ps) (Core.ZL2.RtMSpec.gaddr pw) nw (rcX_ff c) 5%nat md msgp adl base ni ai ti
                 no ao to p1 p2 jdt jrs lo
               is pw ps s IW EPS eq_refl eq_refl eq_refl TPE CELLS GA GW MD LV A8 NW ING HS1
               ltac:(rewrite FS5; unfold rta_ff_size in HS2; lia) S8 ACC ART0 MI0 STK0
               ltac:(unfold STACK_WIN_X in SP0LO; unfold AsanUbsan.W5B.A.RT_iface.STACK_WIN; lia) ltac:(lia)
               ltac:(unfold AsanUbsan.W5B.A.RT_iface.USTACK_TOP in *; lia) SPA).
    - assert (LV : Permutation (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) ([(Core.ZL2.RtMSpec.gaddr ps, 7176)] ++ base))
        by (eapply perm_trans; [exact LVP| apply Permutation_app_tail; exact PCH]).
      exact (RtIendJB.inflateEnd_J0A step nexit silent MR RT AF AXF FREEC MR_mat cu u2win
               Σ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               S (Core.ZL2.RtMSpec.gaddr ps) (rcX_ff c) 5%nat md msgp adl base ni ai ti no ao to p1 p2 jdt jrs lo
               is ps s IW EPS eq_refl eq_refl TPE CELLS GA GW MD LV A8 ING HS1
               ltac:(rewrite FS5; unfold rta_ff_size in HS2; lia) S8 ACC ART0 MI0 STK0
               ltac:(unfold STACK_WIN_X in SP0LO; unfold AsanUbsan.W5B.A.RT_iface.STACK_WIN; lia) ltac:(lia)
               ltac:(unfold AsanUbsan.W5B.A.RT_iface.USTACK_TOP in *; lia) SPA). }
  intros r s' Σ' ms' POST.
  unfold RtIendJB.iendJ_post in POST.
  destruct POST as (ER & (m' & RET & AFT & PRES & (jj & CELL')) & LVP' & EFR & ESP & EVS & ECR & ESO). subst r.
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & EMS). subst ms'.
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
             (Ob ++ isown is) Ob sp tp lo Σ Σ' GLX ART' MI' STK' EFR ESP EVS).
    - intros x Hx. apply IBS'. apply INB. exact Hx.
    - exact (RtDendBXJK.nodup_drop_mid _ _ _ ND).
    - exact APO.
    - exact LIB'. }
  assert (FRAME : frameAX (St := ubsan_halts.Spec.Prog.PState) c s s' m m' sp [(S, S + 112)]).
  { apply (RtW5AGlueBX.frameAX_w5a Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB KCS KS KC c s s' m
    m'
             (Ob ++ isown is) sp tp lo Σ Σ' [(S, S + 112)] base GLX ART' MI' EFR ESP EVS FR1).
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
  (* the stream's 112 bytes *)
  destruct (ubsan_halts.Lib.Tac.rw_cells_forget psegs m' _ _ CELL') as (jk & CB112).
  unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem].
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact FRM0|].
    split; [exists Σ'; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    split; [reflexivity|]. split; [lia|]. exists jk. exact CB112.
  - split; [split; [exact ENVS'| split]|].
    + unfold iend_costAX. lia.
    + rewrite (Permutation_length LVP'). pose proof (Permutation_length LVP) as LL. rewrite length_app in LL.
      rewrite length_app in RM1. unfold ch in LL. rewrite length_map in LL. lia.
    + rewrite <- CE1. unfold AsanUbsan.W5B.A.RT_iface.rt_ceil. rewrite EVS. reflexivity.
Qed.
End IendAXJK.
