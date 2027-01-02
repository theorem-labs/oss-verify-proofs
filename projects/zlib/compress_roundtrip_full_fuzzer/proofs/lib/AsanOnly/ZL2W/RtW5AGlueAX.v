(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtW5AGlueAX — the GENERIC W5A post glue at RtEnvAX (g-residue,           ;           s2: "g-residue writes the
      generic W5A post glue FIRST").  NEW.

    Every W5A callee (deflateInit2_, deflate, deflateEnd, inflateInit2_, inflate, inflateEnd, the interceptors) is
    proved against RT_iface's runtime: its post gives ART at the end state, mem_inv, stk, and the bytes of [aclient]
    kept outside its footprint.  Its K bridge at AX must give gz_post's [frameAX] and [envAX] at the post.  This file
    does that once, at the AX instance's runtime := RT_iface's (rts, ART, rt_live, rt_frames, rt_sp0, rt_ceil) and
    any slot / static / flag / allowance fields:
    - [frameAX_w5a]: frameAX from a W5A keep over a kept live list [Lk] (the old list for an allocation, the new one
      for a free) and the writability of the kept client bytes (wmono, or the free's own fact);
    - [envAXS_w5a]: envAXS at the post's runtime state and owned list, from envAXS at the pre.
    The bytes frameAX keeps beyond aclient rest on the instance's runtime facts, named here for        to confirm at
    RTBA (          s2), one per need:
    - [KCS]: the caller's statics are client statics;
    - [KS]: ART pins the shadow of the stack window and of a chunk live at both states;
    - [KC]: ART pins the held slot's runtime cells (the class-5 frame's last 8 bytes, its flag byte);
    - [K5]: the slot / flag / allowance fields at a post state;
    - [KSH]: ART gives sha_consts.
    The bytes above user space need no fact: mem_inv holds none (Lib/Mem's mem_inv_ov_below, wview_below). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

(** one shadow byte equal at two memories carries a zero granule *)
Lemma zshR1_transfer : forall (m m' : mem) a, zshR psegs m a 1 -> m' (wa (shad a)) = m (wa (shad a)) -> zshR psegs m' a 1.
Proof.
  intros m m' a (H0 & H1 & H) E. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  destruct i as [|i]; [| cbn in Hi; lia]. specialize (H 0%nat Hi).
  replace (shad a + Z.of_nat 0) with (shad a) in * by lia. unfold mrd in *. rewrite E. exact H.
Qed.

Section Glue.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sig.
Local Notation rts := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

Local Notation glX := (envAXS (St := St) addr rts
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT)
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil RT)
                          rt_slot5 rt_cstatic rt_flag5 rt_allowB).

(** ** the instance's runtime facts (       confirms each at RTBA) *)
Hypothesis KCS : forall a, rt_cstatic a ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.client_static a.
Hypothesis KS : forall (Σ Σ' : rts) (m m' : mem) x,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ' m' -> mem_inv psegs m ->
    mem_inv psegs m' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ ->
  ((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ -
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.STACK_WIN <= x <
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP)
   \/ (exists p n, In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live
     RT Σ) /\ In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ')
     /\ p <= x < p + n)) ->
  m' (wa (shad x)) = m (wa (shad x)) /\ (wview psegs m (wa (shad x)) <> None -> wview psegs m' (wa (shad x)) <> None).
Hypothesis KC : forall (Σ Σ' : rts) (m m' : mem) f a,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ' m' -> mem_inv psegs m ->
    mem_inv psegs m' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)] ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ ->
  (f + 2040 <= a < f + 2048 \/ a = rt_flag5 Σ f) ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
Hypothesis K5 : forall (Σ Σ' : rts) (m m' : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ' m' ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts) (m : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m -> sha_consts m.

(** ** frameAX at a W5A post *)
Lemma frameAX_w5a : forall (c : rcX) (s s' : St) (m m' : mem) (O : list (ptr * Z)) (sp tp : word) (lo : Z)
    (Σ Σ' : rts) (X : list (Z * Z)) (Lk : list (Z * Z)),
  glX Σ c s m O sp tp lo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ' m' -> mem_inv psegs m' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ = [(rcX_ff c, 5%nat)]
    ->
  incl (rcX_live c) Lk -> incl Lk
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ) -> incl Lk
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ') ->
  (forall a : word, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.aclient Lk
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ) (bv_unsigned sp)
    (bv_unsigned a) -> outside X (bv_unsigned a) -> m' a = m a) ->
  (forall a : word, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.aclient Lk
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ) (bv_unsigned sp)
    (bv_unsigned a) -> outside X (bv_unsigned a) ->
     wview psegs m a <> None -> wview psegs m' a <> None) ->
  frameAX (St := St) c s s' m m' sp X.
Proof using St ptr addr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB KCS KS KC.
  intros c s s' m m' O sp tp lo Σ Σ' X Lk ENV ART' MI' EFR ESP EVS FR1 IL1 IL2 IL3 KEEP WKEEP.
  pose proof ENV as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  assert (AC : forall a, 0 <= a < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.aclient Lk
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ) (bv_unsigned sp) a
    -> outside X a ->
                 m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)).
  { intros a Ha HC Ho. rewrite <- (wa_unsigned a Ha) in HC, Ho. split; [exact (KEEP _ HC Ho)| exact (WKEEP _ HC Ho)]. }
  assert (SH2048 : forall x, rcX_ff c <= x < rcX_ff c + rta_ff_size - 8 -> shad (rcX_ff c) <= shad x < shad (rcX_ff c +
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.fs_size 5)).
  { intros x Hx. unfold shad, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.fs_size,
    rta_ff_size in *. change (Z.shiftl 64 (Z.of_nat 5)) with 2048.
    clear - Hx. Z.div_mod_to_equations. lia. }
  split.
  - intros a Ha K Ho. destruct K as [CB | [(x & CBx & Hx & ->) | [ST | CELL]]].
    + destruct CB as [Hs | [(p & n & Hin & Hp) | Sl]].
      * destruct (Z_lt_le_dec a
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP) as [Hlt | Hge].
        -- apply AC; [exact Ha| left; unfold
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP in *; lia| exact
          Ho].
        -- assert (N : m (wa a) = None).
           { destruct (m (wa a)) as [b|] eqn:E; [| reflexivity]. exfalso.
             pose proof (mem_inv_ov_below psegs m (wa a) b MI0 E) as L. rewrite wa_unsigned in L by lia.
             unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP, UTOP in
               *. lia. }
           assert (N' : m' (wa a) = None).
           { destruct (m' (wa a)) as [b|] eqn:E; [| reflexivity]. exfalso.
             pose proof (mem_inv_ov_below psegs m' (wa a) b MI' E) as L. rewrite wa_unsigned in L by lia.
             unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP, UTOP in
               *. lia. }
           split; [rewrite N, N'; reflexivity|]. intros W. exfalso.
           pose proof (wview_below psegs m (wa a) MI0 W) as L. rewrite wa_unsigned in L by lia. unfold
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP, UTOP in *.
             lia.
      * apply AC; [exact Ha| | exact Ho]. right; right; left. exists p, n. split; [exact (IL1 _ Hin)| lia].
      * apply AC; [exact Ha| | exact Ho]. right; right; right; left. exists (rcX_ff c), 5%nat. rewrite FR1.
        split; [left; reflexivity|]. unfold
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.fs_size, rta_ff_size in *.
          change (Z.shiftl 64 (Z.of_nat 5)) with 2048. lia.
    + destruct CBx as [Hs | [(p & n & Hin & Hp) | Sl]].
      * apply (KS Σ Σ' m m' x ART0 ART' MI0 MI' EFR ESP EVS). left. unfold STACK_WIN_X,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.STACK_WIN in *.
        unfold UTOP, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP in *.
          lia.
      * apply (KS Σ Σ' m m' x ART0 ART' MI0 MI' EFR ESP EVS). right. exists p, n.
        split; [exact (IL2 _ (IL1 _ Hin))|]. split; [exact (IL3 _ (IL1 _ Hin))| lia].
      * apply AC; [exact Ha| | exact Ho]. right; right; right; right. exists (rcX_ff c), 5%nat. rewrite FR1.
        split; [left; reflexivity| exact (SH2048 x Sl)].
    + destruct ST as (p & n & Hin & Hp). rewrite Forall_forall in STAT. destruct (STAT _ Hin) as (_ & _ & HS).
      apply AC; [exact Ha| | exact Ho]. right; left. exact (KCS a (HS a Hp)).
    + destruct CELL as (iv & Hiv & Hr). unfold ffcellsAX in Hiv. destruct Hiv as [<- | [<- | []]]; cbn [fst snd] in Hr.
      * exact (KC Σ Σ' m m' (rcX_ff c) a ART0 ART' MI0 MI' FR1 EFR (or_introl Hr)).
      * apply (KC Σ Σ' m m' (rcX_ff c) a ART0 ART' MI0 MI' FR1 EFR). right. rewrite <- EFL. lia.
  - intros a H0 Hlo Hsp Hut H8 Ho Z0. apply (zshR1_transfer m m' a Z0).
    apply (KS Σ Σ' m m' a ART0 ART' MI0 MI' EFR ESP EVS). left. rewrite <- ELO in Hlo.
    unfold STACK_WIN_X, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.STACK_WIN,
      UTOP, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.USTACK_TOP in *. lia.
Qed.

(** ** envAXS at a W5A post: the runtime state's facts move, the call's own facts are the caller's to give *)
Lemma envAXS_w5a : forall (c : rcX) (s s' : St) (m m' : mem) (O O' : list (ptr * Z)) (sp tp : word) (lo : Z) (Σ Σ' : rts),
  glX Σ c s m O sp tp lo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ' m' -> mem_inv psegs m' ->
    stk psegs m' lo (bv_unsigned sp) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ ->
  incl (map (oblk addr) O' ++ rcX_live c)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ') -> List.NoDup (map
    (oblk addr) O' ++ rcX_live c) ->
  Forall apart_shA (fp_of addr O') ->
  (* r14: the libc cells at the post (from the W5A keep: they are client statics, see LIB_A_w5a) *)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.L_libA.LIB_A m' ->
  glX Σ' c s' m' O' sp tp lo.
Proof using St ptr addr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH.
  intros c s s' m m' O O' sp tp lo Σ Σ' ENV ART' MI' STK' EFR ESP EVS INCL' ND' APO' LIB'.
  pose proof ENV as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  destruct (K5 Σ Σ' m m' ART0 ART' EFR ESP) as (KSL & KFL & KAB).
  assert (ECE : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil RT Σ' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil RT Σ) by (unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil; rewrite EVS; reflexivity).
  unfold envAXS. rewrite ECE, ESP, EFR.
  split; [exact ART'|]. split; [exact MI'|]. split; [exact STK'|]. split; [exact LOSP|]. split; [exact SEGLO|].
  split; [exact SP0LO|]. split; [exact LOCE|]. split; [exact CEU|]. split; [exact BU|]. split; [exact INCL'|].
  split; [exact INCLF|]. split; [exact (KSH Σ' m' ART')|]. split; [exact SHD|]. split; [exact SHT|]. split; [exact LO8|].
  split; [exact APO'|]. split; [exact APL|]. split; [exact LIVLO|]. split; [exact FFR|]. split; [exact FFLO|].
  split; [exact FFSH|]. split; [exact (KSL _ SLOT)|]. split; [exact SPB|]. split; [exact ND'|]. split; [exact ELO|].
  split; [exact FFCLS|]. split; [exact STAT|]. split; [exact ETP|]. split; [rewrite KFL; exact EFL|].
  split; [exact (KAB ALB)|]. split; [exact LIB'| exact SPB0].
Qed.
End Glue.
