(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtGetcwdAXJK (          ): the getcwd callee's K spec at AX.  NEW.
    [rta_getcwd_AXJK]: RtM2FileDefsJK.rta_getcwd_specJK at the AX instance (e := RtMSpecA.reffA, env := envAX, frame :=
    frameAX, client := clientAX, the link RtEnvAXLawsJK2.glk2, ffr / ffheld := ffrAX / ffheldAX, EA := ERRNO_A), from
    the J impl [getcwd_implJ] (ZL2W/DiagIoIfaceJG; DrvJRtba.GETCWDJ_RTBA at RTBA) by JM_pick (the buffer B), JM_bind
    and JM_ret over RtMSpec.s_getcwd.
    - the buffer: a client range of 2 bytes while the slot is held (ZL2W/RtMemchrAXJK's held_frames and
      clientAX_class_held, word for word, give its runtime class); [gcw_client] gives its place: above 0 and in user
      space, each byte a runtime client byte, apart from the errno cell, the canary, every owned block and libc's
      cells; its cells and its addressability are the pre's;
    - call_ok: the call's stack covers RT_STACK ([FSTK]);
    - the post: getcwd_implJ's munch over the RT_STACK bytes below sp, the errno cell and the buffer gives the frame
      (outside the buffer), the owned blocks and the env, as in ZL2W/RtOpenAXJK; after NULL the errno cell is
      addressable (a client static).
    Named hypotheses: [GCWJ], [AF], [K5], [KSH], [ART_flag_place] and [ART_live_ff_apart] (ZL2W/RtReadAXJK's),
    [ART_fr_det] (ZL2W/RtMemchrAXJK's), [ERRNS], [FSTK], [COSTC]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.SysStep ubsan_halts.Lib.StoreFast ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2FileDefs AsanOnly.ZL2W.RtM2FileDefsA AsanOnly.ZL2W.GzCallJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtM2ShA
  AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvAXLaws
  AsanOnly.ZL2W.RtEnvAXLawsJK AsanOnly.ZL2W.RtEnvAXLawsJK2 AsanOnly.ZL2W.RtM2FileDefsJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.D_defs AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.D_libiface AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.DrvErrnoA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtW5AGlueAX
  AsanOnly.ZL2W.RtDinitAXJK AsanOnly.ZL2W.RtCloseAXJK AsanOnly.ZL2W.RtOpenAXJK AsanOnly.ZL2W.RtReadAXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagIoIfaceJG.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation psegs := RtImageA.rta_psegs.

(** the answer's register is 0 only at NULL: the buffer B is not 0 *)
Lemma gcw_res0 : forall B res, 0 < B -> B + 2 <= 2 ^ 47 -> (res = 0 \/ res = B) -> Z_to_bv 64 res = Z_to_bv 64 0 ->
  res = 0.
Proof.
  intros B res HB HT [-> | ->] E; [reflexivity|].
  apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. lia.
Qed.

Section GetcwdAXJK.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Variable rt_slot5 : rts RT -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts RT -> Z -> Z.
Variable rt_allowB : rts RT -> Prop.
Local Notation ARTr := (ART RT).
Local Notation livr := (rt_live RT).
Local Notation frr := (rt_frames RT).
Local Notation sp0r := (rt_sp0 RT).
Local Notation ceilr := (rt_ceil RT).
Local Notation St := Prog.PState.
Local Notation env := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
  (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glX := (envAXS (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
  (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glkF := (RtEnvAXLawsJK2.glk2 (St := St) RT
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ARTr livr frr sp0r ceilr rt_slot5
  rt_cstatic rt_flag5
                          rt_allowB).
Variable fstk : rt_fcallee -> Z.
Variable cost_gcw : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z) -> Z -> Z.

(** the J impl of getcwd(B, 2) at ASan's wrapper (DrvJRtba.GETCWDJ_RTBA at RTBA) *)
Hypothesis GCWJ : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceJG.getcwd_implJ
  step nexit silent MR RT St.
Hypothesis AF : art_facts RT.
Hypothesis K5 : forall (Σ Σ' : rts RT) (m m' : mem),
  ART RT Σ m -> ART RT Σ' m' -> rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts RT) (m : mem), ART RT Σ m -> sha_consts m.
(** RtEnvAXLawsJK2's ART_flag_place and ART_live_ff_apart, word for word at this instance (ZL2W/RtReadAXJK's) *)
Hypothesis ART_flag_place : forall Σ m f, ART RT Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= rt_sp0 RT Σ - STACK_WIN_X
  /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (rt_live RT Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
Hypothesis ART_live_ff_apart : forall Σ m p n f, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  rt_slot5 Σ f -> p + n <= f \/ f + rta_ff_cls <= p.
(** RtEnvAXFs's frames fact (ZL2W/RtMemchrAXJK's [ART_fr_det]): the held slot gives the frames at every state *)
Hypothesis ART_fr_det : forall (Σ Σ' : rts RT) (m : mem), ART RT Σ m -> ART RT Σ' m -> rt_frames RT Σ = rt_frames RT Σ'.
(** the instance's client statics exclude libc's errno cell (as ZL2W/RtCloseAXJK) *)
Hypothesis ERRNS : forall a, rt_cstatic a ->
  ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.ERRNO_A <= a <
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.ERRNO_A + 4).
(** the call's stack covers call_ok's RT_STACK; the cost table is nonnegative *)
Hypothesis FSTK : RT_STACK <= fstk RFGetcwd.
Hypothesis COSTC : forall O B, 0 <= cost_gcw O B.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, STACK_WIN_X, USTACK_TOP, RT_STACK, kHighShadowEnd, UTOP, RTA_SEGTOP in *; lia.

(** the held slot: the runtime's frames are this invocation's slot *)
Lemma held_frames : forall Σ c s m FF, ART RT Σ m ->
  ffheldAX (St := St) (rts RT) ARTr frr rt_flag5 c s m FF -> rt_frames RT Σ = [(rcX_ff c, 5%nat)].
Proof.
  intros Σ c s m FF AR (EF & Σ0 & AR0 & FR0 & _). subst FF.
  rewrite (ART_fr_det Σ Σ0 m AR AR0). exact FR0.
Qed.

(** a source range's placement and runtime class, from clientAX at the env while the slot is held *)
Lemma clientAX_class_held : forall Σ c s m O sp tp lo A n,
  glX Σ c s m O sp tp lo -> lo + 64 <= bv_unsigned sp -> clientAX (St := St) c s sp A n ->
  rt_frames RT Σ = [(rcX_ff c, 5%nat)] -> 0 <= n ->
  (A + n <= lo \/ bv_unsigned sp <= A) /\ (0 < n -> rng_class RT Σ A n).
Proof.
  intros Σ c s m O sp tp lo A n GLX LO64 (CL & A0 & AU) FR1 N0.
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  destruct CL as [(H1 & H2)|[(p & k & Hin & H1 & H2)|[(H1 & H2)|(-> & H1)]]].
  - split; [right; exact H1|]. intros _. right; right; left. ul.
  - rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hin) as (_ & PL). cbn [fst snd] in PL.
    split; [left; lia|]. intros _. left. exists p, k. split; [| lia].
    apply INCL. apply in_or_app. right. exact Hin.
  - split; [left; lia|]. intros _. right; left. exists (rcX_ff c), 5%nat. rewrite FR1.
    split; [left; reflexivity|]. unfold fs_size. change (Z.shiftl 64 (Z.of_nat 5)) with 2048.
    unfold RtM2FsA.rta_ff_size in *. lia.
  - split; [left; ul|]. intros N. lia.
Qed.

(* the layout constants as numbers, then lia (libc's errno cell and canary come as computed equations, ERV / SSV) *)
Local Ltac ul2 := unfold SEGTOP_A, STACK_WIN, STACK_WIN_X, USTACK_TOP, RT_STACK, kHighShadowEnd, UTOP, RTA_SEGTOP in *;
  lia.
(* the value of a closed term as a hypothesis, computed (no number typed) *)
Local Ltac litof x H := let v := eval vm_compute in x in assert (H : x = v) by (vm_compute; reflexivity).
(* fs_size of a literal class as a number *)
Local Ltac fs_lit := lazymatch goal with |- context [fs_size ?k] =>
  let v := eval vm_compute in (fs_size k) in change (fs_size k) with v end.

(** the buffer's place, from clientAX while the slot is held: above 0 and in user space, each byte a runtime client
    byte, apart from the errno cell, the canary, every owned block and libc's cells *)
Lemma gcw_client : forall Σ c s m O sp tp lo B,
  glX Σ c s m O sp tp lo -> lo + 64 <= bv_unsigned sp -> clientAX (St := St) c s sp B 2 ->
  rt_frames RT Σ = [(rcX_ff c, 5%nat)] ->
  0 < B /\ B + 2 <= 2 ^ 47
  /\ (forall i, 0 <= i < 2 -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (B + i))
  /\ (B + 2 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.ERRNO_A
      \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.ERRNO_A + 4 <= B)
  /\ (B + 2 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_iface.SSP_GUARD
      \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_iface.SSP_GUARD + 8 <= B)
  /\ (forall q, In q O ->
        fst (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr q)
          + snd (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr q) <= B
        \/ B + 2 <= fst (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr q))
  /\ (forall x, in_ranges OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_libiface.LIB_FP x ->
    x < B \/ B + 2 <= x).
Proof.
  intros Σ c s m O sp tp lo B GLX LO64 (CL & A0 & AU) FR1.
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  assert (SHTB : RTA_SEGTOP <= SHTOP) by (unfold SHTOP, shad, UTOP, SHB, RTA_SEGTOP; Z.div_mod_to_equations; lia).
  assert (FFSEG : RTA_SEGTOP <= rcX_ff c) by (destruct FFR as [(F1 & _)| F2]; ul2).
  litof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.ERRNO_A ERV.
  litof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_iface.SSP_GUARD SSV.
  (* an owned block is a live block *)
  assert (HLO : forall q, In q O -> In (oblk
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr q) (rt_live RT Σ)).
  { intros q Hq. apply INCL. apply in_or_app. left. apply in_map. exact Hq. }
  destruct CL as [(H1 & H2)|[(p & k & Hin & H1 & H2)|[(H1 & H2)|(H1 & _)]]].
  - (* on the stack, above sp *)
    split; [ul2|]. split; [ul2|].
    split; [intros i Hi; left; split; [lia| ul2]|].
    split; [ul2|]. split; [ul2|].
    split.
    + intros q Hq. pose proof (af_live_range RT AF Σ m _ _ ART0 (HLO q Hq)) as (_ & PN & _).
      unfold oblk in PN |- *. cbn [fst snd] in PN |- *. left. ul2.
    + intros x Hx. pose proof
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCloseAXJK.LIB_FP_lo x Hx). left. ul2.
  - (* in a caller's live block *)
    assert (HLp : In (p, k) (rt_live RT Σ)) by (apply INCL; apply in_or_app; right; exact Hin).
    pose proof (af_live_range RT AF Σ m p k ART0 HLp) as (PP0 & PPN & PPR).
    split; [lia|]. split; [ul2|].
    split; [intros i Hi; right; right; left; exists p, k; split; [exact HLp| lia]|].
    split; [ul2|]. split; [ul2|].
    split.
    + intros q Hq.
      assert (NE : oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr q <> (p, k)).
      { intros E. apply
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtReadAXJK.nodup_app_disjR _ _ (p, k)
        ND).
        - rewrite <- E. apply in_map. exact Hq.
        - exact Hin. }
      destruct (in_split _ _ HLp) as (l1 & l2 & EL).
      assert (HL' : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr q) (l1 ++
        l2)).
      { pose proof (HLO q Hq) as HL. rewrite EL in HL. apply in_app_or in HL. destruct HL as [H|[H|H]];
          [apply in_or_app; left; exact H| congruence| apply in_or_app; right; exact H]. }
      pose proof (af_live_disj RT AF Σ m p k _ _ l1 l2 ART0 EL HL') as DJ.
      unfold oblk in DJ |- *. cbn [fst snd] in DJ |- *. lia.
    + intros x Hx. pose proof
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCloseAXJK.LIB_FP_lo x Hx). ul2.
  - (* in the held slot *)
    split; [ul2|]. split; [ul2|].
    split; [intros i Hi; right; right; right; left; exists (rcX_ff c), 5%nat; rewrite FR1;
            split; [left; reflexivity| fs_lit; unfold RtM2FsA.rta_ff_size in *; lia]|].
    split; [ul2|]. split; [ul2|].
    split.
    + intros q Hq. pose proof (ART_live_ff_apart Σ m _ _ (rcX_ff c) ART0 (HLO q Hq) SLOT) as AP.
      unfold oblk in AP |- *. cbn [fst snd] in AP |- *. unfold rta_ff_cls, RtM2FsA.rta_ff_size in *. lia.
    + intros x Hx. pose proof
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCloseAXJK.LIB_FP_lo x Hx). ul2.
  - exfalso. lia.
Qed.

Theorem rta_getcwd_AXJK :
  @RtM2FileDefsJK.rta_getcwd_specJK step nexit silent MR RT St
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr rcX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr env
    (frameAX (St := St)) (clientAX (St := St)) fstk glkF cost_gcw (ffrAX (St := St))
    (ffheldAX (St := St) (rts RT) ARTr frr rt_flag5)
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.ERRNO_A.
Proof using CE__ AR__ step nexit silent MR RT rt_slot5 rt_cstatic rt_flag5 rt_allowB fstk cost_gcw GCWJ AF K5 KSH ART_flag_place ART_live_ff_apart ART_fr_det ERRNS FSTK COSTC.
  unfold RtM2FileDefsJK.rta_getcwd_specJK, GzCallJ.call_contractJ2.
  intros kcr rrm O B COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  cbv beta in PRE. destruct PRE as (A0 & A1 & B0 & BC & CLI & (FF & _ & HELD) & ACB).
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  assert (TPE : tp = Z_to_bv 64 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.TP_A) by
    (rewrite ETP; reflexivity).
  assert (ERRC : errno_cell tp = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.ERRNO_A)
    by (rewrite TPE; reflexivity).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof FSTK as FST.
  pose proof (held_frames Σ c s m FF ART0 HELD) as FR1.
  assert (LO64 : lo + 64 <= bv_unsigned sp) by ul2.
  destruct (clientAX_class_held Σ c s m O sp tp lo B 2 GLX LO64 CLI FR1 ltac:(lia)) as (PLC & RCL).
  destruct (gcw_client Σ c s m O sp tp lo B GLX LO64 CLI FR1) as (BPOS & BTOP & ACL & BERR & BSSP & BOWN & BLIB).
  assert (WR : wr_at psegs m B 2) by (destruct BC as (jk & _ & HW); exact HW).
  assert (CD : checked_dst RT Σ m sp B 2).
  { split; [| split].
    - intros _. split; [exact ACB| apply RCL; lia].
    - exact ACL.
    - exact WR. }
  assert (COK : call_ok RT Σ m sp lo).
  { split; [exact STK0|]. split; [ul2|]. split; [ul2|]. split; [ul2| exact SPA]. }
  pose proof (af_got_lib RT AF Σ m ART0) as (_ & GOT).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtOpenAXJK.ssp_anyR m) as (g & SG).
  assert (SSPC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_iface.ssp_cells m) by (exists
    g; split; [exact GOT| exact SG]).
  (* the program: pick the buffer B, getcwd at J, return its answer *)
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.e_getcwd
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA)
    with OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.s_getcwd.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.s_getcwd.
  apply (@JM_pick step nexit silent MR RT St _ 1 _ s _ Σ _ [B]).
  cbv beta.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.ImplJAProofs.JM_bind step nexit
    silent MR RT St) as JB.
  unfold JM_bind_stmt in JB.
  eapply JB.
  { exact (GCWJ Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.Fcsr0.mkFc fc FRM0) m s B lo A0 A1 BPOS
               BTOP CD BC
             ltac:(rewrite ERRC; exact BERR) BSSP
             ltac:(rewrite ERRC; exact
               (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.DrvErrnoA.errno_any m)) TPE SSPC
               ART0 MI0 COK). }
  intros r s' Σ' ms' POST. cbv beta in POST.
  destruct POST as (-> & -> & m' & x & res & ART' & MI' & WM & STK' & RET & MU & ERX & BC' & RES & XR & RA).
  apply (@JM_ret step nexit silent MR RT St _ _ s _ Σ ms').
  rewrite ERRC in MU, ERX.
  litof RTA_SEGTOP RSV. litof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.ERRNO_A
    ERV. litof SEGTOP_A SGA.
  litof (shad 0) SH0. litof RT_STACK RTS. litof USTACK_TOP UST.
  litof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_iface.SSP_GUARD SSV.
  assert (SHTB : RTA_SEGTOP <= SHTOP) by (unfold SHTOP, shad, UTOP, SHB, RTA_SEGTOP; Z.div_mod_to_equations; lia).
  assert (FFSEG : RTA_SEGTOP <= rcX_ff c) by (destruct FFR as [(F1 & _)| F2]; ul2).
  assert (OUTW : forall xw : word,
             (bv_unsigned xw < bv_unsigned sp - RT_STACK \/ bv_unsigned sp <= bv_unsigned xw) ->
             (bv_unsigned xw < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.ERRNO_A
              \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.ERRNO_A + 4 <=
                bv_unsigned xw) ->
             (bv_unsigned xw < B \/ B + 2 <= bv_unsigned xw) -> m' xw = m xw).
  { intros xw H1 H2 H3. apply MU. cbn [outside]. split; [lia| split; [lia| split; [lia| exact I]]]. }
  assert (OUTH : forall a, 0 <= a < 2 ^ 64 ->
             (RTA_SEGTOP <= a < bv_unsigned sp - RT_STACK \/ bv_unsigned sp <= a) -> (a < B \/ B + 2 <= a) ->
             m' (wa a) = m (wa a)).
  { intros a Ha H HB. apply OUTW; rewrite wa_unsigned by exact Ha; ul2. }
  (* the frame (outside the buffer), the owned blocks and the env, off the munch *)
  assert (GEN : frameAX (St := St) c s s m m' sp [(B, B + 2)]
                /\ keeps psegs (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr O)
                  m m'
                /\ glX Σ c s m' O sp tp lo).
  { split; [split|split].
    - intros a Ha K OX. cbn [outside] in OX. split; [| exact (WM (wa a))].
      destruct K as [CB | [(x0 & CBx & Hx & ->) | [ST | CELL]]].
      + destruct CB as [Hs | [(q & n & Hin & Hp) | Sl]].
        * apply OUTH; [exact Ha| right; exact Hs| lia].
        * rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hin) as (LP0 & LPN). cbn [fst snd] in LP0, LPN.
          assert (HL : In (q, n) (rt_live RT Σ)) by (apply INCL; apply in_or_app; right; exact Hin).
          pose proof (af_live_range RT AF Σ m q n ART0 HL) as (_ & _ & PR).
          apply OUTW; rewrite wa_unsigned by exact Ha; ul2.
        * apply OUTH; [exact Ha| left; unfold rta_ff_size in *; ul2| lia].
      + pose proof (shad_lt_top x0 Hx) as (S1 & S2). apply OUTH; [exact Ha| left; ul2| lia].
      + destruct ST as (q & n & Hin & Hp). rewrite Forall_forall in STAT. destruct (STAT _ Hin) as (P1 & P2 & HS).
        cbn [fst snd] in P1, P2, HS. pose proof (ERRNS a (HS a Hp)) as NEa.
        apply OUTW; rewrite wa_unsigned by exact Ha; ul2.
      + destruct CELL as (iv & Hiv & Hr). unfold ffcellsAX in Hiv. destruct Hiv as [<- | [<- | []]]; cbn [fst snd] in Hr.
        * apply OUTH; [exact Ha| left; unfold rta_ff_cls in FFCLS; ul2| lia].
        * pose proof (ART_flag_place Σ m (rcX_ff c) ART0 SLOT) as (FL1 & FL2 & _). rewrite <- EFL in FL1, FL2.
          apply OUTH; [exact Ha| left; ul2| lia].
    - intros a H0 Hlo Hsp Hut H8 OXs Z0. cbn [outside] in OXs.
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtW5AGlueAX.zshR1_transfer m m' a
        Z0).
      pose proof (shad_lt_top a ltac:(lia)) as (S1 & S2). pose proof (shad_range a ltac:(lia)) as SR.
      apply OUTH; [exact SR| left; ul2| lia].
    - intros xw Hx.
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDinitAXJK.fp_in_A
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr O (bv_unsigned xw) Hx)
        as (q & Hq & Hr).
      assert (HL : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr q) (rt_live
        RT Σ)).
      { apply INCL. apply in_or_app. left. apply in_map. exact Hq. }
      pose proof (af_live_range RT AF Σ m _ _ ART0 HL) as (_ & PN & PR). pose proof (BOWN q Hq) as BQ.
      unfold oblk in PN, PR, BQ, Hr. cbn [fst snd] in PN, PR, BQ, Hr.
      split; [| exact (WM xw)].
      apply OUTW; ul2.
    - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtW5AGlueAX.envAXS_w5a
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5
      rt_allowB K5 KSH c s s m m' O O sp tp lo Σ Σ GLX
               ART' MI' STK' eq_refl eq_refl eq_refl INCL ND APO).
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.L_libA.LIB_A_loc m m' LIBm). intros
        a Ha.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCloseAXJK.LIB_FP_lo _ Ha) as
        R. pose proof (BLIB _ Ha) as RB.
      apply OUTW; ul2. }
  destruct GEN as (FRAME & KEEP & ENVS').
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
  unfold GzCallJ.gz_postJ2, gz_post. cbn [ms_mem].
  split.
  - exists u0, u1, u2, (Z_to_bv 64 res), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F',
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.Fcsr0.fcv fc'), m'.
    split; [reflexivity|]. split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.Fcsr0.fc_ok
      fc')|].
    split; [exists Σ; exact ENVS'|]. split; [exact FRAME|]. split; [exact KEEP|].
    exists x. split; [exact ERX|]. split; [exact BC'|].
    split; [intros E; apply XR; exact (gcw_res0 B res BPOS BTOP RES E)|].
    split.
    + split.
      * intros Hr. destruct (proj1 RA Hr) as (-> & Hx). split; [reflexivity| exact Hx].
      * intros (E & Hx). apply (proj2 RA). split; [exact (gcw_res0 B res BPOS BTOP RES E)| exact Hx].
    + intros _. apply (af_acc_static RT AF Σ m' _ 4 ART'); [ul2|].
      intros i Hi. split; [apply
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_clx.client_static_intro; ul2| ul2].
  - split; [split; [exact ENVS'| split; [pose proof (COSTC O B); lia| exact RM1]]| exact CE1].
Qed.
End GetcwdAXJK.
