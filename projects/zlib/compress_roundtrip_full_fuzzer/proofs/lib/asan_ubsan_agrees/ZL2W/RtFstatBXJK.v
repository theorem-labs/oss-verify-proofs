(** * ZL2W.RtFstatBXJK: the fstat callee's K spec at AX.  NEW.
    [rta_fstat_AXJK]: RtM2FileDefsJKB.rta_fstat_specJK at the AX instance (e := RtMSpecA.reffA, env := envAX, frame :=
    frameAX, client := clientAX, the link RtEnvBXLawsJK2.glk2, ffr / ffheld := ffrAX / ffheldAX), from the J impl
    [fstat_implJ] (ZL2W/DiagIoIfaceJSB; ZL2W/DrvJRtbaSB.FSTATJ_RTBA at RTBA) by JM_pick (the kernel's buffer, 160
    bytes below sp, in fstatat's frame), JM_bind and JM_ret over RtMSpec.s_fstat.
    - the struct: a client range of 128 bytes while the slot is held (ZL2W/RtGetcwdAXJK's held_frames); [fst_client]
      gives its place: in user space, each byte a runtime client byte, apart from the errno cell, the canary, every
      owned block and libc's cells; its cells are the pre's;
    - call_ok: the call's stack covers RT_STACK ([FSTK]);
    - the post: fstat_implJ's munch over the RT_STACK bytes below sp, the errno cell and the struct gives the frame
      (outside the struct), the owned blocks and the env, as in ZL2W/RtGetcwdAXJK.
    Named hypotheses: [FSTJ], [AF], [K5], [KSH], [ART_flag_place], [ART_live_ff_apart], [ART_fr_det], [ERRNS],
    [FSTK], [COSTC] (RtGetcwdAXJK's, at fstat). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.PropExec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.MState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Mem OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Cells OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Exec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.FP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ITree OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Nodes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Ceiling.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.StrFun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gz.GzDefs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gz.GzRel OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_consts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_qck.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImageB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtKitB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2Defs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.GzCallJB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2ShB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FsB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvB0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvB5 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsJKB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvErrnoA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCloseBXJK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCloseBXJK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtOpenBXJK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtReadBXJK.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoIfaceJSB.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation psegs := RtImageB.rtb_psegs.


(** the answer's register is 0 only at 0 *)
Lemma fst_res0 : forall res, (res = 0 \/ res = -1) -> Z_to_bv 64 res = Z_to_bv 64 0 -> res = 0.
Proof.
  intros res [-> | ->] E; [reflexivity|].
  apply (f_equal bv_unsigned) in E. vm_compute in E. discriminate E.
Qed.

Section FstatAXJK.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes}.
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
Local Notation env := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glX := (envAXS (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glkF := (RtEnvBXLawsJK2.glk2 (St := St) RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5
                          rt_allowB).
Variable fstk : rt_fcallee -> Z.
Variable cost_fst : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z) -> Z -> Z -> Z.

(** the J impl of fstat(fd, st) at musl's fstat (DrvJRtbaSB.FSTATJ_RTBA at RTBA) *)
Hypothesis FSTJ : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoIfaceJSB.fstat_implJ step nexit silent MR RT St.
Hypothesis AF : art_facts RT.
Hypothesis K5 : forall (Σ Σ' : rts RT) (m m' : mem),
  ART RT Σ m -> ART RT Σ' m' -> rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts RT) (m : mem), ART RT Σ m -> sha_consts m.
(** RtEnvBXLawsJK2's ART_flag_place and ART_live_ff_apart, word for word at this instance (ZL2W/RtReadBXJK's) *)
Hypothesis ART_flag_place : forall Σ m f, ART RT Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= rt_sp0 RT Σ - STACK_WIN_X
  /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (rt_live RT Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
Hypothesis ART_live_ff_apart : forall Σ m p n f, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  rt_slot5 Σ f -> p + n <= f \/ f + rta_ff_cls <= p.
(** RtEnvAXFs's frames fact (ZL2W/RtMemchrAXJK's [ART_fr_det]): the held slot gives the frames at every state *)
Hypothesis ART_fr_det : forall (Σ Σ' : rts RT) (m : mem), ART RT Σ m -> ART RT Σ' m -> rt_frames RT Σ = rt_frames RT Σ'.
(** the instance's client statics exclude libc's errno cell (as ZL2W/RtCloseBXJK) *)
Hypothesis ERRNS : forall a, rt_cstatic a ->
  ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A <= a < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A + 4).
(** the call's stack covers call_ok's RT_STACK; the cost table is nonnegative *)
Hypothesis FSTK : RT_STACK <= fstk RFFstat.
Hypothesis COSTC : forall O fd SB, 0 <= cost_fst O fd SB.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, STACK_WIN_X, USTACK_TOP, RT_STACK, kHighShadowEnd, UTOP, RTA_SEGTOP in *; lia.

(** the held slot: the runtime's frames are this invocation's slot *)
Lemma held_frames : forall Σ c s m FF, ART RT Σ m ->
  ffheldAX (St := St) (rts RT) ARTr frr rt_flag5 c s m FF -> rt_frames RT Σ = [(rcX_ff c, 5%nat)].
Proof.
  intros Σ c s m FF AR (EF & Σ0 & AR0 & FR0 & _). subst FF.
  rewrite (ART_fr_det Σ Σ0 m AR AR0). exact FR0.
Qed.

(* the layout constants as numbers, then lia (libc's errno cell and canary come as computed equations, ERV / SSV) *)
Local Ltac ul2 := unfold SEGTOP_A, STACK_WIN, STACK_WIN_X, USTACK_TOP, RT_STACK, kHighShadowEnd, UTOP, RTA_SEGTOP in *;
  lia.
(* the value of a closed term as a hypothesis, computed (no number typed) *)
Local Ltac litof x H := let v := eval vm_compute in x in assert (H : x = v) by (vm_compute; reflexivity).
(* fs_size of a literal class as a number *)
Local Ltac fs_lit := lazymatch goal with |- context [fs_size ?k] =>
  let v := eval vm_compute in (fs_size k) in change (fs_size k) with v end.

(** the struct's place, from clientAX while the slot is held: in user space, each byte a runtime client byte, apart
    from the errno cell, the canary, every owned block and libc's cells (RtGetcwdAXJK's gcw_client at 128 bytes) *)
Lemma fst_client : forall Σ c s m O sp tp lo SB,
  glX Σ c s m O sp tp lo -> lo + 64 <= bv_unsigned sp -> clientAX (St := St) c s sp SB 128 ->
  rt_frames RT Σ = [(rcX_ff c, 5%nat)] ->
  SB + 128 <= 2 ^ 47
  /\ (forall i, 0 <= i < 128 -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (SB + i))
  /\ (SB + 128 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A
      \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A + 4 <= SB)
  /\ (SB + 128 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.SSP_GUARD
      \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.SSP_GUARD + 8 <= SB)
  /\ (forall q, In q O ->
        fst (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q)
          + snd (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) <= SB
        \/ SB + 128 <= fst (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q))
  /\ (forall x, in_ranges OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.LIB_FP x -> x < SB \/ SB + 128 <= x).
Proof.
  intros Σ c s m O sp tp lo SB GLX LO64 (CL & A0 & AU) FR1.
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  assert (SHTB : RTA_SEGTOP <= SHTOP) by (unfold SHTOP, shad, UTOP, SHB, RTA_SEGTOP; Z.div_mod_to_equations; lia).
  assert (FFSEG : RTA_SEGTOP <= rcX_ff c) by (destruct FFR as [(F1 & _)| F2]; ul2).
  litof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A ERV.
  litof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.SSP_GUARD SSV.
  (* an owned block is a live block *)
  assert (HLO : forall q, In q O -> In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) (rt_live RT Σ)).
  { intros q Hq. apply INCL. apply in_or_app. left. apply in_map. exact Hq. }
  destruct CL as [(H1 & H2)|[(p & k & Hin & H1 & H2)|[(H1 & H2)|(H1 & _)]]].
  - (* on the stack, above sp *)
    split; [ul2|].
    split; [intros i Hi; left; split; [lia| ul2]|].
    split; [ul2|]. split; [ul2|].
    split.
    + intros q Hq. pose proof (af_live_range RT AF Σ m _ _ ART0 (HLO q Hq)) as (_ & PN & _).
      unfold oblk in PN |- *. cbn [fst snd] in PN |- *. left. ul2.
    + intros x Hx. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCloseBXJK.LIB_FP_lo x Hx). left. ul2.
  - (* in a caller's live block *)
    assert (HLp : In (p, k) (rt_live RT Σ)) by (apply INCL; apply in_or_app; right; exact Hin).
    pose proof (af_live_range RT AF Σ m p k ART0 HLp) as (PP0 & PPN & PPR).
    split; [ul2|].
    split; [intros i Hi; right; right; left; exists p, k; split; [exact HLp| lia]|].
    split; [ul2|]. split; [ul2|].
    split.
    + intros q Hq.
      assert (NE : oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q <> (p, k)).
      { intros E. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtReadBXJK.nodup_app_disjR _ _ (p, k) ND).
        - rewrite <- E. apply in_map. exact Hq.
        - exact Hin. }
      destruct (in_split _ _ HLp) as (l1 & l2 & EL).
      assert (HL' : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) (l1 ++ l2)).
      { pose proof (HLO q Hq) as HL. rewrite EL in HL. apply in_app_or in HL. destruct HL as [H|[H|H]];
          [apply in_or_app; left; exact H| congruence| apply in_or_app; right; exact H]. }
      pose proof (af_live_disj RT AF Σ m p k _ _ l1 l2 ART0 EL HL') as DJ.
      unfold oblk in DJ |- *. cbn [fst snd] in DJ |- *. lia.
    + intros x Hx. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCloseBXJK.LIB_FP_lo x Hx). ul2.
  - (* in the held slot *)
    split; [ul2|].
    split; [intros i Hi; right; right; right; left; exists (rcX_ff c), 5%nat; rewrite FR1;
            split; [left; reflexivity| fs_lit; unfold RtM2FsB.rta_ff_size in *; lia]|].
    split; [ul2|]. split; [ul2|].
    split.
    + intros q Hq. pose proof (ART_live_ff_apart Σ m _ _ (rcX_ff c) ART0 (HLO q Hq) SLOT) as AP.
      unfold oblk in AP |- *. cbn [fst snd] in AP |- *. unfold rta_ff_cls, RtM2FsB.rta_ff_size in *. lia.
    + intros x Hx. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCloseBXJK.LIB_FP_lo x Hx). ul2.
  - exfalso. lia.
Qed.

Theorem rta_fstat_AXJK :
  @RtM2FileDefsJKB.rta_fstat_specJK step nexit silent MR RT St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr rcX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr env
    (frameAX (St := St)) (clientAX (St := St)) fstk glkF cost_fst (ffrAX (St := St))
    (ffheldAX (St := St) (rts RT) ARTr frr rt_flag5).
Proof.
  unfold RtM2FileDefsJKB.rta_fstat_specJK, GzCallJB.call_contractJ2.
  intros kcr rrm O fd SB COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  cbv beta in PRE. destruct PRE as (A0 & A1 & FD & SBA & BC & CLI & (FF & _ & HELD) & ACB).
  assert (SB0 : 0 <= SB) by exact (proj1 (proj2 CLI)).
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  assert (TPE : tp = Z_to_bv 64 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.TP_A) by (rewrite ETP; reflexivity).
  assert (ERRC : errno_cell tp = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A) by (rewrite TPE; reflexivity).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof FSTK as FST.
  pose proof (held_frames Σ c s m FF ART0 HELD) as FR1.
  assert (LO64 : lo + 64 <= bv_unsigned sp) by ul2.
  destruct (fst_client Σ c s m O sp tp lo SB GLX LO64 CLI FR1) as (STOP & ACL & SERR & SSSP & SOWN & SLIB).
  assert (COK : call_ok RT Σ m sp lo).
  { split; [exact STK0|]. split; [ul2|]. split; [ul2|]. split; [ul2| exact SPA]. }
  pose proof (af_got_lib RT AF Σ m ART0) as (_ & GOT).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtOpenBXJK.ssp_anyR m) as (g & SG).
  assert (SSPC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.ssp_cells m) by (exists g; split; [exact GOT| exact SG]).
  (* the program: pick the kernel's buffer (160 bytes below sp, in fstatat's frame), fstat at J, return its answer *)
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.e_fstat OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA fd)
    with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.s_fstat fd).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.s_fstat.
  apply (@JM_pick step nexit silent MR RT St _ 1 _ s _ Σ _ [bv_unsigned sp - 160]).
  cbv beta.
  assert (AOK : LinuxProcessSemantics.LinuxProcessSem.State.access_okb (Z_to_bv 64 (bv_unsigned sp - 160))
                  LinuxProcessSemantics.LinuxProcessSem.Sys.Uapi.STAT_SIZE = true).
  { change LinuxProcessSemantics.LinuxProcessSem.Sys.Uapi.STAT_SIZE with (bv_unsigned (Z_to_bv 64 128)).
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Nodes.access_okb_wr; unfold TASK_SIZE; ul2. }
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.fstat_kb_id _ AOK).
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.JM_bind step nexit silent MR RT St) as JB.
  unfold JM_bind_stmt in JB.
  eapply JB.
  { exact (FSTJ Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.mkFc fc FRM0) m s fd SB lo A0 A1 FD SB0 SBA ACL BC
             ltac:(rewrite ERRC; exact SERR) SSSP
             ltac:(rewrite ERRC; exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvErrnoA.errno_any m)) TPE SSPC ART0 MI0 COK). }
  intros r s' Σ' ms' POST. cbv beta in POST.
  destruct POST as (-> & -> & m' & x & res & MODE & j1 & j2 & ART' & MI' & WM & STK' & RET & MU & ERX & SBC & MB & RES & RA).
  apply (@JM_ret step nexit silent MR RT St _ _ s _ Σ ms').
  rewrite ERRC in MU, ERX.
  litof RTA_SEGTOP RSV. litof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A ERV. litof SEGTOP_A SGA.
  litof (shad 0) SH0. litof RT_STACK RTS. litof USTACK_TOP UST.
  litof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.SSP_GUARD SSV.
  assert (SHTB : RTA_SEGTOP <= SHTOP) by (unfold SHTOP, shad, UTOP, SHB, RTA_SEGTOP; Z.div_mod_to_equations; lia).
  assert (FFSEG : RTA_SEGTOP <= rcX_ff c) by (destruct FFR as [(F1 & _)| F2]; ul2).
  assert (OUTW : forall xw : word,
             (bv_unsigned xw < bv_unsigned sp - RT_STACK \/ bv_unsigned sp <= bv_unsigned xw) ->
             (bv_unsigned xw < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A
              \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A + 4 <= bv_unsigned xw) ->
             (bv_unsigned xw < SB \/ SB + 128 <= bv_unsigned xw) -> m' xw = m xw).
  { intros xw H1 H2 H3. apply MU. cbn [outside]. split; [lia| split; [lia| split; [lia| exact I]]]. }
  assert (OUTH : forall a, 0 <= a < 2 ^ 64 ->
             (RTA_SEGTOP <= a < bv_unsigned sp - RT_STACK \/ bv_unsigned sp <= a) -> (a < SB \/ SB + 128 <= a) ->
             m' (wa a) = m (wa a)).
  { intros a Ha H HB. apply OUTW; rewrite wa_unsigned by exact Ha; ul2. }
  (* the frame (outside the struct), the owned blocks and the env, off the munch *)
  assert (GEN : frameAX (St := St) c s s m m' sp [(SB, SB + 128)]
                /\ keeps psegs (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr O) m m'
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
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.zshR1_transfer m m' a Z0).
      pose proof (shad_lt_top a ltac:(lia)) as (S1 & S2). pose proof (shad_range a ltac:(lia)) as SR.
      apply OUTH; [exact SR| left; ul2| lia].
    - intros xw Hx.
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCloseBXJK.fp_in_A OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr O (bv_unsigned xw) Hx)
        as (q & Hq & Hr).
      assert (HL : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) (rt_live RT Σ)).
      { apply INCL. apply in_or_app. left. apply in_map. exact Hq. }
      pose proof (af_live_range RT AF Σ m _ _ ART0 HL) as (_ & PN & PR). pose proof (SOWN q Hq) as BQ.
      unfold oblk in PN, PR, BQ, Hr. cbn [fst snd] in PN, PR, BQ, Hr.
      split; [| exact (WM xw)].
      apply OUTW; ul2.
    - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.envAXS_w5a OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s m m' O O sp tp lo Σ Σ GLX
               ART' MI' STK' eq_refl eq_refl eq_refl INCL ND APO).
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCloseBXJK.LIB_FP_lo _ Ha) as R. pose proof (SLIB _ Ha) as RB.
      apply OUTW; ul2. }
  destruct GEN as (FRAME & KEEP & ENVS').
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
  unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem].
  split.
  - exists u0, u1, u2, (Z_to_bv 64 res), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F',
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.fcv fc'), m'.
    split; [reflexivity|]. split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.fc_ok fc')|].
    split; [exists Σ; exact ENVS'|]. split; [exact FRAME|]. split; [exact KEEP|].
    exists j1, j2, MODE. split; [exact SBC|]. split; [exact MB|].
    split; [destruct RES as [-> | ->]; [left| right]; reflexivity|].
    split.
    + intros Hr. destruct (proj1 RA Hr) as (-> & Hm). split; [reflexivity| exact Hm].
    + intros (E & Hm). apply (proj2 RA). split; [exact (fst_res0 res RES E)| exact Hm].
  - split; [split; [exact ENVS'| split; [pose proof (COSTC O fd SB); lia| exact RM1]]| exact CE1].
Qed.
End FstatAXJK.
