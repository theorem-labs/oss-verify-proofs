(** * ZL2W.RtGetcwdBXJK: the getcwd callee's K spec at the X environment.
    [rta_getcwd_BXJK]: RtM2FileDefsJKB.rta_getcwd_specJK at the X instance (e := the reference effects, env := envAX,
    frame := frameAX, client := clientAX, the budget-indexed link glk2, ffr / ffheld := ffrAX / ffheldAX, EA := the
    errno cell), from the J impl [getcwd_implJ] (DiagIoIfaceJGB) by JM_pick (the buffer B), JM_bind and JM_ret over
    the model's getcwd.
    - the buffer: a client range of 2 bytes while the slot is held (the memchr callee's held_frames and
      clientAX_class_held give its runtime class); [gcw_client] gives its place: above 0 and in user space, each
      byte a runtime client byte, apart from the errno cell, the canary, every owned block and libc's cells; its
      cells and its addressability are the pre's;
    - call_ok: the call's stack covers the runtime's stack budget ([FSTK]);
    - the post: getcwd_implJ's munch over the stack-budget bytes below sp, the errno cell and the buffer gives the
      frame (outside the buffer), the owned blocks and the env, as for the open callee; after NULL the errno cell is
      addressable (a client static).
    Named hypotheses: [GCWJ], [AF], [K5], [KSH], [ART_flag_place] and [ART_live_ff_apart] (the read callee's),
    [ART_fr_det] (the memchr callee's), [ERRNS], [FSTK], [COSTC]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame ITree Nodes RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA SysStep StoreFast Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad StrFun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2Defs RtM2FileDefs RtM2FileDefsB GzCallJB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLaws RtEnvBXLawsJK RtEnvBXLawsJK2 RtM2FileDefsJKB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvErrnoA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtW5AGlueBX RtDinitBXJK RtCloseBXJK RtOpenBXJK RtReadBXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require DiagIoIfaceJGB.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation psegs := RtImageB.rtb_psegs.

Lemma gcw_res0 : forall B res, 0 < B -> B + 2 <= 2 ^ 47 -> (res = 0 \/ res = B) -> Z_to_bv 64 res = Z_to_bv 64 0 ->
  res = 0.
Proof.
  intros B res HB HT [-> | ->] E; [reflexivity|].
  apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. lia.
Qed.

Section GetcwdBXJK.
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
Variable cost_gcw : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z) -> Z -> Z.

Hypothesis GCWJ : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoIfaceJGB.getcwd_implJ step nexit silent MR RT St.
Hypothesis AF : art_facts RT.
Hypothesis K5 : forall (Σ Σ' : rts RT) (m m' : mem),
  ART RT Σ m -> ART RT Σ' m' -> rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts RT) (m : mem), ART RT Σ m -> sha_consts m.

Hypothesis ART_flag_place : forall Σ m f, ART RT Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= rt_sp0 RT Σ - STACK_WIN_X
  /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (rt_live RT Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
Hypothesis ART_live_ff_apart : forall Σ m p n f, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  rt_slot5 Σ f -> p + n <= f \/ f + rta_ff_cls <= p.

Hypothesis ART_fr_det : forall (Σ Σ' : rts RT) (m : mem), ART RT Σ m -> ART RT Σ' m -> rt_frames RT Σ = rt_frames RT Σ'.

Hypothesis ERRNS : forall a, rt_cstatic a ->
  ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A <= a < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A + 4).

Hypothesis FSTK : RT_STACK <= fstk RFGetcwd.
Hypothesis COSTC : forall O B, 0 <= cost_gcw O B.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, STACK_WIN_X, USTACK_TOP, RT_STACK, kHighShadowEnd, UTOP, RTA_SEGTOP in *; lia.

Lemma held_frames : forall Σ c s m FF, ART RT Σ m ->
  ffheldAX (St := St) (rts RT) ARTr frr rt_flag5 c s m FF -> rt_frames RT Σ = [(rcX_ff c, 5%nat)].
Proof.
  intros Σ c s m FF AR (EF & Σ0 & AR0 & FR0 & _). subst FF.
  rewrite (ART_fr_det Σ Σ0 m AR AR0). exact FR0.
Qed.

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
    unfold RtM2FsB.rta_ff_size in *. lia.
  - split; [left; ul|]. intros N. lia.
Qed.

Local Ltac ul2 := unfold SEGTOP_A, STACK_WIN, STACK_WIN_X, USTACK_TOP, RT_STACK, kHighShadowEnd, UTOP, RTA_SEGTOP in *;
  lia.

Local Ltac litof x H := let v := eval vm_compute in x in assert (H : x = v) by (vm_compute; reflexivity).

Local Ltac fs_lit := lazymatch goal with |- context [fs_size ?k] =>
  let v := eval vm_compute in (fs_size k) in change (fs_size k) with v end.

Lemma gcw_client : forall Σ c s m O sp tp lo B,
  glX Σ c s m O sp tp lo -> lo + 64 <= bv_unsigned sp -> clientAX (St := St) c s sp B 2 ->
  rt_frames RT Σ = [(rcX_ff c, 5%nat)] ->
  0 < B /\ B + 2 <= 2 ^ 47
  /\ (forall i, 0 <= i < 2 -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (B + i))
  /\ (B + 2 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A
      \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A + 4 <= B)
  /\ (B + 2 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.SSP_GUARD
      \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.SSP_GUARD + 8 <= B)
  /\ (forall q, In q O ->
        fst (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q)
          + snd (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) <= B
        \/ B + 2 <= fst (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q))
  /\ (forall x, in_ranges OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.LIB_FP x -> x < B \/ B + 2 <= x).
Proof.
  intros Σ c s m O sp tp lo B GLX LO64 (CL & A0 & AU) FR1.
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  assert (SHTB : RTA_SEGTOP <= SHTOP) by (unfold SHTOP, shad, UTOP, SHB, RTA_SEGTOP; Z.div_mod_to_equations; lia).
  assert (FFSEG : RTA_SEGTOP <= rcX_ff c) by (destruct FFR as [(F1 & _)| F2]; ul2).
  litof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A ERV.
  litof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.SSP_GUARD SSV.

  assert (HLO : forall q, In q O -> In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) (rt_live RT Σ)).
  { intros q Hq. apply INCL. apply in_or_app. left. apply in_map. exact Hq. }
  destruct CL as [(H1 & H2)|[(p & k & Hin & H1 & H2)|[(H1 & H2)|(H1 & _)]]].
  -
    split; [ul2|]. split; [ul2|].
    split; [intros i Hi; left; split; [lia| ul2]|].
    split; [ul2|]. split; [ul2|].
    split.
    + intros q Hq. pose proof (af_live_range RT AF Σ m _ _ ART0 (HLO q Hq)) as (_ & PN & _).
      unfold oblk in PN |- *. cbn [fst snd] in PN |- *. left. ul2.
    + intros x Hx. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCloseBXJK.LIB_FP_lo x Hx). left. ul2.
  -
    assert (HLp : In (p, k) (rt_live RT Σ)) by (apply INCL; apply in_or_app; right; exact Hin).
    pose proof (af_live_range RT AF Σ m p k ART0 HLp) as (PP0 & PPN & PPR).
    split; [lia|]. split; [ul2|].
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
  -
    split; [ul2|]. split; [ul2|].
    split; [intros i Hi; right; right; right; left; exists (rcX_ff c), 5%nat; rewrite FR1;
            split; [left; reflexivity| fs_lit; unfold RtM2FsB.rta_ff_size in *; lia]|].
    split; [ul2|]. split; [ul2|].
    split.
    + intros q Hq. pose proof (ART_live_ff_apart Σ m _ _ (rcX_ff c) ART0 (HLO q Hq) SLOT) as AP.
      unfold oblk in AP |- *. cbn [fst snd] in AP |- *. unfold rta_ff_cls, RtM2FsB.rta_ff_size in *. lia.
    + intros x Hx. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCloseBXJK.LIB_FP_lo x Hx). ul2.
  - exfalso. lia.
Qed.

Theorem rta_getcwd_BXJK :
  @RtM2FileDefsJKB.rta_getcwd_specJK step nexit silent MR RT St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr rcX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr env
    (frameAX (St := St)) (clientAX (St := St)) fstk glkF cost_gcw (ffrAX (St := St))
    (ffheldAX (St := St) (rts RT) ARTr frr rt_flag5) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A.
Proof.
  unfold RtM2FileDefsJKB.rta_getcwd_specJK, GzCallJB.call_contractJ2.
  intros kcr rrm O B COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  cbv beta in PRE. destruct PRE as (A0 & A1 & BC & CLI & (FF & _ & HELD) & ACB).
  (* the buffer's address is nonnegative: the client range's own bound *)
  assert (B0 : 0 <= B) by (destruct CLI as (_ & H0 & _); exact H0).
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
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtOpenBXJK.ssp_anyR m) as (g & SG).
  assert (SSPC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.ssp_cells m) by (exists g; split; [exact GOT| exact SG]).

  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.e_getcwd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA)
    with OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.s_getcwd.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.s_getcwd.
  apply (@JM_pick step nexit silent MR RT St _ 1 _ s _ Σ _ [B]).
  cbv beta.
  pose proof (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.JM_bind step nexit silent MR RT St) as JB.
  unfold JM_bind_stmt in JB.
  eapply JB.
  { exact (GCWJ Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.mkFc fc FRM0) m s B lo A0 A1 BPOS BTOP CD BC
             ltac:(rewrite ERRC; exact BERR) BSSP
             ltac:(rewrite ERRC; exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvErrnoA.errno_any m)) TPE SSPC ART0 MI0 COK). }
  intros r s' Σ' ms' POST. cbv beta in POST.
  destruct POST as (-> & -> & m' & x & res & ART' & MI' & WM & STK' & RET & MU & ERX & BC' & RES & XR & RA).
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
             (bv_unsigned xw < B \/ B + 2 <= bv_unsigned xw) -> m' xw = m xw).
  { intros xw H1 H2 H3. apply MU. cbn [outside]. split; [lia| split; [lia| split; [lia| exact I]]]. }
  assert (OUTH : forall a, 0 <= a < 2 ^ 64 ->
             (RTA_SEGTOP <= a < bv_unsigned sp - RT_STACK \/ bv_unsigned sp <= a) -> (a < B \/ B + 2 <= a) ->
             m' (wa a) = m (wa a)).
  { intros a Ha H HB. apply OUTW; rewrite wa_unsigned by exact Ha; ul2. }

  assert (GEN : frameAX (St := St) c s s m m' sp [(B, B + 2)]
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
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDinitBXJK.fp_in_A OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr O (bv_unsigned xw) Hx)
        as (q & Hq & Hr).
      assert (HL : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) (rt_live RT Σ)).
      { apply INCL. apply in_or_app. left. apply in_map. exact Hq. }
      pose proof (af_live_range RT AF Σ m _ _ ART0 HL) as (_ & PN & PR). pose proof (BOWN q Hq) as BQ.
      unfold oblk in PN, PR, BQ, Hr. cbn [fst snd] in PN, PR, BQ, Hr.
      split; [| exact (WM xw)].
      apply OUTW; ul2.
    - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.envAXS_w5a OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s m m' O O sp tp lo Σ Σ GLX
               ART' MI' STK' eq_refl eq_refl eq_refl INCL ND APO).
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCloseBXJK.LIB_FP_lo _ Ha) as R. pose proof (BLIB _ Ha) as RB.
      apply OUTW; ul2. }
  destruct GEN as (FRAME & KEEP & ENVS').
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
  unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem].
  split.
  - exists u0, u1, u2, (Z_to_bv 64 res), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F',
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.fcv fc'), m'.
    split; [reflexivity|]. split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.fc_ok fc')|].
    split; [exists Σ; exact ENVS'|]. split; [exact FRAME|]. split; [exact KEEP|].
    exists x. split; [exact ERX|]. split; [exact BC'|].
    split; [intros E; apply XR; exact (gcw_res0 B res BPOS BTOP RES E)|].
    split.
    + intros Hr. destruct (proj1 RA Hr) as (-> & Hx). split; [reflexivity| exact Hx].
    + intros (E & Hx). apply (proj2 RA). split; [exact (gcw_res0 B res BPOS BTOP RES E)| exact Hx].
  - split; [split; [exact ENVS'| split; [pose proof (COSTC O B); lia| exact RM1]]| exact CE1].
Qed.
End GetcwdBXJK.
