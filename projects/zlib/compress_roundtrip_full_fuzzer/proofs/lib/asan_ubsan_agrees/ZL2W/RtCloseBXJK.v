(* B twin (       ,           ; RtM2FileBX stage 2):                   (       's             ) over                   , md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * ZL2W.RtCloseBXJK — the close callee's K spec at AX (mmap-port,           ;           FUZZJ (A2),        "close
    fits; proceed").  NEW.
    [rta_close_AXJK]: RtM2FileDefsJKB.rta_close_specJK at the AX instance (e := RtMSpecA.reffA, env := envAX, frame :=
    frameAX, the link RtEnvBXLawsJK2.glk2), from unit-d's J impl [close_implJ] (ZL2W/DiagIoIfaceJB; CLSJ_RTBA in
    ZL2W/DrvJRtba proves it at RTBA) by JM_bind and JM_ret over RtMSpec.s_close.
    - musl's close runs on the caller's ghost and returns it ([Σ' = Σ]); it writes at most the 128 bytes below sp and
      the errno cell (musl_after's munch), so env, frame and keeps are read off the munch at the same runtime state;
    - the errno cell: the pre gives it in any memory (W5D/DrvErrnoA.errno_any);
    - the post link is the pre link at the lower floor (the instance's cost is >= 0) at the same runtime state.
    Named hypotheses:
    - [CLSJ] (unit-d's J impl), [AF] (RT_iface's art_facts: the live blocks' place), [K5] [KSH] (RtW5AGlueAX's, for
      envAXS_w5a);
    - [ART_flag_place], RtEnvAXLawsJK2's hypothesis WORD FOR WORD at this instance: the slot's flag byte, which
      frameAX keeps, lies at or above RTA_SEGTOP and below the stack window (the K pre holds no frame, so KC's
      [rt_frames Σ = [(f, 5)]] is not available);
    - [ERRNS]: the instance's client statics exclude libc's errno cell.  THIS HOLDS ONLY at an instance whose
      [rt_cstatic] excludes that cell (mmap-port's        erratum, option (ii')); at the A5 tower's current choice
      [rt_cstatic := client_static] it is FALSE (the errno cell,          at B, is client_static).  Pending g-residue /
            's ruling between (ii') and putting the cell in X;
    - [FSTK]: the call's stack budget covers musl's 128 bytes; [COSTC]: the cost table is nonnegative. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2FileDefs RtM2FileDefsB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2FileDefsJKB GzCallJB RtEnvBXLawsJK2 RtW5AGlueBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require DiagIoIfaceJB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvErrnoA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Decode.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Module DIF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Module DLI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Module RTF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
Module DEA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvErrnoA.
Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Module FC0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Module DEC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Decode.
Module GLU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.
(** RtDinitAXJK's fp_in_A (M0J/IBrRT.fp_in at any address map), restated here: it is image-generic *)
Lemma fp_in_A : forall {ptr : Type} (addr : ptr -> Z) (l : list (ptr * Z)) a, ~ outside (fp_of addr l) a ->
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
Module DIJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoIfaceJB.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** the libc constant cells lie below musl's TLS block (LIB_FP's seven ranges end at          at B) *)
Lemma LIB_FP_lo : forall a, RI.in_ranges DLI.LIB_FP a -> 0x10000 < a < 0x5fc800.
Proof.
  intros a (l & h & Hin & Hr). unfold DLI.LIB_FP in Hin. cbn [In] in Hin.
  destruct Hin as [E|[E|[E|[E|[E|[E|[E|[]]]]]]]]; injection E as <- <-; lia.
Qed.

Section CloseAXJK.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RI.rt_sig.
Local Notation rts := (RI.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.
Variable fstk : rt_fcallee -> Z.
Variable cost_close : list (RMSp.gptr * Z) -> Z -> Z.

(** unit-d's J impl of close (DrvJRtba.CLSJ_RTBA at RTBA) *)
Hypothesis CLSJ : @DIJ.close_implJ step nexit silent MR RT PRG.PState.
(** RT_iface's runtime facts (the live blocks' place) *)
Hypothesis AF : RI.art_facts RT.
(** RtW5AGlueAX's two instance facts read by envAXS_w5a *)
Hypothesis K5 : forall (Σ Σ' : rts) (m m' : mem),
  RI.ART RT Σ m -> RI.ART RT Σ' m' -> RI.rt_frames RT Σ' = RI.rt_frames RT Σ -> RI.rt_sp0 RT Σ' = RI.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts) (m : mem), RI.ART RT Σ m -> sha_consts m.
(** RtEnvAXLawsJK2's ART_flag_place, word for word at this instance *)
Hypothesis ART_flag_place : forall Σ m f, RI.ART RT Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= RI.rt_sp0 RT Σ - STACK_WIN_X
  /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (RI.rt_live RT Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
(** the instance's client statics exclude libc's errno cell (see the header: an instance choice, pending) *)
Hypothesis ERRNS : forall a, rt_cstatic a -> ~ (DDF.ERRNO_A <= a < DDF.ERRNO_A + 4).
(** the stack budget covers musl's 128 bytes below sp; the cost table is nonnegative *)
Hypothesis FSTK : 128 <= fstk RFClose.
Hypothesis COSTC : forall O fd, 0 <= cost_close O fd.

Local Notation envX := (envAX (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvBXLawsJK2.glk2 (St := PRG.PState) RT RMSp.gaddr (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT)
                          (RI.rt_sp0 RT) (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).

Theorem rta_close_AXJK :
  RtM2FileDefsJKB.rta_close_specJK step nexit silent MR RT RMSA.reffA RMSp.gaddr envX (frameAX (St := PRG.PState)) fstk
    glk2X cost_close.
Proof.
  unfold RtM2FileDefsJKB.rta_close_specJK, GzCallJB.call_contractJ2.
  intros kcr rrm O fd COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  cbv beta in PRE. destruct PRE as (A0 & FD).
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  assert (TPE : tp = Z_to_bv 64 DDF.TP_A) by (rewrite ETP; reflexivity).
  assert (ERRC : RI.errno_cell tp = DDF.ERRNO_A) by (rewrite TPE; reflexivity).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP.
  assert (L128 : lo + 128 <= bv_unsigned sp) by lia.
  assert (EB : DDF.ERRNO_A + 4 <= RTA_SEGTOP) by (unfold DDF.ERRNO_A, DDF.TP_A, RTA_SEGTOP; lia).
  assert (SW : RI.STACK_WIN = STACK_WIN_X) by reflexivity.
  (* musl's close at the J level, then the model's [ret tt] *)
  change (RMP.e_close RMSA.reffA fd) with (RMSp.s_close fd). unfold RMSp.s_close.
  pose proof (@IJP.JM_bind step nexit silent MR RT PRG.PState) as JB. unfold JM_bind_stmt in JB.
  eapply JB.
  { exact (CLSJ Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
             (FC0.mkFc fc FRM0) m s fd lo A0 FD STK0 L128 ltac:(rewrite SW; lia)
             ltac:(rewrite ERRC; exact (DEA.errno_any m)) TPE ART0 MI0). }
  intros u s' Σ' ms' POST. cbv beta in POST. destruct POST as (-> & -> & v & m' & RET & AFT).
  apply (@JM_ret step nexit silent MR RT PRG.PState unit tt s _ Σ ms').
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
  destruct AFT as (ART' & MI' & WM & STK' & MU).
  rewrite ERRC in MU.
  (* the bytes musl keeps: everything off its 128 stack bytes and the errno cell *)
  assert (OUTW : forall x : word, (bv_unsigned x < bv_unsigned sp - 128 \/ bv_unsigned sp <= bv_unsigned x) ->
                   (bv_unsigned x < DDF.ERRNO_A \/ DDF.ERRNO_A + 4 <= bv_unsigned x) -> m' x = m x).
  { intros x H1 H2. apply MU. cbn [outside]. split; [lia| split; [lia| exact I]]. }
  assert (OUTH : forall a, 0 <= a < 2 ^ 64 -> (RTA_SEGTOP <= a < bv_unsigned sp - 128 \/ bv_unsigned sp <= a) ->
                   m' (wa a) = m (wa a)).
  { intros a Ha H. apply OUTW; rewrite wa_unsigned by exact Ha; lia. }
  assert (SH0 : shad 0 = 2147450880) by reflexivity.
  assert (RSV : RTA_SEGTOP = 0x5ff000) by reflexivity.
  assert (ERV : DDF.ERRNO_A = 0x5fd0ac) by reflexivity.
  assert (SHTB : RTA_SEGTOP <= SHTOP) by (unfold SHTOP, shad, UTOP, SHB, RTA_SEGTOP; Z.div_mod_to_equations; lia).
  assert (FFSEG : RTA_SEGTOP <= rcX_ff c) by (destruct FFR as [(F1 & _)| F2]; lia).
  (* the libc cells *)
  assert (LIB' : LLA.LIB_A m').
  { apply (LLA.LIB_A_loc m m' LIBm). intros a Ha. pose proof (LIB_FP_lo _ Ha) as R.
    apply OUTW; unfold DDF.ERRNO_A, DDF.TP_A, RTA_SEGTOP in *; lia. }
  (* env at the post: the same runtime state *)
  assert (ENVS' : envAXS (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                    (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m' O sp tp lo).
  { exact (GLU.envAXS_w5a RMSp.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s m m' O O sp tp lo Σ Σ GLX
             ART' MI' STK' eq_refl eq_refl eq_refl INCL ND APO LIB'). }
  (* frameAX with X = [] *)
  assert (FRAME : frameAX (St := PRG.PState) c s s m m' sp []).
  { split.
    - intros a Ha K _. split; [| exact (WM (wa a))].
      destruct K as [CB | [(x & CBx & Hx & ->) | [ST | CELL]]].
      + destruct CB as [Hs | [(p & n & Hin & Hp) | Sl]].
        * apply OUTH; [exact Ha| right; exact Hs].
        * rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hin) as (LP0 & LPN). cbn [fst snd] in LP0, LPN.
          assert (HL : In (p, n) (RI.rt_live RT Σ)) by (apply INCL; apply in_or_app; right; exact Hin).
          pose proof (RI.af_live_range RT AF Σ m p n ART0 HL) as (_ & _ & PR).
          apply OUTW; rewrite wa_unsigned by exact Ha; unfold RI.SEGTOP_A, DDF.ERRNO_A, DDF.TP_A, RTA_SEGTOP in *; lia.
        * apply OUTH; [exact Ha|]. left. unfold rta_ff_size in *. lia.
      + pose proof (shad_lt_top x Hx) as (S1 & S2). apply OUTH; [exact Ha|]. left. lia.
      + destruct ST as (p & n & Hin & Hp). rewrite Forall_forall in STAT. destruct (STAT _ Hin) as (P1 & P2 & HS).
        cbn [fst snd] in P1, P2, HS. pose proof (ERRNS a (HS a Hp)) as NE.
        apply OUTW; rewrite wa_unsigned by exact Ha; lia.
      + destruct CELL as (iv & Hiv & Hr). unfold ffcellsAX in Hiv. destruct Hiv as [<- | [<- | []]]; cbn [fst snd] in Hr.
        * apply OUTH; [exact Ha|]. left. unfold rta_ff_cls in FFCLS. lia.
        * pose proof (ART_flag_place Σ m (rcX_ff c) ART0 SLOT) as (FL1 & FL2 & _). rewrite <- EFL in FL1, FL2.
          apply OUTH; [exact Ha|]. left. lia.
    - intros a H0 Hlo Hsp Hut H8 _ Z0. apply (GLU.zshR1_transfer m m' a Z0).
      pose proof (shad_lt_top a ltac:(lia)) as (S1 & S2). pose proof (shad_range a ltac:(lia)) as SR.
      apply OUTH; [exact SR|]. left. lia. }
  (* the owned blocks *)
  assert (KEEP : keeps psegs (fp_of RMSp.gaddr O) m m').
  { intros xw Hx. destruct (fp_in_A RMSp.gaddr O (bv_unsigned xw) Hx) as (q & Hq & Hr).
    assert (HL : In (oblk RMSp.gaddr q) (RI.rt_live RT Σ)).
    { apply INCL. apply in_or_app. left. apply in_map. exact Hq. }
    pose proof (RI.af_live_range RT AF Σ m _ _ ART0 HL) as (_ & PN & PR). unfold oblk in PN, PR. cbn [fst snd] in PN, PR.
    split; [| exact (WM xw)].
    apply OUTW; rewrite SW in *; unfold RI.SEGTOP_A, DDF.ERRNO_A, DDF.TP_A, RTA_SEGTOP in *; lia. }
  unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem].
  split.
  - exists u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', (FC0.fcv fc'), m'.
    split; [reflexivity|].
    split; [exact (FC0.fc_ok fc')|].
    split; [exists Σ; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP| exact I].
  - split; [split; [exact ENVS'| split; [pose proof (COSTC O fd); lia| exact RM1]]| exact CE1].
Qed.
End CloseAXJK.
