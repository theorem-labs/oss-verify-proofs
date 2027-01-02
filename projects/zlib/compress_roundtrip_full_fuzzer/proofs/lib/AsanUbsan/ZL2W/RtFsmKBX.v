(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*           (          ): v6 frame of        's RtM2FsB          /          's RtM2FsJKFB          (1568 bytes, 196
   shadow bytes): WMISS / frame zone at 1560 / 196; the post's cells by fs5_cells_v6 (RT_B unchanged). *)
(* B twin (       ,           ;                    option (a)):                  over                , md5                                  *)
(** * ZL2W.RtFsmKBX — FUZZJ (A1): __asan_stack_malloc_5's K spec at AX, JM form, at RTBA (            ,           ;
                s3; r2:           s2, the fake-only statement).  NEW.
    [rta_fsm_AXJKF]: RtM2FsJKFB.rtb_fsm_specJKF (the K post's fake arm alone: FF = FF0 <> 0, held at the post), at the AX instance over
    (B twin,          A's decline-arm form rta_fsm_AXJK is not carried; the B plan chain is fake-only, catch 16)
    RT := RtbArA's RTBA (env := envAX with
    rt_slot5 := slot5_B, rt_flag5 := flag5_B, rt_allowB := allowBA, the instance's rt_cstatic; frame := frameAX;
    client := clientAX; ffr := ffrAX; ffresh := ffreshAX at rt_ff5 := ff5_B; ffrel := ffrelAX; ffcells := ffcellsAX;
    ffheld := ffheldAX; the link RtEnvBXLawsJK2.glk2).
    The source is W5AB/RT_B.B_fsm_run (no frame out -> the next slot ff5_B handed out, an evt).  The fresh slot of the
    pre is the runtime's next slot (RT_B.ART_fs_det_B: memory fixes frames and ff5).  The lift is ImplJAProofs'
    JM_evt, JM_ghost to the post's runtime state (GHeq: allow and ARTM read the A part, which is the same) and JM_ret;
    the result is the handed-out slot (the fake arm), with ffheldAX at the post state.
    - env at the post at B' (envAXS conjunct by conjunct, the one frame out is the config's slot);
    - frame (X = the slot's word at +24, the first 196 shadow bytes and the slot's two cells): every kept byte outside
      X misses the munch (RT_B.W5t_target: those, the slot's last word, the 256 shadow bytes, the 208 stack bytes and
      the class-5 metadata), as in RtFsfreeKBX;
    - the link: the A part is the same, so the credit, the live list and the ceiling are.
    Named hypotheses: JM_evt's (ARTM_ms, MR_mat), the stack budget (208 <= fsstk) and a nonnegative cost. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_state AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BB.RT_B AsanUbsan.W5BB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BB.RTB_frame AsanUbsan.W5BB.RTB_drv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbArA AsanUbsan.W5E.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtcGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2FsJKFB
  AsanUbsan.ZL2W.GzCallJB AsanUbsan.ZL2W.RtEnvBXLawsJK2 AsanUbsan.ZL2W.RtW5AGlueBX AsanUbsan.ZL2W.RtFsfreeKBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.L_libA AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* the body that zify_convert_to_euclidean_division_equations_flag has here comes from AsanUbsan/W5B/AS/AsanPlanSound.v
  *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.


(**           (v6 frame,        's RtM2FsB 70729d79): the handed-out class-5 slot's first 1568 bytes and its first
    196 shadow bytes as cells, from the busy slot's runtime words (RT_B.fs5_busy_rep: the whole 2048-byte slot and its
    256 shadow bytes are writable).  RT_B.fsm_postB states the old frame's cells (1408 / 176); the v6 harness frame
    is 1568 bytes with 196 shadow bytes, so the post's cells come from the runtime state at the post instead. *)
Lemma fs5_cells_v6 : forall (B : W5BB.RT_B.rtsB) (m : mem) (f : Z), W5BB.RT_B.ART_B B m -> W5BB.RT_B.frames_B B = [(f,
  5%nat)] ->
  (exists jf : list byte, rw_cells psegs m f [CB 1568 jf])
  /\ (exists jsh : list byte, rw_cells psegs m (shad f) [CB 196 jsh]).
Proof.
  intros B m f HB FR.
  destruct HB as (_ & _ & _ & _ & _ & _ & _ & BR).
  unfold W5BB.RT_B.frames_B in FR. unfold W5BB.RT_B.fs5_busy_rep in BR.
  set (bl := W5BB.RT_B.busy_from _ 0) in *. clearbody bl.
  destruct bl as [|p [|q r]]; cbn [map] in FR; try discriminate FR.
  pose proof (Forall_inv BR) as (W1 & W2 & _).
  assert (WF : wr_at psegs m f 2048 /\ wr_at psegs m (shad f) 256).
  { injection FR; intros; subst f. split; [exact W1| exact W2]. }
  clear W1 W2. destruct WF as (W1 & W2).
  split.
  - assert (W3 : wr_at psegs m f 1568).
    { destruct W1 as (Wa & Wn & Wi). split; [lia|]. split; [lia|]. intros i Hi. exact (Wi i ltac:(lia)). }
    pose proof (AsanUbsan.W5B.A.RT_facts.wr_at_stk m _ _ W3 ltac:(lia)) as St.
    destruct (stk_bytes psegs m _ _ St ltac:(lia)) as (bs & Hl & Hbs).
    exists bs. split; [split|].
    + cbn [cells_wf cell_wf]. split; [| exact I]. rewrite Hl.
      replace (f + 1568 - f) with 1568 by lia. reflexivity.
    + cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
    + cbn [cells_size csize]. exact W3.
  - assert (W3 : wr_at psegs m (shad f) 196).
    { destruct W2 as (Wa & Wn & Wi). split; [lia|]. split; [lia|]. intros i Hi. exact (Wi i ltac:(lia)). }
    pose proof (AsanUbsan.W5B.A.RT_facts.wr_at_stk m _ _ W3 ltac:(lia)) as St.
    destruct (stk_bytes psegs m _ _ St ltac:(lia)) as (bs & Hl & Hbs).
    exists bs. split; [split|].
    + cbn [cells_wf cell_wf]. split; [| exact I]. rewrite Hl.
      replace (shad f + 196 - shad f) with 196 by lia. reflexivity.
    + cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
    + cbn [cells_size csize]. exact W3.
Qed.
Section FsmKAX.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : AsanUbsan.W5B.A.RT_state.layoutA}.
Local Notation RT := (@W5E.RtbArA.RTBA CE__ AR__ LAY).
Local Notation rts := (AsanUbsan.W5B.A.RT_iface.rts RT).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable fsstk : Z.
Variable cost_fm : rcX -> list (Core.ZL2.RtMSpec.gptr * Z) -> Z -> Z -> Z -> mem -> Z.
Hypothesis ARTM_ms : forall Σ, mat_stable (AsanUbsan.W5B.A.RT_iface.ARTM RT Σ).
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis FSTK : 208 <= fsstk.
Hypothesis COSTM : forall c O A n FF0 m0, 0 <= cost_fm c O A n FF0 m0.

Local Notation envX := (envAX (St := ubsan_halts.Spec.Prog.PState) Core.ZL2.RtMSpec.gaddr rts
  (AsanUbsan.W5B.A.RT_iface.ART RT) (AsanUbsan.W5B.A.RT_iface.rt_live RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT)
  (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT)
                        (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) W5BB.RT_B.slot5_B rt_cstatic W5BB.RTB_flag.flag5_B
                          W5E.RtbaSlotsA.allowBA).
Local Notation glXP := (envAXS (St := ubsan_halts.Spec.Prog.PState) Core.ZL2.RtMSpec.gaddr rts
  (AsanUbsan.W5B.A.RT_iface.ART RT) (AsanUbsan.W5B.A.RT_iface.rt_live RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT)
  (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT)
                        (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) W5BB.RT_B.slot5_B rt_cstatic W5BB.RTB_flag.flag5_B
                          W5E.RtbaSlotsA.allowBA).
Local Notation glk2X := (RtEnvBXLawsJK2.glk2 (St := ubsan_halts.Spec.Prog.PState) RT Core.ZL2.RtMSpec.gaddr
  (AsanUbsan.W5B.A.RT_iface.ART RT) (AsanUbsan.W5B.A.RT_iface.rt_live RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT)
                          (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT) (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) W5BB.RT_B.slot5_B
                            rt_cstatic W5BB.RTB_flag.flag5_B W5E.RtbaSlotsA.allowBA).
Local Notation ffheldX := (ffheldAX (St := ubsan_halts.Spec.Prog.PState) rts (AsanUbsan.W5B.A.RT_iface.ART RT)
  (AsanUbsan.W5B.A.RT_iface.rt_frames RT) W5BB.RTB_flag.flag5_B).
Local Notation ffrelX := (ffrelAX (St := ubsan_halts.Spec.Prog.PState) rts (AsanUbsan.W5B.A.RT_iface.ART RT)
  (AsanUbsan.W5B.A.RT_iface.rt_frames RT)).
Local Notation ffreshX := (ffreshAX (St := ubsan_halts.Spec.Prog.PState) rts (AsanUbsan.W5B.A.RT_iface.ART RT)
  (AsanUbsan.W5B.A.RT_iface.rt_frames RT) W5BB.RT_B.ff5_B).

(** the fake-only form (          s2, catch 16): the K post's fake arm alone, FF = FF0 <> 0 *)
Theorem rta_fsm_AXJKF :
  @RtM2FsJKFB.rtb_fsm_specJKF step nexit silent MR RT ubsan_halts.Spec.Prog.PState Core.ZL2.RtMSpec.gptr rcX envX
    (frameAX (St := ubsan_halts.Spec.Prog.PState))
    (clientAX (St := ubsan_halts.Spec.Prog.PState)) (ffrAX (St := ubsan_halts.Spec.Prog.PState)) fsstk ffreshX ffcellsAX
      ffheldX glk2X cost_fm.
Proof using CE__ AR__ LAY step nexit silent MR rt_cstatic fsstk cost_fm ARTM_ms MR_mat FSTK COSTM.
  unfold RtM2FsJKFB.rtb_fsm_specJKF, GzCallJB.call_contractJ2.
  intros kcr rrm c0 O A n FF0 m0 COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros HE HG PRE LOS SPA FRM0.
  destruct PRE as (<- & EA0 & CLI & <- & HFR & SEPA & SEPS).
  pose proof HG as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  destruct HFR as (EFF & Σ0 & AR0 & FR0 & F50). subst FF0.
  set (FF := rcX_ff c) in *.
  subst tp.
  pose proof ART0 as (HB & HL & HD).
  pose proof AR0 as (HB0 & _ & _).
  (* no frame is out, and the next slot is the config's *)
  destruct (W5BB.RT_B.ART_fs_det_B Σ Σ0 m HB HB0) as (EFR0 & EF50).
  assert (FR1 : W5BB.RT_B.frames_B Σ = []) by (rewrite EFR0; exact FR0).
  assert (EF5 : W5BB.RT_B.ff5_B Σ = FF) by (rewrite EF50; exact F50).
  pose proof (W5BB.RTB_frame.geoB Σ m HB) as (GEO1 & GEO2 & GEO3 & GEO4 & GEO5 & GEO6).
  assert (FF8 : FF mod 8 = 0).
  { destruct SLOT as (q & Hq & EQ). rewrite EQ, W5BB.RTB_frame.fa5. unfold W5BB.RT_B.FSB_B in *. Z.div_mod_to_equations.
    lia. }
  assert (SP0W : AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X <= lo) by exact SP0LO.
  assert (LOB : lo <= bv_unsigned sp - 208) by lia.
  assert (SPH : bv_unsigned sp <= 2 ^ 47) by (unfold UTOP in BU; lia).
  (* the source *)
  pose proof (W5BB.RT_B.B_fsm_run ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6
                F fc m Σ lo HB MI0 FR1 ltac:(unfold STACK_WIN_X, AsanUbsan.W5B.A.RT_iface.STACK_WIN in *; exact SP0W)
                  LOB SPH STK0) as EV.
  unfold rta_fsm_pc.
  apply (@W5E.ImplJAProofs.JM_evt step nexit silent MR RT ubsan_halts.Spec.Prog.PState ARTM_ms MR_mat unit
    (ubsan_halts.Spec.Monad.mret tt) s _ _ Σ _ EV).
  intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & B' & EMS & MU & WM & MI' & HB'
              & FR' & ELV & ESP & ECE & SL5 & F32 & (jf & RWF) & (jsh & RWS) & SH0s & EFST).
  rewrite EF5 in EMS, FR', F32, RWF, RWS, SH0s.
  unfold W5BB.RT_B.W5t_target in MU. rewrite EF5 in MU.
  pose proof (W5BB.RT_B.meta_place_B Σ m HB) as MP. rewrite Forall_forall in MP.
  set (W := [(FF + 24, FF + 32); (FF + 2040, FF + 2048); (shad FF, shad FF + 2048 / 8);
             (bv_unsigned sp - 208, bv_unsigned sp)] ++ W5BB.RT_B.meta_B Σ) in *.
  pose proof (W5BB.RTB_frame.shad_add8 FF 256) as SH256. change (FF + 8 * 256) with (FF + 2048) in SH256.
  pose proof (RtFsfreeKBX.shad_le_of (FF + 2048) lo ltac:(unfold rta_ff_cls in FFCLS; lia)) as SHLO.
  assert (FF0p : 0 <= FF) by (destruct FFR as [(F1 & _)|F1]; [unfold RTA_SEGTOP in F1; lia| change SHTOP with 17594333495296 in F1; lia]).
  assert (SH0 : shad 0 <= shad FF) by (apply RtFsfreeKBX.shad_le_of; lia).
  assert (SHB0 : shad 0 = 2147450880) by reflexivity.
  assert (SHT' : shad UTOP <= lo) by exact SHT.
  assert (SHU : shad (FF + 2048) <= shad UTOP) by (apply RtFsfreeKBX.shad_le_of; unfold rta_ff_cls in FFCLS; unfold UTOP
    in *; lia).
  assert (SXU : forall x, 0 <= x < UTOP -> shad 0 <= shad x < shad UTOP).
  { intros x Hx. split; [apply RtFsfreeKBX.shad_le_of; lia|].
    unfold shad. assert (x / 8 < UTOP / 8) by (apply Z.div_lt_upper_bound; unfold UTOP in *; lia). lia. }
  assert (SP0W' : W5BB.RT_B.sp0_B Σ - 0x800000 <= lo) by (change (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ) with
    (W5BB.RT_B.sp0_B Σ) in SP0W;
                                                   unfold STACK_WIN_X in SP0W; lia).
  (* the slot lies apart from the shadow and above the image *)
  assert (FFP : (RTA_SEGTOP <= FF /\ FF + 2048 <= shad 0) \/ shad UTOP <= FF) by (unfold rta_ff_cls, SHTOP in FFR; exact FFR).
  (* the image misses the write set *)
  assert (WIMG : forall a, 0x10000 <= a < RTA_SEGTOP -> outside W a).
  { intros a Ha. apply RtFsfreeKBX.outside_all. intros l h Hin. unfold W in Hin. apply in_app_or in Hin. destruct Hin as
    [Hin|Hin].
    - cbn [In] in Hin. destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-; change (2048 / 8) with 256;
        unfold RTA_SEGTOP in *; lia.
    - pose proof (MP _ Hin) as (M1 & M2 & M3 & M4 & M5). cbn [fst snd] in M2. unfold RTA_SEGTOP in Ha. lia. }
  (* every zone a kept byte (outside X) can be in misses the write set *)
  assert (WMISS : forall a,
     ~ (FF + 24 <= a < FF + 32) -> ~ (shad FF <= a < shad FF + 196) ->
     (bv_unsigned sp <= a
      \/ (exists p n, In (p, n) (rcX_live c) /\ p <= a < p + n)
      \/ (FF <= a < FF + 1560)
      \/ (exists x, (lo <= x \/ (exists p n, In (p, n) (rcX_live c) /\ p <= x < p + n) \/ (FF <= x < FF + 1560))
                    /\ 0 <= x < UTOP /\ a = shad x)) ->
     outside W a).
  { intros a NW NX ZONE. apply RtFsfreeKBX.outside_all. intros l h Hin. unfold W in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    - cbn [In] in Hin. destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-; change (2048 / 8) with 256.
      + (* the slot's word at +24: X's *)
        destruct ZONE as [Z1|[(p & nq & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
        * unfold rta_ff_cls in FFCLS. lia.
        * assert (Hl : In (p, nq) (W5BB.RT_B.live_B Σ)) by (apply INCL; apply in_or_app; right; exact Hp).
          destruct (W5BB.RT_B.live_ff_apart_B Σ m p nq FF HB Hl SLOT); lia.
        * lia.
        * pose proof (SXU x Hx) as (L1 & L2). destruct FFP as [(F1 & F2)|F2]; lia.
      + (* the slot's last word *)
        destruct ZONE as [Z1|[(p & nq & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
        * unfold rta_ff_cls in FFCLS. lia.
        * assert (Hl : In (p, nq) (W5BB.RT_B.live_B Σ)) by (apply INCL; apply in_or_app; right; exact Hp).
          destruct (W5BB.RT_B.live_ff_apart_B Σ m p nq FF HB Hl SLOT); lia.
        * lia.
        * pose proof (SXU x Hx) as (L1 & L2). destruct FFP as [(F1 & F2)|F2]; lia.
      + (* the frame's shadow; the first 196 bytes are X's *)
        destruct ZONE as [Z1|[(p & nq & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
        * lia.
        * rewrite Forall_forall in APL. pose proof (APL _ Hp) as AP. unfold apart_shA, chunkA in AP. cbn [fst snd] in AP.
          unfold SHTOP in AP. lia.
        * destruct FFP as [(F1 & F2)|F2]; lia.
        * destruct Zx as [Zx|[(p & nq & Hp & Zx)|Zx]].
          -- pose proof (RtFsfreeKBX.shad_le_of lo x Zx) as L1. lia.
          -- assert (Hl : In (p, nq) (W5BB.RT_B.live_B Σ)) by (apply INCL; apply in_or_app; right; exact Hp).
             destruct (W5BB.RT_B.live_ff_apart_B Σ m p nq FF HB Hl SLOT) as [A1|A1].
             ++ pose proof (RtFsfreeKBX.shad_lt_al x FF FF8 ltac:(lia)) as L1. lia.
             ++ pose proof (RtFsfreeKBX.shad_le_of (FF + 2048) x ltac:(lia)) as L1. lia.
          -- exfalso. apply NX. exact (RtFsfreeKBX.shad_slot x FF FF8 Zx).
      + (* the 208 bytes below sp *)
        destruct ZONE as [Z1|[(p & nq & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
        * lia.
        * rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hp) as (_ & LL). cbn [fst snd] in LL. lia.
        * unfold rta_ff_size in FFLO. lia.
        * pose proof (SXU x Hx) as (L1 & L2). lia.
    - (* the class-5 metadata *)
      pose proof (MP _ Hin) as (M1 & M2 & M3 & M4 & M5). cbn [fst snd] in M1, M2, M3, M4, M5.
      destruct ZONE as [Z1|[(p & nq & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
      + lia.
      + assert (Hl : In (p, nq) (W5BB.RT_B.live_B Σ)) by (apply INCL; apply in_or_app; right; exact Hp).
        destruct (M4 p nq Hl); lia.
      + destruct (M5 FF SLOT); lia.
      + pose proof (SXU x Hx) as (L1 & L2). lia. }
  (* the runtime state at the post *)
  assert (HL' : W5E.RtbArA.lay_link B') by (unfold W5E.RtbArA.lay_link in *; rewrite EFST; exact HL).
  assert (HA' : AsanUbsan.W5B.A.RT_rep.ART_A (fst B') m') by (destruct HB' as (HA' & _); exact HA').
  assert (HD' : AsanUbsan.W5B.A.D_defs.drv_consts m').
  { apply (W5BB.RTB_drv.drv_consts_keep (fst B') m m' HD); [| exact HA'].
    intros a Ha. apply MU. apply WIMG. unfold RTA_SEGTOP. lia. }
  assert (ART' : AsanUbsan.W5B.A.RT_iface.ART RT B' m') by exact (W5E.RtbArA.rtba_of_rtb B' m' HB' HL' HD').
  assert (ESP' : AsanUbsan.W5B.A.RT_iface.rt_sp0 RT B' = AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ) by exact ESP.
  assert (ELV' : AsanUbsan.W5B.A.RT_iface.rt_live RT B' = AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) by exact ELV.
  assert (EVS' : AsanUbsan.W5B.A.RT_iface.rt_vsh RT B' = AsanUbsan.W5B.A.RT_iface.rt_vsh RT Σ) by (unfold
    W5E.RtbArA.RTBA; cbn [AsanUbsan.W5B.A.RT_iface.rt_vsh]; rewrite EFST; reflexivity).
  assert (ECR' : AsanUbsan.W5B.A.RT_iface.rt_credit RT B' = AsanUbsan.W5B.A.RT_iface.rt_credit RT Σ) by (unfold
    W5E.RtbArA.RTBA; cbn [AsanUbsan.W5B.A.RT_iface.rt_credit]; rewrite EFST; reflexivity).
  assert (EAL' : AsanUbsan.W5B.A.RT_iface.rt_allow RT B' = AsanUbsan.W5B.A.RT_iface.rt_allow RT Σ) by (unfold
    W5E.RtbArA.RTBA; cbn [AsanUbsan.W5B.A.RT_iface.rt_allow]; rewrite EFST; reflexivity).
  assert (EAM' : forall mo, AsanUbsan.W5B.A.RT_iface.ARTM RT B' mo = AsanUbsan.W5B.A.RT_iface.ARTM RT Σ mo)
    by (intros mo; unfold W5E.RtbArA.RTBA; cbn [AsanUbsan.W5B.A.RT_iface.ARTM]; rewrite EFST; reflexivity).
  assert (ECE' : AsanUbsan.W5B.A.RT_iface.rt_ceil RT B' = AsanUbsan.W5B.A.RT_iface.rt_ceil RT Σ) by (unfold
    AsanUbsan.W5B.A.RT_iface.rt_ceil; rewrite EVS'; reflexivity).
  assert (EFL' : W5BB.RTB_flag.flag5_B B' FF = W5BB.RTB_flag.flag5_B Σ FF) by (unfold W5BB.RTB_flag.flag5_B,
    W5BB.RT_B.FSB_B; rewrite EFST; reflexivity).
  assert (STK' : stk psegs m' lo (bv_unsigned sp)) by exact (stk_wmonoA0 m m' lo (bv_unsigned sp) STK0 WM).
  assert (LIB' : W5B.A.L_libA.LIB_A m').
  { apply (W5B.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha. apply MU. apply WIMG.
    pose proof (LIB_FP_mid _ Ha) as R. lia. }
  (* env at the post, at B' (the config's slot is the one frame out) *)
  assert (ENVS' : glXP B' c s m' O sp (Z_to_bv 64 TP_AX) lo).
  { unfold envAXS. rewrite ECE', ESP', ELV'.
    split; [exact ART'|]. split; [exact MI'|]. split; [exact STK'|]. split; [exact LOSP|]. split; [exact SEGLO|].
    split; [exact SP0LO|]. split; [exact LOCE|]. split; [exact CEU|]. split; [exact BU|]. split; [exact INCL|].
    split; [change (AsanUbsan.W5B.A.RT_iface.rt_frames RT B') with (W5BB.RT_B.frames_B B'); rewrite FR'; intros x Hx;
      exact Hx|].
    split; [exact (W5E.RtcGlueA.KSH_RTBA B' m' ART')|]. split; [exact SHD|]. split; [exact SHT|]. split; [exact LO8|].
    split; [exact APO|]. split; [exact APL|]. split; [exact LIVLO|]. split; [exact FFR|]. split; [exact FFLO|].
    split; [exact FFSH|]. split; [exact (SL5 _ SLOT)|]. split; [exact SPB|]. split; [exact ND|]. split; [exact ELO|].
    split; [exact FFCLS|]. split; [exact STAT|]. split; [reflexivity|]. split; [rewrite EFL'; exact EFL|].
    split; [exact (W5E.RtbaSlotsA.ART_allowB_RTBA B' m' ART')|]. split; [exact LIB'| exact SPB0]. }
  (* frame: every kept byte outside X is outside the write set *)
  assert (FRAME : frameAX (St := ubsan_halts.Spec.Prog.PState) c s s m m' sp
                    ([(FF + 24, FF + 32); (shad FF, shad FF + rta_ff_sh)] ++ ffcellsAX c FF)).
  { split.
    - intros a Ha K Ho.
      assert (NW : ~ (FF + 24 <= a < FF + 32)).
      { exact (RtFsfreeKBX.outside_in_F ([(FF + 24, FF + 32); (shad FF, shad FF + rta_ff_sh)] ++ ffcellsAX c FF) (FF +
        24) (FF + 32) a
                 ltac:(left; reflexivity) Ho). }
      assert (NX : ~ (shad FF <= a < shad FF + 196)).
      { pose proof (RtFsfreeKBX.outside_in_F ([(FF + 24, FF + 32); (shad FF, shad FF + rta_ff_sh)] ++ ffcellsAX c FF)
                      (shad FF) (shad FF + rta_ff_sh) a ltac:(right; left; reflexivity) Ho) as H.
        unfold rta_ff_sh in H. exact H. }
      assert (EQ : m' (wa a) = m (wa a)).
      { apply MU. rewrite wa_unsigned by exact Ha.
        destruct K as [CB|[(x & CBx & Hx & ->)|[ST|CELL]]].
        - apply WMISS; [exact NW| exact NX|]. destruct CB as [Hs|[(p & nq & Hin & Hp)|Sl]].
          + left. exact Hs.
          + right; left. exists p, nq. split; [exact Hin| exact Hp].
          + right; right; left. unfold rta_ff_size in Sl. lia.
        - apply WMISS; [| exact NX|].
          + pose proof (SXU x Hx) as (L1 & L2). destruct FFP as [(F1 & F2)|F2]; lia.
          + right; right; right. exists x. split; [| split; [exact Hx| reflexivity]].
            destruct CBx as [Hs|[(p & nq & Hin & Hp)|Sl]].
            * left. lia.
            * right; left. exists p, nq. split; [exact Hin| exact Hp].
            * right; right. unfold rta_ff_size in Sl. lia.
        - destruct ST as (p & nq & Hin & Hp). rewrite Forall_forall in STAT. destruct (STAT _ Hin) as (S1 & S2 & _).
          cbn [fst snd] in S1, S2. apply WIMG. lia.
        - exfalso. destruct CELL as ([l h] & Hiv & Hr). cbn [fst snd] in Hr.
          apply (RtFsfreeKBX.outside_in_F ([(FF + 24, FF + 32); (shad FF, shad FF + rta_ff_sh)] ++ ffcellsAX c FF) l h
            a);
            [apply in_or_app; right; exact Hiv| exact Ho| exact Hr]. }
      split; [exact EQ|]. intros Wv. unfold wview in *. rewrite EQ. exact Wv.
    - intros a H0 HLo Hsp Hut H8 Ho Z0. apply (RtW5AGlueBX.zshR1_transfer m m' a Z0). apply MU.
      assert (Ha : 0 <= a < UTOP) by (unfold UTOP in *; lia).
      pose proof (SXU a Ha) as (L1 & L2).
      rewrite wa_unsigned by (unfold shad, SHB, UTOP in *; Z.div_mod_to_equations; lia).
      apply WMISS.
      + destruct FFP as [(F1 & F2)|F2]; lia.
      + rewrite <- ELO in HLo. pose proof (RtFsfreeKBX.shad_le_of lo a HLo) as L3. lia.
      + right; right; right. exists a. split; [left; rewrite <- ELO in HLo; exact HLo| split; [exact Ha| reflexivity]]. }
  (* the post at the new ghost *)
  apply (W5E.ImplJAProofs.JM_ghost step nexit silent MR RT (ubsan_halts.Spec.Monad.mret tt) s _ Σ B' ms').
  { intros c1 Hc1. apply (W5E.ImplJAProofs.GH_move RT Σ B' ms' c1); [exact EAL'| intros mo Hmo; rewrite EAM'; exact Hmo|
    exact Hc1]. }
  apply (@JM_ret step nexit silent MR RT ubsan_halts.Spec.Prog.PState unit tt s _ B' ms').
  subst ms'. unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem]. cbv beta.
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact FRM0|].
    split; [exists B'; exact ENVS'|].
    split; [exact FRAME|].
    split; [intros x Hx; exfalso; apply Hx; exact I|].
    exists FF. split; [reflexivity|].
    assert (FFpos : 0 < FF) by (destruct FFP as [(F1 & F2)|F2]; unfold RTA_SEGTOP in *; lia).
    assert (FFU : FF + 1568 <= UTOP) by (unfold rta_ff_size in FFLO; unfold UTOP in *; lia).
    split; [unfold UTOP in FFU; lia|].
    split; [exact FFpos|]. split; [unfold UTOP in FFU; lia|]. split; [exact F32|].
    split; [split; [reflexivity| split; [lia| unfold rta_ff_size; exact FFU]]|].
    destruct (fs5_cells_v6 B' m' FF HB' FR') as (CF6 & CS6).
    split; [exact CF6|]. split; [exact CS6|]. split; [reflexivity|].
    split; [exact SEPA|]. split; [exact SEPS|].
    split; [right; unfold rta_img_hi; destruct FFP as [(F1 & F2)|F2]; unfold RTA_SEGTOP in *; lia|].
    split; [unfold rta_ff_size; destruct FFP as [(F1 & F2)|F2]; [left; lia| right; exact F2]|].
    split; [reflexivity|]. exists B'. split; [exact ART'|]. split; [exact FR'|]. rewrite EFL'. symmetry. exact EFL.
  - split; [split; [exact ENVS'| split]|].
    + rewrite ECR'. pose proof (COSTM c O A n FF m). lia.
    + rewrite ELV'. exact RM1.
    + rewrite ECE'. exact CE1.
Qed.
End FsmKAX.
