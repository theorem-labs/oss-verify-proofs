(*           (          ): v6 frame of        's RtM2FsB          (1568 bytes, 196 shadow bytes): shad_slot, WMISS and
   the frame zone at 1560 / 196 (were the old frame's 1400 / 176). *)
(* B twin (       ,           ;                    option (a)):                  over                   , md5                                  *)
(** * ZL2W.RtFsfreeKBX — FUZZJ (A1): __asan_stack_free's K spec at AX, EVT form, at RTBA (            ,           ;
                s3).  NEW.
    [rta_fsfree_AXJKe]: RtM2FsEJKB.rta_fsfree_specJKe at the AX instance over RT := RtbArA's RTBA (env := envAX with
    rt_slot5 := slot5_B, rt_flag5 := flag5_B, rt_allowB := allowBA, the instance's rt_cstatic; frame := frameAX;
    ffr := ffrAX; ffrel := ffrelAX; ffcells := ffcellsAX; ffheld := ffheldAX; the link RtEnvBXLawsJK2.glk2).
    The source is W5AB/RT_B.B_fsfree_run (the release of the one busy class-5 frame, an evt): its post gives a new
    runtime state B' (no frame out, the same live list / sp0 / A part) and a munch over the frame's 256 shadow bytes,
    the 208 bytes below sp and the class-5 metadata (meta_B: the 512 flags and the hint word).
    - the runtime state at the post: ART_BA by ART_B from the post, lay_link (the A part is the same), drv_consts (its
      windows lie in the image, the munch misses them: RTB_drv.drv_consts_keep);
    - env at the post at B' (envAXS conjunct by conjunct: the A part is the same, so sp0 / ceiling / flag / allowance;
      slot5 from the post; no frame is out); the post link at B' with GHeq (allow and ARTM read the A part);
    - frame (X = the frame's first 196 shadow bytes and the slot's two cells): every kept byte outside X misses the
      munch: the shadow tail [shad FF + 196, shad FF + 256) shadows the class-5 frame's tail, which is no kept byte;
      the 208 bytes are below sp, above lo; the metadata is apart from the live blocks, the slots, the shadow, the
      stack and the image (RT_B.meta_place_B);
    - the result: ffrelAX at B'.
    Named hypotheses: the stack budget (208 <= fsstk) and a nonnegative cost. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_drv.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2FsEJKB GzCallJB RtEnvBXLawsJK2 RtW5AGlueBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Module RST := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Module RRP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Module RFD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Module RB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Module RBF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Module RBFr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_frame.
Module RBD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_drv.
Module RBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Module RBS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Module RCG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module GLU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** ** small facts *)
Lemma outside_all : forall (W : list (Z * Z)) x, (forall lo hi, In (lo, hi) W -> ~ (lo <= x < hi)) -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x H; cbn [outside]; [exact I|].
  split; [apply H; left; reflexivity| apply IH; intros lo hi Hin; apply H; right; exact Hin].
Qed.

Lemma outside_in_F : forall (W : list (Z * Z)) lo hi x, In (lo, hi) W -> outside W x -> ~ (lo <= x < hi).
Proof.
  intros W lo hi x. induction W as [|[l h] W IH]; cbn [In outside]; [tauto|].
  intros [E|Hin] (H1 & H2); [injection E as <- <-; exact H1| exact (IH Hin H2)].
Qed.

Lemma shad_le_of : forall x y, x <= y -> shad x <= shad y.
Proof. intros x y H. unfold shad. pose proof (Z.div_le_mono x y 8 ltac:(lia) H). lia. Qed.

Lemma shad_lt_al : forall x f, f mod 8 = 0 -> x < f -> shad x < shad f.
Proof. intros x f Hf H. unfold shad. Z.div_mod_to_equations. lia. Qed.

Lemma shad_slot : forall x f, f mod 8 = 0 -> f <= x < f + 1560 -> shad f <= shad x < shad f + 196.
Proof. intros x f Hf H. unfold shad. Z.div_mod_to_equations. lia. Qed.

Section FsfreeKAX.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : RST.layoutA}.
Local Notation RT := (@RBA.RTBA CE__ AR__ LAY).
Local Notation rts := (RI.rts RT).
Variable rt_cstatic : Z -> Prop.
Variable fsstk : Z.
Variable cost_ff : rcX -> list (RMSp.gptr * Z) -> Z -> Z.
Hypothesis FSTK : 208 <= fsstk.
Hypothesis COSTF : forall c O FF, 0 <= cost_ff c O FF.

Local Notation envX := (envAX (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) RB.slot5_B rt_cstatic RBF.flag5_B RBS.allowBA).
Local Notation glXP := (envAXS (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) RB.slot5_B rt_cstatic RBF.flag5_B RBS.allowBA).
Local Notation glk2X := (RtEnvBXLawsJK2.glk2 (St := PRG.PState) RT RMSp.gaddr (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT)
                          (RI.rt_sp0 RT) (RI.rt_ceil RT) RB.slot5_B rt_cstatic RBF.flag5_B RBS.allowBA).
Local Notation ffheldX := (ffheldAX (St := PRG.PState) rts (RI.ART RT) (RI.rt_frames RT) RBF.flag5_B).
Local Notation ffrelX := (ffrelAX (St := PRG.PState) rts (RI.ART RT) (RI.rt_frames RT)).

Theorem rta_fsfree_AXJKe :
  @RtM2FsEJKB.rta_fsfree_specJKe RT PRG.PState RMSp.gptr rcX envX (frameAX (St := PRG.PState)) (ffrAX (St := PRG.PState))
    fsstk ffrelX ffcellsAX ffheldX glk2X cost_ff.
Proof.
  unfold RtM2FsEJKB.rta_fsfree_specJKe, RtM2FsEJKB.call_contractJE.
  intros kcr rrm c0 O FF COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σg.
  intros HE HEG PRE LOS SPA FRM0.
  destruct PRE as (<- & EA0 & EA1 & HFR & HHD). subst a0.
  destruct HEG as (Σ & HG & EAg & HMg).
  pose proof HG as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  destruct HFR as (EFF & FF0 & FFU). subst FF.
  set (FF := rcX_ff c) in *.
  (* the held slot is the runtime's one frame *)
  assert (FR1 : RB.frames_B Σ = [(FF, 5%nat)]).
  { destruct HHD as (_ & Σ0 & AR0 & FR0 & _).
    change (RI.rt_frames RT Σ = [(FF, 5%nat)]). rewrite (RCG.ART_fr_det_RTBA Σ Σ0 m ART0 AR0). exact FR0. }
  pose proof ART0 as (HB & HL & HD).
  pose proof (RBFr.geoB Σ m HB) as (GEO1 & GEO2 & GEO3 & GEO4 & GEO5 & GEO6).
  (* the slot's address is 8-aligned (a class-5 slot of the fake stack) *)
  assert (FF8 : FF mod 8 = 0).
  { destruct SLOT as (q & Hq & EQ). rewrite EQ, RBFr.fa5. unfold RB.FSB_B in *. Z.div_mod_to_equations. lia. }
  assert (SP0W : RI.rt_sp0 RT Σ - STACK_WIN_X <= lo) by exact SP0LO.
  assert (LOB : lo <= bv_unsigned sp - 208) by lia.
  assert (SPH : bv_unsigned sp <= 2 ^ 47) by (unfold UTOP in BU; lia).
  (* the source *)
  pose proof (RB.B_fsfree_run ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m Σ lo FF HB MI0 FR1 ltac:(unfold STACK_WIN_X, RI.STACK_WIN in *; exact SP0W) LOB SPH STK0) as EV.
  unfold rta_fsfree_pc.
  eapply evt_mono; [exact EV|].
  intros ms' (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & B' & EMS & MU & WM & MI' & HB'
              & FR' & ELV & ESP & ECE & SL5 & SHF5 & EFST).
  subst ms'.
  pose proof (RB.meta_place_B Σ m HB) as MP. rewrite Forall_forall in MP.
  set (W := [(shad FF, shad FF + 2048 / 8); (bv_unsigned sp - 208, bv_unsigned sp)] ++ RB.meta_B Σ) in *.
  pose proof (RBFr.shad_add8 FF 256) as SH256. change (FF + 8 * 256) with (FF + 2048) in SH256.
  pose proof (shad_le_of (FF + 2048) lo ltac:(unfold rta_ff_cls in FFCLS; lia)) as SHLO.
  assert (SH0 : shad 0 <= shad FF) by (apply shad_le_of; lia).
  assert (SHB0 : shad 0 = 2147450880) by reflexivity.
  assert (SHT' : shad UTOP <= lo) by exact SHT.
  assert (SHU : shad (FF + 2048) <= shad UTOP) by (apply shad_le_of; unfold rta_ff_cls in FFCLS; unfold UTOP in *; lia).
  assert (SXU : forall x, 0 <= x < UTOP -> shad 0 <= shad x < shad UTOP).
  { intros x Hx. split; [apply shad_le_of; lia|].
    unfold shad. assert (x / 8 < UTOP / 8) by (apply Z.div_lt_upper_bound; unfold UTOP in *; lia). lia. }
  assert (SP0W' : RB.sp0_B Σ - 0x800000 <= lo) by (change (RI.rt_sp0 RT Σ) with (RB.sp0_B Σ) in SP0W;
                                                   unfold STACK_WIN_X in SP0W; lia).
  (* the image misses the write set *)
  assert (WIMG : forall a, 0x10000 <= a < RTA_SEGTOP -> outside W a).
  { intros a Ha. apply outside_all. intros l h Hin. unfold W in Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    - cbn [In] in Hin. destruct Hin as [E|[E|[]]]; injection E as <- <-; change (2048 / 8) with 256;
        unfold RTA_SEGTOP in *; lia.
    - pose proof (MP _ Hin) as (M1 & M2 & M3 & M4 & M5). cbn [fst snd] in M2. unfold RTA_SEGTOP in Ha. lia. }
  (* every zone a kept byte (outside the frame's first 196 shadow bytes) can be in misses the write set *)
  assert (WMISS : forall a,
     ~ (shad FF <= a < shad FF + 196) ->
     (bv_unsigned sp <= a
      \/ (exists p n, In (p, n) (rcX_live c) /\ p <= a < p + n)
      \/ (FF <= a < FF + 1560)
      \/ (exists x, (lo <= x \/ (exists p n, In (p, n) (rcX_live c) /\ p <= x < p + n) \/ (FF <= x < FF + 1560))
                    /\ 0 <= x < UTOP /\ a = shad x)) ->
     outside W a).
  { intros a NX ZONE. apply outside_all. intros l h Hin. unfold W in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    - cbn [In] in Hin. destruct Hin as [E|[E|[]]]; injection E as <- <-; change (2048 / 8) with 256.
      + (* the frame's shadow; the first 196 bytes are X's *)
        destruct ZONE as [Z1|[(p & n & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
        * lia.
        * rewrite Forall_forall in APL. pose proof (APL _ Hp) as AP. unfold apart_shA, chunkA in AP. cbn [fst snd] in AP.
          unfold SHTOP in AP. lia.
        * destruct FFR as [(F1 & F2)|F2]; unfold rta_ff_cls, SHTOP in *; lia.
        * destruct Zx as [Zx|[(p & n & Hp & Zx)|Zx]].
          -- pose proof (shad_le_of lo x Zx) as L1. lia.
          -- assert (Hl : In (p, n) (RB.live_B Σ)) by (apply INCL; apply in_or_app; right; exact Hp).
             destruct (RB.live_ff_apart_B Σ m p n FF HB Hl SLOT) as [A|A].
             ++ pose proof (shad_lt_al x FF FF8 ltac:(lia)) as L1. lia.
             ++ pose proof (shad_le_of (FF + 2048) x ltac:(lia)) as L1. lia.
          -- exfalso. apply NX. exact (shad_slot x FF FF8 Zx).
      + (* the 208 bytes below sp *)
        destruct ZONE as [Z1|[(p & n & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
        * lia.
        * rewrite Forall_forall in LIVLO. pose proof (LIVLO _ Hp) as (_ & LL). cbn [fst snd] in LL. lia.
        * unfold rta_ff_size in FFLO. lia.
        * pose proof (SXU x Hx) as (L1 & L2). lia.
    - (* the class-5 metadata *)
      pose proof (MP _ Hin) as (M1 & M2 & M3 & M4 & M5). cbn [fst snd] in M1, M2, M3, M4, M5.
      destruct ZONE as [Z1|[(p & n & Hp & Z2)|[Z3|(x & Zx & Hx & ->)]]].
      + lia.
      + assert (Hl : In (p, n) (RB.live_B Σ)) by (apply INCL; apply in_or_app; right; exact Hp).
        destruct (M4 p n Hl); lia.
      + destruct (M5 FF SLOT); lia.
      + pose proof (SXU x Hx) as (L1 & L2). lia. }
  (* the runtime state at the post *)
  assert (HL' : RBA.lay_link B') by (unfold RBA.lay_link in *; rewrite EFST; exact HL).
  assert (HA' : RRP.ART_A (fst B') m') by (destruct HB' as (HA' & _); exact HA').
  assert (HD' : DDF.drv_consts m').
  { apply (RBD.drv_consts_keep (fst B') m m' HD); [| exact HA'].
    intros a Ha. apply MU. apply WIMG. unfold RTA_SEGTOP. lia. }
  assert (ART' : RI.ART RT B' m') by exact (RBA.rtba_of_rtb B' m' HB' HL' HD').
  (* the fields the A part fixes *)
  assert (ESP' : RI.rt_sp0 RT B' = RI.rt_sp0 RT Σ) by exact ESP.
  assert (ELV' : RI.rt_live RT B' = RI.rt_live RT Σ) by exact ELV.
  assert (EVS' : RI.rt_vsh RT B' = RI.rt_vsh RT Σ) by (unfold RBA.RTBA; cbn [RI.rt_vsh]; rewrite EFST; reflexivity).
  assert (ECR' : RI.rt_credit RT B' = RI.rt_credit RT Σ) by (unfold RBA.RTBA; cbn [RI.rt_credit]; rewrite EFST; reflexivity).
  assert (EAL' : RI.rt_allow RT B' = RI.rt_allow RT Σ) by (unfold RBA.RTBA; cbn [RI.rt_allow]; rewrite EFST; reflexivity).
  assert (EAM' : forall mo, RI.ARTM RT B' mo = RI.ARTM RT Σ mo)
    by (intros mo; unfold RBA.RTBA; cbn [RI.ARTM]; rewrite EFST; reflexivity).
  assert (ECE' : RI.rt_ceil RT B' = RI.rt_ceil RT Σ) by (unfold RI.rt_ceil; rewrite EVS'; reflexivity).
  assert (EFL' : RBF.flag5_B B' FF = RBF.flag5_B Σ FF) by (unfold RBF.flag5_B, RB.FSB_B; rewrite EFST; reflexivity).
  assert (STK' : stk psegs m' lo (bv_unsigned sp)) by exact (stk_wmonoA0 m m' lo (bv_unsigned sp) STK0 WM).
  assert (LIB' : LLA.LIB_A m').
  { apply (LLA.LIB_A_loc m m' LIBm). intros a Ha. apply MU. apply WIMG.
    pose proof (LIB_FP_mid _ Ha) as R. lia. }
  (* env at the post, at B' *)
  assert (ENVS' : glXP B' c s m' O sp tp lo).
  { unfold envAXS. rewrite ECE', ESP', ELV'.
    split; [exact ART'|]. split; [exact MI'|]. split; [exact STK'|]. split; [exact LOSP|]. split; [exact SEGLO|].
    split; [exact SP0LO|]. split; [exact LOCE|]. split; [exact CEU|]. split; [exact BU|]. split; [exact INCL|].
    split; [change (RI.rt_frames RT B') with (RB.frames_B B'); rewrite FR'; intros x []|].
    split; [exact (RCG.KSH_RTBA B' m' ART')|]. split; [exact SHD|]. split; [exact SHT|]. split; [exact LO8|].
    split; [exact APO|]. split; [exact APL|]. split; [exact LIVLO|]. split; [exact FFR|]. split; [exact FFLO|].
    split; [exact FFSH|]. split; [exact (SL5 _ SLOT)|]. split; [exact SPB|]. split; [exact ND|]. split; [exact ELO|].
    split; [exact FFCLS|]. split; [exact STAT|]. split; [exact ETP|]. split; [rewrite EFL'; exact EFL|].
    split; [exact (RBS.ART_allowB_RTBA B' m' ART')|]. split; [exact LIB'| exact SPB0]. }
  (* frame: every kept byte outside X is outside the write set *)
  assert (FRAME : frameAX (St := PRG.PState) c s s m m' sp ([(shad FF, shad FF + rta_ff_sh)] ++ ffcellsAX c FF)).
  { split.
    - intros a Ha K Ho.
      assert (NX : ~ (shad FF <= a < shad FF + 196)).
      { pose proof (outside_in_F ([(shad FF, shad FF + rta_ff_sh)] ++ ffcellsAX c FF) (shad FF) (shad FF + rta_ff_sh) a
          ltac:(left; reflexivity) Ho) as H.
        unfold rta_ff_sh in H. exact H. }
      assert (EQ : m' (wa a) = m (wa a)).
      { apply MU. rewrite wa_unsigned by exact Ha.
        destruct K as [CB|[(x & CBx & Hx & ->)|[ST|CELL]]].
        - apply WMISS; [exact NX|]. destruct CB as [Hs|[(p & n & Hin & Hp)|Sl]].
          + left. exact Hs.
          + right; left. exists p, n. split; [exact Hin| exact Hp].
          + right; right; left. unfold rta_ff_size in Sl. lia.
        - apply WMISS; [exact NX|]. right; right; right. exists x. split; [| split; [exact Hx| reflexivity]].
          destruct CBx as [Hs|[(p & n & Hin & Hp)|Sl]].
          + left. lia.
          + right; left. exists p, n. split; [exact Hin| exact Hp].
          + right; right. unfold rta_ff_size in Sl. lia.
        - destruct ST as (p & n & Hin & Hp). rewrite Forall_forall in STAT. destruct (STAT _ Hin) as (S1 & S2 & _).
          cbn [fst snd] in S1, S2. apply WIMG. lia.
        - exfalso. destruct CELL as ([l h] & Hiv & Hr). cbn [fst snd] in Hr.
          apply (outside_in_F ([(shad FF, shad FF + rta_ff_sh)] ++ ffcellsAX c FF) l h a); [apply in_or_app; right; exact Hiv| exact Ho| exact Hr]. }
      split; [exact EQ|]. intros Wv. unfold wview in *. rewrite EQ. exact Wv.
    - intros a H0 HLo Hsp Hut H8 Ho Z0. apply (GLU.zshR1_transfer m m' a Z0). apply MU.
      assert (Ha : 0 <= a < UTOP) by (unfold UTOP in *; lia).
      pose proof (SXU a Ha) as (L1 & L2).
      rewrite wa_unsigned by (unfold shad, SHB, UTOP in *; Z.div_mod_to_equations; lia).
      apply WMISS.
      + rewrite <- ELO in HLo. pose proof (shad_le_of lo a HLo) as L3. lia.
      + right; right; right. exists a. split; [left; rewrite <- ELO in HLo; exact HLo| split; [exact Ha| reflexivity]]. }
  (* the post *)
  split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact FRM0|].
    split; [exists B'; exact ENVS'|].
    split; [exact FRAME|].
    split; [intros x Hx; exfalso; apply Hx; exact I|].
    exists B'. split; [exact ART'| exact FR'].
  - exists B'. split.
    + split; [split; [exact ENVS'| split]|].
      * rewrite ECR'. pose proof (COSTF c O FF). lia.
      * rewrite ELV'. exact RM1.
      * rewrite ECE'. exact CE1.
    + split; [rewrite EAL'; exact EAg|].
      intros mo Hmo. rewrite EAM'. exact (HMg mo Hmo).
Qed.
End FsfreeKAX.
