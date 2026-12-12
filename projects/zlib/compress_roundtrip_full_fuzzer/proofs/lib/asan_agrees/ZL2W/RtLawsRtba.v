(** * ZL2W.RtLawsRtba — FUZZJ's law premises at the AX / RTBA instance (pc-inflate,           ; g-residue's
      notes/laws-at-RTBA,           s4 /        s3).  NEW.

    One theorem per row of g-residue's list, at the instance of its section 0:
      RT := RTBA, St := Prog.PState, ptr := RtMSpec.gptr, addr := RtMSpec.gaddr, env := envAX at RTBA's fields with
      rt_slot5 := slot5_B, rt_cstatic := client_static, rt_flag5 := flag5_B, rt_allowB := allowBA,
      frame / client / ffr / ffresh / ffrel / ffcells / ffheld := RtEnvAX's AX forms, glk := RtEnvAXLawsJK2.glk2.
    Part 1: the runtime facts at RTBA that the generic laws keep (conversions of RTB / RTBA facts in live).
    Part 2: the laws that need no runtime write fact.
    (Stage 1.  The write facts ART_user_write / ART_slot_shadow_write(_k) and the rows that need them follow;
    LSOWN waits on a ruling, pc-inflate note-lsown-rtba.) *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts plain_halts.Gz.GzEnvLaws.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvAXLaws RtEnvAXLawsJK2 RtM2FileA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvKeepA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_freelift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_fs_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_write.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvLawsJ2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZL2.RtGluePlan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2Run RtM2MemDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM2CoreA RtM2KitA2 RtM2RunCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Bytes FP.
Import ListNotations.
Open Scope Z_scope.

(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws expanded *)
(* kitfix4 alias stage: Module J := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2 expanded *)
(* kitfix4 alias stage: Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA expanded *)
(* kitfix4 alias stage: Module RLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA expanded *)
(* kitfix4 alias stage: Module RFL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag expanded *)
(* kitfix4 alias stage: Module RGA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA expanded *)
(* kitfix4 alias stage: Module RFA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2FileA expanded *)
(* kitfix4 alias stage: Module DKA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvKeepA expanded *)
(* kitfix4 alias stage: Module RBF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame expanded *)
(* kitfix4 alias stage: Module RBW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_write expanded *)
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section LawsRtba.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := Prog.PState.

(** the instance (g-residue's section 0) *)
Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B client_static flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.glk2 (St := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B client_static flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).

(* ------------------------------------------------------------------------- *)
(** ** Part 1: the runtime facts at RTBA                                       *)
(* ------------------------------------------------------------------------- *)

(** af_acc_live (RtEnvAXLaws' form: acc only), from AF_RTBA *)
Theorem af_acc_live_RTBA : forall (Σ : rts RTBA) (m : mem) p n, ART RTBA Σ m -> In (p, n) (rt_live RTBA Σ) ->
  acc psegs m p n.
Proof. intros Σ m p n H I. exact (proj2 (af_acc_live RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA Σ m p n H I)). Qed.

(** ART_live_disj (In form), from AF_RTBA's split form *)
Theorem ART_live_disj_RTBA : forall (Σ : rts RTBA) (m : mem) p n q k, ART RTBA Σ m ->
  In (p, n) (rt_live RTBA Σ) -> In (q, k) (rt_live RTBA Σ) -> (p, n) <> (q, k) -> p + n <= q \/ q + k <= p.
Proof.
  intros Σ m p n q k H I1 I2 NE.
  destruct (in_split _ _ I1) as (l1 & l2 & E).
  assert (I3 : In (q, k) (l1 ++ l2)).
  { rewrite E in I2. apply in_app_or in I2 as [I2|[I2|I2]].
    - apply in_or_app. left. exact I2.
    - exfalso. apply NE. exact I2.
    - apply in_or_app. right. exact I2. }
  exact (af_live_disj RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA Σ m p n q k l1 l2 H E I3).
Qed.

(** ART_flag_set / ART_flag_frames at RTBA, from RTB_flag through art_rtba_rtb *)
Theorem ART_flag_set_RTBA : forall (Σ : rts RTBA) (m : mem) f, ART RTBA Σ m -> rt_frames RTBA Σ = [(f, 5%nat)] ->
  m (wa (flag5_B Σ f)) = Some (Z_to_bv 8 1).
Proof. intros Σ m f H E. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.rtb_flag_set Σ m f (art_rtba_rtb Σ m H) E). Qed.

Theorem ART_flag_frames_RTBA : forall (Σ : rts RTBA) (m : mem) f, ART RTBA Σ m -> slot5_B Σ f ->
  incl (rt_frames RTBA Σ) [(f, 5%nat)] -> m (wa (flag5_B Σ f)) = Some (Z_to_bv 8 1) -> rt_frames RTBA Σ = [(f, 5%nat)].
Proof. intros Σ m f H S I E. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.rtb_flag_frames Σ m f (art_rtba_rtb Σ m H) S I E). Qed.

(* ------------------------------------------------------------------------- *)
(** ** Part 2: the laws that need no runtime write fact                        *)
(* ------------------------------------------------------------------------- *)

(** CLAWS *)
Theorem CLAWS_RTBA : client_laws envR frameR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_client_laws _ _ _ _ _ _ _ _ _ _ _). Qed.

(** L_cmono / L_csub / L_cown *)
Theorem L_cmono_RTBA : forall c s (sp sp' : word) a n, clientR c s sp a n -> bv_unsigned sp' <= bv_unsigned sp ->
  clientR c s sp' a n.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_cmono St). Qed.

(** LSE *)
Theorem LSE_RTBA : law_sha_env envR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_env _ _ _ _ _ _ _ _ _ _ _). Qed.

(** LIMG *)
Theorem LIMG_RTBA : law_lo_img envR rta_img_hi.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_lo_img _ _ _ _ _ _ _ _ _ _ _). Qed.

(** LSF *)
Theorem LSF_RTBA : law_sha_frame frameR clientR.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_frame St). Qed.

(** LSP *)
Theorem LSP_RTBA : law_sha_place envR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_place _ _ _ _ _ _ _ _ _ _ _). Qed.

(** LSA *)
Theorem LSA_RTBA : law_sha_apart envR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_apart _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_place_RTBA). Qed.

(** LSFREE *)
Theorem LSFREE_RTBA : law_sha_free envR frameR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_free _ _ _ _ _ _ _ _ _ _ _). Qed.

(** LSO *)
Theorem LSO_RTBA : law_sha_owned OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_owned _ _ _ _ _ _ _ _ _ _ _ af_acc_live_RTBA). Qed.

(** LA7 *)
Theorem LA7_RTBA : law_sha_own_apart OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_own_apart _ _ _ _ _ _ _ _ _ _ _). Qed.

(** L_fkeep *)
Theorem L_fkeep_RTBA : law_frame_keeps frameR.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_frame_keeps St). Qed.

(** LFP / LFC / LFF *)
Theorem LFP_RTBA : law_ff_place envR ffrR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_ff_place _ _ _ _ _ _ _ _ _ _ _). Qed.

Theorem LFC_RTBA : law_ff_client clientR ffrR.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_ff_client St). Qed.

Theorem LFF_RTBA : law_ff_frame frameR ffrR.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_ff_frame St). Qed.

(** LF8 *)
Theorem LF8_RTBA : law_ffheld_frame envR frameR ffcellsAX ffheldR.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_ffheld_frame _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA ART_flag_set_RTBA ART_flag_frames_RTBA).
Qed.

(** LF9 *)
Theorem LF9_RTBA : law_ffcells_apart envR clientR ffrR ffcellsAX.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_ffcells_apart _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_ff_apart_RTBA). Qed.

(** LOU: law_own_unsha from the pointwise form *)
Theorem LOU_RTBA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2FileA.law_own_unsha OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR.
Proof.
  intros c s m O sp tp lo p k x H I X.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_own_unsha_u _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_place_RTBA ART_live_disj_RTBA
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_ff_apart_RTBA c s m O sp tp lo p k x H I X).
Qed.

(** glk_mono (g-residue's form, R fixed), from glk2_mono at R' := R *)
Theorem glk_mono_RTBA : forall k k' R Σ c s m O sp tp lo, k' <= k -> glkR k R Σ c s m O sp tp lo ->
  glkR k' R Σ c s m O sp tp lo.
Proof. intros k k' R Σ c s m O sp tp lo HK H. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.glk2_mono _ _ _ _ _ _ _ _ _ _ _ k k' R R Σ c s m O sp tp lo HK (Z.le_refl R) H). Qed.

(* ------------------------------------------------------------------------- *)
(** ** Part 3: the runtime write facts at RTBA (W5AB/RTB_write at RTB, plus the layout link and the drv cells)  *)
(* ------------------------------------------------------------------------- *)

(** ART_user_write (RtEnvAXLaws / JK2 form) at RTBA *)
Theorem ART_user_write_RTBA : forall (Σ : rts RTBA) (m m' : mem) W, ART RTBA Σ m -> munch W m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> Forall (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.uivX (rts RTBA) (rt_live RTBA) (rt_sp0 RTBA) slot5_B Σ) W -> Forall apart_shA W ->
  ART RTBA Σ m'.
Proof.
  intros Σ m m' W H MU WM MI FU FA.
  pose proof (art_rtba_rtb Σ m H) as HB.
  apply rtba_of_rtb; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_write.ART_user_write_RTB Σ m m' W HB MU WM MI FU FA)| exact (rtba_link Σ m H)|].
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvKeepA.drv_munch W m m' (rtba_drv Σ m H) MU). intros x Hx. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_write.outside_intro. intros lo hi Hin Hlh.
  rewrite Forall_forall in FU, FA. specialize (FU (lo, hi) Hin). specialize (FA (lo, hi) Hin).
  unfold apart_shA in FA. cbn [fst snd] in FA.
  pose proof (af_sp0_win RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA Σ m H) as SW.
  destruct Σ as [S g]. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame.geoB (S, g) m HB) as (GL & G0 & _).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvKeepA.drv_fp_range x Hx) as [D|D].
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.uivX in FU. cbn [fst snd] in FU.
    destruct FU as [(p & n & Hpn & P1 & P2)|[(P1 & P2)|(f & (q & Hq & ->) & P1 & P2)]].
    + destruct (af_live_range RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA (S, g) m p n H Hpn) as (L0 & _ & [L1|L1]);
        unfold SEGTOP_A in *; lia.
    + unfold RtEnvAX.STACK_WIN_X, SEGTOP_A in *. lia.
    + rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame.fa5 in P1. unfold FSB_B in G0, P1. cbn [fst] in G0, P1. unfold SEGTOP_A in *.
      assert (0 <= q * 2048) by lia. lia.
  - unfold RtEnvA5.SHTOP, shad, UTOP, SHB in FA, D |- *. change (0 / 8) with 0 in FA.
    destruct FA as [FA|FA]; lia.
Qed.

(** ART_slot_shadow_write's memory half at RTBA: the same state *)
Lemma slot_shadow_RTBA : forall (Σ : rts RTBA) (m m' : mem) W f, ART RTBA Σ m -> slot5_B Σ f ->
  munch W m m' -> sub_fp W [RtM2FsA.sha_of f rta_ff_size] -> wmono psegs m m' -> ART RTBA Σ m'.
Proof.
  intros Σ m m' W f H SL MU SUB WM.
  pose proof (art_rtba_rtb Σ m H) as HB. destruct Σ as [S g].
  apply rtba_of_rtb; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_write.rtb_slot_shadow_munch S g m m' W f HB SL MU SUB WM)| exact (rtba_link (S, g) m H)|].
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvKeepA.drv_munch W m m' (rtba_drv (S, g) m H) MU). intros x Hx. apply SUB. cbn [outside]. split; [| exact I].
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame.geoB (S, g) m HB) as (GL & G0 & _). unfold FSB_B in G0. cbn [fst] in G0.
  destruct SL as (q & Hq & ->). unfold FSB_B. cbn [fst]. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame.fa5.
  unfold RtM2FsA.sha_of, rta_ff_size. cbn [fst snd]. intros Hlh.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvKeepA.drv_fp_range x Hx) as [D|D]; unfold shad, SHB, SEGTOP_A in *; Z.div_mod_to_equations; lia.
Qed.

(** LAWS *)
Theorem LAWS_RTBA : env_laws psegs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_env_laws _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_place_RTBA ART_live_disj_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_ff_apart_RTBA ART_user_write_RTBA).
Qed.

(** JLAWS *)
Theorem JLAWS_RTBA : forall k R, RtEnvLawsJ2.env_lawsJ2 RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR clientR ffrR (glkR k R).
Proof.
  intros k R.
  refine (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.AXJK2_env_laws (St := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
            (rt_ceil RTBA) slot5_B client_static flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA _ _ _ _ _ _ k R).
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_place_RTBA.
  - exact ART_live_disj_RTBA.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_ff_apart_RTBA.
  - exact ART_user_write_RTBA.
  - intros Σ m m' W f H SL MU SUB WM MI. exists Σ.
    split; [exact (slot_shadow_RTBA Σ m m' W f H SL MU SUB WM)|].
    split; [| split; reflexivity].
    exact (conj eq_refl (conj eq_refl (conj eq_refl (conj (fun f h => h) (conj eq_refl (conj (fun h => h)
             (conj eq_refl (fun mo h => h)))))))).
Qed.

(** LSOWN, slot branch only (                 (a), catch 16: law_sha_own_ff; the real-stack branch is false at RTBA):
    AXL_sha_own's slot case at RTBA, with the runtime state unchanged (slot_shadow_RTBA) *)
Theorem LSOWN_ff_RTBA : forall c s m m' O sp tp lo A n W,
  envR c s m O sp tp lo -> 0 < n -> (ffrR c s A /\ n = rta_ff_size) ->
  munch W m m' -> sub_fp W [RtM2FsA.sha_of A n] -> wmono psegs m m' -> mem_inv psegs m' ->
  envR c s m' O sp tp lo /\ frameR c s s m m' sp W.
Proof.
  intros c s m m' O sp tp lo A n W
    (Σ & AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH & CBL
       & FFS & FFL & FFSH & FF5 & SPB & ND) N0 ((-> & F0 & F1) & ->) MU SUB WM MI'.
  assert (MU1 : munch [RtM2FsA.sha_of (rcX_ff c) rta_ff_size] m m') by (eapply munch_weaken; [exact SUB| exact MU]).
  pose proof (slot_shadow_RTBA Σ m m' W (rcX_ff c) AR FF5 MU SUB WM) as AR'.
  pose proof (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.ff_two_cases c FFS)) as HA1.
  assert (HIMG : Forall img_apartA [RtM2FsA.sha_of (rcX_ff c) rta_ff_size]).
  { constructor; [| constructor]. unfold img_apartA, RtM2FsA.sha_of; cbn [fst snd]. right.
    clear - HA1. unfold RTA_SEGTOP, SHTOP, shad, SHB, UTOP in *. Z.div_mod_to_equations. lia. }
  assert (HTBL : Forall tbl_apartA [RtM2FsA.sha_of (rcX_ff c) rta_ff_size]).
  { constructor; [| constructor]. unfold tbl_apartA, RtM2FsA.sha_of; cbn [fst snd]. right.
    clear - HA1. unfold RTA_SEGTOP, SHTOP, shad, SHB, rta_strategy_tbl, UTOP in *. Z.div_mod_to_equations. lia. }
  split.
  - exists Σ. split; [exact AR'|]. split; [exact MI'|]. split; [exact (stk_wmonoA0 _ _ _ _ ST WM)|].
    split; [exact LOSP|]. split; [exact SEG|]. split; [exact WIN|]. split; [exact CE1|]. split; [exact CE2|].
    split; [exact BU|]. split; [exact INC|]. split; [exact FRS|].
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.sha_consts_munch _ m m' SC MU1 HIMG HTBL)|]. split; [exact DYN|]. split; [exact TOP|].
    split; [exact AL|]. split; [exact OSH|]. split; [exact CSH|]. split; [exact CBL|]. split; [exact FFS|].
    split; [exact FFL|]. split; [exact FFSH|]. split; [exact FF5|]. split; [exact SPB|].
    destruct ND as (ND1 & ELO & FFC & STI & TPA & FLG & ALB & LIBm & SPB0).
    split; [exact ND1|]. split; [exact ELO|]. split; [exact FFC|]. split; [exact STI|]. split; [exact TPA|].
    split; [exact FLG|]. split; [exact ALB|]. split; [exact (LIB_A_munchX _ m m' LIBm MU1 HIMG)| exact SPB0].
  - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.frame_of_munch c s m m' sp W W MU WM); [intros a _ _ Ho; exact Ho| intros a _ _ _ Ho; exact Ho].
Qed.

(** ARTM_ms *)
Theorem ARTM_ms_RTBA : forall (Σ : rts RTBA), RzCPS.mat_stable (ARTM RTBA Σ).
Proof. exact (af_mat_stable RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA). Qed.

(** ART_fs_det (RtEnvAXLaws form) at RTBA, rt_ff5 := ff5_B, from RT_B.ART_fs_det_B *)
Theorem ART_fs_det_RTBA : forall (Σ Σ' : rts RTBA) (m : mem), ART RTBA Σ m -> ART RTBA Σ' m ->
  rt_frames RTBA Σ = rt_frames RTBA Σ' /\ ff5_B Σ = ff5_B Σ'.
Proof. intros Σ Σ' m H H'. exact (ART_fs_det_B Σ Σ' m (art_rtba_rtb Σ m H) (art_rtba_rtb Σ' m H')). Qed.

(** L_fresh *)
Theorem L_fresh_RTBA : law_ff_fresh envR (ffreshAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) ff5_B).
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_ff_fresh _ _ _ _ _ _ _ _ _ _ _ _ ART_user_write_RTBA ART_fs_det_RTBA). Qed.

(** LFREL: some memory carries no RTBA runtime state (the empty one: the class-5 flags must be readable) *)
Lemma none_bytes : forall a bs, bytes_at psegs (fun _ : word => @None byte) a bs -> R_cache_defs.img_hull_hi <= a -> bs = [].
Proof.
  intros a [|b bs] (H0 & H1 & H2) Ha; [reflexivity| exfalso].
  specialize (H2 0%nat ltac:(cbn [length]; lia)). cbn [nth_error] in H2. rewrite Z.add_0_r in H2.
  unfold mrd in H2. rewrite RT_freelift.fn_seg_rom_off in H2; [discriminate|].
  cbn [length] in H1. rewrite wa_unsigned by lia. right. exact Ha.
Qed.

Theorem ART_none_RTBA : exists m : mem, forall Σ : rts RTBA, ~ ART RTBA Σ m.
Proof.
  exists (fun _ => None). intros [S g] H. pose proof (art_rtba_rtb (S, g) _ H) as HB.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_frame.geoB (S, g) _ HB) as (_ & G0 & _). unfold FSB_B in G0. cbn [fst] in G0.
  destruct HB as (_ & _ & _ & FL & _ & (OKL & _) & _).
  unfold fs_flags, FSB_B in FL. cbn [fst snd] in FL. destruct FL as (FB & _).
  apply none_bytes in FB;
    [| unfold fl_base, flags_off, R_cache_defs.img_hull_hi; change (32768 - 2 ^ (15 - 5)) with 31744; lia].
  apply (f_equal (@length byte)) in FB. rewrite length_map in FB. cbn [length] in FB.
  rewrite FB in OKL. vm_compute in OKL. discriminate OKL.
Qed.

Theorem LFREL_RTBA : forall s : St, exists m, ~ ffrelAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) s m.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.ffrelAX_nonvac (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) ART_none_RTBA). Qed.

(** L_csub / L_cown (no runtime fact) *)
Definition L_csub_RTBA := @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_csub St.
Definition L_cown_RTBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_cown (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA)
                            (rt_sp0 RTBA) (rt_ceil RTBA) slot5_B client_static flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA.

(* ------------------------------------------------------------------------- *)
(** ** Part 4: the instance facts (g-residue's section 3)                      *)
(* ------------------------------------------------------------------------- *)

(** MON at e := RtMSpecA.reffA (RtM3Inst.mon_reff's script) *)
Theorem MON_RTBA : rt_eff_spec_monad OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA.
Proof. unfold rt_eff_spec_monad. repeat split; intros; reflexivity. Qed.

(** PDS (model only): ZL2.RtGluePlan.plan_decode_suffix, suf unfolded *)
Theorem PDS_RTBA : forall c, exists pre, c = pre ++ snd (plan_decode c).
Proof. intros c. exact (RtGluePlan.plan_decode_suffix c). Qed.

End LawsRtba.

(** RCX / RCE / ROE at the A zlib record and the ASan run's core RtM2CoreA.rcore_cA / own RtM2Run.rown_c, for any
    deflate / inflate state reps that keep under their owned blocks (RtM2KitA2's DSR_K / ISR_K): RT-free, so g-residue
    instantiates dsr / isr at its reps (RtM0DRepA.dsrA, its isrA) *)
Section RunCoreA.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Local Notation St := Prog.PState.
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win).
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z).
Variable isown : zIS z -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z).
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (isown is)) m m' ->
  isr is m' S.
Local Notation rcoreR := (RtM2CoreA.rcore_cA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr dsr isr).
Local Notation rownR := (rown_c z dsown isown).

Theorem RCX_A : rcore_xportA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr rcoreR rownR.
Proof using CE__ AR__ cu u2win dsr isr dsown isown DSR_K ISR_K. exact (RtM2KitA2.rcore_cA_xport z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr dsr isr dsown isown DSR_K ISR_K). Qed.

Theorem RCE_A : rcore_es z rcoreR.
Proof. intros r es s m R PL H. exact H. Qed.

Theorem ROE_A : rown_es z rownR.
Proof. intros r es. reflexivity. Qed.

(** RCC: RtM2RunCall.rcore_c_call at the ASan image and rcore_cA (the same proof, psegs := RtImageA.rta_psegs);
    L_fclient is the AX client laws' frame + keep halves (RCC_RTBA below) *)
Lemma keeps_sub_A : forall V V' (m m' : mem), keeps psegs V m m' -> (forall x, ~ outside V' x -> ~ outside V x) ->
  keeps psegs V' m m'.
Proof. intros V V' m m' K H x Hx. apply K, H, Hx. Qed.

Lemma keeps_cons_agree_A : forall a n V (m m' : mem), GzCall.agree_on m m' a n -> keeps psegs V m m' ->
  keeps psegs ((a, a + n) :: V) m m'.
Proof.
  intros a n V m m' AG K x Hx.
  destruct (RtM2RunCall.not_outside_cons_inv_rc _ _ _ _ Hx) as [Hin|Hn]; [| exact (K x Hn)].
  pose proof (AG x Hin) as E. split; [exact E|]. intros W. unfold wview in *. rewrite E. exact W.
Qed.

Lemma bytes_keeps_A : forall V (m m' : mem) A bs, keeps psegs V m m' -> bytes_at psegs m A bs ->
  (forall x, A <= x < A + Z.of_nat (length bs) -> ~ outside V x) -> bytes_at psegs m' A bs.
Proof.
  intros V m m' A bs K B H. eapply GzCall.bytes_at_agree; [exact B|]. intros x Hx. exact (proj1 (K x (H _ Hx))).
Qed.

Lemma rwc_keeps_A : forall V (m m' : mem) A cs, keeps psegs V m m' -> rw_cells psegs m A cs ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> ~ outside V x) -> rw_cells psegs m' A cs.
Proof.
  intros V m m' A cs K [[Hwf Hb] Hw] H. split; [split; [exact Hwf|]|].
  - eapply bytes_keeps_A; [exact K| exact Hb|]. rewrite (cells_bytes_length cs Hwf). exact H.
  - destruct Hw as (Ha & Hn & Hw). split; [lia|]. split; [lia|]. intros i Hi.
    destruct (K (wa (A + i))) as [_ W]; [rewrite wa_unsigned by lia; apply H; lia|]. apply W. apply Hw. exact Hi.
Qed.

Lemma wr_at_keeps_A : forall K (m m' : mem) a n lo hi, keeps psegs K m m' -> In (lo, hi) K -> lo <= a -> a + n <= hi ->
  wr_at psegs m a n -> wr_at psegs m' a n.
Proof.
  intros K m m' a n lo hi HK Hin H1 H2 (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
  intros i Hi. destruct (HK (wa (a + i))) as [_ HW]; [| apply HW; apply W2; exact Hi].
  rewrite wa_unsigned by lia. clear - Hin H1 H2 Hi. induction K as [|[l h] K IH]; [contradiction|].
  cbn [outside]. intros [Hn Ho]. destruct Hin as [E|Hin]; [injection E as -> ->; apply Hn; lia| exact (IH Hin Ho)].
Qed.

Lemma rcellsA_keeps : forall r (m m' : mem) R PL, RtM2CoreA.rcellsA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr r m R PL ->
  keeps psegs ((R, R + RT_ES) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rownR r)) m m' -> RtM2CoreA.rcellsA z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr r m' R PL.
Proof.
  intros r m m' R PL (C0 & (n1 & o1 & a1 & p1 & q1 & C1) & (n2 & o2 & a2 & p2 & q2 & C2 & B2 & FB2 & LU2) & C3 & RD & RI
                      & BK & WCB & WOB) K.
  assert (HR : forall x, R <= x < R + 264 -> ~ outside ((R, R + RT_ES) :: fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rownR r)) x)
    by (intros x Hx; apply (RtM2RunCall.in_not_outside_rc _ R (R + RT_ES)); [left; reflexivity| unfold RT_ES; lia]).
  split; [eapply rwc_keeps_A; [exact K| exact C0| cbn [cells_size csize]; intros x Hx; apply HR; lia]|].
  split; [exists n1, o1, a1, p1, q1; eapply rwc_keeps_A; [exact K| exact C1|];
          unfold zpub; cbn [cells_size csize]; intros x Hx; apply HR; lia|].
  split.
  { exists n2, o2, a2, p2, q2.
    split; [eapply rwc_keeps_A; [exact K| exact C2|]; unfold zpub; cbn [cells_size csize]; intros x Hx; apply HR; lia|].
    split; [| split; [exact FB2| exact LU2]].
    destruct LU2 as [[E0 _]|[L2 U2]].
    - rewrite E0 in B2 |- *. destruct B2 as (B0 & B1 & _). split; [exact B0|]. split; [exact B1|].
      intros i Hi. cbn in Hi. lia.
    - eapply bytes_keeps_A; [exact K| exact B2|]. unfold zbytes. rewrite length_map. intros x Hx.
      apply (RtM2RunCall.in_not_outside_rc _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_cbuf z r)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_cbuf z r) + RT_PIECE_MAX));
        [| unfold rlen in U2; lia].
      right. unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX). split; [reflexivity|].
      unfold rown_c. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  split; [eapply rwc_keeps_A; [exact K| exact C3| cbn [cells_size csize]; intros x Hx; apply HR; lia]|].
  split; [exact RD|]. split; [exact RI|]. split; [exact BK|].
  split.
  - apply (wr_at_keeps_A _ m m' _ _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_cbuf z r)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_cbuf z r) + RT_PIECE_MAX) K);
      [| lia| lia| exact WCB].
    right. unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX). split; [reflexivity|].
    unfold rown_c. rewrite !in_app_iff. cbn [In]. tauto.
  - apply (wr_at_keeps_A _ m m' _ _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_obuf z r)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (m_obuf z r) + RT_PIECE_MAX) K);
      [| lia| lia| exact WOB].
    right. unfold fp_of. apply in_map_iff. exists (m_obuf z r, RT_PIECE_MAX). split; [reflexivity|].
    unfold rown_c. rewrite !in_app_iff. cbn [In]. tauto.
Qed.

Section Rcc.
Context {Cl : Type}.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  GzCall.agree_on m m' a n /\ client c s' sp a n.

Theorem RCC_A : forall c r s s' m m' sp X R PL,
  rcoreR r s m R PL -> frame c s s' m m' sp X -> client c s sp R RT_ES ->
  disjoint_from X R RT_ES -> keeps psegs (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rownR r)) m m' ->
  rcoreR r s' m' R PL.
Proof.
  intros c r s s' m m' sp X R PL (RC & DS & IS) FR CL DJ K.
  assert (OUT : forall x, R <= x < R + RT_ES -> outside X x)
    by (intros x Hx; eapply disjoint_outside; [exact DJ| exact Hx]).
  destruct (L_fclient c s s' m m' sp X R RT_ES FR CL OUT) as [AG _].
  pose proof (keeps_cons_agree_A R RT_ES _ m m' AG K) as K2.
  split; [eapply rcellsA_keeps; [exact RC| exact K2]|].
  split.
  - eapply DSR_K; [exact DS|]. eapply keeps_sub_A; [exact K2|]. intros x Hx.
    destruct (RtM2RunCall.not_outside_cons_inv_rc _ _ _ _ Hx) as [Hin|Hn].
    + apply (RtM2RunCall.in_not_outside_rc _ R (R + RT_ES)); [left; reflexivity| unfold RT_ES; lia].
    + apply (RtM2RunCall.not_outside_incl_rc (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (dsown (m_ds z r)))); [| exact Hn].
      intros iv Hiv. right. unfold rown_c. rewrite !fp_of_app. apply in_or_app. left. exact Hiv.
  - eapply ISR_K; [exact IS|]. eapply keeps_sub_A; [exact K2|]. intros x Hx.
    destruct (RtM2RunCall.not_outside_cons_inv_rc _ _ _ _ Hx) as [Hin|Hn].
    + apply (RtM2RunCall.in_not_outside_rc _ R (R + RT_ES)); [left; reflexivity| unfold RT_ES; lia].
    + apply (RtM2RunCall.not_outside_incl_rc (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (isown (m_is z r)))); [| exact Hn].
      intros iv Hiv. right. unfold rown_c. rewrite !fp_of_app. apply in_or_app. right. apply in_or_app. left.
      exact Hiv.
Qed.
End Rcc.

(** RCC at the AX instance: L_fclient from the AX client laws (CLAWS: law_client_frame, law_client_keep) *)
Theorem RCC_AX : forall c r s s' m m' sp X R PL,
  rcoreR r s m R PL -> frameAX (St := St) c s s' m m' sp X -> clientAX (St := St) c s sp R RT_ES ->
  disjoint_from X R RT_ES -> keeps psegs (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rownR r)) m m' ->
  rcoreR r s' m' R PL.
Proof using CE__ AR__ cu u2win dsr isr dsown isown DSR_K ISR_K.
  apply (RCC_A (frameAX (St := St)) (clientAX (St := St))).
  intros c s s' m m' sp X a n FR CL OUT. split.
  - intros x Hx. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_client_keep c s s' m m' sp X a n x FR CL Hx (OUT _ Hx)).
  - exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_client_frame c s s' m m' sp X a n FR CL).
Qed.

End RunCoreA.
