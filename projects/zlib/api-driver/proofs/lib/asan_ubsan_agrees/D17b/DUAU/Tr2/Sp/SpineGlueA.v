(* AU RE-FIT r1 (           's subagent,                  ; paths-only port          in attic/SpineGlueA.v.sg2-pathsonly-sub1):
   the glue re-threaded to the AU fragment statements (      D17b/DUAU/Tr2/ASpFrags r4) and register files (ASpInv:
   lregsA's 21 free words x1 x5 x6 x7 x10 .. x17 x18 x19 x20 x22 x25 x28 .. x31, hregsA's 20). Statement changes, all
   forced by the AU fragments: (1) no status word (ASpInv.flags_slotsA s af; frag_RE / frag_X lost it; r2 returns
   any_failed ? 3 : 0): at_headA / at_tdA / at_endA / at_summedA and frame_glueA / frames_glueA / unreached_glueA /
   teardown_glueA / body_glueA lose the [status] binder; rep_loopA loses [status] and [0 <= status <= 1] and is
   stated at run_repeatsD's status 0 (target_runD passes 0, run_repeatsD carries it unchanged). (2) at_summedA pins
   s3 = ShadowA.SHB (frag_S0's post) in place of the 11-15 s8 = ac_cfg. (3) the teardown loops follow the AU places:
   td_desc_loopA from TDO with s6 = V + 192 (frag_TD_head's post), td1_loopA with i, k, &h[i], &h[0] in s2 s3 s4 s6
   and s9 kept, ending at TDT with s3 = k, s6 = V + 192; td2_loopA with i, 16 in s2 s3, s4 s6 s9 kept. Proof-only:
   FL's new premise d_nbits = 0 from l0_dA; TD_head's fpA / sprivA / slots_invA from at_tdA; tr_s1_cases' 1024. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 2 border Require(s) re-pointed at the twin's D17b/ texts, 9 line(s) changed; nothing else differs *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                     (md5         ): rule 2; split partly twinned statements (DUA: Both:DAImg StdioFilesA RTlsA | shared:ModelA | Both:ShadowA StackA ShadowWrA LayoutA; DUA.Sp: Both:ASpFrame ASpInv | shared:ASpPure ASpPureL | Both:ASpTall ASpMach ASpFrags; DslSpec: shared:KitFacts VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD DslZlibDA | Both:SpineStmtA); body whole paths to twinned texts given `Both.`: AsanW.ABase 14, AsanW.AFake_iface 5, AsanW.AFpZone 31, AsanW.AMalloc_iface 10, D6A.FrameOccA 6, DUA.Sp.AFpZoneA 2; `exists (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z20 z21 z24 z25 z28 z29 z30 z31 : word)` -> `exists (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z18 z22 z24 z28 z29 z30 z31 : word)` at l.359; `MS (lregs9A F SPE z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z20 z21 z24 z25 z28 z29 z30 z31)` -> `MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Both.DUA.Sp.ASpInv.lregsA F SPE z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z18 z22 z24 z28 z29 z30 z31)` at l.361. EDITION r2 (g-residue           ,        's        of         the bullets follow the LAID both fragment posts,                       ): the frame loop's VM / library / join bullets over lregsA's 19 words (no s9 word: the both join keeps s11 = 1); the teardown loops with i in s2 and k in s6 (the both code's places, frag_TD_ohead / TD1_body / TD_itail / TD_otail / TD2_head / TD2_body / TD2_tail); at_summedA / rep_loopA with s8 = the config pointer and the both hregsA (frag_S0 / RE / R / T; ASan: s4 = 8208, s8 = the config length); E0's post with s2 and s6 its own; target_run_glueA names the both statement's class-1 free slot (SM1, SpineStmtA l.212). EDITION r4 (      's row 46; rows R-1 .. R-5 to               ): the callers' free class-1 fake slot SM1 is carried down beside class 2 (sm_free1_ownA; frame_glueA, frames_glueA, body_glueA, rep_loopA gain it) for VOP's obj /      arms. EDITION r3 (       's                  on       's row 27, ASpFrags edition 2): E0's post fixes s6 = V + 176 (&V.arena, which S0's first memset reads), so body_glueA's E0 bullet loses that binder and hands `wz (V_A F + 176)` to at_summedA's s6 word: proof only. *)
(*            ((e) the ASan spine, the glue, r0 DRAFT,           ): SpineStmtA.dtarget_run_stmtA (r7) from the
   fragment statements of DUA/Sp/ASpFrags (Section hypotheses here, the proofs at the instantiation) and three laws of
   the library representation (ASpMach.arm_machA's lr_beginA / lr_emptyA / lr_hp_noneA, word for word). The ASan twin
   of DslSpec/SpineGlueU, in the footprint form: every model action is ImplA.implMDA over a footprint that only grows
   (fp_le), the cut-point predicates carry the run's first footprint RNG0 and OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Both.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG.
   Structure as SpineGlueU's: the frame loop (frame_glueA, frames_glueA), the unreached count, the two teardown passes,
   one repeat body, the repeat loop, the target. The pure layer is ASpPureL, the tall facts ASpTall.
          (         's              , U's form): against SpineStmtA r8; FL's arm and VOP's serializer take the exit kit,
   held as [exit_kitA m0] from the entry memory through the loops and re-derived at each frame from at_headA's frame
   relation and MemInvA by the one Section hypothesis [EKP] (ASpFrags.ekit_presA).
              (ArmStmtA r21 / ASpMach r5): the repeat loop, the body and the frame loop carry unw_okA and the saved
   ra = main + 0x174 (dtarget_run_stmtA's r10 pin) down to FL, whose arm 2 builds trrec_okA from them.
             ,         (C-ASan part 2, ASpMach r6; SpineGlueU's B threading): at_headA gains [BudDef.bud_post d]. The
   frames keep it: a VM frame by vf_h / vf_steps, the library frame by bud_pre_bumpA and FL's post, the join by
   sd_pc. The repeat head gets it from its empty slots.
              (ArmStmtA r24, SpineStmtA r11): the caller's free class-2 slot stays free over [ac_fk F] (target_run's
   own fake frame is class 5: sm_free2_ownA); the repeat loop, the body and the frame loop carry it down to FL. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpTall. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpMach. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DriverDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require BudDef.   (* C: the arm budget (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDA := (MD PStateA aptrA DslZlib.zt DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.

(** target_run's own fake frame (class 5), as T files it at the end of [ac_fk] *)
Definition own_fkA (F : actxA) : ablock :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake A_TR_FKC)
    (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC).

Section GlueA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MDA Z.
  Variable zkill_def : zstrm -> deflate_state -> MDA unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDA unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable glob_shzA : mem -> Prop.
  (** the exit path's cells (ArmStmtA's Section Variable), held from target_run's entry memory on and re-derived at each
      frame by [EKP] (U: SpineGlueU's ekit / ekit_pres;                 ) *)
  Variable exit_kitA : mem -> Prop.
  Hypothesis EKP : ekit_presA AI glob_shzA exit_kitA.
  (*         (the release path): the context half of fpA_fpk_minv, from spctx_okA *)
  Local Ltac spk := match goal with H : spctx_okA ?F _ _ |- actx_okA ?F => exact (proj1 H) end.
  (* fpA across fpk: the heap of any MINV / FreedA / EndedA in context (AI_zone does not read its footprint) *)
  Local Ltac fpaz :=
    first [ eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minv AI); [spk| eassumption| | ]
          | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_ok AI); [spk| | | ];
            [ first [ match goal with H : FreedA _ _ _ _ _ _ _ _ |- _ =>
                        let HA := fresh "HA" in pose proof H as (?cz & _ & _ & _ & _ & HA & _); exact HA end
                    | match goal with H : EndedA _ _ _ _ _ _ _ _ |- _ =>
                        let HA := fresh "HA" in pose proof H as (?cz & ?LAz & _ & _ & _ & _ & HA & _); exact HA end
                    | match goal with H : RepHeadA _ _ _ _ _ _ _ |- _ =>
                        let HA := fresh "HA" in pose proof H as (_ & _ & _ & HA & _); exact HA end ]
            | | ] ].

  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation KILL := (z_killD zkill_def zkill_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).

  (** ** the fragments (DUA/Sp/ASpFrags) *)
  Hypotheses (FT : frag_T_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA)
             (FRR : frag_R_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf hp AI glob_shzA)
             (FL0x : frag_L0x_stmtA librep hp AI glob_shzA)
             (FL0 : frag_L0_stmtA librep hp AI glob_shzA)
             (FFL : frag_FL_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA)
             (FJ : frag_J_stmtA librep hp AI glob_shzA)
             (FVOP : frag_VOP_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA)
             (FU0 : frag_U0_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA)
             (FTDh : frag_TD_head_stmtA) (FTDoh : frag_TD_ohead_stmtA)
             (FTD1 : frag_TD1_body_stmtA zkill_def zkill_inf librep hp AI glob_shzA)
             (FTDit : frag_TD_itail_stmtA) (FTDot : frag_TD_otail_stmtA) (FTD2h : frag_TD2_head_stmtA)
             (FTD2 : frag_TD2_body_stmtA zkill_def zkill_inf librep hp AI glob_shzA) (FTD2t : frag_TD2_tail_stmtA)
             (FE0a : frag_E0a_stmtA librep hp AI glob_shzA) (FE0 : frag_E0_stmtA hp AI glob_shzA)
             (FS0 : frag_S0_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf hp AI glob_shzA)
             (FRE : frag_RE_stmtA hp AI glob_shzA) (FX : frag_X_stmtA AI glob_shzA).

  (** ** the library representation's laws (ASpMach.arm_machA's fields, word for word) *)
  Hypothesis LR_BEGIN : forall m d ps (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      begun_okA d -> ps = repeat 0 16%nat -> length (d_h d) = 16%nat ->
      DslZlib.zt_win (d_t d) = arr_make (Z.of_N DslZlib.SC_WIN) 0 ->
      rw_cells psegs m AddrAU.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegs m AddrAU.d_sc_out [C8 (wz (A2 + 16))] ->
      rw_cells psegs m AddrAU.d_sc_dict [C8 (wz (A3 + 16))] -> rw_cells psegs m AddrAU.d_sc_win [C8 (wz (A4 + 16))] ->
      rw_cells psegs m AddrAU.d_fa_ready [C1 (Z_to_bv 8 1)] ->
      rw_cells psegs m AddrAU.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      (exists armed, 0 <= armed < 256 /\ rw_cells psegs m AddrAU.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]) ->
      librep m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [].
  Hypothesis LR_EMPTY : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) ->
      LBL = [] /\ d_blocks d = [].
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.

  (* =================================================================== *)
  (** ** Plumbing *)
  (* =================================================================== *)
  Lemma presFA_reflG : forall F W m, presFA AI F W m m.
  Proof. intros F W m a _ _. split; [reflexivity| intros H; exact H]. Qed.
  Lemma presFA_transG : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha Hc. destruct (H1 a Ha Hc) as [E1 V1]. destruct (H2 a Ha Hc) as [E2 V2].
    split; [congruence| intros H; apply V2; apply V1; exact H].
  Qed.

  Lemma fpA_monoG : forall F RNG RNG', fp_le RNG RNG' -> fpA F RNG -> fpA F RNG'.
  Proof.
    intros F RNG RNG' LE (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    split; [eapply rng_fp_le; eassumption|]. split; [eapply rng_fp_le; eassumption|].
    split; [eapply rng_fp_le; eassumption|]. split; [eapply rng_fp_le; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng_mono; eassumption|].
    split; [eapply rng_fp_le; eassumption|]. split; [eapply rng_fp_le; eassumption|].
    split; eapply rng_fp_le; eassumption.
  Qed.

  Lemma implMDA_evtF : forall {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA A) s Q (P : machine_state -> Prop) ms,
    evtF psegs RNG P ms -> (forall ms', P ms' -> implMDA RNG c s Q ms') -> implMDA RNG c s Q ms.
  Proof. intros A RNG c s Q P ms H K. unfold implMDA in *. eapply implF_evtF; [exact H| exact K]. Qed.

  Lemma glue_bindA : forall {A B} RNG (ma : MDA A) (f : A -> MDA B) (d : DS) s
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG (ma d) s Q1 ms ->
    (forall a d' s' RNG' ms', Q1 (a, d') s' RNG' ms' -> implMDA RNG' (f a d') s' Q ms') ->
    implMDA RNG (bindD ma f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD.
    eapply implMDA_bind; [exact H|]. intros [a d'] s' RNG' ms' HQ. cbn [fst snd]. apply K. exact HQ.
  Qed.
  Lemma glue_getA : forall {B} RNG (f : DS -> MDA B) d s Q ms,
    implMDA RNG (f d d) s Q ms -> implMDA RNG (bindD getD f d) s Q ms.
  Proof.
    intros B RNG f d s Q ms H. unfold bindD, getD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (d, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.
  Lemma glue_modifyA : forall {B} RNG g (f : unit -> MDA B) d s Q ms,
    implMDA RNG (f tt (g d)) s Q ms -> implMDA RNG (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify g) f d) s Q ms.
  Proof.
    intros B RNG g f d s Q ms H. unfold bindD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, modifyD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, g d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.
  Lemma glue_pureA : forall {A B} RNG (h : DS -> A * DS) (f : A -> MDA B) d s Q ms,
    implMDA RNG (f (fst (h d)) (snd (h d))) s Q ms -> implMDA RNG (bindD (pureD h) f d) s Q ms.
  Proof.
    intros A B RNG h f d s Q ms H. unfold bindD, pureD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = h d /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). exact H.
  Qed.
  Lemma glue_retA : forall {A} RNG (a : A) d s (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    evtF psegs RNG (Q (a, d) s RNG) ms -> implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a d) s Q ms.
  Proof. intros A RNG a d s Q ms H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret, retD. apply implMDA_ret. exact H. Qed.
  Lemma glue_modify_endA : forall RNG g d s (Q : unit * DS -> PStateA -> footprint -> machine_state -> Prop) ms,
    evtF psegs RNG (Q (tt, g d) s RNG) ms -> implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify g d) s Q ms.
  Proof. intros RNG g d s Q ms H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, modifyD. apply implMDA_ret. exact H. Qed.

  Lemma frame_hdrD_pureA : @frame_hdrD PStateA aptrA DslZlib.zt DslZlib.zobj = pureD hdr_dA.
  Proof. reflexivity. Qed.

  Lemma dconstA_eq : forall K (d d' : DS), dconstA K d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_repeats d' = d_repeats d -> d_terse d' = d_terse d -> d_step_max d' = d_step_max d ->
    dconstA K d'.
  Proof. intros K d d' (A1 & A2 & A3 & A4 & A5) E1 E2 E3 E4 E5. unfold dconstA. rewrite E1, E2, E3, E4, E5. auto. Qed.
  Lemma pkeepA_dconst : forall K d0 d, pkeepA d0 d -> dconstA K d0 -> dconstA K d.
  Proof. intros K d0 d [A1 A2 A3 A4 A5 A6 A7 A8] HK. eapply dconstA_eq; [exact HK| ..]; assumption. Qed.

  (** the context facts the loops use *)
  Lemma spctx_VA : forall F K SPE, spctx_okA F K SPE -> 0 <= V_A F /\ V_A F + 576 <= 2^64.
  Proof.
    intros F K SPE (AOK & _). unfold actx_okA in AOK. decompose [and] AOK. unfold A_V_SIZE in *. lia.
  Qed.
  Lemma spctx_inputsA : forall F K SPE, spctx_okA F K SPE ->
    inputs_okA (k_cfg K) (k_prog K) /\ 1 <= k_repeats K <= 4 /\ step_max_okA (k_step_max K).
  Proof.
    intros F K SPE (AOK & OWN & ES1 & ESP & SPE16 & LOS & SP0 & SAB & BC1 & BC2 & BC3 & BSZ & B8 & FPG & FCF & REP & SM).
    assert (0 <= zlength (k_cfg K)) by (unfold zlength; lia). assert (0 <= zlength (k_prog K)) by (unfold zlength; lia).
    split; [constructor; [exact FCF| exact FPG| lia| lia]|]. split; [exact REP| exact SM].
  Qed.

  (** the program bytes: a cursor inside the program means a non-empty program *)
  Lemma d_prog_sd_stepsA : forall (d : DS) n, d_prog (sd_steps d n) = d_prog d.
  Proof. reflexivity. Qed.

  (** every slot empty: V's 16 address words are 0 (vm_rel's [hs_rel] + the nullness law) *)
  Lemma pws_emptyA : forall n (cs : list (Z * Z * Z)),
    hs_rel hp (repeat h_empty n) cs -> map (fun x : Z * Z * Z => snd (fst x)) cs = repeat 0 n.
  Proof.
    intros n. induction n as [|n IH]; intros [|[[k p] mm] cs] HS; cbn in HS |- *; try tauto.
    destruct HS as [(_ & Hp & _ & _) HS']. f_equal; [apply (proj1 (LR_HP_NONE p)); exact Hp| apply IH; auto].
  Qed.

  (** BegunA (R's exit) and the facts dsl_begin's model leaves (ASpTall.rinitD_TA) make MemInvA *)
  Lemma Begun_MemInvA : forall F RNG d st m, fpA F RNG -> BegunA hp AI glob_shzA F RNG d st m ->
    slots_emptyA d -> d_blocks d = [] ->
    DslZlib.zt_heads (d_t d) = [] -> DslZlib.zt_ibufs (d_t d) = [] -> DslZlib.zt_ihdr (d_t d) = 0 -> 1 <= DslZlib.zt_next_hid (d_t d) ->
    DslZlib.zt_in_ok (d_t d) = true -> DslZlib.zt_out_ok (d_t d) = true -> DslZlib.zt_dict_ok (d_t d) = true ->
    DslZlib.zt_win_ok (d_t d) = true ->
    DslZlib.zt_win (d_t d) = arr_make (Z.of_N DslZlib.SC_WIN) 0 -> MINV F RNG d st m.
  Proof.
    intros F RNG d st m FP HBG HSE HBL HZ1 HZ2 HZ3 HZ4 HO1 HO2 HO3 HO4 HW.
    destruct HBG as (c & LA & armed & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & V & VR & WF & AC & EA & ELA & HP & R1 & R2 & R3 & R4
                     & Ha & ARM & FA & IH & SI & SO & SD & SW & SZV & B & VHU).
    destruct B as (errv & AEF & SOF & BP & BC & I1 & I2 & I3 & ER & UP & MI & STK & AU & RTC & SZ0 & SW0 & GLOB & GLOBS & SHWD & PENVm).
    assert (LR : librep m d (pws c) LA []).
    { rewrite ELA. apply (LR_BEGIN m d (pws c) p1 p2 p3 p4 A1 A2 A3 A4).
      - split; [| auto]. unfold slots_emptyA in HSE. rewrite HSE, repeatN_repeat. apply Forall_forall. intros e He.
        apply repeat_spec in He. exact He.
      - assert (HS : hs_rel hp (d_h d) (mv_h c)) by (unfold vm_rel in VR; decompose [and] VR; assumption).
        unfold slots_emptyA in HSE. rewrite HSE, repeatN_repeat in HS. change (N.to_nat 16) with 16%nat in HS. unfold pws.
        exact (pws_emptyA 16 (mv_h c) HS).
      - exact (vw_h_len _ WF).
      - exact HW.
      - exact SI.
      - exact SO.
      - exact SD.
      - exact SW.
      - exact FA.
      - exact IH.
      - exact R4.
      - exists armed. split; [exact Ha| exact ARM]. }
    exists c, LA, [], errv. rewrite app_nil_r.
    split; [exact V|]. split; [exact VR|]. split; [exact WF|]. split; [exact AC|].
    split.
    { split; [exact HO1|]. split; [exact HO2|]. split; [exact HO3|]. split; [exact HO4|].
      exists [], p1, p2, p3, p4, A1, A2, A3, A4, (repeat (Z_to_bv 8 0) (Z.to_nat 8192)), (repeat (Z_to_bv 8 0) (Z.to_nat 16384)),
        (repeat (Z_to_bv 8 0) (Z.to_nat 32768)).
      split; [exact ELA|]. split; [exact SI|]. split; [exact SO|]. split; [exact SD|]. split; [exact SW|].
      split; [exact R1|]. split; [exact R2| exact R3]. }
    split; [exact HP|]. split; [exact LR|]. split; [exact AEF|]. split; [exact SOF|]. split; [exact BP|]. split; [exact BC|].
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact ER|]. split; [exact UP|]. split; [exact MI|].
    split; [exact STK|]. split; [exact AU|]. split; [exact RTC|]. split; [exact SZ0|]. split; [exact SW0|].
    split; [exact SZV|]. split; [exact GLOB|]. split; [exact VHU|].
    split; [exact PENVm| exact (ASpKitB.penvA_rng_of_fpA F RNG FP)].
  Qed.

  (** at the end of teardown the library holds no block *)
  Lemma MemInv_emptyA : forall F RNG d st m, MINV F RNG d st m -> slots_emptyA d -> d_blocks d = [].
  Proof.
    intros F RNG d st m (c & LA & LBL & errv & _ & _ & _ & _ & _ & _ & LR & _) HSE.
    exact (proj2 (LR_EMPTY m d (pws c) LA LBL LR (slots_emptyA_kinds d HSE))).
  Qed.

  (* =================================================================== *)
  (** ** The frame loop *)
  (* =================================================================== *)
  Definition loop_pcA (d : DS) : Z := if d_pc d <? zlength (d_prog d) then A_TR_LOOP else A_TR_TD.

  (** "at the loop head for D-state [d]": the loop's registers, the invariants, the frame kept since [m0], the footprint
      grown from the run's first one [RNG0] *)
  Definition at_headA (F : actxA) (K : spconst) (SPE : Z) (sv : svregs) (af : bool) (rep nb : Z)
      (RNG0 : footprint) (m0 : mem) (d : DS) (st : PStateA) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32)
           (m : mem) (s : trslotsA),
      ms = MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR (wz (loop_pcA d)) fc None m
              (seg_rom psegs)
      /\ frm0 fc /\ MINV F RNG d st m /\ sprivA F SPE s sv m /\ slots_invA F K s /\ flags_slotsA s af /\ ta_rep s = rep
      /\ PRES F SPE m0 m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG /\ LInvA nb d /\ dconstA K d
      /\ BudDef.bud_post d.   (* C: the arm budget at the loop head (       , SpineGlueU's B threading) *)

  (** C: the budget reads only the slots and d_steps; the empty slots of a fresh repeat meet any bound *)
  Lemma nthN_repeat_sameA : forall {A} (x : A) n i, nthN i (repeat x n) x = x.
  Proof. intros A x n. induction n as [|n IH]; intros i; cbn; [reflexivity|]. destruct (i =? 0)%N; [reflexivity| apply IH]. Qed.
  Lemma dbud_slots_emptyA : forall B (d : DS), slots_emptyA d -> BudDef.dbud B d.
  Proof.
    intros B d HSE i z ds Hi. unfold slots_emptyA in HSE. rewrite HSE, repeatN_repeat, nthN_repeat_sameA in Hi.
    discriminate Hi.
  Qed.
  (**                  , AN UNBUILT LABELLED TRIAL EDITION (the dsk_blk carrier;             's word B2; the Both twin
      of DUA/Sp/SpineGlueA's edition         , by hand): bud_pre / bud_post carry BlkDef.dblk as their last conjunct:
      the empty slots meet it, and it reads only the slots. Three proof spots follow the new conjunct; one new lemma
      (dblk_slots_emptyA); no statement changes. *)
  Lemma dblk_slots_emptyA : forall (d : DS), slots_emptyA d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkDef.dblk d.
  Proof.
    intros d HSE i z ds Hi. unfold slots_emptyA in HSE. rewrite HSE, repeatN_repeat, nthN_repeat_sameA in Hi.
    discriminate Hi.
  Qed.
  Lemma bud_post_sameA : forall (d d' : DS), d_h d' = d_h d -> d_steps d' = d_steps d -> BudDef.bud_post d ->
    BudDef.bud_post d'.
  Proof.
    intros d d' EH ES H. unfold BudDef.bud_post in *. destruct H as [H HK]. rewrite ES.
    split; [eapply BudDef.dbud_eqh; [exact H| exact EH]
           | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkDef.dblk_eqh d d' HK EH)].
  Qed.
  Lemma bud_pre_bumpA : forall (d d2 : DS), d_h d2 = d_h d -> d_steps d2 = d_steps d -> 0 <= d_steps d ->
    BudDef.bud_post d -> BudDef.bud_pre (sd_steps d2 (d_steps d2 + 1)).
  Proof.
    intros d d2 EH ES H0 H. unfold BudDef.bud_pre, BudDef.bud_post in *. destruct H as [H HK]. cbn [d_steps sd_steps]. split; [lia|].
    replace (d_steps d2 + 1 - 1) with (d_steps d) by lia.
    split; [eapply BudDef.dbud_eqh; [exact H|]; cbn; exact EH|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkDef.dblk_eqh; [exact HK|]. cbn. exact EH.
  Qed.

  (** one live frame *)
  Lemma frame_glueA : forall F K SPE sv af rep nb RNG0 m0 d st RNG ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 2 ->   (* r24: FL's arm *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 1 ->   (* r4: VOP's obj /      arms (      's row 46) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.loop_live d = true -> at_headA F K SPE sv af rep nb RNG0 m0 d st RNG ms -> exit_kitA m0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.unw_okA F SPE sv -> bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv1 sv) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_MAIN_TR_RA ->   (* r21: FL's arm 2 *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.frame_iterD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa TGT d) st
      (fun r st' RNG' ms' => at_headA F K SPE sv af rep nb RNG0 m0 (snd r) st' RNG' ms'
                             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget (snd r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d + 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_step_max (snd r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_step_max d) ms.
  Proof.
    intros F K SPE sv af rep nb RNG0 m0 d st RNG ms HC FP0 RV SM2 SM1 Hlive
      (x1 & x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x22 & x25 & x28 & x29 & x30 & x31 & FR & fc & m & s
       & -> & Hfc & HM & HS & HSI & HF & HR & HP & LE & HLI & HK & HBUD) EK0 UW RAM.
    assert (FP : fpA F RNG) by (fpaz; [exact LE| exact FP0]).
    pose proof (l0_factsA nb d HLI Hlive) as LF. cbv zeta in LF.
    destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16
                    & B17 & B18 & B19 & B20 & B21 & B22).
    assert (HK2 : dconstA K (snd (l0_dA d))) by (eapply dconstA_eq; [exact HK| ..]; assumption).
    pose proof (vw_cur _ (di_wf _ (li_dinv _ _ HLI))) as Hcur.
    unfold loop_pcA. replace (d_pc d <? zlength (d_prog d)) with true by (symmetry; apply Z.ltb_lt; lia).
    (* the machine runs the loop head (silent) *)
    pose proof (FL0 F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
                  HC FP HM HS HK Hlive Hvr) as EV.
    rewrite (surjective_pairing (l0_dA d)) in EV. cbv beta iota zeta in EV.
    eapply implMDA_evtF; [exact EV|].
    intros ms2 (y1 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m2 & -> & _ & HM2 & HS2 & HP2).
    clear EV.
    assert (EK2 : exit_kitA m2)
      by exact (ekit_MemInvA librep hp AI glob_shzA exit_kitA EKP _ _ _ _ _ _ _ (presFA_transG _ _ _ _ _ HP HP2) HM2 EK0).
    (* the model: header, budget *)
    unfold frame_iterD. rewrite frame_hdrD_pureA. apply glue_pureA. apply glue_modifyA.
    replace (sd_budget (sd_nbits (snd (hdr_dA d)) 0) (d_budget (snd (hdr_dA d)) + 1)) with (snd (l0_dA d))
      by (rewrite l0_dA_eq; reflexivity).
    replace (fst (hdr_dA d)) with (fst (l0_dA d)) by (rewrite l0_dA_eq; reflexivity).
    change DSL_OP_VM with 255.
    eapply (glue_bindA RNG _ _ _ st
              (fun r st' RNG' ms' => exists (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z22 z25 z28 z29 z30 z31 : word)
                   FR' fc' m' s',
                 ms' = MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z22 z25 z28 z29 z30 z31) FR' (wz A_TR_JOIN)
                          fc' None m' (seg_rom psegs)
                 /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivA F SPE s' sv m' /\ slots_invA F K s' /\ flags_slotsA s' af
                 /\ ta_rep s' = rep /\ PRES F SPE m0 m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG'
                 /\ LInvA nb (sd_pc (snd r) (d_fe (snd r))) /\ d_budget (snd r) = d_budget d + 1 /\ d_step_max (snd r) = d_step_max d
                 /\ dconstA K (snd r) /\ BudDef.bud_post (snd r))).
    - destruct (Z.eqb_spec (fst (l0_dA d)) 255) as [E255|NE255].
      + (* a VM frame *)
        rewrite E255. eapply implMDA_mono.
        * eapply implMDA_tallS; [| apply dsl_vopD_vfTA].
          eapply (FVOP F K SPE RNG (snd (l0_dA d)) st m2 s sv); try eassumption.
        * intros [u d3] st' RNG' ms'
            ((LE3 & z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z19 & z20 & z22 & z25 & z28 & z29 & z30 & z31
              & FR' & fc' & m' & s' & -> & Hfc' & HM3 & HS3 & HSI3 & HP3 & HFP3 & HR3) & V3).
          cbn [fst snd] in *.
          pose proof (vop_factsA nb d d3 HLI Hlive V3) as (L3 & C1 & C2 & C3 & C4 & C5 & C6).
          exists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z22, z25, z28, z29, z30, z31, FR', fc', m', s'.
          split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM3|]. split; [exact HS3|]. split; [exact HSI3|].
          split; [apply HFP3; exact HF|]. split; [rewrite HR3; exact HR|].
          split; [eapply presFA_transG; [exact HP| eapply presFA_transG; [exact HP2| exact HP3]]|].
          split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE| exact LE3]|].
          split; [exact L3|]. split; [exact C1|]. split; [exact C2|]. split; [eapply dconstA_eq; [exact HK| ..]; assumption|].
          (* C: a VM frame moves neither the slots nor d_steps *)
          eapply (bud_post_sameA d d3); [rewrite (vf_h _ _ _ _ _ V3); exact B15| rewrite (vf_steps _ _ _ _ _ V3); exact B7
                                         | exact HBUD].
      + (* a library frame *)
        pose proof (fl_preA nb d HLI Hlive) as (P1 & P2 & P3 & P4 & P5 & P6). cbv zeta in P1.
        eapply implMDA_mono.
        * eapply (FFL F K SPE RNG (snd (l0_dA d)) st m2 s sv (fst (l0_dA d))); try eassumption.
          -- (* AU: the inlined arm's d_nbits = 0 (L0's nbits := 0) *)
             rewrite l0_dA_eq. reflexivity.
          -- split; [exact P6|]. rewrite d_prog_sd_stepsA, B3. lia.
          -- (* C: the arm budget's headroom, from the loop head's bound *)
             eapply (bud_pre_bumpA d); [exact B15| exact B7| pose proof (vw_steps _ (di_wf _ (li_dinv _ _ HLI))); lia
                                       | exact HBUD].
        * intros [u d3] st' RNG' ms'
            (LE3 & z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z19 & z20 & z22 & z25 & z28 & z29 & z30 & z31 & FR' & fc' & m'
             & -> & Hfc' & HM3 & HS3 & HP3 & FR3 & BU3).
          cbn [fst snd] in *.
          pose proof (fl_factsA nb d _ d3 HLI Hlive FR3) as (L3 & C1 & C2 & C3 & C4 & C5 & C6).
          exists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z22, z25, z28, z29, z30, z31, FR', fc', m', s.
          split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM3|]. split; [exact HS3|]. split; [exact HSI|].
          split; [exact HF|]. split; [exact HR|].
          split; [eapply presFA_transG; [exact HP| eapply presFA_transG; [exact HP2| exact HP3]]|].
          split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE| exact LE3]|].
          split; [exact L3|]. split; [exact C1|]. split; [exact C2|]. split; [eapply dconstA_eq; [exact HK| ..]; assumption| exact BU3].
    - (* the join: pc := frame_end (silent) *)
      intros [] d3 st' RNG' ms'
        (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z19 & z20 & z22 & z25 & z28 & z29 & z30 & z31 & FR' & fc'
         & m' & s' & -> & Hfc' & HM3 & HS3 & HSI3 & HF3 & HR3 & HP3 & LE3 & L3 & C1 & C2 & HK3 & BU3).
      cbn [fst snd]. apply glue_modify_endA.
      assert (FP3 : fpA F RNG') by (fpaz; [exact LE3| exact FP0]).
      pose proof (FJ F K SPE RNG' d3 st' m' s' sv z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z22 z25 z28 z29 z30 z31
                    FR' fc' HC FP3 HM3 HS3 HK3) as EV.
      eapply evtF_mono; [exact EV|]. intros ms4 (m4 & -> & HM4 & HS4 & HP4).
      split; [| cbn; auto].
      exists z1, z5, z6, z7, (wz (zlength (d_prog d3))), (wz (d_fe d3)), z12, z13, z14, z15, z16, z17, z18, z19, z20, z22, z25, z28, z29, z30, z31,
        FR', fc', m4, s'.
      split; [unfold loop_pcA; cbn; reflexivity|]. split; [exact Hfc'|]. split; [exact HM4|]. split; [exact HS4|].
      split; [exact HSI3|]. split; [exact HF3|]. split; [exact HR3|].
      split; [eapply presFA_transG; [exact HP3| exact HP4]|]. split; [exact LE3|]. split; [exact L3|].
      split; [eapply dconstA_eq; [exact HK3| ..]; reflexivity|].
      eapply (bud_post_sameA d3); [reflexivity| reflexivity| exact BU3].
  Qed.

  (** the frame loop: fuel exact; ends with the loop dead, the head shape kept *)
  Lemma frames_glueA : forall fuel F K SPE sv af rep nb RNG0 m0 d st RNG ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 1 ->
    Z.of_nat fuel = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_step_max d - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    at_headA F K SPE sv af rep nb RNG0 m0 d st RNG ms -> exit_kitA m0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.unw_okA F SPE sv -> bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv1 sv) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_MAIN_TR_RA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.run_framesD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa TGT fuel d) st
      (fun r st' RNG' ms' => at_headA F K SPE sv af rep nb RNG0 m0 (snd r) st' RNG' ms' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.loop_live (snd r) = false) ms.
  Proof.
    induction fuel as [|f IH]; intros F K SPE sv af rep nb RNG0 m0 d st RNG ms HC FP0 RV SM2 SM1 Hfuel HA EK0 UW RAM;
      cbn [run_framesD]; apply glue_getA.
    - destruct (loop_live d) eqn:E.
      + exfalso. unfold loop_live in E. apply andb_prop in E. destruct E as [_ E]. apply Z.ltb_lt in E. cbn in Hfuel. lia.
      + apply glue_retA. apply evtF_done. cbn [fst snd]. auto.
    - destruct (loop_live d) eqn:E.
      + eapply glue_bindA; [apply frame_glueA; [exact HC| exact FP0| exact RV| exact SM2| exact SM1| exact E| exact HA| exact EK0| exact UW
                                                | exact RAM]|].
        intros [] d1 st1 RNG1 ms1 (HA1 & HB1 & HS1). cbn [fst snd] in *.
        apply IH; [exact HC| exact FP0| exact RV| exact SM2| exact SM1| lia| exact HA1| exact EK0| exact UW| exact RAM].
      + apply glue_retA. apply evtF_done. cbn [fst snd]. auto.
  Qed.

  (** "at the teardown's entry for D-state [d]" *)
  Definition at_tdA (F : actxA) (K : spconst) (SPE : Z) (sv : svregs) (af : bool) (rep : Z)
      (RNG0 : footprint) (m0 : mem) (d : DS) (st : PStateA) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32)
           (m : mem) (s : trslotsA),
      ms = MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR (wz A_TR_TD) fc None m
              (seg_rom psegs)
      /\ frm0 fc /\ MINV F RNG d st m /\ sprivA F SPE s sv m /\ slots_invA F K s /\ flags_slotsA s af /\ ta_rep s = rep
      /\ PRES F SPE m0 m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG /\ dinv d /\ dconstA K d.

  (** dsl_unreached: either the cursor already left the payload (no machine code) or the budget ran out (L0x, then U0) *)
  Lemma unreached_glueA : forall F K SPE sv af rep nb RNG0 m0 d st RNG ms,
    spctx_okA F K SPE -> fpA F RNG0 -> loop_live d = false ->
    at_headA F K SPE sv af rep nb RNG0 m0 d st RNG ms ->
    implMDA RNG (dsl_unreachedD psa_so set_so_psa TGT d) st
      (fun r st' RNG' ms' => at_tdA F K SPE sv af rep RNG0 m0 (snd r) st' RNG' ms' /\ pkeepA d (snd r)) ms.
  Proof.
    intros F K SPE sv af rep nb RNG0 m0 d st RNG ms HC FP0 Hdead
      (x1 & x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x22 & x25 & x28 & x29 & x30 & x31 & FR & fc & m & s
       & -> & Hfc & HM & HS & HSI & HF & HR & HP & LE & HLI & HK & _).
    assert (FP : fpA F RNG) by (fpaz; [exact LE| exact FP0]).
    pose proof (li_dinv _ _ HLI) as Hd. pose proof (di_wf _ Hd) as W.
    unfold loop_pcA. destruct (Z.ltb_spec (d_pc d) (zlength (d_prog d))) as [Hlt|Hge].
    - (* budget exhausted: L0x then U0 *)
      assert (Hbud : d_step_max d <= d_budget d).
      { unfold loop_live in Hdead. rewrite (proj2 (Z.ltb_lt _ _) Hlt) in Hdead. cbn in Hdead. apply Z.ltb_ge in Hdead. exact Hdead. }
      assert (Hvr : vroomA d).
      { destruct HLI as [Hd' Hnb Hsm Han Hob Hnc Hnf]. destruct W. unfold vroomA, FRAME_OUT_A in *. lia. }
      eapply implMDA_evtF; [apply (FL0x F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31
                                     FR fc); assumption|].
      intros ms1 ->.
      eapply implMDA_mono.
      + eapply implMDA_tallS; [| apply (dsl_unreachedD_TA RESV zstepD zkill_def zkill_inf zser_def zser_inf nb); [exact HLI| exact Hdead]].
        eapply (FU0 F K SPE RNG d st m s sv); eassumption.
      + intros [u d'] st' RNG' ms'
          ((LE' & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y22 & y25 & y28 & y29 & y30 & y31 & FR' & fc'
            & m' & s' & -> & Hfc' & HM' & HS' & HSI' & HP' & HFP' & HR') & Hd' & UK).
        cbn [fst snd] in *.
        split; [| destruct UK; constructor; assumption].
        exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y22, y25, y28, y29, y30, y31, FR', fc', m', s'.
        split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM'|]. split; [exact HS'|]. split; [exact HSI'|].
        split; [apply HFP'; exact HF|]. split; [rewrite HR'; exact HR|].
        split; [eapply presFA_transG; [exact HP| exact HP']|]. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE| exact LE']|].
        split; [exact Hd'|]. destruct UK. eapply dconstA_eq; [exact HK| ..]; assumption.
    - (* the cursor left the payload: the model's test returns at once *)
      unfold dsl_unreachedD. apply glue_getA.
      rewrite (proj2 (Z.leb_le _ _) Hge). apply glue_retA. apply evtF_done. cbn [fst snd]. split; [| apply pkeepA_refl].
      exists x1, x5, x6, x7, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x22, x25, x28, x29, x30, x31, FR, fc, m, s.
      repeat (split; [first [reflexivity| eassumption]|]). exact HK.
  Qed.

  (* =================================================================== *)
  (** ** Teardown *)
  (* =================================================================== *)
  #[local] Abbreviation TD1BODY k := (fun i : N => bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.handle_at i) (fun e => if h_kind e =? k then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear KILL i else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt)).

  (** the inner loop of the first teardown pass, from slot [i] with [cnt] slots to go *)
  Lemma td1_loopA : forall cnt F K SPE sv RNG0 m0 (k i : Z) acc d st RNG
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word) FR fc m s,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG0 RNG -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i -> 1 <= k <= 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> MINV F RNG d st m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m -> PRES F SPE m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.dconstA K d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux cnt (Z.to_N i) (TD1BODY k) acc d) st
      (fun r st' RNG' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y25 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 (wz k) y20 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + 192)) y25 y28 y29 y30 y31)
                    FR' (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TDT) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m' /\ PRES F SPE m0 m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG0 RNG'
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (snd r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.pkeepA d (snd r))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz k) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + 192 + 24 * i))
                                                         (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + 192)) x25 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TD1) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    induction cnt as [|cnt IH]; intros F K SPE sv RNG0 m0 k i acc d st RNG x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31
      FR fc m s HC FP0 LE Hcnt Hsum Hi Hk Hfc HM HS HP Hd HK; [lia|].
    assert (FP : fpA F RNG) by (fpaz; [exact LE| exact FP0]).
    pose proof (spctx_VA F K SPE HC) as (HV0 & HV1).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux]. eapply glue_bindA.
    - eapply (FTD1 F K SPE RNG d st m s sv k i); try eassumption. lia.
    - intros e d1 st1 RNG1 ms1
        (LE1 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR' & fc' & m' & -> & Hfc'
         & HM1 & HS1 & HP1 & Hd1 & TR1).
      cbn [fst snd] in *. pose proof (td1_relA_pkeep _ _ _ _ TR1) as [PK1 L1].
      eapply implMDA_evtF; [apply (FTDit F SPE RNG1 k i); lia|]. intros ms2 ->.
      replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
      destruct cnt as [|cnt'].
      + (* that was the last slot *)
        replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux]. apply glue_retA. apply evtF_done.
        cbn [fst snd]. replace (i + 1) with 16 by lia.
        exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, (wz 16), (wz (V_A F + 192 + 24 * 16)), x25, y28, y29, y30, y31,
          FR', fc', m'.
        split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM1|]. split; [exact HS1|].
        split; [eapply presFA_transG; [exact HP| exact HP1]|]. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE| exact LE1]|].
        split; [exact Hd1| exact PK1].
      + replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
        eapply implMDA_mono; [eapply (IH F K SPE sv RNG0 m0 k (i + 1)); try eassumption; try lia|].
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE| exact LE1]. }
        { eapply presFA_transG; [exact HP| exact HP1]. }
        { eapply pkeepA_dconst; [exact PK1| exact HK]. }
        intros [l d2] st2 RNG2 ms3
          (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z20 & z25 & z28 & z29 & z30 & z31 & FR2 & fc2 & m2 & -> & Hfc2
           & HM2 & HS2 & HP2 & LE2 & Hd2 & PK2).
        cbn [fst snd] in *.
        exists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z18, z20, z25, z28, z29, z30, z31, FR2, fc2, m2.
        repeat (split; [first [reflexivity| eassumption]|]). eapply pkeepA_trans; [exact PK1| exact PK2].
  Qed.

  (** the first pass: kinds k, k-1, .., 1, from the outer head (a0 = k); ends at the second pass's head *)
  Lemma td_desc_loopA : forall k F K SPE sv RNG0 m0 d st RNG
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x25 x28 x29 x30 x31 : word) FR fc m s,
    spctx_okA F K SPE -> fpA F RNG0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG -> (1 <= k <= 64)%nat ->
    frm0 fc -> MINV F RNG d st m -> sprivA F SPE s sv m -> PRES F SPE m0 m -> dinv d -> dconstA K d ->
    implMDA RNG (clear_kinds_descD TGT k d) st
      (fun r st' RNG' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
                    FR' (wz A_TR_TD2I) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivA F SPE s sv m' /\ PRES F SPE m0 m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG'
           /\ dinv (snd r) /\ pkeepA d (snd r))
      (MS (lregsA F SPE x1 x5 x6 x7 (wz (Z.of_nat k)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (V_A F + 192)) x25 x28 x29 x30 x31)
          FR (wz A_TR_TDO) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros F K SPE sv RNG0 m0 d st RNG x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x25 x28 x29 x30 x31
      FR fc m s HC FP0 LE Hk Hfc HM HS HP Hd HK; [lia|].
    cbn [clear_kinds_descD].
    (* the outer head (AU): i := 0 (s2), s3 := k, s4 := s6 = &V.h[0] *)
    eapply implMDA_evtF; [apply (FTDoh F SPE RNG (Z.of_nat (S k)) m x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x25 x28 x29 x30 x31
                                    FR fc)|].
    intros ms1 ->.
    set (PI := fun (d1 : DS) st' RNG' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y25 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 (wz (Z.of_nat (S k))) y20 (wz (V_A F + 192))
                            y25 y28 y29 y30 y31)
                    FR' (wz A_TR_TDT) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ MINV F RNG' d1 st' m' /\ sprivA F SPE s sv m' /\ PRES F SPE m0 m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG' /\ dinv d1 /\ pkeepA d d1).
    eapply (glue_bindA RNG _ _ _ st (fun r => PI (snd r))).
    - (* clear_kindD (S k): the inner loop then ret *)
      unfold clear_kindD. cbn [dtD_limits dtD_kill zlib_targetDA zlib_targetD]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep.
      eapply (glue_bindA RNG _ _ _ st (fun r => PI (snd r))).
      + change 0%N with (Z.to_N 0). subst PI.
        (* AU: s4 = &h[0 + 0] and s6 = &h[0] are the same word; only s4 is the cursor *)
        pose proof (td1_loopA (N.to_nat (DSL_HANDLES Lz)) F K SPE sv RNG0 m0 (Z.of_nat (S k)) 0 [] d st RNG
                      x1 x5 x6 x7 (wz (Z.of_nat (S k))) x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 FR fc m s) as TL.
        rewrite (Z.mul_0_r 24), (Z.add_0_r (V_A F + 192)) in TL.
        apply TL; try eassumption; cbn; lia.
      + intros l d1 st1 RNG1 ms1 H1. apply glue_retA. apply evtF_done. exact H1.
    - subst PI. intros [] d1 st1 RNG1 ms1
        (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y20 & y25 & y28 & y29 & y30 & y31 & FR' & fc' & m' & -> & Hfc'
         & HM1 & HS1 & HP1 & LE1 & Hd1 & PK1).
      cbn [fst snd] in *.
      eapply implMDA_evtF; [apply (FTDot F SPE RNG1 (Z.of_nat (S k))); lia|]. intros ms2 ->.
      destruct k as [|k'].
      + (* k = 1: on to the second pass *)
        cbn [clear_kinds_descD]. apply glue_retA. apply evtF_done. cbn [fst snd Z.of_nat Pos.of_succ_nat Z.ltb Z.compare Pos.compare].
        exists y1, y5, y6, y7, (wz (1 - 1)), y11, y12, y13, y14, y15, y16, y17, y18, (wz 1), y20, (wz (V_A F + 192)), y25, y28, y29, y30,
          y31, FR', fc', m'.
        repeat (split; [first [reflexivity| eassumption]|]). exact PK1.
      + replace (1 <? Z.of_nat (S (S k'))) with true by (symmetry; apply Z.ltb_lt; lia).
        replace (Z.of_nat (S (S k')) - 1) with (Z.of_nat (S k')) by lia.
        eapply implMDA_mono; [eapply (IH F K SPE sv RNG0 m0 d1 st1 RNG1); try eassumption; [lia| eapply pkeepA_dconst; [exact PK1| exact HK]]|].
        intros [u d2] st2 RNG2 ms4
          (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z19 & z20 & z22 & z25 & z28 & z29 & z30 & z31 & FR2 & fc2 & m2
           & -> & Hfc2 & HM2 & HS2 & HP2 & LE2 & Hd2 & PK2).
        cbn [fst snd] in *.
        exists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z22, z25, z28, z29, z30, z31, FR2, fc2, m2.
        repeat (split; [first [reflexivity| eassumption]|]). eapply pkeepA_trans; [exact PK1| exact PK2].
  Qed.

  (** the second pass: clear every slot; afterwards every slot is the empty entry *)
  Lemma td2_loopA : forall cnt F K SPE sv RNG0 m0 (i : Z) acc d st RNG
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31 : word) FR fc m s,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG0 RNG -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> MINV F RNG d st m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m -> PRES F SPE m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.dconstA K d ->
    length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) = 16%nat -> (forall j, (j < Z.to_N i)%N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux cnt (Z.to_N i) (fun j => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear KILL j) acc d) st
      (fun r st' RNG' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 (wz 16) x20 x22 x25 y28 y29 y30 y31)
                    FR' (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_END) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m' /\ PRES F SPE m0 m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG0 RNG'
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (snd r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.pkeepA d (snd r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.slots_emptyA (snd r))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz 16) x20 x22 x25 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_TD2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    induction cnt as [|cnt IH]; intros F K SPE sv RNG0 m0 i acc d st RNG x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x25 x28 x29 x30 x31
      FR fc m s HC FP0 LE Hcnt Hsum Hi Hfc HM HS HP Hd HK Hlen Hbelow; [lia|].
    assert (FP : fpA F RNG) by (fpaz; [exact LE| exact FP0]).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux]. eapply glue_bindA.
    - eapply (FTD2 F K SPE RNG d st m s sv i); try eassumption. lia.
    - intros e d1 st1 RNG1 ms1
        (LE1 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR' & fc' & m' & -> & Hfc'
         & HM1 & HS1 & HP1 & Hd1 & HR1).
      cbn [fst snd] in *. pose proof (hclear_relA_pkeep _ _ _ HR1) as (PK1 & L1 & S1 & S2).
      assert (Hbelow1 : forall j, (j < Z.to_N (i + 1))%N -> nthN j (d_h d1) h_empty = h_empty).
      { intros j Hj. destruct (N.eq_dec j (Z.to_N i)) as [->|NE]; [exact S1|]. rewrite (S2 _ NE). apply Hbelow. lia. }
      eapply implMDA_evtF; [apply (FTD2t F SPE RNG1 i); lia|]. intros ms2 ->.
      replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
      destruct cnt as [|cnt'].
      + replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep_aux]. apply glue_retA. apply evtF_done.
        cbn [fst snd]. replace (i + 1) with 16 in * by lia.
        exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, (wz 16), y28, y29, y30, y31, FR', fc', m'.
        split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM1|]. split; [exact HS1|].
        split; [eapply presFA_transG; [exact HP| exact HP1]|]. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE| exact LE1]|].
        split; [exact Hd1|]. split; [exact PK1|].
        apply slots_emptyA_of; [rewrite L1; exact Hlen|]. intros j Hj. apply Hbelow1. lia.
      + replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
        eapply implMDA_mono; [eapply (IH F K SPE sv RNG0 m0 (i + 1)); try eassumption; try lia|].
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE| exact LE1]. }
        { eapply presFA_transG; [exact HP| exact HP1]. }
        { eapply pkeepA_dconst; [exact PK1| exact HK]. }
        intros [l d2] st2 RNG2 ms3
          (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z28 & z29 & z30 & z31 & FR2 & fc2 & m2 & -> & Hfc2
           & HM2 & HS2 & HP2 & LE2 & Hd2 & PK2 & SE2).
        cbn [fst snd] in *.
        exists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z18, z28, z29, z30, z31, FR2, fc2, m2.
        repeat (split; [first [reflexivity| eassumption]|]). split; [eapply pkeepA_trans; [exact PK1| exact PK2]| exact SE2].
  Qed.

  (** "at dsl_end's entry for D-state [d]", every slot empty *)
  Definition at_endA (F : actxA) (K : spconst) (SPE : Z) (sv : svregs) (af : bool) (rep : Z)
      (RNG0 : footprint) (m0 : mem) (d : DS) (st : PStateA) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32)
           (m : mem) (s : trslotsA),
      ms = MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR (wz A_TR_END) fc None m
              (seg_rom psegs)
      /\ frm0 fc /\ MINV F RNG d st m /\ sprivA F SPE s sv m /\ slots_invA F K s /\ flags_slotsA s af /\ ta_rep s = rep
      /\ PRES F SPE m0 m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG /\ dinv d /\ dconstA K d /\ slots_emptyA d.

  Lemma teardown_glueA : forall F K SPE sv af rep RNG0 m0 d st RNG ms,
    spctx_okA F K SPE -> fpA F RNG0 -> at_tdA F K SPE sv af rep RNG0 m0 d st RNG ms ->
    implMDA RNG (teardownD TGT d) st
      (fun r st' RNG' ms' => at_endA F K SPE sv af rep RNG0 m0 (snd r) st' RNG' ms' /\ pkeepA d (snd r)) ms.
  Proof.
    intros F K SPE sv af rep RNG0 m0 d st RNG ms HC FP0
      (x1 & x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x22 & x25 & x28 & x29 & x30 & x31 & FR & fc & m & s
       & -> & Hfc & HM & HS & HSI & HF & HR & HP & LE & Hd & HK).
    assert (FP : fpA F RNG) by (fpaz; [exact LE| exact FP0]).
    (* AU: the head loads s6 := the slot ta_vh (= V + 192) under the footprint (r2 of frag_TD_head_stmtA) *)
    eapply implMDA_evtF; [apply (FTDh F K SPE RNG m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
                                   HC FP HS HSI)|].
    intros ms1 ->.
    unfold teardownD. cbn [dtD_limits dtD_kill zlib_targetDA zlib_targetD]. eapply glue_bindA.
    - change (Z.to_nat (DSL_KIND_MAX Lz)) with 64%nat. replace (wz 64) with (wz (Z.of_nat 64)) by reflexivity.
      eapply (td_desc_loopA 64 F K SPE sv RNG0 m0 d st RNG); try eassumption. lia.
    - intros [] d1 st1 RNG1 ms2
        (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y22 & y25 & y28 & y29 & y30 & y31 & FR' & fc' & m'
         & -> & Hfc' & HM1 & HS1 & HP1 & LE1 & Hd1 & PK1).
      cbn [fst snd] in *.
      eapply implMDA_evtF; [apply (FTD2h F SPE RNG1 m' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31 FR' fc')|].
      intros ms3 ->.
      set (PI := fun (d2 : DS) st' RNG' ms' => exists (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z18 z28 z29 z30 z31 : word) FR2 fc2 m2,
           ms' = MS (lregsA F SPE z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z18 (wz 16) y20 y22 y25 z28 z29 z30 z31) FR2 (wz A_TR_END) fc2
                    None m2 (seg_rom psegs)
           /\ frm0 fc2 /\ MINV F RNG' d2 st' m2 /\ sprivA F SPE s sv m2 /\ PRES F SPE m0 m2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG' /\ dinv d2
           /\ pkeepA d1 d2 /\ slots_emptyA d2).
      eapply (glue_bindA RNG1 _ _ _ st1 (fun r => PI (snd r))); subst PI.
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.mrep. change 0%N with (Z.to_N 0).
        eapply (td2_loopA (N.to_nat (DSL_HANDLES Lz)) F K SPE sv RNG0 m0 0 []); try eassumption; try (cbn; lia).
        all: try exact (vw_h_len _ (di_wf _ Hd1)). all: try (intros j Hj; lia). all: try (eapply pkeepA_dconst; [exact PK1| exact HK]).
      + intros l d2 st2 RNG2 ms4
          (z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z28 & z29 & z30 & z31 & FR2 & fc2 & m2 & -> & Hfc2
           & HM2 & HS2 & HP2 & LE2 & Hd2 & PK2 & SE2).
        cbn [fst snd] in *. apply glue_retA. apply evtF_done. cbn [fst snd].
        assert (PK : pkeepA d d2) by (eapply pkeepA_trans; [exact PK1| exact PK2]).
        split; [| exact PK].
        exists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z18, (wz 16), y20, y22, y25, z28, z29, z30, z31, FR2, fc2, m2, s.
        split; [reflexivity|]. split; [exact Hfc2|]. split; [exact HM2|]. split; [exact HS2|]. split; [exact HSI|]. split; [exact HF|].
        split; [exact HR|]. split; [exact HP2|]. split; [exact LE2|]. split; [exact Hd2|].
        split; [eapply pkeepA_dconst; [exact PK| exact HK]| exact SE2].
  Qed.

  (* =================================================================== *)
  (** ** One repeat body *)
  (* =================================================================== *)
  (** "at the repeat's end (RE) after the summary of repeat [rep]". AU (frag_S0_stmtA's post): s3 = ShadowA.SHB (E0's
      load from the slot ta_shoff, kept by S0), s2 s4 s6 s9 any words; RE reads none of them. (THE BOTH IMAGE: s8 = the
      config pointer; ASan: s4 = 8208, s8 = the config length) *)
  Definition at_summedA (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (K : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.spconst) (SPE : Z) (sv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.svregs) (af : bool) (rep : Z)
      (RNG0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (d : DS) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32)
           (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA),
      ms = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) x20 x22 x25 x28 x29 x30 x31)
              FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_RE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.SummedA hp AI glob_shzA F RNG d st m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.slots_invA F K s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.flags_slotsA s af
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_rep s = rep /\ PRES F SPE m0 m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG0 RNG /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.dconstA K d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.slots_emptyA d /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d = []
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = [].

  Lemma body_glueA : forall F K SPE sv af rep nb RNG0 m0 d st RNG ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.unw_okA F SPE sv -> bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv1 sv) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_MAIN_TR_RA -> 0 <= rep < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_repeats K ->
    at_headA F K SPE sv af rep nb RNG0 m0 d st RNG ms -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d = 0 -> exit_kitA m0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.rbodyD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa TGT rep d) st
      (fun r st' RNG' ms' => at_summedA F K SPE sv af rep RNG0 m0 (snd r) st' RNG' ms'
                             /\ fst r = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_failed (snd r), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_saw_liberr (snd r)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n (snd r) <= nb + 2^22) ms.
  Proof.
    intros F K SPE sv af rep nb RNG0 m0 d st RNG ms HC FP0 RV SM2 SM1 UW RAM Hrep HA HB0 EK0.
    assert (HLI : LInvA nb d)
      by (destruct HA as (x1 & x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x22 & x25 & x28 & x29 & x30 & x31
                          & FR & fc & m & s & _ & _ & _ & _ & _ & _ & _ & _ & _ & HLI & _); exact HLI).
    pose proof (di_wf _ (li_dinv _ _ HLI)) as W.
    unfold rbodyD. apply glue_getA.
    (* the frame loop *)
    eapply glue_bindA; [apply (frames_glueA _ F K SPE sv af rep nb RNG0 m0);
                        [exact HC| exact FP0| exact RV| exact SM2| exact SM1
                        | rewrite Z2Nat.id; [reflexivity| pose proof (vw_budget _ W); lia]| exact HA
                        | exact EK0| exact UW| exact RAM]|].
    intros [] d2 st2 RNG2 ms2 [HA2 Hdead2]. cbn [fst snd] in *.
    assert (HLI2 : LInvA nb d2)
      by (destruct HA2 as (x1 & x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x22 & x25 & x28 & x29 & x30 & x31
                           & FR & fc & m & s & _ & _ & _ & _ & _ & _ & _ & _ & _ & HLI2 & _); exact HLI2).
    (* dsl_unreached *)
    eapply glue_bindA; [apply (unreached_glueA F K SPE sv af rep nb RNG0 m0); [exact HC| exact FP0| exact Hdead2| exact HA2]|].
    intros [] d3 st3 RNG3 ms3 [HT3 PK3]. cbn [fst snd] in *.
    (* teardown *)
    eapply glue_bindA; [apply teardown_glueA; [exact HC| exact FP0| exact HT3]|].
    intros [] d4 st4 RNG4 ms4 [HE4 PK4]. cbn [fst snd] in *.
    destruct HE4 as (x1 & x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x22 & x25 & x28 & x29 & x30 & x31 & FR & fc
                     & m & s & -> & Hfc & HM & HS & HSI & HF & HR & HP & LE4 & Hd4 & HK4 & HE4).
    assert (FP4 : fpA F RNG4) by (fpaz; [exact LE4| exact FP0]).
    pose proof (MemInv_emptyA _ _ _ _ _ HM HE4) as HBL4.
    (* dsl_end (silent): the model's tput, the machine's stores *)
    cbn [dtD_end zlib_targetDA zlib_targetD]. unfold z_endD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput.
    pose proof (FE0a F K SPE RNG4 d4 st4 m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
                  HC FP4 HM HS HSI HK4 (slots_emptyA_kinds d4 HE4) Hfc) as EV.
    eapply implMDA_evtF; [exact EV|]. clear EV.
    intros ms5 (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR5 & fc5 & m5 & -> & Hfc5
                & HEnd & HS5 & HP5).
    apply glue_modifyA.
    assert (HK5 : dconstA K (sd_t d4 DslZlib.zt_init)) by (eapply dconstA_eq; [exact HK4| ..]; reflexivity).
    (* arena release *)
    eapply glue_bindA; [eapply (FE0 F K SPE RNG4 (sd_t d4 DslZlib.zt_init) st4 m5 s sv); try eassumption; apply dinv_sd_tA; exact Hd4|].
    intros [] d5 st5 RNG5 ms6
      (LE5 & z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18 & z28 & z29 & z30 & z31 & FR6 & fc6 & m6 & -> & Hfc6
       & Ed5 & HFr & HS6 & HP6).
    cbn [fst snd] in *. subst d5.
    assert (FP5 : fpA F RNG5) by (fpaz; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE4| exact LE5]| exact FP0]).
    (* summary *)
    eapply glue_bindA.
    { eapply implMDA_tallR; [| apply (summaryD_TA RESV zstepD zkill_def zkill_inf zser_def zser_inf)].
      eapply (FS0 F K SPE RNG5 (sd_t d4 DslZlib.zt_init) st5 m6 s sv rep); try eassumption.
      all: apply dinv_sd_tA; exact Hd4. }
    intros [] d6 st6 RNG6 ms7
      ((LE6 & w1 & w5 & w6 & w7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w28 & w29 & w30 & w31 & FR7 & fc7 & m7 & s7 & ->
        & Hfc7 & HSum & HS7 & HSI7 & HR7 & HP7 & HFP7) & [_ Ed6]).
    cbn [fst snd] in *. subst d6.
    (* read the flags and return *)
    apply glue_getA. apply glue_retA. apply evtF_done. cbn [fst snd].
    destruct PK3, PK4. pose proof (li_alloc_n _ _ HLI2) as HA2n. pose proof (li_step_max _ _ HLI2) as HSM2.
    pose proof (vw_budget _ (di_wf _ (li_dinv _ _ HLI2))) as HB2.
    split; [| split; [reflexivity| cbn; unfold ARM_TICKS_MAX in *; lia]].
    exists w1, w5, w6, w7, w10, w11, w12, w13, w14, w15, w16, w17, z18, x20, x22, x25, w28, w29, w30, w31, FR7, fc7, m7, s7.
    split; [reflexivity|]. split; [exact Hfc7|]. split; [exact HSum|]. split; [exact HS7|]. split; [exact HSI7|].
    split; [apply HFP7; exact HF|]. split; [exact HR7|].
    split; [eapply presFA_transG; [exact HP| eapply presFA_transG; [exact HP5| eapply presFA_transG; [exact HP6| exact HP7]]]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE4| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE5| exact LE6]]|].
    split; [apply dinv_summaryA; apply dinv_sd_tA; exact Hd4|].
    split; [eapply dconstA_eq; [exact HK4| ..]; reflexivity|].
    split; [unfold slots_emptyA in *; cbn; exact HE4|]. split; [reflexivity|]. cbn. exact HBL4.
  Qed.

  (* =================================================================== *)
  (** ** The repeat loop *)
  (* =================================================================== *)
  (** what target_run's last fragment establishes, as a post over the model's result (status, final D-state) *)
  Definition XPOSTA (F : actxA) (SPE : Z) (sv : svregs) (LF : list ablock) (RNG0 : footprint) (m0 : mem)
      (r : Z * DS) (st' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv bits : word),
      ms' = MS (mkR (sv1 sv) (wz SPE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (sv8 sv) (sv9 sv) (wz (fst r)) a1 a2 a3 a4 a5 a6 a7
                    (sv18 sv) (sv19 sv) (sv20 sv) (sv21 sv) (sv22 sv) (sv23 sv) (sv24 sv) (sv25 sv) (sv26 sv) (sv27 sv) t3 t4 t5 t6)
               FR' (ret_pc (sv1 sv)) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ mem_inv psegs m' /\ stk psegs m' (ac_lo F) SPE /\ rw_cells psegs m' RERRNO_A [C4 errv]
      /\ rauxv_okA m' (ac_ab F)
      /\ AHEAPa (ac_L F) RNG' (psa_m st') (map to_ablock (ac_lb F) ++ LF) m'
      /\ stdout_file m' (psa_so st')
      /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 bits; C4 (wz (d_alloc_n (snd r)))]
      /\ stk_shz0 psegs m' SPE A_TR_KEEP /\ stk_shw psegs m' SPE A_TR_KEEP
      /\ PRES F SPE m0 m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG' /\ 0 <= fst r <= 3 /\ 0 <= d_alloc_n (snd r) < 2^31
      /\ exit_kitA m'.

  (** AU (r2 driver): the status word is gone (target_run returns any_failed ? 3 : 0, DslRunD.run_repeatsD carries
      [status] unchanged and target_runD passes 0), so the loop is stated at status 0 *)
  Lemma rep_loopA : forall k F K SPE sv nb RNG0 m0 (rep : Z) d st RNG (af : bool) LF
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) FR fc m s,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.spctx_okA F K SPE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.fpA F RNG0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG0 RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.unw_okA F SPE sv -> bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv1 sv) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_MAIN_TR_RA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) (SPE - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F = LF ++ [own_fkA F] ->
    (1 <= k)%nat -> rep + Z.of_nat k = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_repeats K -> 0 <= rep ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.RepHeadA AI glob_shzA F RNG d st m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.sprivA F SPE s sv m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.slots_invA F K s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.flags_slotsA s af ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.ginvA nb d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d = [] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = [] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_prog K -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_cfg K ->
    nb + 2^22 * Z.of_nat k + 2^23 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.NB_MAX_A ->
    PRES F SPE m0 m -> exit_kitA m0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.run_repeatsD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa TGT k rep (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_cfg K) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_prog K) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_repeats K) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_terse K) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.k_step_max K)
                              0 af d) st
      (XPOSTA F SPE sv LF RNG0 m0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.hregsA F SPE rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_REP) fc None m
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    induction k as [|k IH]; intros F K SPE sv nb RNG0 m0 rep d st RNG af LF x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29
      x30 x31 FR fc m s HC FP0 LE UW RAM RV SM2 SMF1 RLO EFK Hk Hrep Hrep0 Hfc HRH HS HSI HFS G Har Hbl Hprog Hcfg Hroom HP EK0; [lia|].
    assert (FP : fpA F RNG) by (fpaz; [exact LE| exact FP0]).
    pose proof (spctx_inputsA F K SPE HC) as (IO & Hreps & Hsm).
    cbn [run_repeatsD].
    (* R: V re-initialised, dsl_begin *)
    eapply glue_bindA.
    { eapply implMDA_tallS; [| apply (rinitD_TA RESV zstepD zkill_def zkill_inf zser_def zser_inf nb); eassumption].
      eapply (FRR F K SPE RNG d st m s sv rep); try eassumption; [| lia].
      apply di_wf. eapply (dinv_freshA RESV zstepD zkill_def zkill_inf zser_def zser_inf); eassumption. }
    intros [] d1 st1 RNG1 ms1
      ((LE1 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y22 & y25 & y28 & y29 & y30 & y31 & FR1 & fc1 & m1
        & s1 & -> & Hfc1 & HB1 & HS1 & HSI1 & HR1 & HFP1 & HP1)
       & (RP1 & Hpc1 & Hsch1 & Hbl1 & _ & _ & _ & HSE1 & (HZ1 & HZ2 & HZ3 & HZ4) & (HO1 & HO2 & HO3 & HO4) & _ & HW1)).
    cbn [fst snd] in *.
    destruct RP1 as (L1 & B1 & SM1 & PR1 & CF1 & RE1 & TE1 & LL1).
    assert (FP1 : fpA F RNG1) by (fpaz; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE| exact LE1]| exact FP0]).
    destruct G as [GH GS GA GNB].
    assert (HA1 : at_headA F K SPE sv af rep nb RNG0 m0 d1 st1 RNG1
              (MS (lregsA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y25 y28 y29 y30 y31)
                  FR1 (wz (if 0 <? zlength (k_prog K) then A_TR_LOOP else A_TR_TD)) fc1 None m1 (seg_rom psegs))).
    { exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y22, y25, y28, y29, y30, y31, FR1, fc1, m1, s1.
      split; [unfold loop_pcA; rewrite Hpc1, PR1; reflexivity|]. split; [exact Hfc1|].
      split; [apply (Begun_MemInvA F RNG1 d1 st1 m1 FP1 HB1 HSE1); [rewrite Hbl1; exact Hbl| exact HZ1| exact HZ2| exact HZ3| exact HZ4
                                                                   | exact HO1| exact HO2| exact HO3| exact HO4| exact HW1]|].
      split; [exact HS1|]. split; [exact HSI1|]. split; [apply HFP1; exact HFS|]. split; [exact HR1|].
      split; [eapply presFA_transG; [exact HP| exact HP1]|]. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact LE| exact LE1]|].
      split; [eapply LInvA_nb_mono; [exact L1| unfold NB_MAX_A in *; lia]|]. split; [unfold dconstA; auto|].
      (* C: the fresh repeat's slots are empty *)
      unfold BudDef.bud_post. split; [apply dbud_slots_emptyA; exact HSE1| apply dblk_slots_emptyA; exact HSE1]. }
    (* the body *)
    eapply glue_bindA; [apply (body_glueA F K SPE sv af rep nb RNG0 m0 d1 st1 RNG1); [exact HC| exact FP0| exact RV| exact SM2| exact SMF1| exact UW| exact RAM| lia| exact HA1
                                                                                              | exact B1| exact EK0]|].
    intros [failed saw] d6 st6 RNG6 ms6 (HSM6 & Efs & HA6). cbn [fst snd] in *. inversion Efs; subst failed saw. clear Efs.
    destruct HSM6 as (w1 & w5 & w6 & w7 & w10 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & w18 & w20 & w22 & w25 & w28 & w29 & w30 & w31 & FR6 & fc6 & m6 & s6
                      & -> & Hfc6 & HSum & HS6 & HSI6 & HF6 & HR6 & HP6 & LE6 & Hd6 & HK6 & HE6 & Har6 & Hbl6).
    assert (FP6 : fpA F RNG6) by (fpaz; [exact LE6| exact FP0]).
    (* RE: flags, rep test (AU: no status word) *)
    eapply implMDA_evtF; [eapply (FRE F K SPE RNG6 d6 st6 m6 s6 sv rep af); try eassumption; lia|].
    intros ms7 (v11 & v12 & m7 & s7 & -> & HRH7 & HS7 & HSI7 & HFS7 & HR7 & HP7).
    pose proof (di_wf _ Hd6) as W6.
    destruct k as [|k'].
    - (* the last repeat: X, return *)
      replace (rep + 1 =? k_repeats K) with true by (symmetry; apply Z.eqb_eq; cbn in Hrep; lia).
      cbn [run_repeatsD]. apply glue_retA.
      eapply evtF_mono; [eapply (FX F K SPE RNG6 d6 st6 m7 s7 sv rep (af || d_failed d6) LF);
                         try eassumption|].
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE6| exact RLO|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop.
        match goal with H : spctx_okA F _ _ |- _ => destruct (proj1 H) as (_ & ?HLO & _) end. lia. }
      intros ms8 (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR8 & fc8 & m8 & errv & bits & -> & Hfc8 & MI & STK
                  & ER & AU & AH & SO & AEF & SZ & SW & HP8 & GL8).
      assert (HP08 : PRES F SPE m0 m8)
        by (eapply presFA_transG; [exact HP6| eapply presFA_transG; [exact HP7| exact HP8]]).
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR8, fc8, m8, errv, bits. cbn [fst snd].
      split; [reflexivity|]. split; [exact Hfc8|]. split; [exact MI|]. split; [exact STK|]. split; [exact ER|]. split; [exact AU|].
      split; [exact AH|]. split; [exact SO|]. split; [exact AEF|]. split; [exact SZ|]. split; [exact SW|].
      split; [exact HP08|].
      split; [exact LE6|]. split; [destruct (af || d_failed d6); lia|].
      split; [exact (vw_alloc_n _ W6)|].
      (* the exit kit, kept from the repeat loop's start (r10) *)
      exact (EKP F (winFA F SPE) m0 m8 HP08 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ AH) GL8 EK0).
    - (* another repeat *)
      replace (rep + 1 =? k_repeats K) with false by (symmetry; apply Z.eqb_neq; lia).
      eapply (IH F K SPE sv (nb + 2^22) RNG0 m0 (rep + 1) d6 st6 RNG6); try eassumption; try lia.
      all: first [ (constructor; [exact HE6| exact (vw_sched32 _ W6)| pose proof (vw_alloc_n _ W6); lia| unfold NB_MAX_A in *; lia])
                 | (destruct HK6 as (K1 & K2 & _); assumption)
                 | (eapply presFA_transG; [exact HP6| exact HP7]) ].
  Qed.

  (* =================================================================== *)
  (** ** THE TARGET of this file *)
  (* =================================================================== *)
  Lemma zlength_hdr_configA : forall Lc content, 0 <= Lc -> 2 + Lc <= zlength content -> zlength (hdr_config Lc content) = Lc.
  Proof.
    intros Lc content H0 H1. unfold hdr_config, zlength in *. rewrite length_firstn, length_skipn. lia.
  Qed.

  Lemma own_fkA_addr : forall F, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr (own_fkA F) = ac_fr F.
  Proof. reflexivity. Qed.
  Lemma own_fkA_size : forall F,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size (own_fkA F) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC.
  Proof. reflexivity. Qed.

  (** what target_run keeps for its caller, from the spine's frame relation: the frames target_run writes (its real
      frame below the entry sp, its own fake frame) are apart from the caller's stack, blocks and fake frames *)
  Lemma tr_presA_ofA : forall F SPE LF RNG st m1 m m',
    ac_fk F = LF ++ [own_fkA F] ->
    AHEAPa (ac_L F) RNG st (map to_ablock (ac_lb F) ++ ac_fk F) m1 ->
    ATOP + 4096 <= ac_sp F -> ac_sp F <= SPE ->
    PRES F SPE m m' -> tr_presA AI (ac_lb F) LF SPE m m'.
  Proof.
    intros F SPE LF RNG st m1 m m' EFK AH HSP HSPE HP a Ha Hc.
    set (LBk := map to_ablock (ac_lb F) ++ ac_fk F) in *.
    assert (IOWN : In (own_fkA F) LBk)
      by (subst LBk; rewrite EFK; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
    assert (ILF : forall b, In b LF -> In b LBk)
      by (intros b Hb; subst LBk; rewrite EFK; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (BND : forall b, In b LBk -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                        + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ b AH Hb)))).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ AH) as ND.
    assert (NOTOWN : forall b, In b LF -> b <> own_fkA F).
    { intros b Hb E. subst b. subst LBk. rewrite EFK in ND. apply NoDup_app_remove_l in ND.
      apply NoDup_remove_2 with (l := LF) (l' := []) in ND. apply ND. rewrite app_nil_r. exact Hb. }
    assert (DISJ : forall b, In b LF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                        + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= ac_fr F
                                        \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC
                                           <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b).
    { intros b Hb. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ b (own_fkA F) AH
                                 (ILF b Hb) IOWN (NOTOWN b Hb)) as D.
      rewrite own_fkA_addr, own_fkA_size in D. exact D. }
    pose proof (BND _ IOWN) as OWNB. rewrite own_fkA_addr, own_fkA_size in OWNB.
    apply HP; [exact Ha|]. unfold aclientA, winFA.
    destruct Hc as [H1|[H2|[H3|[H4|H5]]]].
    - left. split; [lia|]. intros [W1|W2]; lia.
    - right. left. exact H2.
    - right. right. left. destruct H3 as (b & Hb & Hab). exists b. split; [rewrite EFK; apply in_or_app; left; exact Hb|].
      split; [exact Hab|]. intros [W1|W2]; [pose proof (BND b (ILF b Hb)); lia| destruct (DISJ b Hb); lia].
    - right. right. right. left. exact H4.
    - right. right. right. right. destruct H5 as (a' & Ha' & ->). exists a'. split; [| split; [| reflexivity]].
      + destruct Ha' as [H|(b & Hb & Hab)]; [left; lia| right; exists b; split; [rewrite EFK; apply in_or_app; left; exact Hb| exact Hab]].
      + destruct Ha' as [H|(b & Hb & Hab)]; intros [W1|W2]; try lia.
        * pose proof (BND b (ILF b Hb)). lia.
        * destruct (DISJ b Hb); lia.
  Qed.

  (** r24: target_run's own fake frame is class 5, so the callers' free class-2 slot is still free with it filed *)
  Lemma sm_free2_ownA : forall F LB LF,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (map to_ablock LB ++ LF) 2 ->
    ac_fk F = LF ++ [own_fkA F] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2.
  Proof.
    intros F LB LF (pos & PB & NI) EFK. exists pos. split; [exact PB|]. rewrite EFK.
    intros H. apply in_app_or in H as [H|[H|[]]].
    - apply NI. apply in_or_app. right. exact H.
    - assert (KD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_kind (own_fkA F)
                   = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 2) by (rewrite H; reflexivity).
      unfold own_fkA, A_TR_FKC in KD. cbn in KD. discriminate KD.
  Qed.

  (** r4 (      's row 46): the same for the callers' free class-1 slot, which VOP's obj /      arms take *)
  Lemma sm_free1_ownA : forall F LB LF,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock LB ++ LF) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F = LF ++ [own_fkA F] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) 1.
  Proof.
    intros F LB LF (pos & PB & NI) EFK. exists pos. split; [exact PB|]. rewrite EFK.
    intros H. apply in_app_or in H as [H|[H|[]]].
    - apply NI. apply in_or_app. right. exact H.
    - assert (KD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_kind (own_fkA F)
                   = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 1) by (rewrite H; reflexivity).
      unfold own_fkA, A_TR_FKC in KD. cbn in KD. discriminate KD.
  Qed.

  Theorem target_run_glueA : dtarget_run_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold dtarget_run_stmtA.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st LB LF p A cap Lc
      content AB lo errv bitmap HAH HIn HLF HFK SM5 SM3 SM0 SM2 SM1 SM32 ATR EK ARV HBA HFC Hlen Hcap HL0 HL6 Hcap8 Hbm HAEF HDSLC HAU HspAB HAB
      Hstk Hlo Hlo2 Hsp0 HER HSP HMI Hfc HSO HRT HSZ HSW HGA HGS HSWD HPEN R1 R2 R3 R4 R5 R6 Hra1 Hra2 Hra3 HraM HCS HMR HFR HZ1 HZ2 Htp
      Hsp16 Ha0 Ha1 Ha2 Ha3.
    (* the prologue *)
    eapply implMDA_evtF; [eapply FT; eassumption|].
    cbv zeta.
    intros ms1 (Ff & x1 & x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x22 & x25 & x28 & x29 & x30 & x31 & FR1 & fc1 & m1 & s
                & -> & Hfc1 & HRH1 & HS1 & HSI1 & HFS1 & HC & HFP & HUW & HSM & HP1).
    set (SPE := bv_unsigned sp) in *.
    set (F := ACTXA (tr_s1 SPE) (tr_s1 SPE) Ff (bv_unsigned gp) (p, A, cap) LB
                    (LF ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake A_TR_FKC) Ff
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)])
                    (A + 6 + Lc) (A + 2) lo AB L) in *.
    set (config := hdr_config Lc content) in *. set (payload := hdr_payload Lc content) in *. set (c0 := nth 0 config 0) in *.
    set (K := SPC payload config (1 + c0 mod 4) (Z.testbit c0 2) (Z.shiftl 1024 (2 * ((c0 / 8) mod 4)))) in *.
    set (sv := SVR s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) in *.
    assert (KP : k_prog K = payload) by reflexivity. assert (KC : k_cfg K = config) by reflexivity.
    assert (KR : k_repeats K = 1 + c0 mod 4) by reflexivity. assert (KT : k_terse K = Z.testbit c0 2) by reflexivity.
    assert (KS : k_step_max K = Z.shiftl 1024 (2 * ((c0 / 8) mod 4))) by reflexivity.
    assert (EFK : ac_fk F = LF ++ [own_fkA F]) by reflexivity.
    pose proof (sm_free2_ownA F LB LF SM2 EFK) as SM2F.
    pose proof (sm_free1_ownA F LB LF SM1 EFK) as SM1F.   (* r4: the class-1 slot down to the fragments *)
    assert (ECL : zlength config = Lc) by (apply zlength_hdr_configA; lia).
    pose proof (Z.mod_pos_bound c0 4 ltac:(lia)) as Hm4.
    pose proof HC as (AOK & _ & _ & ESP & _).
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in Hlo2; pose proof (@ATOP_lo rc); lia).   (* AU: ASpFrame.tr_s1_cases asks 1024 *)
    pose proof (tr_s1_cases SPE SPA Hsp16) as (TS & _).
    assert (HSPF : ATOP + 4096 <= ac_sp F) by (unfold actx_okA in AOK; decompose [and] AOK; unfold ARM_STACK_A in *; lia).
    assert (HSPE : ac_sp F <= SPE) by (rewrite ESP; lia).
    pose proof HRH1 as (_ & _ & _ & AH1 & _).
    (* the repeat loop, then the result map *)
    unfold runD_zlibA, runD_zlib, target_runD. cbn [dtD_limits zlib_targetDA zlib_targetD]. cbv zeta.
    fold config. fold c0. change (Z.of_N (DSL_STEPS Lz)) with 1024.
    eapply implMDA_bind.
    - pose proof (rep_loopA (Z.to_nat (k_repeats K)) F K SPE sv 0 RNG m 0 (init_dstate TGT bitmap config payload) st RNG false LF
                    x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR1 fc1 m1 s HC HFP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl (ac_L F) RNG) HUW HraM)
        as Rl.
      rewrite KP, KC, KR, KT, KS, Z2Nat.id in Rl by lia. apply Rl; clear Rl; try assumption; try lia.
      all: first [ reflexivity
                 | (unfold NB_MAX_A; lia)
                 | (constructor; [reflexivity| cbn; rewrite Hbm; apply DriverDFacts.hdr_bitmap_ok; exact HFC| cbn; lia
                                  | unfold NB_MAX_A; lia]) ].
    - intros [status dF] st' RNG' ms' XP. cbn [fst snd]. apply implMDA_ret. apply evtF_done.
      destruct XP as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m' & errv' & bits & -> & Hfc' & MI
                      & STK & ER & AU & AH & SO & AEF & SZ & SW & HP' & LE' & Hst & Hn & EK').
      cbn [fst snd] in *. split; [exact LE'|]. unfold dtarget_run_postA.
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR', fc', m', errv'.
      subst sv. cbn [sv1 sv8 sv9 sv18 sv19 sv20 sv21 sv22 sv23 sv24 sv25 sv26 sv27].
      replace (wz SPE) with sp by (subst SPE; symmetry; apply Z_to_bv_bv_unsigned).
      replace (wz (ac_gp F)) with gp by (subst F; cbn [ac_gp]; symmetry; apply Z_to_bv_bv_unsigned).
      rewrite <- Htp.
      split; [reflexivity|]. split; [exact Hst|]. split; [exact Hn|]. split; [exact MI|]. split; [exact Hfc'|].
      split; [exact STK|]. split; [exact ER|]. split; [exact AU|].
      split; [exact (tr_presA_ofA F SPE LF RNG (psa_m st) m1 m m' EFK AH1 HSPF HSPE HP')|].
      split; [exact AH|]. split; [exact SO|]. split; [exists bits; exact AEF|]. split; [exact SZ|]. split; [exact SW| exact EK'].
  Qed.
End GlueA.
