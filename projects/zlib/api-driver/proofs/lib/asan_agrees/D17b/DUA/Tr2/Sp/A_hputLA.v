(*           r2 port, claim                (          ):         D17b/DUA/Sp/A_hputLA.v (md5
   265af7e0ad58b94795f88ac050b3bb0b, replay 0) retargeted by           's relabel_a1 / repath_a1 / strmap_a1
   (                ); the statement (A_hputLS.hput_siteLA_stmt) and the names kept. By hand: H_hput imported from
                 , as the placed A_hsiteA / A_hputA (                   ).      speed: liaD (lia over the context with
   its disjunctions cleared, full lia as the fallback) where lia is meant to succeed; D3's proofs by `clear -`; the two
   destructor branches split off as the Section lemmas hput_tail_deflW / hput_tail_inflW (generated from Show dumps by
               's                  , then                     +                   ; dump decimals refolded to AddrA
   names). Kept, not addresses: the ASan shadow layout constants 0x7fff8000 (LibA.Shadow.KLOW) / 0x10007fff8000 (KHIGH)
   in SHW (            rows). *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the proof over A_hputLS's new premise (one name more in the intros). A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                             (set A). *)
(* reloc14 a9d8a5d907d298a4f43cf8361e70f049 *)
(* pc-inflate (          step (4), r0           ): THE PROOF of A_hputLS.hput_siteLA_stmt, dsl_hput of a pending library
   stream, the ASan port of        's DU/Sp/A_hputL.hput_siteL onto A_hsiteA.hput_siteA's machine proof:
   - the slot's victim is cleared (A_hputA.dsl_hput_segA); a byte victim is dropped (LibRepAP.lrx_clearA), a stream victim
     is killed (deflateEnd / inflateEnd, the x-form destructors of A_killXS) at the table WITHOUT the new stream's grants,
     at the arena list and header map the pending stream is read at, with the grants' blocks pushed onto the caller's
     blocks (pushlbA) so the kill keeps them; the model's destructor runs at the table with the grants, and
     ZKillPendA.pend_okA (Section hypotheses KPEND_DEF / KPEND_INF, ZKillPendA.zkillD_def_addnbA / zkillD_inf_addnbA at
     the instance) lifts the kill there;
   - across the kill the pending stream's footprint is kept: its z_stream lies in a payload arena block apart from the
     victim's (presArA), its blocks are the grants (the kill's caller blocks, presFA), and the shadow of both is pinned by
     AI_block in the heaps before and after (A_sitesA.shadow_pin_hbA);
   - then the pending stream is filed (A_hputLS.FILE_PEND_A, A_hputLP.FILE_PEND_A_ok) and the ordinary invariant
     (LibRepA.librepA) closes at the filed state ([minv_closeG], A_hsiteA.minv_file_closeHA with the representations of
     the two ends apart). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
(* r2 (         ): H_hput from               , as the placed A_hsiteA and A_hputA import it, so that hput_list here is
   the one their lemmas (A_hsiteA.hput_list_set_nthA, pws_set_hA; A_hputA.dsl_hput_segA) state;         had
   D17b/DU/Sp's (k47: "Found no subterm matching H_hput.hput_list") *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require Import H_hput.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS LibRepA A_hsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA A_hputA ArmReadA A_zallocA A_sitesA A_hputLS A_hputLP A_killXS LibRepAP ZKillPendA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(* r2 speed (         ,     ; k48: hput_siteLA's lia sentences ~1-2 s u each over the walk's context): lia with the
   context's disjunctions and negations cleared first, the full lia as the fallback, so it proves whatever lia proved
   (memory rocq-qed-lia-speed lia_dj). Used only where lia is meant to succeed (never under try / first / repeat). *)
Local Ltac clear_disjA := repeat match goal with H : _ \/ _ |- _ => clear H | H : ~ _ |- _ => clear H end.
Local Ltac liaD := first [ (clear_disjA; lia) | lia ].

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation MDA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.

Section PushLB.
Context {rc : runConstT}.
(** the context with the blocks [NL] among the caller's blocks (U's A_hputL: the pending stream's grants ride a kill as
    caller blocks, so its presFA keeps them) *)
Definition pushlbA (F : actxA) (NL : list ablk3) : actxA :=
  ACTXA (ac_sp F) (ac_s1 F) (ac_fr F) (ac_gp F) (ac_buf F) (ac_lb F ++ NL) (ac_fk F) (ac_pay F) (ac_cfg F) (ac_lo F)
        (ac_ab F) (ac_L F).

Lemma actx_site_pushlbA : forall F NL, actx_siteA F -> actx_siteA (pushlbA F NL).
Proof.
  intros F NL (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16).
  unfold actx_siteA, pushlbA, V_A in *. cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L].
  repeat (split; [first [assumption| (apply in_or_app; left; assumption)]|]). exact A16.
Qed.

Lemma fpA_pushlbA : forall F NL RNG, fpA F RNG -> fpA (pushlbA F NL) RNG.
Proof. intros F NL RNG H. exact H. Qed.

(** the caller's heap list with [NL] moved among the caller's blocks *)
Lemma lba_pushlb_permA : forall F NL LA LBL0,
  Permutation (LBa F LA (NL ++ LBL0)) (map to_ablock (ac_lb (pushlbA F NL) ++ LA ++ LBL0) ++ ac_fk (pushlbA F NL)).
Proof.
  intros F NL LA LBL0. unfold LBa, pushlbA. cbn [ac_lb ac_fk].
  apply Permutation_app_tail. apply Permutation_map. rewrite <- app_assoc. apply Permutation_app_head.
  apply Permutation_app_swap_app.
Qed.

Lemma aclient_pushlbA : forall AI F NL W a, aclientA AI F W a -> aclientA AI (pushlbA F NL) W a.
Proof.
  intros AI F NL W a HC. unfold aclientA in *. cbn [pushlbA ac_lb].
  destruct HC as [H|[(b & Hb & Hr)|H]]; [left; exact H| right; left| right; right; exact H].
  exists b. split; [apply in_or_app; left; exact Hb| exact Hr].
Qed.
End PushLB.

(** the grants' ids are looked up in front (U's bmap_app_in) *)
Lemma bmapA_app_inA : forall nb NL X Y b, lbl_relA nb NL -> In b (map fst nb) -> bmapA (nb ++ X) (NL ++ Y) b = bmapA nb NL b.
Proof.
  induction nb as [|[i [p n]] nb IH]; intros [|blk NL] X Y b Hr Hin; cbn in Hr, Hin |- *; try contradiction.
  destruct (N.eqb_spec i b) as [->|NE]; [reflexivity|].
  destruct Hr as (_ & _ & Hr). apply IH; [exact Hr| destruct Hin as [E|Hin]; [exfalso; apply NE; exact E| exact Hin]].
Qed.

Lemma to_ablock_injA : forall (b b' : ablk3), b <> b' -> to_ablock b <> to_ablock b'.
Proof.
  intros [[p A] n] [[p' A'] n'] NE E. apply NE. unfold to_ablock in E. injection E as E1 E2 E3. subst. reflexivity.
Qed.

Section HputLA.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation KILLDA := (@z_killD PStateA aptrA zkill_def zkill_inf).
  #[local] Abbreviation LIBX := (librepAx srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation PEND := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.librepPendA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LAT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_killXS.librepAtA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation SROF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.srep_ofA srep_defA srep_infA).

  (** mmap-port's __asan_memset in the footprint form *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** the representations' laws and the library's (LibRepInstA / LibRepAP.LIB_LAWS_A_ok at the instance) *)
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  Hypothesis LAWS : lib_lawsA LIB hp.
  (** A_minvA's image facts *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the destructors run the same with grants they do not free in front of the table (ZKillPendA.zkillD_def_addnbA /
      zkillD_inf_addnbA at ZArmsD's destructors over the ASan allocator) *)
  Hypothesis KPEND_DEF : forall nb z ds, Forall (fun b => ~ In b (map fst nb)) (def_blksA ds) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.pend_okA nb (zkill_def z ds).
  Hypothesis KPEND_INF : forall nb z st, Forall (fun b => ~ In b (map fst nb)) (inf_blksA st) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.pend_okA nb (zkill_inf z st).
  (** the destructors in the x form (A_killXS) *)
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_killXS.kill_stmtAx srep_defA srep_infA trepA tfpA hp AI glob_shzA
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.A_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_killXS.kill_stmtAx srep_defA srep_infA trepA tfpA hp AI glob_shzA
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.A_INFLATE_END (zkill_inf z st) pv F i d.

  (* ------------------------------------------------------------------ *)
  (** *** the pinned representation's laws (U's lrat_frame / lrat_vm)     *)
  (* ------------------------------------------------------------------ *)
  Lemma lrat_frameA : forall LA0 HA m m' d ps LA LBL, LAT LA0 HA m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LAT LA0 HA m' d ps LA LBL.
  Proof.
    intros LA0 HA m m' d ps LA LBL [E X] AG _. split; [exact E|].
    destruct REPL as (SDF & SIF & _ & _ & TRF & TFP & _).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_frame_genA with (Sx := fun a => A_DSLC_LO <= a < A_DSLC_HI) (m := m).
    all: first [ exact SDF | exact SIF | exact TRF | exact TFP | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.statics_rngA_dslc
               | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.ihdr_rangeA_dslc | exact X | idtac ].
    exact AG.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** the closes, the representations of the two ends apart          *)
  (* ------------------------------------------------------------------ *)
  (** A_hsiteA.minv_file_closeHA with the entry's representation [L1] ignored and the exit's [L2] supplied at the OLD
      memory, framed by its own law *)
  Lemma minv_closeG : forall (L1 L2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop),
    (forall m m' d ps LA LBL, L2 m d ps LA LBL ->
       (forall a, 0 <= a < 2^64 ->
          (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
           \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
          m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
       arena_blocks_ofA d LA -> L2 m' d ps LA LBL) ->
    forall F RNG (d d' : DS) s m m' W (c c' : vmc) LA LBL errv,
    MemInvAo L1 hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W [] ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    L2 m d' (pws c') LA LBL ->
    mv_arena c' = mv_arena c -> d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc L2 hp AI glob_shzA F RNG d' s m' c'.
  Proof.
    intros L1 L2 LR_FRAME F RNG d d' s m m' W c c' LA LBL errv MO AOK MU WM WA MI' ST' SO' SZ' SCR' V' REL' WF' LR'
           EAR EA EP EC ES EN.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr)).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 &UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    apply MemInvAc_iff. exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EA, EAR. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { eapply (librep_frame_armA L2 AI LR_FRAME); try eassumption. unfold arena_blocks_ofA. rewrite EA.
             eapply arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact AEF'. }
    split; [exact SO'|].
    split. { rewrite EP. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { rewrite EC. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply errno_frame_armA; eassumption|].
    split; [eapply astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply rauxv_ok_frame_armA; eassumption|].
    split; [eapply rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply shz0_V_frame_armA; eassumption|].
    split; [eapply glob_shz_frame_armA; eassumption|].
    split; [eapply vhull_okA_mono; [exact VHU| exact WM| fprf]|].
    split; [eapply penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  (** the destructor's pre at the table without the grants, the grants' blocks among the caller's *)
  Lemma minvKc_pushA : forall (L1 L2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG i pv (d : DS) bl s m c
      LA NL LBL0,
    MemInvKcA L1 hp AI glob_shzA F RNG i pv d s m c LA (NL ++ LBL0) ->
    L2 m (sd_blocks d bl) (set_nthN i (pws c) pv) LA LBL0 ->
    MemInvKcA L2 hp AI glob_shzA (pushlbA F NL) RNG i pv (sd_blocks d bl) s m c LA LBL0.
  Proof.
    intros L1 L2 F RNG i pv d bl s m c LA NL LBL0 (errv & V & REL & WF & CH & SCR & HP & _ & REST) L2'.
    exists errv. split; [exact V|]. split; [exact REL|]. split; [destruct WF; constructor; assumption|].
    split; [exact CH|]. split; [exact SCR|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm AI); [exact (lba_pushlb_permA F NL LA LBL0)| exact HP]|].
    split; [exact L2'| exact REST].
  Qed.

  (** ... and back: the caller's blocks without the grants, the grants among the library's *)
  Lemma minvo_unpushA : forall (L1 L2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F NL RNG (d : DS) s m c LA LBL
      errv,
    MemInvAo L1 hp AI glob_shzA (pushlbA F NL) RNG d s m c LA LBL errv -> L2 m d (pws c) LA (NL ++ LBL) ->
    MemInvAo L2 hp AI glob_shzA F RNG d s m c LA (NL ++ LBL) errv.
  Proof.
    intros L1 L2 F NL RNG d s m c LA LBL errv (V & REL & WF & CH & SCR & HP & _ & REST) L2'.
    split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH|]. split; [exact SCR|].
    split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm AI);
            [exact (Permutation_sym (lba_pushlb_permA F NL LA LBL))| exact HP]|].
    split; [exact L2'| exact REST].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** the pending stream across the destructor                       *)
  (* ------------------------------------------------------------------ *)
  Lemma srep_of_remapA : forall m nb NL X Y X' Y' HA pv o, lbl_relA nb NL -> Permutation (map fst nb) (obj_blksA (Some o)) ->
    SROF m (bmapA (nb ++ X) (NL ++ Y)) HA pv o -> SROF m (bmapA (nb ++ X') (NL ++ Y')) HA pv o.
  Proof.
    intros m nb NL X Y X' Y' HA pv o LR PM SR. destruct REPL as (_ & _ & SDM & SIM & _).
    assert (HL : forall b, In b (obj_blksA (Some o)) -> bmapA (nb ++ X') (NL ++ Y') b = bmapA (nb ++ X) (NL ++ Y) b).
    { intros b Hb. assert (Hn : In b (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
      rewrite (bmapA_app_inA nb NL X' Y' b LR Hn), (bmapA_app_inA nb NL X Y b LR Hn). reflexivity. }
    destruct o as [bs|bs|z ds|z st]; cbn in SR, HL |- *; try contradiction.
    - eapply SDM; [exact SR| exact HL].
    - eapply SIM; [exact SR| exact HL].
  Qed.

  (** the pending stream's footprint (its z_stream, a payload arena block's apart from the victim's; its blocks, the
      grants among the destructor's caller blocks; the shadow of both) is kept by the destructor *)
  Lemma pend_keep_killA : forall F2 RNG RNG2 st st2 LA LBL0 LBL2 (m' m2 : mem) (nb : list (N * (aptrA * Z))) NL bl0 pv p0 o,
    AHEAPa (ac_L F2) RNG st (LBa F2 LA LBL0) m' -> AHEAPa (ac_L F2) RNG2 st2 (LBa F2 LA LBL2) m2 ->
    (forall blk, In blk NL -> In blk (ac_lb F2)) ->
    presFA AI F2 (fun _ => False) m' m2 -> presArA LA p0 m' m2 ->
    (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F2 ++ LA) a -> wview psegs m' (Mem.wa a) <> None -> wview psegs m2 (Mem.wa a) <> None) ->
    lbl_relA nb NL -> Permutation (map fst nb) (obj_blksA (Some o)) ->
    in_lib_arenaA LA pv 112 -> in_lib_arenaA LA p0 112 -> pv <> p0 ->
    keepsA m' m2 (with_shadowA (fun a => fp_strmA pv a \/ fp_blksA (bmapA (nb ++ bl0) (NL ++ LBL0)) (obj_blksA (Some o)) a)).
  Proof.
    intros F2 RNG RNG2 st st2 LA LBL0 LBL2 m' m2 nb NL bl0 pv p0 o HP HP2 INL PR PA WK LRn PM IA IA0 NEP.
    destruct IA as ([[pp Ap] np] & HBp & EBp & RBp). destruct IA0 as ([[p0' A0] n0] & HB0 & EB0 & RB0).
    unfold ab3_addr, ab3_size in EBp, RBp, EB0, RB0. cbn [fst snd] in EBp, RBp, EB0, RB0.
    assert (INp : In (pp, Ap, np) LA)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.In_lib_arenaA; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.pay_arenaA_sub; exact HBp).
    assert (IN0 : In (p0', A0, n0) LA)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.In_lib_arenaA; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.pay_arenaA_sub; exact HB0).
    assert (LBp : In (pp, Ap, np) (ac_lb F2 ++ LA ++ LBL0)) by (apply in_or_app; right; apply in_or_app; left; exact INp).
    assert (LB2p : In (pp, Ap, np) (ac_lb F2 ++ LA ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; exact INp).
    (* the two z_streams are apart *)
    assert (SAP : forall a, pv <= a < pv + 112 -> ~ (p0 <= a < p0 + 112)).
    { intros a Ra R0. destruct (ablk3_eq_dec (pp, Ap, np) (p0', A0, n0)) as [E|NE].
      - injection E as E1 E2 E3. subst. lia.
      - assert (LB0 : In (p0', A0, n0) (ac_lb F2 ++ LA ++ LBL0)) by (apply in_or_app; right; apply in_or_app; left; exact IN0).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                      (In_LBa_l _ _ _ _ LBp) (In_LBa_l _ _ _ _ LB0) (to_ablock_injA _ _ NE)) as DJ.
        cbn in DJ. lia. }
    (* a grant block is a caller block of the destructor, in both heaps *)
    assert (GB : forall b blk, In b (obj_blksA (Some o)) -> bmapA (nb ++ bl0) (NL ++ LBL0) b = Some blk ->
                   In blk (ac_lb F2) /\ In blk (ac_lb F2 ++ LA ++ LBL0) /\ In blk (ac_lb F2 ++ LA ++ LBL2)).
    { intros b blk Hb Eb. assert (Hn : In b (map fst nb)) by (eapply Permutation_in; [symmetry; exact PM| exact Hb]).
      rewrite (bmapA_app_inA nb NL bl0 LBL0 b LRn Hn) in Eb.
      pose proof (INL _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ Eb)) as Hc.
      split; [exact Hc| split; apply in_or_app; left; exact Hc]. }
    intros a Ha P. unfold with_shadowA in P.
    destruct P as [[Hs|(b & blk & Hb & Eb & Rb)]|(a' & [Hs|(b & blk & Hb & Eb & Rb)] & ->)].
    - unfold fp_strmA in Hs. split.
      + apply PA; [exists (pp, Ap, np); split; [exact INp| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]|].
        apply SAP. exact Hs.
      + apply WK; [exact Ha|]. exists (pp, Ap, np). split; [apply in_or_app; right; exact INp| unfold ab3_addr, ab3_size; cbn [fst snd]; lia].
    - destruct (GB b blk Hb Eb) as (Hc & _ & _). apply PR; [exact Ha|]. right; left. exists blk. split; [exact Hc| exact Rb].
    - unfold fp_strmA in Hs.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pp Ap np a' HP
                  (In_LBa_l _ _ _ _ LBp) HP2 (In_LBa_l _ _ _ _ LB2p) ltac:(lia)) as [E W].
      split; [exact E| intros _; exact W].
    - destruct (GB b blk Hb Eb) as (_ & G1 & G2). destruct blk as [[pq Aq] nq]. unfold ab3_addr, ab3_size in Rb. cbn [fst snd] in Rb.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq Aq nq a' HP
                  (In_LBa_l _ _ _ _ G1) HP2 (In_LBa_l _ _ _ _ G2) Rb) as [E W].
      split; [exact E| intros _; exact W].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** the site                                                        *)
  (* ------------------------------------------------------------------ *)
  (** r2 speed (         ,      (4)): hput_siteLA's inflateEnd branch (the victim slot held an inflate stream), split off
      as a Section lemma so the main Qed is under the gate (k49: 2.32 s u with both destructor branches; k50 with both
      stubbed: 0.74 s u). Statement generated by                                      from a Show dump at the cut (after
      the branch's clear), with EVERY context name as a premise; the context's local definitions (slotZ, dc, dc1, e0)
      are let-binders (x : T := body), as at the cut (                  ); the proof is the branch's text verbatim *)
  Lemma hput_tail_inflW :
    forall (F : actxA)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (m : mem)
      (c : vmc)
      (LA : list ablk3)
      (errv : word)
      (kind : Z)
      (o : zobj)
      (pv : Z)
      (n : Z)
      (nb : list (N * (aptrA * Z)))
      (sp : Z)
      (frame : list cell)
      (x1 : word)
      (x5 : word)
      (x6 : word)
      (x7 : word)
      (x8 : word)
      (x9 : word)
      (x14 : word)
      (x15 : word)
      (x16 : word)
      (x17 : word)
      (x18 : word)
      (x19 : word)
      (x20 : word)
      (x21 : word)
      (x22 : word)
      (x23 : word)
      (x24 : word)
      (x25 : word)
      (x26 : word)
      (x27 : word)
      (x28 : word)
      (x29 : word)
      (x30 : word)
      (x31 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (AOK : actx_siteA F)
      (FP : fpA F RNG)
      (V : VAT psegs m (V_A F) c)
      (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c)
      (WF : vm_wf d)
      (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA)
      (SCR : scratch_okA m d LA)
      (NL : list ablk3)
      (LBL0 : list ablk3)
      (LRP : PEND o pv n nb m d (pws c) LA (NL ++ LBL0))
      (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA (NL ++ LBL0)) m)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (SO : stdout_file m (psa_so s))
      (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)))
      (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)))
      (pbf : aptrA)
      (Abf : Z)
      (nbf : Z)
      (EBF : ac_buf F = (pbf, Abf, nbf))
      (MI : mem_inv psegs m)
      (STK : stk psegs m (ac_lo F) (ac_sp F))
      (SZ0 : stk_shz0 psegs m (ac_sp F) 131072)
      (SW : stk_shw psegs m (ac_sp F) 131072)
      (SHZV : shz0 psegs m (V_A F) A_V_SIZE)
      (GLOB : glob_shzA m)
      (VHU : vhull_okA RNG m (V_A F))
      (PENm : PenvA.penvA_m m)
      (PENr : PenvA.penvA_rng RNG)
      (DINV : dinv d)
      (PLP : 0 < zlength (d_prog d))
      (FRM : rw_cells psegs m sp frame)
      (FSZ : sp + Z.of_nat (cells_size frame) = ac_sp F)
      (SPT : sp <= ac_sp F - 32)
      (SP16 : sp mod 16 = 0)
      (SPLO : ac_sp F - 131072 + 32768 + 64 <= sp)
      (KO : kind = K_DEF /\ (exists (z : zstrm) (ds : deflate_state), o = ZO_def z ds) \/ kind = K_INF /\ exists (z : zstrm) (st : inflate_state), o = ZO_inf z st)
      (NR : 0 <= n < 2 ^ 64)
      (RA2 : bv_unsigned x1 mod 2 = 0)
      (FRM0 : frm0 fc)
      (LR_FRAMEL : forall (m m' : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3), LIB m d ps LA LBL -> (forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ A_DSLC_LO <= a < A_DSLC_HI \/ (exists a' : Z, (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a') -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) -> arena_blocks_ofA d LA -> LIB m' d ps LA LBL)
      (LR_HP_NONE : forall pv : Z, hp None pv <-> pv = 0)
      (LR_HP_SOME : forall (o : zobj) (pv : Z), 0 < pv < 2 ^ 64 -> hp (Some o) pv)
      (MO0 : MemInvAo (PEND o pv n nb) hp AI glob_shzA F RNG d s m c LA (NL ++ LBL0) errv)
      (bl0 : list (N * (aptrA * Z)))
      (HA : Z -> option Z)
      (LRn : lbl_relA nb NL)
      (EB : d_blocks d = nb ++ bl0)
      (LX : LIBX m (sd_blocks d bl0) (pws c) LA LBL0 HA)
      (LP : lib_payload (Some o) = true)
      (PM : Permutation (map fst nb) (obj_blksA (Some o)))
      (FRS : forall (b : N) (x : N * (aptrA * Z)), In b (map fst nb) -> In x bl0 -> x.1 <> b)
      (IA : in_lib_arenaA LA pv 112)
      (PVR : 0 < pv < 2 ^ 64)
      (SR : SROF m (bmapA (nb ++ bl0) (NL ++ LBL0)) HA pv o)
      (TA : forall a : Z, fp_strmA pv a -> tfpA (d_t d) LA HA a -> False)
      (DW : forall j : nat, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j (pws c) 0 <> pv)
      (ZO : zt_slot_okA (d_t d) (hput_eA (kind_ofA (Some o)) o n))
      (A32 : ac_sp F mod 32 = 0)
      (ALO : ATOP + 4096 <= ac_lo F)
      (ALS : ac_lo F + 131072 <= ac_sp F)
      (AAB : ac_sp F <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (FR32 : ac_fr F mod 32 = 0)
      (INB : In (pbf, Abf, nbf) (ac_lb F))
      (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F))
      (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ))
      (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b))
      (VFK : exists c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c)
      (UZ2 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U (ac_L F)))
      (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F)))
      (RV : amem_rng (V_A F) A_V_SIZE)
      (VIM : AddrA.img_hi <= V_A F)
      (VAB : V_A F + A_V_SIZE <= ac_ab F /\ atraces_okA (ac_L F))
      (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F))
      (FV : ExecF.rng RNG (V_A F) A_V_SIZE)
      (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE)))
      (FFR : ExecF.rng RNG (ac_fr F) 2048)
      (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256)
      (MC : MemInvAc (PEND o pv n nb) hp AI glob_shzA F RNG d s m c)
      (WFC : vmc_wf c)
      (RVV : amem_rng (V_A F) VSIZE)
      (VIM' : AddrA.img_hi <= V_A F)
      (PLC : 0 < mv_prog_len c)
      (EKO : kind_ofA (Some o) = kind)
      (VT : V_A F + VSIZE <= ATOP)
      (E1 : mv_prog c = ac_pay F)
      (E2 : mv_prog_len c = zlength (d_prog d))
      (b : Z)
      (d1 : DS)
      (EU : u8DA d = (b, d1))
      (UB : b = u8_val c (to_bytes (d_prog d)))
      (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (u8_pc c)))
      (WF1 : vm_wf d1)
      (K1 : dkeepA d d1)
      (DINV1 : dinv d1)
      (BR : 0 <= b < 256)
      (slotZ : Z := b mod 16)
      (SLR : 0 <= slotZ < 16)
      (KP : d_prog d1 = d_prog d)
      (KC : d_cfg d1 = d_cfg d)
      (KFE : d_fe d1 = d_fe d)
      (KH : d_h d1 = d_h d)
      (KT : d_t d1 = d_t d)
      (KA : d_arena d1 = d_arena d)
      (KB : d_blocks d1 = d_blocks d)
      (KS : d_sched32 d1 = d_sched32 d)
      (KN : d_alloc_n d1 = d_alloc_n d)
      (KOB : d_out_bytes d1 = d_out_bytes d)
      (KOW : d_out_written d1 = d_out_written d)
      (KDG : d_digest d1 = d_digest d)
      (KTE : d_terse d1 = d_terse d)
      (KL : d_live d1 = d_live d)
      (KB' : d_blocks d1 = d_blocks d)
      (EB1 : d_blocks d1 = nb ++ bl0)
      (dc : DS := sd_blocks d bl0)
      (dc1 : DS := sd_blocks d1 bl0)
      (REL0 : vm_rel hp (ac_pay F) (ac_cfg F) dc c)
      (WF0 : vm_wf dc)
      (LX1 : LIBX m dc1 (pws c) LA LBL0 HA)
      (kd : Z)
      (p0 : Z)
      (n0 : Z)
      (NTH : nth_error (mv_h c) (Z.to_nat slotZ) = Some (kd, p0, n0))
      (e0 : handle zobj := nthN (Z.to_N slotZ) (d_h d) h_empty)
      (EKD : kd = h_kind e0)
      (HPP : hp (h_p e0) p0)
      (P0R : 0 <= p0 < 2 ^ 64)
      (EN0 : n0 = h_n e0)
      (KD : kd = K_DEF <-> exists (z : zstrm) (ds : deflate_state), h_p e0 = Some (ZO_def z ds))
      (KI : kd = K_INF <-> exists (z : zstrm) (st : inflate_state), h_p e0 = Some (ZO_inf z st))
      (K0 : kd = 0 -> h_p e0 = None)
      (KDR : 0 <= kd <= 64)
      (EP0 : p0 = nthN (Z.to_N slotZ) (pws c) 0)
      (HK' : 0 <= kind < 2 ^ 31)
      (Hp' : zu64 pv)
      (Hn' : zu64 n)
      (LOA' : ATOP <= ac_lo F)
      (LO' : ac_lo F + 4192 <= sp)
      (FS0 : 0 <= Z.of_nat (cells_size frame))
      (SP47' : sp <= 2 ^ 47)
      (VLOW' : V_A F + VSIZE <= ac_lo F)
      (SEPP' : mv_prog c + mv_prog_len c <= ac_lo F)
      (SZS' : stk_shz0 psegs m (sp - 64) 4128)
      (STlo : stk psegs m (ac_lo F) sp)
      (SThi : stk psegs m sp (ac_sp F))
      (FSTK' : ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      (HL16 : length (mv_h c) = 16%nat)
      (DHL : length (d_h d) = 16%nat)
      (SPW : ATOP + 4096 <= sp - 4192)
      (VL6 : V_A F + 648 <= ac_lo F)
      (SHW : 2147450880 <= shadow_of (sp - 4192) /\ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= 17594333495296)
      (DW0 : forall X n : Z, X + n <= V_A F + 16 \/ V_A F + 648 <= X -> X + n <= sp - 4192 \/ sp <= X -> X + n <= shadow_of (sp - 4192) \/ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= X -> disjoint_from (A_hputA.hput_ws (V_A F) slotZ sp) X n)
      (WA : warmA F (A_hputA.hput_ws (V_A F) slotZ sp) [])
      (EK' : h_kind (hput_eA kind o n) = kind_ofA (Some o)),
    kd = 4 -> A_hputA.hput_kdtor RNG x1 (wz (ac_gp F)) (wz RATP_A) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) c (to_bytes (d_prog d)) kind pv n (ac_lo F) m (fun ms' : machine_state => implMDA RNG ((if kd =? 0 then ret () else modify (fun d0 : DS => sd_h d0 (set_nthN (Z.to_N slotZ) (d_h d0) h_empty));;; KILLDA kd (h_p e0) (h_n e0)) d1) s (fun (r : () * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => implMDA RNG' ((modify (fun d0 : DS => sd_h d0 (set_nthN (Z.to_N slotZ) (d_h d0) {| h_kind := kind; h_p := Some o; h_n := n |}));;; ret (Z.to_N slotZ)) r.2) s' (fun (r0 : N * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'1 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG'0 /\ A_hputLS.hputLA_postA srep_defA srep_infA trepA tfpA hp AI glob_shzA F d m LA sp frame kind o pv n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r0 s'0 RNG'0 ms'1) ms'0) ms') A_hclearA.A_INFLATE_END p0.
  Proof.
 intros F RNG d s m c LA errv kind o pv n nb sp frame x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR NL LBL0 LRP HP AEF SO PAY CFG pbf Abf nbf EBF MI STK SZ0 SW SHZV GLOB VHU PENm PENr DINV PLP FRM FSZ SPT SP16 SPLO KO NR RA2 FRM0 LR_FRAMEL LR_HP_NONE LR_HP_SOME MO0 bl0 HA LRn EB LX LP PM FRS IA PVR SR TA DW ZO A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FV FVS FFR FFRS MC WFC RVV VIM' PLC EKO VT E1 E2 b d1 EU UB REL1 WF1 K1 DINV1 BR slotZ SLR KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE KL KB' EB1 dc dc1 REL0 WF0 LX1 kd p0 n0 NTH e0 EKD HPP P0R EN0 KD KI K0 KDR EP0 HK' Hp' Hn' LOA' LO' FS0 SP47' VLOW' SEPP' SZS' STlo SThi FSTK' HL16 DHL SPW VL6 SHW DW0 WA EK'.
 pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      intros EK m' j8 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HD.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      destruct HD as (V' & MI' & ST' & FRh & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hv1, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hslot
        in V', MU |- *.
      rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat slotZ)))
        in *.
      (* the model: clear the slot, then the destructor *)
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(unfold K_INF in EK; liaD)). apply implMDA_modify_bind.
      destruct (proj1 KI EK) as (z & st & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold z_killD. rewrite EP.
      (* the destructor's pre at m', over the pending representation *)
      assert (FRM' : rw_cells psegs m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW0; [right; liaD| right; liaD| right; liaD]. }
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m' (ac_lo F) (sp + -64) _ ST' FRh ltac:(liaD)) as X. cbn [cells_size csize Nat.add] in X.
        replace (sp + -64 + Z.of_nat 64) with sp in X by liaD.
        apply (stk_merge psegs m' (ac_lo F) sp (ac_sp F)); [exact X| | liaD].
        eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]. apply DW0; [right; liaD| right; liaD| right; liaD]. }
      assert (SO' : stdout_file m' (psa_so s)).
      { eapply stdout_file_munchA; [exact SO| exact MU| exact WM| |]; apply DW0; liaD. }
      assert (SZ0' : stk_shz0 psegs m' (ac_sp F) 131072).
      { unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *.
        eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|].
        intros x Hx Hn. replace (sp - 64 - 4128) with (sp - 4192) in Hn by liaD.
        rewrite (nshz_win4128 sp SP16 ltac:(liaD)) in Hn.
        apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR); [| liaD| exact SP16| | exact Hn].
        - unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV. liaD.
        - apply (stk_shadow_bandA (ac_sp F) x); [liaD| liaD| exact Hx]. }
      assert (DB : forall bq, In bq LA ->
                   disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| liaD| liaD].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
      assert (SCRK : scratch_okA m' d1 LA).
      { eapply scratch_okA_munchA; [exact SCR| exact KT| exact MU| exact WM| | | | | exact DB]; apply DW0; liaD. }
      assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. apply (vm_rel_hclrHA hp LR_HP_NONE F d1 (set_pc c (u8_pc c)) slotZ REL1 ltac:(liaD)). vmcbn. rewrite HL16. liaD. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_hA. rewrite <- (pws_set_hA c). apply (pws_hclear_restoreA c slotZ kd p0 n0 NTH). liaD. }
      assert (MKp : MemInvKcA (PEND o pv n nb) hp AI glob_shzA F RNG (Z.to_N slotZ) p0 d1 s m' cK LA (NL ++ LBL0)).
      { eapply (minvK_closeHA (PEND o pv n nb) hp AI glob_shzA
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLP.PEND_FRAME_A_ok _ _ _ _ REPL o pv n nb)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLP.PEND_VM_A_ok _ _ _ _ o pv n nb)
                  GS_FRAME ACI_FILE ACI_BUF F RNG d d1 s m m' _ c cK LA (NL ++ LBL0) errv (Z.to_N slotZ) p0 MO0 AOK MU WM WA MI'
                  STF SO' SZ0' SCRK V' RELK WF1); first [subst cK; vmcbn; reflexivity| exact PWSK| assumption]. }
      (* the pending representation at m': the table without the grants, the grants' blocks, the stream *)
      pose proof MKp as (_ & _ & _ & _ & _ & _ & _ & LRK & _).
      destruct LRK as (NL' & LBL0' & bl0' & HA' & ELBL' & LRn' & EB' & LX' & LP' & PM' & FRS' & IA' & PVR' & SR' & TA' & DW'
                       & ZO').
      rewrite ELBL' in MKp.
      set (F2 := pushlbA F NL').
      set (dc1' := sd_blocks d1 bl0').
      assert (MKc : MemInvKcA (LAT LA HA') hp AI glob_shzA F2 RNG (Z.to_N slotZ) p0 dc1' s m' cK LA LBL0')
        by exact (minvKc_pushA (PEND o pv n nb) (LAT LA HA') F RNG (Z.to_N slotZ) p0 d1 bl0' s m' cK LA NL' LBL0' MKp
                    (conj eq_refl LX')).
      assert (ED1 : hclr (Z.to_N slotZ) d1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnbA nb (hclr (Z.to_N slotZ) dc1')).
      { rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.hclr_addnbA nb). f_equal. symmetry.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnb_sdbA. exact EB'. }
      assert (Ee0 : nth (Z.to_nat slotZ) (d_h d) h_empty = e0) by (subst e0; rewrite nthN_nth, Z_nat_NA by liaD; reflexivity).
      (* the victim's blocks are not the grants *)
      assert (FA : Forall (fun b' => ~ In b' (map fst nb)) (inf_blksA st)).
      { apply Forall_forall. intros b' Hb Hn.
        pose proof LX' as (_ & _ & _ & PMX & _).
        assert (Hb' : In b' (slots_blksA (d_h dc1'))).
        { unfold slots_blksA. apply in_flat_map. exists e0. split.
          - change (d_h dc1') with (d_h d1). rewrite KH. rewrite <- Ee0. apply nth_In. rewrite DHL. liaD.
          - rewrite EP. exact Hb. }
        apply (Permutation_in _ (Permutation_sym PMX)) in Hb'.
        apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS' b' x Hn Hx Ex). }
      (* the victim's z_stream: a payload arena block's, at another word than the pending stream's *)
      assert (VIC : in_lib_arenaA LA p0 112).
      { pose proof LX' as (_ & (_ & SL) & _). specialize (SL (Z.to_nat slotZ) ltac:(liaD)). rewrite PWSK in SL.
        assert (SL' : slot_repA srep_defA srep_infA m' (bmapA bl0' LBL0') HA' LA (nth (Z.to_nat slotZ) (pws c) 0) e0)
          by (rewrite <- Ee0, <- KH; exact SL).
        unfold slot_repA in SL'. rewrite EP in SL'.
        destruct SL' as (_ & _ & IV & _). rewrite EP0, nthN_nth, Z_nat_NA by liaD. exact IV. }
      assert (HN0 : h_p (nth (Z.to_nat slotZ) (d_h d1) h_empty) <> None) by (rewrite KH, Ee0, EP; discriminate).
      assert (NEP : pv <> p0).
      { intros E. apply (DW' (Z.to_nat slotZ) ltac:(liaD) HN0).
        rewrite PWSK. rewrite EP0, nthN_nth, Z_nat_NA in E by liaD. symmetry. exact E. }
      assert (IO1 : ids_ok (nb ++ bl0') (d_alloc_n d1)) by (rewrite <- EB'; exact (di_ids _ DINV1)).
      assert (IO0 : ids_ok bl0' (d_alloc_n d1)).
      { destruct IO1 as [F1 N1]. split; [apply Forall_app in F1; exact (proj2 F1)|]. rewrite map_app in N1.
        exact (NoDup_app_remove_l _ _ N1). }
      assert (DINVc : dinv dc1') by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.dinv_blocksA; [exact DINV1| exact IO0]).
      (* the destructor, at the table without the grants; the model's, lifted *)
      pose proof (AM_KILL_INFX F2 dc1' (Z.to_N slotZ) z st p0 ltac:(change (d_h dc1') with (d_h d1); rewrite KH; exact EP) LA HA')
        as KSt.
      unfold kill_stmtA in KSt.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.pend_okA_at nb (zkill_inf z st) (hclr (Z.to_N slotZ) dc1'));
        [exact (KPEND_INF nb z st FA)| exact ED1|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (KSt RNG s); [exact (actx_site_pushlbA F NL' AOK)| exact (fpA_pushlbA F NL' RNG FP)| exact MKc| exact DINVc| | | reflexivity
                            | reflexivity| | reflexivity| exact FRM0].
        - change (ac_sp F2) with (ac_sp F). unfold ARM_STACK_A, KILL_STACK_A. rewrite unsigned_lit by liaD. liaD.
        - rewrite unsigned_lit by liaD. clear - SP16. Z.div_mod_to_equations. liaD.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.A_HPUT_RET. rewrite unsigned_lit by liaD. reflexivity. }
      cbv beta. intros [[] dk0] s2 RNG2 ms2 [FPLE PO]. unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MC2
                      & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.liftnbA fst snd].
      rewrite unsigned_lit in STK2 by liaD.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.A_HPUT_RET.
      rewrite (ret_pc_even (AddrA.f_dsl_hput + 0xc4)) by liaD.
      fold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.A_HPUT_RET.
      (* after the destructor: the pinned representation at the same arena list, the caller's blocks back *)
      pose proof MC2 as MC2'. apply MemInvAc_iff in MC2' as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (_ & _ & _ & _ & _ & _ & (ELA2 & LX2) & _). subst LA2.
      pose proof (minvo_unpushA (LAT LA HA') (fun _ _ _ _ _ => True) F NL' RNG2 dk0 s2 m2 cK LA LBL2 errv2 MO2 I) as MO2u.
      pose proof MO2u as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2u & _ & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & SPC2
                          & MI2 & ST2 & AUX2 & RTC2 & SZ02 & SW2 & SHZV2 & GLOB2 & VHU2 & PEN2).
      fold (LBa F LA (NL' ++ LBL2)) in HP2u.
      pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _). fold (LBa F2 LA LBL2) in HP2.
      destruct (stk_split psegs m2 (ac_lo F) (sp + -64) (ac_sp F) ST2 ltac:(liaD)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegs m2 (sp + -64) [CB 8 j8; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      { eapply (rw_cells_restoreA m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize Nat.add] in Ha; liaD|].
        cbn [cells_size csize Nat.add]. destruct (stk_split psegs m2 (sp + -64) (sp + -64 + Z.of_nat 64) (ac_sp F) ST2hi ltac:(liaD))
          as [X _]. exact X. }
      assert (FRM2' : rw_cells psegs m2 sp frame).
      { eapply (rw_cells_restoreA m' m2); [exact FRM'| intros a Ha; apply STK2; liaD| rewrite FSZ].
        destruct (stk_split psegs m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(liaD)) as [_ X]. exact X. }
      pose proof (kf_eq _ _ KF2) as EDK.
      assert (DKH : d_h dk0 = set_nthN (Z.to_N slotZ) (d_h d1) h_empty) by (rewrite EDK; reflexivity).
      assert (DKA : d_arena dk0 = d_arena d1 /\ d_t dk0 = d_t d1 /\ d_prog dk0 = d_prog d1 /\ d_cfg dk0 = d_cfg d1
                    /\ d_sched32 dk0 = d_sched32 d1 /\ d_alloc_n dk0 = d_alloc_n d1).
      { rewrite EDK. repeat split; reflexivity. }
      destruct DKA as (DKA & DKT & DKP & DKC & DKS & DKN).
      assert (PLPK : 0 < zlength (d_prog dk0)) by (rewrite DKP, KP; exact PLP).
      assert (MC2u : MemInvAc (fun _ _ _ _ _ => True) hp AI glob_shzA F RNG2 dk0 s2 m2 cK)
        by (apply MemInvAc_iff; exists LA, (NL' ++ LBL2), errv2; exact MO2u).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA (fun _ _ _ _ _ => True) hp AI glob_shzA F RNG2 dk0 s2 m2
                    cK AOK MC2u PLPK)
        as (WFCK & PREK & _ & _ & SZVK & _ & RVK & _ & _ & _).
      (* the pending stream survived the slot clear and the destructor *)
      assert (HPm' : AHEAPa (ac_L F2) RNG (psa_m s) (LBa F2 LA LBL0') m')
        by (pose proof MKc as (_ & _ & _ & _ & _ & _ & X & _); exact X).
      assert (SR2 : SROF m2 (bmapA (nb ++ bl0') (NL' ++ LBL0')) HA' pv o).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLP.srep_of_frameP _ _ _ _ REPL); [exact SR'|].
        eapply (pend_keep_killA F2 RNG RNG2 (psa_m s) (psa_m s2) LA LBL0' LBL2 m' m2 nb NL' bl0' pv p0 o HPm' HP2);
          [intros blk Hb; change (In blk (ac_lb F ++ NL')); apply in_or_app; right; exact Hb| exact PR2| exact PA2| exact WMk
          | exact LRn'| exact PM'| exact IA'| exact VIC| exact NEP]. }
      assert (SR3 : SROF m2 (bmapA (nb ++ d_blocks dk0) (NL' ++ LBL2)) HA' pv o)
        by (eapply srep_of_remapA; [exact LRn'| exact PM'| exact SR2]).
      assert (TA3 : forall a, fp_strmA pv a -> tfpA (d_t dk0) LA HA' a -> False)
        by (intros a Ha Ht; apply (TA' a Ha); rewrite <- DKT; exact Ht).
      assert (FRSk : forall b x, In b (map fst nb) -> In x (d_blocks dk0) -> fst x <> b)
        by (intros b' x Hb Hx; exact (FRS' b' x Hb (kf_sub _ _ KF2 x Hx))).
      assert (WDk : forall j, (j < 16)%nat -> j <> Z.to_nat slotZ -> h_p (nth j (d_h dk0) h_empty) <> None -> nth j (pws cK) 0 <> pv).
      { intros j Hj NEj Hn E. rewrite DKH, set_nthN_set_nth, Z_nat_NA, nth_set_nth_other in Hn by first [exact NEj| lia].
        apply (DW' j Hj Hn). rewrite set_nthN_set_nth, Z_nat_NA, nth_set_nth_other by first [exact NEj| lia]. exact E. }
      assert (ZOk : zt_slot_okA (d_t dk0) (hput_eA kind o n)) by (rewrite DKT, <- EKO; exact ZO').
      assert (DINVk : dinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnbA nb dk0)).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnbA.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.dinv_blocksA; [exact DINV2|].
        pose proof (di_ids _ DINV2) as IOk. rewrite DKN in IOk |- *.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.ids_ok_addnbA nb (d_blocks dk0) bl0' (d_alloc_n d1) IO1 IOk FRSk). }
      assert (KFk : kill_frame (hclr (Z.to_N slotZ) d1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnbA nb dk0))
        by (rewrite ED1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.kill_frame_addnbA; exact KF2).
      (* the tail of dsl_hput: the slot store, the frame down, the return *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.dsl_hput_tailA RNG2 sp (V_A F) cK slotZ kind pv n (ac_lo F) m2
                  FR2 fc2 j8 x1 x8 x9 x18 x19 x20 x21 (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5
                  a6 a7 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6);
          [exact V2| exact WFCK| | exact RVK| exact MI2| exact SLR| exact HK'| exact Hp'| exact Hn'| exact ST2lo| exact LOA'| liaD
          | exact VLOW'| exact FRh2| exact SZVK| | | ].
        - pose proof PREK as (_ & ALK & _). exact ALK.
        - rngkx FPLE FSTK'.
        - rngkx FPLE FV.
        - rngkx FPLE FVS. }
      intros ms3 PT. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hput_tail_postA in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      split; [exact FPLE|].
      (* the filed state at m3 *)
      set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, pv, n))) in *.
      set (dk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnbA nb dk0) in *.
      set (d3 := sd_h dk (set_nthN (Z.to_N slotZ) (d_h dk) {| h_kind := kind; h_p := Some o; h_n := n |})).
      assert (HLK : length (mv_h cK) = 16%nat)
        by (subst cK; vmcbn; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list_length; [exact HL16| liaD]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) pv).
      { subst c3. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HLK; liaD).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by liaD. reflexivity. }
      assert (D3 : forall X n, (X + n <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n <= sp - 64 \/ sp <= X) ->
                   disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] X n).
      { intros X n0' H1 H2. cbn [disjoint_from fst snd].
        (* r2 speed (         ,     ; k48: 1.9 s u over the walk's context): D3's own premises and the slot bound *)
        repeat split; try exact I; first [ (clear - H1 H2 SLR; lia) | lia ]. }
      assert (WA3 : warmA F [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] []).
      { apply warmA_cons_V; [liaD| unfold A_V_SIZE; liaD|]. apply warmA_cons_stk; [liaD| liaD|]. apply warmA_nil. }
      assert (FRM3 : rw_cells psegs m3 sp frame).
      { eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3|]. apply D3; [right; liaD| right; liaD]. }
      assert (STF3 : stk psegs m3 (ac_lo F) (ac_sp F)).
      { apply (stk_merge psegs m3 (ac_lo F) sp (ac_sp F)); [exact ST3| | liaD].
        destruct (stk_split psegs m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(liaD)) as [_ X].
        eapply stk_transport_disjoint; [exact X| exact MU3| exact WM3|]. apply D3; [right; liaD| right; liaD]. }
      assert (SO3 : stdout_file m3 (psa_so s2)).
      { eapply stdout_file_munchA; [exact SO2| exact MU3| exact WM3| |]; apply D3; liaD. }
      assert (SZ03 : stk_shz0 psegs m3 (ac_sp F) 131072).
      { pose proof (stk_shadow_rangeA (ac_sp F) ltac:(liaD) ltac:(liaD)) as (SR1 & SR2').
        unfold stk_shz0, shz0, u8ro in SZ02 |- *. eapply bytes_at_transport; [exact SZ02| exact MU3|]. rewrite repeat_length.
        apply D3; [unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV; liaD| left; liaD]. }
      assert (SCR3 : scratch_okA m3 d3 LA).
      { eapply scratch_okA_munchA; [exact SCR2| reflexivity| exact MU3| exact WM3| | | | |].
        1-4: apply D3; liaD.
        intros bq Hbq. assert (INq : In bq (ac_lb F ++ LA ++ NL' ++ LBL2))
          by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        pose proof (blkA_range AI _ _ _ F _ (NL' ++ LBL2) m2 bq HP2u INq) as (R1 & R2 & R3).
        assert (VB : ab3_addr bq + ab3_size bq <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr bq)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.V_apart_blk; eassumption).
        apply D3; [unfold A_V_SIZE in VB; liaD| left; liaD]. }
      assert (DHLK : length (d_h dk0) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3).
      { subst d3. apply dinv_set_hA; [exact DINVk| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth. exact DHLK.
        - apply Forall_set_nthA; [exact (vw_h _ (di_wf _ DINV2))|]. cbn.
          destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF in *; liaD.
        - apply Forall_set_nthA; [exact (di_h0 _ DINV2)|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; intros; liaD.
        - apply Forall_set_nthA; [exact (di_bytes _ DINV2)|]. intros bs' [Eb|Eb]; cbn in Eb;
            destruct KO as [[_ (z' & ds' & ->)]|[_ (z' & s' & ->)]]; discriminate Eb. }
      assert (REL3' : vm_rel hp (ac_pay F) (ac_cfg F)
                        (sd_h dk0 (set_nthN (Z.to_N slotZ) (d_h dk0) {| h_kind := kind; h_p := Some o; h_n := n |})) c3).
      { subst c3. pose proof REL2 as RR. unfold vm_rel in RR |- *. dvcbnH_in RR. dvcbnH. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA by (rewrite ?HLK; liaD).
        apply hs_rel_putA; [assumption| rewrite HLK; lia|]. unfold h_rel. cbn. repeat split; try lia. apply LR_HP_SOME. lia. }
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3) by exact REL3'.
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      assert (LRF3 : LIB m2 d3 (pws c3) LA (NL' ++ LBL2)).
      { exists HA'. rewrite PWS3. subst d3 dk. rewrite !set_nthN_set_nth, !Z_nat_NA by liaD.
        assert (E0 : nth (Z.to_nat slotZ) (d_h dk0) h_empty = h_empty).
        { rewrite DKH, set_nthN_set_nth, Z_nat_NA by liaD. apply nth_set_nth_same. rewrite KH, DHL. liaD. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLP.FILE_PEND_A_ok _ _ _ _ REPL m2 dk0 (pws cK) LA LBL2 HA'
                      (Z.to_nat slotZ) (hput_eA kind o n) pv nb NL' o LX2 ltac:(liaD) E0 LRn' FRSk PM' eq_refl EK' LP' IA' PVR' SR3
                      TA3 WDk ZOk) as LF.
        exact LF. }
      assert (MC3 : MemInvAc LIB hp AI glob_shzA F RNG2 d3 s2 m3 c3).
      { eapply (minv_closeG (fun _ _ _ _ _ => True) LIB LR_FRAMEL F RNG2 dk0 d3 s2 m2 m3 _ cK c3 LA (NL' ++ LBL2) errv2 MO2u AOK
                  MU3 WM3 WA3 MI3 STF3 SO3 SZ03 SCR3 V3 REL3 WF3 LRF3);
          subst d3 dk c3; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnbA; vmcbn; dvcbnH; reflexivity. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.hputLA_postA.
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk, c3.
      split; [reflexivity|]. split; [exact FRM2|]. split; [exact MC3|]. split; [exact FRM3|].
      split.
      { eapply presFA_transA; [eapply presFA_transA|].
        - eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []].
        - apply presFA_False_winA. intros a Ha HC. apply PR2; [exact Ha| exact (aclient_pushlbA AI F NL' _ a HC)].
        - eapply presF_armA; [exact HP2u| exact AOK| exact MU3| exact WM3| exact WA3| intros iv []]. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact KFk|].
      split; [exact DINVk|].
      split; [reflexivity|]. split; [exact DINV3|].
      split; [change 16%N with (Z.to_N 16); apply Z2N.inj_lt; liaD|].
      split; [rewrite PWS3; apply nthN_set_nthN_sameA; rewrite Z_nat_NA by liaD; unfold pws; rewrite length_map, HLK; liaD|].
      intros a Ra IB Wa. apply WM3. apply (WMk a Ra); [| apply WM; exact Wa].
      destruct IB as (bq & Hbq & Rbq). exists bq. split; [| exact Rbq].
      change (In bq ((ac_lb F ++ NL') ++ LA)).
      apply in_app_or in Hbq as [Hbq|Hbq]; apply in_or_app; [left; apply in_or_app; left; exact Hbq| right; exact Hbq].
  Qed.

  (** r2 speed (         ,      (4)): hput_siteLA's deflateEnd branch (the victim slot held a deflate stream), split off
      as a Section lemma so the main Qed is under the gate (k49: 2.32 s u with both destructor branches; k50 with both
      stubbed: 0.74 s u). Statement generated by                                      from a Show dump at the cut (after
      the branch's clear), with EVERY context name as a premise; the context's local definitions (slotZ, dc, dc1, e0)
      are let-binders (x : T := body), as at the cut (                  ); the proof is the branch's text verbatim *)
  Lemma hput_tail_deflW :
    forall (F : actxA)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (m : mem)
      (c : vmc)
      (LA : list ablk3)
      (errv : word)
      (kind : Z)
      (o : zobj)
      (pv : Z)
      (n : Z)
      (nb : list (N * (aptrA * Z)))
      (sp : Z)
      (frame : list cell)
      (x1 : word)
      (x5 : word)
      (x6 : word)
      (x7 : word)
      (x8 : word)
      (x9 : word)
      (x14 : word)
      (x15 : word)
      (x16 : word)
      (x17 : word)
      (x18 : word)
      (x19 : word)
      (x20 : word)
      (x21 : word)
      (x22 : word)
      (x23 : word)
      (x24 : word)
      (x25 : word)
      (x26 : word)
      (x27 : word)
      (x28 : word)
      (x29 : word)
      (x30 : word)
      (x31 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (AOK : actx_siteA F)
      (FP : fpA F RNG)
      (V : VAT psegs m (V_A F) c)
      (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c)
      (WF : vm_wf d)
      (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA)
      (SCR : scratch_okA m d LA)
      (NL : list ablk3)
      (LBL0 : list ablk3)
      (LRP : PEND o pv n nb m d (pws c) LA (NL ++ LBL0))
      (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA (NL ++ LBL0)) m)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (SO : stdout_file m (psa_so s))
      (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)))
      (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)))
      (pbf : aptrA)
      (Abf : Z)
      (nbf : Z)
      (EBF : ac_buf F = (pbf, Abf, nbf))
      (MI : mem_inv psegs m)
      (STK : stk psegs m (ac_lo F) (ac_sp F))
      (SZ0 : stk_shz0 psegs m (ac_sp F) 131072)
      (SW : stk_shw psegs m (ac_sp F) 131072)
      (SHZV : shz0 psegs m (V_A F) A_V_SIZE)
      (GLOB : glob_shzA m)
      (VHU : vhull_okA RNG m (V_A F))
      (PENm : PenvA.penvA_m m)
      (PENr : PenvA.penvA_rng RNG)
      (DINV : dinv d)
      (PLP : 0 < zlength (d_prog d))
      (FRM : rw_cells psegs m sp frame)
      (FSZ : sp + Z.of_nat (cells_size frame) = ac_sp F)
      (SPT : sp <= ac_sp F - 32)
      (SP16 : sp mod 16 = 0)
      (SPLO : ac_sp F - 131072 + 32768 + 64 <= sp)
      (KO : kind = K_DEF /\ (exists (z : zstrm) (ds : deflate_state), o = ZO_def z ds) \/ kind = K_INF /\ exists (z : zstrm) (st : inflate_state), o = ZO_inf z st)
      (NR : 0 <= n < 2 ^ 64)
      (RA2 : bv_unsigned x1 mod 2 = 0)
      (FRM0 : frm0 fc)
      (LR_FRAMEL : forall (m m' : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3), LIB m d ps LA LBL -> (forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ A_DSLC_LO <= a < A_DSLC_HI \/ (exists a' : Z, (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a') -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) -> arena_blocks_ofA d LA -> LIB m' d ps LA LBL)
      (LR_HP_NONE : forall pv : Z, hp None pv <-> pv = 0)
      (LR_HP_SOME : forall (o : zobj) (pv : Z), 0 < pv < 2 ^ 64 -> hp (Some o) pv)
      (MO0 : MemInvAo (PEND o pv n nb) hp AI glob_shzA F RNG d s m c LA (NL ++ LBL0) errv)
      (bl0 : list (N * (aptrA * Z)))
      (HA : Z -> option Z)
      (LRn : lbl_relA nb NL)
      (EB : d_blocks d = nb ++ bl0)
      (LX : LIBX m (sd_blocks d bl0) (pws c) LA LBL0 HA)
      (LP : lib_payload (Some o) = true)
      (PM : Permutation (map fst nb) (obj_blksA (Some o)))
      (FRS : forall (b : N) (x : N * (aptrA * Z)), In b (map fst nb) -> In x bl0 -> x.1 <> b)
      (IA : in_lib_arenaA LA pv 112)
      (PVR : 0 < pv < 2 ^ 64)
      (SR : SROF m (bmapA (nb ++ bl0) (NL ++ LBL0)) HA pv o)
      (TA : forall a : Z, fp_strmA pv a -> tfpA (d_t d) LA HA a -> False)
      (DW : forall j : nat, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j (pws c) 0 <> pv)
      (ZO : zt_slot_okA (d_t d) (hput_eA (kind_ofA (Some o)) o n))
      (A32 : ac_sp F mod 32 = 0)
      (ALO : ATOP + 4096 <= ac_lo F)
      (ALS : ac_lo F + 131072 <= ac_sp F)
      (AAB : ac_sp F <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (FR32 : ac_fr F mod 32 = 0)
      (INB : In (pbf, Abf, nbf) (ac_lb F))
      (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F))
      (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ))
      (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b))
      (VFK : exists c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c)
      (UZ2 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U (ac_L F)))
      (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F)))
      (RV : amem_rng (V_A F) A_V_SIZE)
      (VIM : AddrA.img_hi <= V_A F)
      (VAB : V_A F + A_V_SIZE <= ac_ab F /\ atraces_okA (ac_L F))
      (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F))
      (FV : ExecF.rng RNG (V_A F) A_V_SIZE)
      (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE)))
      (FFR : ExecF.rng RNG (ac_fr F) 2048)
      (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256)
      (MC : MemInvAc (PEND o pv n nb) hp AI glob_shzA F RNG d s m c)
      (WFC : vmc_wf c)
      (RVV : amem_rng (V_A F) VSIZE)
      (VIM' : AddrA.img_hi <= V_A F)
      (PLC : 0 < mv_prog_len c)
      (EKO : kind_ofA (Some o) = kind)
      (VT : V_A F + VSIZE <= ATOP)
      (E1 : mv_prog c = ac_pay F)
      (E2 : mv_prog_len c = zlength (d_prog d))
      (b : Z)
      (d1 : DS)
      (EU : u8DA d = (b, d1))
      (UB : b = u8_val c (to_bytes (d_prog d)))
      (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (u8_pc c)))
      (WF1 : vm_wf d1)
      (K1 : dkeepA d d1)
      (DINV1 : dinv d1)
      (BR : 0 <= b < 256)
      (slotZ : Z := b mod 16)
      (SLR : 0 <= slotZ < 16)
      (KP : d_prog d1 = d_prog d)
      (KC : d_cfg d1 = d_cfg d)
      (KFE : d_fe d1 = d_fe d)
      (KH : d_h d1 = d_h d)
      (KT : d_t d1 = d_t d)
      (KA : d_arena d1 = d_arena d)
      (KB : d_blocks d1 = d_blocks d)
      (KS : d_sched32 d1 = d_sched32 d)
      (KN : d_alloc_n d1 = d_alloc_n d)
      (KOB : d_out_bytes d1 = d_out_bytes d)
      (KOW : d_out_written d1 = d_out_written d)
      (KDG : d_digest d1 = d_digest d)
      (KTE : d_terse d1 = d_terse d)
      (KL : d_live d1 = d_live d)
      (KB' : d_blocks d1 = d_blocks d)
      (EB1 : d_blocks d1 = nb ++ bl0)
      (dc : DS := sd_blocks d bl0)
      (dc1 : DS := sd_blocks d1 bl0)
      (REL0 : vm_rel hp (ac_pay F) (ac_cfg F) dc c)
      (WF0 : vm_wf dc)
      (LX1 : LIBX m dc1 (pws c) LA LBL0 HA)
      (kd : Z)
      (p0 : Z)
      (n0 : Z)
      (NTH : nth_error (mv_h c) (Z.to_nat slotZ) = Some (kd, p0, n0))
      (e0 : handle zobj := nthN (Z.to_N slotZ) (d_h d) h_empty)
      (EKD : kd = h_kind e0)
      (HPP : hp (h_p e0) p0)
      (P0R : 0 <= p0 < 2 ^ 64)
      (EN0 : n0 = h_n e0)
      (KD : kd = K_DEF <-> exists (z : zstrm) (ds : deflate_state), h_p e0 = Some (ZO_def z ds))
      (KI : kd = K_INF <-> exists (z : zstrm) (st : inflate_state), h_p e0 = Some (ZO_inf z st))
      (K0 : kd = 0 -> h_p e0 = None)
      (KDR : 0 <= kd <= 64)
      (EP0 : p0 = nthN (Z.to_N slotZ) (pws c) 0)
      (HK' : 0 <= kind < 2 ^ 31)
      (Hp' : zu64 pv)
      (Hn' : zu64 n)
      (LOA' : ATOP <= ac_lo F)
      (LO' : ac_lo F + 4192 <= sp)
      (FS0 : 0 <= Z.of_nat (cells_size frame))
      (SP47' : sp <= 2 ^ 47)
      (VLOW' : V_A F + VSIZE <= ac_lo F)
      (SEPP' : mv_prog c + mv_prog_len c <= ac_lo F)
      (SZS' : stk_shz0 psegs m (sp - 64) 4128)
      (STlo : stk psegs m (ac_lo F) sp)
      (SThi : stk psegs m sp (ac_sp F))
      (FSTK' : ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      (HL16 : length (mv_h c) = 16%nat)
      (DHL : length (d_h d) = 16%nat)
      (SPW : ATOP + 4096 <= sp - 4192)
      (VL6 : V_A F + 648 <= ac_lo F)
      (SHW : 2147450880 <= shadow_of (sp - 4192) /\ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= 17594333495296)
      (DW0 : forall X n : Z, X + n <= V_A F + 16 \/ V_A F + 648 <= X -> X + n <= sp - 4192 \/ sp <= X -> X + n <= shadow_of (sp - 4192) \/ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= X -> disjoint_from (A_hputA.hput_ws (V_A F) slotZ sp) X n)
      (WA : warmA F (A_hputA.hput_ws (V_A F) slotZ sp) [])
      (EK' : h_kind (hput_eA kind o n) = kind_ofA (Some o)),
    kd = 3 -> A_hputA.hput_kdtor RNG x1 (wz (ac_gp F)) (wz RATP_A) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) c (to_bytes (d_prog d)) kind pv n (ac_lo F) m (fun ms' : machine_state => implMDA RNG ((if kd =? 0 then ret () else modify (fun d0 : DS => sd_h d0 (set_nthN (Z.to_N slotZ) (d_h d0) h_empty));;; KILLDA kd (h_p e0) (h_n e0)) d1) s (fun (r : () * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => implMDA RNG' ((modify (fun d0 : DS => sd_h d0 (set_nthN (Z.to_N slotZ) (d_h d0) {| h_kind := kind; h_p := Some o; h_n := n |}));;; ret (Z.to_N slotZ)) r.2) s' (fun (r0 : N * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'1 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG'0 /\ A_hputLS.hputLA_postA srep_defA srep_infA trepA tfpA hp AI glob_shzA F d m LA sp frame kind o pv n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r0 s'0 RNG'0 ms'1) ms'0) ms') A_hclearA.A_DEFLATE_END p0.
  Proof.
 intros F RNG d s m c LA errv kind o pv n nb sp frame x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR NL LBL0 LRP HP AEF SO PAY CFG pbf Abf nbf EBF MI STK SZ0 SW SHZV GLOB VHU PENm PENr DINV PLP FRM FSZ SPT SP16 SPLO KO NR RA2 FRM0 LR_FRAMEL LR_HP_NONE LR_HP_SOME MO0 bl0 HA LRn EB LX LP PM FRS IA PVR SR TA DW ZO A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FV FVS FFR FFRS MC WFC RVV VIM' PLC EKO VT E1 E2 b d1 EU UB REL1 WF1 K1 DINV1 BR slotZ SLR KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE KL KB' EB1 dc dc1 REL0 WF0 LX1 kd p0 n0 NTH e0 EKD HPP P0R EN0 KD KI K0 KDR EP0 HK' Hp' Hn' LOA' LO' FS0 SP47' VLOW' SEPP' SZS' STlo SThi FSTK' HL16 DHL SPW VL6 SHW DW0 WA EK'.
 pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      intros EK m' j8 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HD.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      destruct HD as (V' & MI' & ST' & FRh & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hv1, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hslot
        in V', MU |- *.
      rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list (mv_h c) (Z.to_nat slotZ)))
        in *.
      (* the model: clear the slot, then the destructor *)
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(unfold K_DEF in EK; liaD)). apply implMDA_modify_bind.
      destruct (proj1 KD EK) as (z & ds & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold z_killD. rewrite EP.
      (* the destructor's pre at m', over the pending representation *)
      assert (FRM' : rw_cells psegs m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW0; [right; liaD| right; liaD| right; liaD]. }
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m' (ac_lo F) (sp + -64) _ ST' FRh ltac:(liaD)) as X. cbn [cells_size csize Nat.add] in X.
        replace (sp + -64 + Z.of_nat 64) with sp in X by liaD.
        apply (stk_merge psegs m' (ac_lo F) sp (ac_sp F)); [exact X| | liaD].
        eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]. apply DW0; [right; liaD| right; liaD| right; liaD]. }
      assert (SO' : stdout_file m' (psa_so s)).
      { eapply stdout_file_munchA; [exact SO| exact MU| exact WM| |]; apply DW0; liaD. }
      assert (SZ0' : stk_shz0 psegs m' (ac_sp F) 131072).
      { unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *.
        eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|].
        intros x Hx Hn. replace (sp - 64 - 4128) with (sp - 4192) in Hn by liaD.
        rewrite (nshz_win4128 sp SP16 ltac:(liaD)) in Hn.
        apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR); [| liaD| exact SP16| | exact Hn].
        - unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV. liaD.
        - apply (stk_shadow_bandA (ac_sp F) x); [liaD| liaD| exact Hx]. }
      assert (DB : forall bq, In bq LA ->
                   disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| liaD| liaD].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
      assert (SCRK : scratch_okA m' d1 LA).
      { eapply scratch_okA_munchA; [exact SCR| exact KT| exact MU| exact WM| | | | | exact DB]; apply DW0; liaD. }
      assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. apply (vm_rel_hclrHA hp LR_HP_NONE F d1 (set_pc c (u8_pc c)) slotZ REL1 ltac:(liaD)). vmcbn. rewrite HL16. liaD. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_hA. rewrite <- (pws_set_hA c). apply (pws_hclear_restoreA c slotZ kd p0 n0 NTH). liaD. }
      assert (MKp : MemInvKcA (PEND o pv n nb) hp AI glob_shzA F RNG (Z.to_N slotZ) p0 d1 s m' cK LA (NL ++ LBL0)).
      { eapply (minvK_closeHA (PEND o pv n nb) hp AI glob_shzA
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLP.PEND_FRAME_A_ok _ _ _ _ REPL o pv n nb)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLP.PEND_VM_A_ok _ _ _ _ o pv n nb)
                  GS_FRAME ACI_FILE ACI_BUF F RNG d d1 s m m' _ c cK LA (NL ++ LBL0) errv (Z.to_N slotZ) p0 MO0 AOK MU WM WA MI'
                  STF SO' SZ0' SCRK V' RELK WF1); first [subst cK; vmcbn; reflexivity| exact PWSK| assumption]. }
      (* the pending representation at m': the table without the grants, the grants' blocks, the stream *)
      pose proof MKp as (_ & _ & _ & _ & _ & _ & _ & LRK & _).
      destruct LRK as (NL' & LBL0' & bl0' & HA' & ELBL' & LRn' & EB' & LX' & LP' & PM' & FRS' & IA' & PVR' & SR' & TA' & DW'
                       & ZO').
      rewrite ELBL' in MKp.
      set (F2 := pushlbA F NL').
      set (dc1' := sd_blocks d1 bl0').
      assert (MKc : MemInvKcA (LAT LA HA') hp AI glob_shzA F2 RNG (Z.to_N slotZ) p0 dc1' s m' cK LA LBL0')
        by exact (minvKc_pushA (PEND o pv n nb) (LAT LA HA') F RNG (Z.to_N slotZ) p0 d1 bl0' s m' cK LA NL' LBL0' MKp
                    (conj eq_refl LX')).
      assert (ED1 : hclr (Z.to_N slotZ) d1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnbA nb (hclr (Z.to_N slotZ) dc1')).
      { rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.hclr_addnbA nb). f_equal. symmetry.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnb_sdbA. exact EB'. }
      assert (Ee0 : nth (Z.to_nat slotZ) (d_h d) h_empty = e0) by (subst e0; rewrite nthN_nth, Z_nat_NA by liaD; reflexivity).
      (* the victim's blocks are not the grants *)
      assert (FA : Forall (fun b' => ~ In b' (map fst nb)) (def_blksA ds)).
      { apply Forall_forall. intros b' Hb Hn.
        pose proof LX' as (_ & _ & _ & PMX & _).
        assert (Hb' : In b' (slots_blksA (d_h dc1'))).
        { unfold slots_blksA. apply in_flat_map. exists e0. split.
          - change (d_h dc1') with (d_h d1). rewrite KH. rewrite <- Ee0. apply nth_In. rewrite DHL. liaD.
          - rewrite EP. exact Hb. }
        apply (Permutation_in _ (Permutation_sym PMX)) in Hb'.
        apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS' b' x Hn Hx Ex). }
      (* the victim's z_stream: a payload arena block's, at another word than the pending stream's *)
      assert (VIC : in_lib_arenaA LA p0 112).
      { pose proof LX' as (_ & (_ & SL) & _). specialize (SL (Z.to_nat slotZ) ltac:(liaD)). rewrite PWSK in SL.
        assert (SL' : slot_repA srep_defA srep_infA m' (bmapA bl0' LBL0') HA' LA (nth (Z.to_nat slotZ) (pws c) 0) e0)
          by (rewrite <- Ee0, <- KH; exact SL).
        unfold slot_repA in SL'. rewrite EP in SL'.
        destruct SL' as (_ & _ & IV & _). rewrite EP0, nthN_nth, Z_nat_NA by liaD. exact IV. }
      assert (HN0 : h_p (nth (Z.to_nat slotZ) (d_h d1) h_empty) <> None) by (rewrite KH, Ee0, EP; discriminate).
      assert (NEP : pv <> p0).
      { intros E. apply (DW' (Z.to_nat slotZ) ltac:(liaD) HN0).
        rewrite PWSK. rewrite EP0, nthN_nth, Z_nat_NA in E by liaD. symmetry. exact E. }
      assert (IO1 : ids_ok (nb ++ bl0') (d_alloc_n d1)) by (rewrite <- EB'; exact (di_ids _ DINV1)).
      assert (IO0 : ids_ok bl0' (d_alloc_n d1)).
      { destruct IO1 as [F1 N1]. split; [apply Forall_app in F1; exact (proj2 F1)|]. rewrite map_app in N1.
        exact (NoDup_app_remove_l _ _ N1). }
      assert (DINVc : dinv dc1') by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.dinv_blocksA; [exact DINV1| exact IO0]).
      (* the destructor, at the table without the grants; the model's, lifted *)
      pose proof (AM_KILL_DEFX F2 dc1' (Z.to_N slotZ) z ds p0 ltac:(change (d_h dc1') with (d_h d1); rewrite KH; exact EP) LA HA')
        as KSt.
      unfold kill_stmtA in KSt.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.pend_okA_at nb (zkill_def z ds) (hclr (Z.to_N slotZ) dc1'));
        [exact (KPEND_DEF nb z ds FA)| exact ED1|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (KSt RNG s); [exact (actx_site_pushlbA F NL' AOK)| exact (fpA_pushlbA F NL' RNG FP)| exact MKc| exact DINVc| | | reflexivity
                            | reflexivity| | reflexivity| exact FRM0].
        - change (ac_sp F2) with (ac_sp F). unfold ARM_STACK_A, KILL_STACK_A. rewrite unsigned_lit by liaD. liaD.
        - rewrite unsigned_lit by liaD. clear - SP16. Z.div_mod_to_equations. liaD.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.A_HPUT_RET. rewrite unsigned_lit by liaD. reflexivity. }
      cbv beta. intros [[] dk0] s2 RNG2 ms2 [FPLE PO]. unfold kill_postA in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MC2
                      & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.liftnbA fst snd].
      rewrite unsigned_lit in STK2 by liaD.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.A_HPUT_RET.
      rewrite (ret_pc_even (AddrA.f_dsl_hput + 0xc4)) by liaD.
      fold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.A_HPUT_RET.
      (* after the destructor: the pinned representation at the same arena list, the caller's blocks back *)
      pose proof MC2 as MC2'. apply MemInvAc_iff in MC2' as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (_ & _ & _ & _ & _ & _ & (ELA2 & LX2) & _). subst LA2.
      pose proof (minvo_unpushA (LAT LA HA') (fun _ _ _ _ _ => True) F NL' RNG2 dk0 s2 m2 cK LA LBL2 errv2 MO2 I) as MO2u.
      pose proof MO2u as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2u & _ & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & SPC2
                          & MI2 & ST2 & AUX2 & RTC2 & SZ02 & SW2 & SHZV2 & GLOB2 & VHU2 & PEN2).
      fold (LBa F LA (NL' ++ LBL2)) in HP2u.
      pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _). fold (LBa F2 LA LBL2) in HP2.
      destruct (stk_split psegs m2 (ac_lo F) (sp + -64) (ac_sp F) ST2 ltac:(liaD)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegs m2 (sp + -64) [CB 8 j8; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      { eapply (rw_cells_restoreA m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize Nat.add] in Ha; liaD|].
        cbn [cells_size csize Nat.add]. destruct (stk_split psegs m2 (sp + -64) (sp + -64 + Z.of_nat 64) (ac_sp F) ST2hi ltac:(liaD))
          as [X _]. exact X. }
      assert (FRM2' : rw_cells psegs m2 sp frame).
      { eapply (rw_cells_restoreA m' m2); [exact FRM'| intros a Ha; apply STK2; liaD| rewrite FSZ].
        destruct (stk_split psegs m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(liaD)) as [_ X]. exact X. }
      pose proof (kf_eq _ _ KF2) as EDK.
      assert (DKH : d_h dk0 = set_nthN (Z.to_N slotZ) (d_h d1) h_empty) by (rewrite EDK; reflexivity).
      assert (DKA : d_arena dk0 = d_arena d1 /\ d_t dk0 = d_t d1 /\ d_prog dk0 = d_prog d1 /\ d_cfg dk0 = d_cfg d1
                    /\ d_sched32 dk0 = d_sched32 d1 /\ d_alloc_n dk0 = d_alloc_n d1).
      { rewrite EDK. repeat split; reflexivity. }
      destruct DKA as (DKA & DKT & DKP & DKC & DKS & DKN).
      assert (PLPK : 0 < zlength (d_prog dk0)) by (rewrite DKP, KP; exact PLP).
      assert (MC2u : MemInvAc (fun _ _ _ _ _ => True) hp AI glob_shzA F RNG2 dk0 s2 m2 cK)
        by (apply MemInvAc_iff; exists LA, (NL' ++ LBL2), errv2; exact MO2u).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA (fun _ _ _ _ _ => True) hp AI glob_shzA F RNG2 dk0 s2 m2
                    cK AOK MC2u PLPK)
        as (WFCK & PREK & _ & _ & SZVK & _ & RVK & _ & _ & _).
      (* the pending stream survived the slot clear and the destructor *)
      assert (HPm' : AHEAPa (ac_L F2) RNG (psa_m s) (LBa F2 LA LBL0') m')
        by (pose proof MKc as (_ & _ & _ & _ & _ & _ & X & _); exact X).
      assert (SR2 : SROF m2 (bmapA (nb ++ bl0') (NL' ++ LBL0')) HA' pv o).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLP.srep_of_frameP _ _ _ _ REPL); [exact SR'|].
        eapply (pend_keep_killA F2 RNG RNG2 (psa_m s) (psa_m s2) LA LBL0' LBL2 m' m2 nb NL' bl0' pv p0 o HPm' HP2);
          [intros blk Hb; change (In blk (ac_lb F ++ NL')); apply in_or_app; right; exact Hb| exact PR2| exact PA2| exact WMk
          | exact LRn'| exact PM'| exact IA'| exact VIC| exact NEP]. }
      assert (SR3 : SROF m2 (bmapA (nb ++ d_blocks dk0) (NL' ++ LBL2)) HA' pv o)
        by (eapply srep_of_remapA; [exact LRn'| exact PM'| exact SR2]).
      assert (TA3 : forall a, fp_strmA pv a -> tfpA (d_t dk0) LA HA' a -> False)
        by (intros a Ha Ht; apply (TA' a Ha); rewrite <- DKT; exact Ht).
      assert (FRSk : forall b x, In b (map fst nb) -> In x (d_blocks dk0) -> fst x <> b)
        by (intros b' x Hb Hx; exact (FRS' b' x Hb (kf_sub _ _ KF2 x Hx))).
      assert (WDk : forall j, (j < 16)%nat -> j <> Z.to_nat slotZ -> h_p (nth j (d_h dk0) h_empty) <> None -> nth j (pws cK) 0 <> pv).
      { intros j Hj NEj Hn E. rewrite DKH, set_nthN_set_nth, Z_nat_NA, nth_set_nth_other in Hn by first [exact NEj| lia].
        apply (DW' j Hj Hn). rewrite set_nthN_set_nth, Z_nat_NA, nth_set_nth_other by first [exact NEj| lia]. exact E. }
      assert (ZOk : zt_slot_okA (d_t dk0) (hput_eA kind o n)) by (rewrite DKT, <- EKO; exact ZO').
      assert (DINVk : dinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnbA nb dk0)).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnbA.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.dinv_blocksA; [exact DINV2|].
        pose proof (di_ids _ DINV2) as IOk. rewrite DKN in IOk |- *.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.ids_ok_addnbA nb (d_blocks dk0) bl0' (d_alloc_n d1) IO1 IOk FRSk). }
      assert (KFk : kill_frame (hclr (Z.to_N slotZ) d1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnbA nb dk0))
        by (rewrite ED1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.kill_frame_addnbA; exact KF2).
      (* the tail of dsl_hput: the slot store, the frame down, the return *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.dsl_hput_tailA RNG2 sp (V_A F) cK slotZ kind pv n (ac_lo F) m2
                  FR2 fc2 j8 x1 x8 x9 x18 x19 x20 x21 (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5
                  a6 a7 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6);
          [exact V2| exact WFCK| | exact RVK| exact MI2| exact SLR| exact HK'| exact Hp'| exact Hn'| exact ST2lo| exact LOA'| liaD
          | exact VLOW'| exact FRh2| exact SZVK| | | ].
        - pose proof PREK as (_ & ALK & _). exact ALK.
        - rngkx FPLE FSTK'.
        - rngkx FPLE FV.
        - rngkx FPLE FVS. }
      intros ms3 PT. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hput_tail_postA in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      split; [exact FPLE|].
      (* the filed state at m3 *)
      set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, pv, n))) in *.
      set (dk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnbA nb dk0) in *.
      set (d3 := sd_h dk (set_nthN (Z.to_N slotZ) (d_h dk) {| h_kind := kind; h_p := Some o; h_n := n |})).
      assert (HLK : length (mv_h cK) = 16%nat)
        by (subst cK; vmcbn; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.hclear_list_length; [exact HL16| liaD]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) pv).
      { subst c3. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HLK; liaD).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by liaD. reflexivity. }
      assert (D3 : forall X n, (X + n <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n <= sp - 64 \/ sp <= X) ->
                   disjoint_from [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] X n).
      { intros X n0' H1 H2. cbn [disjoint_from fst snd].
        (* r2 speed (         ,     ; k48: 1.9 s u over the walk's context): D3's own premises and the slot bound *)
        repeat split; try exact I; first [ (clear - H1 H2 SLR; lia) | lia ]. }
      assert (WA3 : warmA F [(V_A F + 192 + 24 * slotZ, V_A F + 192 + 24 * slotZ + 24); (sp - 64, sp)] []).
      { apply warmA_cons_V; [liaD| unfold A_V_SIZE; liaD|]. apply warmA_cons_stk; [liaD| liaD|]. apply warmA_nil. }
      assert (FRM3 : rw_cells psegs m3 sp frame).
      { eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3|]. apply D3; [right; liaD| right; liaD]. }
      assert (STF3 : stk psegs m3 (ac_lo F) (ac_sp F)).
      { apply (stk_merge psegs m3 (ac_lo F) sp (ac_sp F)); [exact ST3| | liaD].
        destruct (stk_split psegs m2 (sp + -64) sp (ac_sp F) ST2hi ltac:(liaD)) as [_ X].
        eapply stk_transport_disjoint; [exact X| exact MU3| exact WM3|]. apply D3; [right; liaD| right; liaD]. }
      assert (SO3 : stdout_file m3 (psa_so s2)).
      { eapply stdout_file_munchA; [exact SO2| exact MU3| exact WM3| |]; apply D3; liaD. }
      assert (SZ03 : stk_shz0 psegs m3 (ac_sp F) 131072).
      { pose proof (stk_shadow_rangeA (ac_sp F) ltac:(liaD) ltac:(liaD)) as (SR1 & SR2').
        unfold stk_shz0, shz0, u8ro in SZ02 |- *. eapply bytes_at_transport; [exact SZ02| exact MU3|]. rewrite repeat_length.
        apply D3; [unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV; liaD| left; liaD]. }
      assert (SCR3 : scratch_okA m3 d3 LA).
      { eapply scratch_okA_munchA; [exact SCR2| reflexivity| exact MU3| exact WM3| | | | |].
        1-4: apply D3; liaD.
        intros bq Hbq. assert (INq : In bq (ac_lb F ++ LA ++ NL' ++ LBL2))
          by (apply in_or_app; right; apply in_or_app; left; exact Hbq).
        pose proof (blkA_range AI _ _ _ F _ (NL' ++ LBL2) m2 bq HP2u INq) as (R1 & R2 & R3).
        assert (VB : ab3_addr bq + ab3_size bq <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr bq)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.V_apart_blk; eassumption).
        apply D3; [unfold A_V_SIZE in VB; liaD| left; liaD]. }
      assert (DHLK : length (d_h dk0) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3).
      { subst d3. apply dinv_set_hA; [exact DINVk| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth. exact DHLK.
        - apply Forall_set_nthA; [exact (vw_h _ (di_wf _ DINV2))|]. cbn.
          destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF in *; liaD.
        - apply Forall_set_nthA; [exact (di_h0 _ DINV2)|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; intros; liaD.
        - apply Forall_set_nthA; [exact (di_bytes _ DINV2)|]. intros bs' [Eb|Eb]; cbn in Eb;
            destruct KO as [[_ (z' & ds' & ->)]|[_ (z' & s' & ->)]]; discriminate Eb. }
      assert (REL3' : vm_rel hp (ac_pay F) (ac_cfg F)
                        (sd_h dk0 (set_nthN (Z.to_N slotZ) (d_h dk0) {| h_kind := kind; h_p := Some o; h_n := n |})) c3).
      { subst c3. pose proof REL2 as RR. unfold vm_rel in RR |- *. dvcbnH_in RR. dvcbnH. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA by (rewrite ?HLK; liaD).
        apply hs_rel_putA; [assumption| rewrite HLK; lia|]. unfold h_rel. cbn. repeat split; try lia. apply LR_HP_SOME. lia. }
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3) by exact REL3'.
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      assert (LRF3 : LIB m2 d3 (pws c3) LA (NL' ++ LBL2)).
      { exists HA'. rewrite PWS3. subst d3 dk. rewrite !set_nthN_set_nth, !Z_nat_NA by liaD.
        assert (E0 : nth (Z.to_nat slotZ) (d_h dk0) h_empty = h_empty).
        { rewrite DKH, set_nthN_set_nth, Z_nat_NA by liaD. apply nth_set_nth_same. rewrite KH, DHL. liaD. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLP.FILE_PEND_A_ok _ _ _ _ REPL m2 dk0 (pws cK) LA LBL2 HA'
                      (Z.to_nat slotZ) (hput_eA kind o n) pv nb NL' o LX2 ltac:(liaD) E0 LRn' FRSk PM' eq_refl EK' LP' IA' PVR' SR3
                      TA3 WDk ZOk) as LF.
        exact LF. }
      assert (MC3 : MemInvAc LIB hp AI glob_shzA F RNG2 d3 s2 m3 c3).
      { eapply (minv_closeG (fun _ _ _ _ _ => True) LIB LR_FRAMEL F RNG2 dk0 d3 s2 m2 m3 _ cK c3 LA (NL' ++ LBL2) errv2 MO2u AOK
                  MU3 WM3 WA3 MI3 STF3 SO3 SZ03 SCR3 V3 REL3 WF3 LRF3);
          subst d3 dk c3; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.addnbA; vmcbn; dvcbnH; reflexivity. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.hputLA_postA.
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk, c3.
      split; [reflexivity|]. split; [exact FRM2|]. split; [exact MC3|]. split; [exact FRM3|].
      split.
      { eapply presFA_transA; [eapply presFA_transA|].
        - eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []].
        - apply presFA_False_winA. intros a Ha HC. apply PR2; [exact Ha| exact (aclient_pushlbA AI F NL' _ a HC)].
        - eapply presF_armA; [exact HP2u| exact AOK| exact MU3| exact WM3| exact WA3| intros iv []]. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact KFk|].
      split; [exact DINVk|].
      split; [reflexivity|]. split; [exact DINV3|].
      split; [change 16%N with (Z.to_N 16); apply Z2N.inj_lt; liaD|].
      split; [rewrite PWS3; apply nthN_set_nthN_sameA; rewrite Z_nat_NA by liaD; unfold pws; rewrite length_map, HLK; liaD|].
      intros a Ra IB Wa. apply WM3. apply (WMk a Ra); [| apply WM; exact Wa].
      destruct IB as (bq & Hbq & Rbq). exists bq. split; [| exact Rbq].
      change (In bq ((ac_lb F ++ NL') ++ LA)).
      apply in_app_or in Hbq as [Hbq|Hbq]; apply in_or_app; [left; apply in_or_app; left; exact Hbq| right; exact Hbq].
  Qed.

  Theorem hput_siteLA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.hput_siteLA_stmt srep_defA srep_infA trepA tfpA hp AI
                          glob_shzA zkill_def zkill_inf.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.hput_siteLA_stmt.
    intros F RNG d s m c LA LBL errv kind o pv n nb sp frame
           x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DINV PLP FRM FSZ SPT SP16 SPLO KO NR RA2 FRM0.
    pose proof (ll_frameA _ _ LAWS) as LR_FRAMEL. pose proof (ll_hp_noneA _ _ LAWS) as LR_HP_NONE.
    pose proof (ll_hp_someA _ _ LAWS) as LR_HP_SOME.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LRP & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & (PENm & PENr)).
    pose proof LRP as (NL & LBL0 & bl0 & HA & ELBL & LRn & EB & LX & LP & PM & FRS & IA & PVR & SR & TA & DW & ZO).
    subst LBL.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK &UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (MC : MemInvAc (PEND o pv n nb) hp AI glob_shzA F RNG d s m c) by (apply MemInvAc_iff; exists LA, (NL ++ LBL0), errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA (PEND o pv n nb) hp AI glob_shzA F RNG d s m c AOK MC PLP)
      as (WFC & PRE & PB0 & SHB0 & SZV & SZP & RVV & RP & VIM' & PLC).
    unfold ARM_STACK_A, KILL_STACK_A in *.
    assert (EKO : kind_ofA (Some o) = kind) by (destruct KO as [[-> (z' & ds' & ->)]|[-> (z' & s' & ->)]]; reflexivity).
    (* V lies in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. liaD. }
    (* the payload lies in the input buffer's block, below ATOP *)
    pose proof (blkA_range AI _ _ _ F LA (NL ++ LBL0) m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    (* the model: the slot *)
    unfold DslPrimD.dsl_hput. change (DSL_HANDLES DslZlib.Lz) with 16%N.
    apply (implMDA_run_bind RNG (DslPrimD.dsl_choice 16) (choiceDA 16)); [intros s0; apply dsl_choice_runA|].
    pose proof (u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL1 & WF1 & K1).
    pose proof (dinv_u8DA d DINV) as DINV1.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in UB, REL1, WF1, K1, DINV1.
    unfold choiceDA. rewrite EU. cbn [fst snd N.eqb].
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- UB in BR.
    set (slotZ := b mod 16). pose proof (Z.mod_pos_bound b 16 ltac:(liaD)) as SLR. fold slotZ in SLR.
    replace (Z.to_N b mod 16)%N with (Z.to_N slotZ) by (subst slotZ; rewrite Z2N.inj_mod by liaD; reflexivity).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE & KL & KB').
    assert (EB1 : d_blocks d1 = nb ++ bl0) by (rewrite KB; exact EB).
    (* the grants-free view of the table *)
    set (dc := sd_blocks d bl0).
    set (dc1 := sd_blocks d1 bl0).
    assert (REL0 : vm_rel hp (ac_pay F) (ac_cfg F) dc c) by exact REL.
    assert (WF0 : vm_wf dc) by (destruct WF; constructor; assumption).
    assert (LX1 : LIBX m dc1 (pws c) LA LBL0 HA)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_vmA; [exact LX| exact KH| exact KT| reflexivity]).
    destruct (slot_factsHA LIB hp (ll_kindsA _ _ LAWS) F dc c m (pws c) LA LBL0 slotZ REL0 WF0 (ex_intro _ HA LX) SLR)
      as (kd & p0 & n0 & NTH & EKD & HPP & P0R & EN0 & KD & KI & K0 & KDR & EP0).
    change (d_h dc) with (d_h d) in *.
    set (e0 := nthN (Z.to_N slotZ) (d_h d) h_empty) in *.
    (* the model: dsl_hclear's read of the slot *)
    apply implMDA_bindD_cps. unfold DslPrimD.dsl_hclear, DslPrimD.handle_at.
    apply (implMDA_run_bind RNG _ (fun d2 => (nthN (Z.to_N slotZ) (d_h d2) h_empty, d2))); [intros s0; reflexivity|].
    cbn [fst snd]. rewrite KH. fold e0. rewrite <- EKD.
    (* the machine's premises *)
    assert (HK' : 0 <= kind < 2 ^ 31) by (destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; liaD).
    assert (Hp' : zu64 pv) by (unfold zu64; liaD).
    assert (Hn' : zu64 n) by (unfold zu64; liaD).
    assert (LOA' : ATOP <= ac_lo F) by liaD.
    assert (LO' : ac_lo F + 4192 <= sp) by liaD.
    assert (FS0 : 0 <= Z.of_nat (cells_size frame)) by liaD.
    assert (SP47' : sp <= 2 ^ 47) by liaD.
    assert (VLOW' : V_A F + VSIZE <= ac_lo F) by liaD.
    assert (SEPP' : mv_prog c + mv_prog_len c <= ac_lo F) by (rewrite E1, E2; liaD).
    assert (SZS' : stk_shz0 psegs m (sp - 64) 4128).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; liaD. }
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(liaD)) as [STlo SThi].
    assert (NTH' : nth_error (mv_h c) (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hslot c (to_bytes (d_prog d))))
                   = Some (kd, p0, n0)) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hslot; rewrite <- UB; exact NTH).
    assert (FSTK' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| liaD| liaD]).
    destruct (ac_buf F) as [[pbf Abf] nbf] eqn:EBF.
    unfold ab3_addr, ab3_size in IB1, IB2, IB3, BK, BS, BT. cbn [fst snd] in IB1, IB2, IB3, BK, BS, BT.
    assert (INBF : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pbf) Abf nbf)
                      (LBa F LA (NL ++ LBL0))).
    { apply in_or_app. left. apply in_map_iff. exists (pbf, Abf, nbf). split; [reflexivity|].
      apply in_or_app. left. exact INB. }
    fold (LBa F LA (NL ++ LBL0)) in HP.
    destruct (blk_rng_subA AI _ _ _ _ _ pbf Abf nbf (mv_prog c) (mv_prog_len c) HP INBF ltac:(rewrite E1; unfold zlength in *; liaD)
                ltac:(rewrite E1, E2; unfold zlength in *; liaD) PLC) as [FP' FPS'].
    (* facts every exit uses *)
    pose proof (wf_h_len c WFC) as HL16. unfold NHANDLES in HL16.
    pose proof (vw_h_len _ WF) as DHL.
    assert (SPW : ATOP + 4096 <= sp - 4192) by liaD.
    assert (VL6 : V_A F + 648 <= ac_lo F) by (unfold VSIZE in VLOW'; liaD).
    assert (SHW : 0x7fff8000 <= shadow_of (sp - 4192)
                  /\ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= 0x10007fff8000).
    { rewrite shadow_of_div, nshz_val by liaD. unfold SHB. Z.div_mod_to_equations. liaD. }
    assert (DW0 : forall X n, (X + n <= V_A F + 16 \/ V_A F + 648 <= X) -> (X + n <= sp - 4192 \/ sp <= X) ->
                 (X + n <= shadow_of (sp - 4192) \/ shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096) <= X) ->
                 disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) X n)
      by (intros; apply hput_ws_disjA; auto).
    assert (WA : warmA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) []).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hput_ws.
      apply warmA_cons_V; [liaD| unfold A_V_SIZE; liaD|].
      apply warmA_cons_V; [liaD| unfold A_V_SIZE; liaD|].
      apply warmA_cons_stk; [liaD| liaD|].
      apply warmA_cons_stksh; [| | apply warmA_nil].
      - rewrite !shadow_of_div. apply Z.add_le_mono_r. apply Z.div_le_mono; liaD.
      - rewrite !shadow_of_div, nshz_val by liaD. Z.div_mod_to_equations. liaD. }
    assert (EK' : h_kind (hput_eA kind o n) = kind_ofA (Some o)) by (rewrite EKO; reflexivity).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.dsl_hput_segA MSETF RNG x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
              x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc sp (V_A F) c (to_bytes (d_prog d))
              kind pv n (ac_lo F) m PRE HK' Hp' Hn' LOA' LO' SP16 SP47' VLOW' SEPP' PLC RTC SZV SZP
              VHU SZS' RVV RP VIM' _ kd p0 n0 V PB0 MI STlo NTH' FSTK' FIMG FV FVS FP' FPS').
    - (* ===== no destructor: the slot was empty, or held bytes ===== *)
      clear FSTK FSTKS FIMG FIMGS FAKR FV FVS FP' FPS' FSTK' NTH NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      intros NK3 NK4 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      destruct HM as (V' & MI' & ST' & PB' & RT' & SZV' & SZP' & SZS'' & MU & WM).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hvmc, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hv1,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hslot in V', MU.
      rewrite <- UB in V', MU. fold slotZ in V', MU.
      set (c' := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (hput_list (mv_h c) (Z.to_nat slotZ) (kind, pv, n))) in *.
      assert (PWS' : pws c' = set_nthN (Z.to_N slotZ) (pws c) pv).
      { subst c'. rewrite pws_set_hA, hput_list_set_nthA by (rewrite HL16; liaD).
        rewrite map_set_nthA, set_nthN_set_nth, Z_nat_NA by liaD. reflexivity. }
      (* the frames, the stack and the image cells at m' *)
      assert (FRM' : rw_cells psegs m' sp frame).
      { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. apply DW0; [right; liaD| right; liaD| right; liaD]. }
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { apply (stk_merge psegs m' (ac_lo F) sp (ac_sp F)); [exact ST'| | liaD].
        eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM|]. apply DW0; [right; liaD| right; liaD| right; liaD]. }
      assert (SO' : stdout_file m' (psa_so s)).
      { eapply stdout_file_munchA; [exact SO| exact MU| exact WM| |]; apply DW0; liaD. }
      assert (SZ0' : stk_shz0 psegs m' (ac_sp F) 131072).
      { unfold stk_shz0, shz0, u8ro in SZ0, SZS'' |- *.
        eapply bytes_at_zero_patchA; [exact SZ0| exact SZS''| exact MU|].
        intros x Hx Hn. replace (sp - 64 - 4128) with (sp - 4192) in Hn by liaD.
        rewrite (nshz_win4128 sp SP16 ltac:(liaD)) in Hn.
        apply (hput_ws_outside_shA (V_A F) slotZ sp x SLR); [| liaD| exact SP16| | exact Hn].
        - unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in RVV. liaD.
        - apply (stk_shadow_bandA (ac_sp F) x); [liaD| liaD| exact Hx]. }
      assert (DB : forall bq, In bq LA ->
                   disjoint_from (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputA.hput_ws (V_A F) slotZ sp) (ab3_addr bq) (ab3_size bq)).
      { intros bq Hbq. eapply blk_hput_disjA; [exact HP| exact AOK| | exact SLR| liaD| liaD].
        apply in_or_app; right; apply in_or_app; left; exact Hbq. }
      (* the filed D-state *)
      set (enew := hput_eA kind o n).
      set (d' := sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) enew)).
      assert (DINV' : dinv d').
      { subst d'. apply dinv_set_hA; [exact DINV1| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth, KH. exact DHL.
        - apply Forall_set_nthA; [rewrite KH; exact (vw_h _ WF)|]. subst enew. cbn.
          destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF in *; liaD.
        - apply Forall_set_nthA; [rewrite KH; exact (di_h0 _ DINV)|]. subst enew. cbn.
          destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; intros; liaD.
        - apply Forall_set_nthA; [rewrite KH; exact (di_bytes _ DINV)|]. subst enew. intros bs' [Eb|Eb]; cbn in Eb;
            destruct KO as [[_ (z' & ds' & ->)]|[_ (z' & s' & ->)]]; discriminate Eb. }
      assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c').
      { subst d' c'. pose proof REL1 as RR. unfold vm_rel in RR |- *. dvcbnH_in RR. dvcbnH. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nthA, set_nthN_set_nth, Z_nat_NA, KH by (rewrite ?HL16; liaD).
        apply hs_rel_putA; [rewrite <- KH; assumption| rewrite HL16; liaD|]. subst enew. unfold h_rel, hput_eA. cbn.
        repeat split; try lia. apply LR_HP_SOME. lia. }
      assert (WF' : vm_wf d') by exact (di_wf _ DINV').
      (* the filed representation, at the old memory: the pending stream into the (cleared) slot *)
      assert (TA1 : forall a, fp_strmA pv a -> tfpA (d_t dc1) LA HA a -> False)
        by (intros a Ha Ht; apply (TA a Ha); rewrite <- KT; exact Ht).
      assert (DW1 : forall j, (j < 16)%nat -> h_p (nth j (d_h dc1) h_empty) <> None -> nth j (pws c) 0 <> pv).
      { intros j Hj Hn. apply (DW j Hj). change (d_h dc1) with (d_h d1) in Hn. rewrite KH in Hn. exact Hn. }
      assert (ZO1 : zt_slot_okA (d_t dc1) enew) by (change (d_t dc1) with (d_t d1); rewrite KT; subst enew; rewrite <- EKO; exact ZO).
      assert (Ee0 : nth (Z.to_nat slotZ) (d_h d) h_empty = e0) by (subst e0; rewrite nthN_nth, Z_nat_NA by liaD; reflexivity).
      assert (LRF : LIB m d' (pws c') LA (NL ++ LBL0)).
      { exists HA. rewrite PWS'. subst d'. rewrite !set_nthN_set_nth, !Z_nat_NA by liaD.
        rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZKillPendA.pend_shapeA nb d1 bl0 _ EB1).
        destruct (Z.eq_dec kd 0) as [KZ|KNZ].
        - (* empty slot: file directly *)
          assert (E0 : nth (Z.to_nat slotZ) (d_h dc1) h_empty = h_empty).
          { change (d_h dc1) with (d_h d1). rewrite KH, Ee0. pose proof (proj1 (Forall_forall _ _) (di_h0 _ DINV) e0) as X.
            apply X; [| rewrite <- EKD; exact KZ]. rewrite <- Ee0. apply nth_In. rewrite DHL. liaD. }
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLP.FILE_PEND_A_ok _ _ _ _ REPL m dc1 (pws c) LA LBL0 HA
                   (Z.to_nat slotZ) enew pv nb NL o LX1 ltac:(liaD) E0 LRn FRS PM eq_refl EK' LP IA PVR SR TA1
                   (fun j Hj _ Hn => DW1 j Hj Hn) ZO1).
        - (* a byte object: clear, then file *)
          assert (NLP : lib_payload (h_p (nth (Z.to_nat slotZ) (d_h dc1) h_empty)) = false).
          { change (d_h dc1) with (d_h d1). rewrite KH, Ee0. destruct (h_p e0) as [[bs'|bs'|z ds|z st0]|] eqn:EPe; try reflexivity; exfalso.
            - apply NK3. apply (proj2 KD). exists z, ds. reflexivity.
            - apply NK4. apply (proj2 KI). exists z, st0. reflexivity. }
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_clearA _ _ _ _ m dc1 (pws c) LA LBL0 HA (Z.to_nat slotZ) LX1 NLP)
            as LX2.
          assert (E0 : nth (Z.to_nat slotZ) (d_h (hclr (N.of_nat (Z.to_nat slotZ)) dc1)) h_empty = h_empty).
          { unfold hclr. rewrite d_h_sd_hA, set_nthN_set_nth, Nat2N.id. apply nth_set_nth_same. change (d_h dc1) with (d_h d1).
            rewrite KH, DHL. liaD. }
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLP.FILE_PEND_A_ok _ _ _ _ REPL m
                        (hclr (N.of_nat (Z.to_nat slotZ)) dc1) (set_nth (Z.to_nat slotZ) (pws c) 0) LA LBL0 HA (Z.to_nat slotZ) enew
                        pv nb NL o LX2 ltac:(liaD) E0 LRn FRS PM eq_refl EK' LP IA PVR SR TA1
                        ltac:(intros j Hj NEj Hn; unfold hclr in Hn;
                              rewrite d_h_sd_hA, set_nthN_set_nth, Nat2N.id, nth_set_nth_other in Hn by exact NEj;
                              rewrite nth_set_nth_other by exact NEj; exact (DW1 j Hj Hn))
                        ZO1) as LF.
          unfold hclr in LF. rewrite d_h_sd_hA, sd_h_sd_hA, set_nthN_set_nth, Nat2N.id, !set_nth_set_nthA in LF. exact LF. }
      assert (SCR' : scratch_okA m' d' LA).
      { eapply scratch_okA_munchA; [exact SCR| subst d'; dvcbnH; exact KT| exact MU| exact WM| | | | | exact DB];
          apply DW0; liaD. }
      assert (MC' : MemInvAc LIB hp AI glob_shzA F RNG d' s m' c').
      { eapply (minv_closeG (PEND o pv n nb) LIB LR_FRAMEL F RNG d d' s m m' _ c c' LA (NL ++ LBL0) errv MO0 AOK MU WM WA MI'
                  STF SO' SZ0' SCR' V' REL' WF' LRF); subst d' c'; vmcbn; dvcbnH; try reflexivity; assumption. }
      (* the model's tail: the slot store and the return, from either D-state the destructor-free path leaves *)
      assert (TAIL : forall dm : DS, dm = d1 \/ dm = hclr (Z.to_N slotZ) d1 ->
        implMDA RNG (bindD (DslPrimD.modify (fun d2 : DS => sd_h d2 (set_nthN (Z.to_N slotZ) (d_h d2)
                                {| h_kind := kind; h_p := Some o; h_n := n |})))
                           (fun _ => DslPrimD.ret (Z.to_N slotZ)) dm) s
          (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.hputLA_postA srep_defA srep_infA trepA tfpA hp AI glob_shzA F d m
                  LA sp frame kind o pv n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
          (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23
                   x24 x25 x26 x27 y28 y29 y30 y31) FR (ret_pc x1) fc None m' (seg_rom psegs))).
      { intros dm Hdm. apply implMDA_modify_bind. apply implMDA_retD'. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        split; [fprf|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.hputLA_postA.
        exists x1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m', (hclr (Z.to_N slotZ) d1), c'.
        assert (ED : sd_h dm (set_nthN (Z.to_N slotZ) (d_h dm) {| h_kind := kind; h_p := Some o; h_n := n |}) = d').
        { subst d' enew. unfold hput_eA. destruct Hdm as [-> | ->]; [reflexivity|]. unfold hclr.
          rewrite d_h_sd_hA, sd_h_sd_hA, set_nthN_twiceA. reflexivity. }
        rewrite ED.
        split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC'|]. split; [exact FRM'|].
        split; [eapply presF_armA; [exact HP| exact AOK| exact MU| exact WM| exact WA| intros iv []]|].
        split; [rewrite EU; reflexivity|].
        split; [rewrite EU; cbn [snd]; apply kill_frame_reflA|].
        split; [apply dinv_clear_slotA; exact DINV1|].
        split; [subst d' enew; unfold hclr, hput_eA; rewrite d_h_sd_hA, sd_h_sd_hA, set_nthN_twiceA; reflexivity|].
        split; [exact DINV'|].
        split; [change 16%N with (Z.to_N 16); apply Z2N.inj_lt; liaD|].
        split; [rewrite PWS'; apply nthN_set_nthN_sameA; rewrite Z_nat_NA by liaD; unfold pws; rewrite length_map, HL16; liaD|].
        intros a _ _ Wa; apply WM; exact Wa. }
      destruct (Z.eq_dec kd 0) as [KZ|KNZ].
      + rewrite (proj2 (Z.eqb_eq _ _) KZ). apply implMDA_retD'. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        cbn [fst snd]. apply TAIL. left. reflexivity.
      + rewrite (proj2 (Z.eqb_neq _ _) KNZ). apply implMDA_modify_bind.
        assert (KRET : forall s0, (KILLDA kd (h_p e0) (h_n e0) : MDA unit) (hclr (Z.to_N slotZ) d1) s0
                                  = mret (tt, hclr (Z.to_N slotZ) d1) s0).
        { intros s0. unfold z_killD. destruct (h_p e0) as [[bs'|bs'|z ds|z st1]|] eqn:EPe; try reflexivity; exfalso.
          - apply NK3. apply (proj2 KD). exists z, ds. reflexivity.
          - apply NK4. apply (proj2 KI). exists z, st1. reflexivity. }
        unfold hclr in KRET |- *.
        apply (implMDA_run RNG _ (fun dd => (tt, dd))); [intros s0; apply KRET|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbn [fst snd]. apply TAIL. right. reflexivity.
    - (* ===== deflateEnd: the victim is a deflate stream ===== *)
      clear FSTKS FIMG FIMGS FAKR FP' FPS' NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      exact (hput_tail_deflW F RNG d s m c LA errv kind o pv n nb sp frame x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR NL LBL0 LRP HP AEF SO PAY CFG pbf Abf nbf EBF MI STK SZ0 SW SHZV GLOB VHU PENm PENr DINV PLP FRM FSZ SPT SP16 SPLO KO NR RA2 FRM0 LR_FRAMEL LR_HP_NONE LR_HP_SOME MO0 bl0 HA LRn EB LX LP PM FRS IA PVR SR TA DW ZO A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FV FVS FFR FFRS MC WFC RVV VIM' PLC EKO VT E1 E2 b d1 EU UB REL1 WF1 K1 DINV1 BR SLR KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE KL KB' EB1 REL0 WF0 LX1 kd p0 n0 NTH EKD HPP P0R EN0 KD KI K0 KDR EP0 HK' Hp' Hn' LOA' LO' FS0 SP47' VLOW' SEPP' SZS' STlo SThi FSTK' HL16 DHL SPW VL6 SHW DW0 WA EK').
    - (* ===== inflateEnd: the victim is an inflate stream ===== *)
      clear FSTKS FIMG FIMGS FAKR FP' FPS' NTH' PB0 PRE SHB0 SZV SZP RP E3 E4 E5 Erest BK BS BT
            ERR SPC AUX RTC IB1 IB2 IB3 INBF.
      exact (hput_tail_inflW F RNG d s m c LA errv kind o pv n nb sp frame x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR NL LBL0 LRP HP AEF SO PAY CFG pbf Abf nbf EBF MI STK SZ0 SW SHZV GLOB VHU PENm PENr DINV PLP FRM FSZ SPT SP16 SPLO KO NR RA2 FRM0 LR_FRAMEL LR_HP_NONE LR_HP_SOME MO0 bl0 HA LRn EB LX LP PM FRS IA PVR SR TA DW ZO A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FV FVS FFR FFRS MC WFC RVV VIM' PLC EKO VT E1 E2 b d1 EU UB REL1 WF1 K1 DINV1 BR SLR KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE KL KB' EB1 REL0 WF0 LX1 kd p0 n0 NTH EKD HPP P0R EN0 KD KI K0 KDR EP0 HK' Hp' Hn' LOA' LO' FS0 SP47' VLOW' SEPP' SZS' STlo SThi FSTK' HL16 DHL SPW VL6 SHW DW0 WA EK').
  Qed.
End HputLA.
