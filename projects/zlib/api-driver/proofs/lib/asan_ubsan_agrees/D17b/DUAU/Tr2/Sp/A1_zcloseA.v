(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                      (                       ,                   ; api r2         , ASAN+UBSAN pin                     ,
   lps         ): D17b/DUAU/Tr2/Sp/A1_zcloseA.v, the SHARED AU close of the opened arm invariant after a zc library call
   (one home for AU_A02's CALL site and AU_A01). The AU twin of          's ASan r2                             
   (2bf7e915; locals in target_run's own fake frame, the r2 inlined form) by            's               (paths,
   AddrA -> AddrAU) plus hand rows (                   ): ACI_BUFH / ACI_RSEG in the AU canonical spellings; the ASan-only
   A_FK_LOC -> ASpFrame.A_TR_LOCALS (both 32). Lemma names kept (minvc_close_zcA, minvc_close_zcA_fpk, zcX1).
                      (statements APPROVED): the ASan twin's module name A1_zcloseA; ONE LAWS hypothesis
   (Sites.AsanLawsA_r2 ed.2) with its fields bound as Lets (GS_ACI = al_gs_frame, ACI_DSLC / ERRNO / AUXV / FILE / BUF /
   SSP / BUFH / RSEG), ACI_GOTSTD / ACI_STDC separate (RelroLawsA); NEW zc_errno_alibA and zc_presF_armA (presFA over
   winArmA from the zc frame rule, the AU form of          's a2_presF_zcA over any zcX1 window). *)
(*                      (claim                 ,             ;           ; api r2         , ASan pin         , lps         ): the r2
   port of         D17b/DUA/Sp/A1_zcloseA.v (md5                                 , replay-free by grep -c) at D17b/DUA/Tr2 (       path rule):            tools/
                 (stack_chk_guard, ofl_lock, fa_n (+ 4), img_lo by name;             -> r2's d_tramp_armed) +
                (the imports at their r2 paths) +           's two HAND ROWS, word for word as A_csiteA          l.147-148:
   ACI_BUFH's top (the 11-15 stdout-buffer top, an [a1115] literal) -> (AddrAU.d_stdin__buf + 0x20) (relabel: "buf + 0x20, r2 has 3 symbols buf"), ACI_RSEG's top (the
   relabel's wrong name for the 11-15 extent, ...ReInitialize... + 0x170) -> (AddrAU.seg1_lo + 0x1000). One      change: the
   two `split; [exact INFL| lia]` sentences (2.2 s u each) try lia on the hull facts first (plain lia as fallback). Every
   name and statement kept (A_A02 cites minvc_close_zcA_fpk and zcX1). *)
(* reloc14 f964bb31282bd78df840c02b675315ca *)
(*         (ASan arm 1 [compress], r0           ): the opened invariant after compress2 / compress (ZcStmtA.zc_postA's
   frame rule), the twin of        's A_pendGA.minvc_close_callA with compress2's write set: every client address at
   the call's sp is kept but zcXA, which lies in a scratch block's payload (the destination, sc_out), a local of a live
   fake frame other than V's (the destLen local in dsl_step's F'), errno, and the hook's two counters (hook_XA). The caller
   supplies what the call rewrites: scratch_okA with the destination's new bytes, errno's cell, the representation
   after the call; the close rebuilds the other conjuncts as minvc_close_callA does. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_sitesA A_zallocA PenvKeepA A_pendGA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.   (* LAWS (                  ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F'
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).

(** compress2's write set beyond the hook's counters: the destination [D, D + n), a fake-frame local [B, B + k), errno *)
Definition zcX1 (D n B k : Z) (a : Z) : Prop :=
  (D <= a < D + n) \/ (B <= a < B + k) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a
  \/ (RERRNO_A <= a < RERRNO_A + 4).

Section ZcCloseA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs).

  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let GS_ACI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS.
  Let ACI_DSLC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS.
  Let ACI_ERRNO := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Let ACI_AUXV := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS.
  Let ACI_FILE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS.
  Let ACI_BUF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS.
  Let ACI_SSP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS.
  Let ACI_BUFH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS.
  Let ACI_RSEG := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS.

  (** THE CLOSE (compress2 / compress): the opened invariant before the call, the call's frame rule over zcX1, where
      the destination and the local lie, the call's post, the model's side, and what the caller rebuilds (the scratch
      with the destination's new bytes, errno's cell, the representation) -> the opened invariant after it *)
  Lemma minvc_close_zcA : forall (librep' : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
      (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d' : DS) (s s' : PStateA)
      (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv errv' : word) (sp D n B k : Z) (bs : ablk3),
    actx_siteA F -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    (* the call's frame rule *)
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ zcX1 D n B k a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (* the destination in a scratch block's payload, the local among the arms' locals of V's OWN fake frame (Orig/: target_run's frame; the patched text had it in another live fake frame) *)
    In bs (scr_tailA LA) -> ab3_addr bs + 16 <= D -> D + n <= ab3_addr bs + ab3_size bs ->
    ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS <= B -> B + k <= V_A F ->
    (* the call's post *)
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' -> psa_so s' = psa_so s ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
    (* what the call rewrites, rebuilt by the caller *)
    rw_cells psegs m' RERRNO_A [C4 errv'] -> scratch_okA m' d' LA ->
    (* the model's side *)
    vm_rel hp (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    librep' m' d' (pws c) LA LBL ->
    MemInvAo librep' hp AI glob_shzA F RNG' d' s' m' c LA LBL errv'.
  Proof.
    intros librep' F RNG RNG' d d' s s' m m' c LA LBL errv errv' sp D n B k bs AOK MO SPL SPS FPLE ZP
           BS1 BS2 BS3 FB3 FB4 HP' SOE AEF' MI' RT' ST' ERR' SCR' REL' WF' EAR EP EC LR'.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ---- the two blocks X meets, and where X lies ---- *)
    assert (INbs : In bs (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact BS1).
    pose proof (blkA_range AI _ _ _ F LA LBL m bs HP INbs) as (BSK & BSZ & BST).
    assert (INbsL : In (to_ablock bs) (LBa F LA LBL)) by (apply In_LBa_l; exact INbs).
    destruct VFK as (cf & INF & VSZ). assert (VE : V_A F = ac_fr F + 480) by reflexivity. assert (VS1 : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf) by (unfold A_V_OFF, A_V_SIZE in VSZ; lia). assert (LOC32 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS = 32) by reflexivity. assert (INFB : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (FKA _ INF) as FBK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FBK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BSK, FBK.
    assert (XH : forall a, zcX1 D n B k a ->
              (ab3_addr bs + 16 <= a < ab3_addr bs + ab3_size bs)
              \/ (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS <= a < V_A F)
              \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a \/ (RERRNO_A <= a < RERRNO_A + 4)).
    { intros a [Ha|[Ha|[Ha|Ha]]]; [left; lia| right; left; lia| right; right; left; exact Ha| right; right; right; exact Ha]. }
    assert (XLT : forall a, zcX1 D n B k a -> a < ATOP).
    { intros a Xa. destruct (XH a Xa) as [Ha|[Ha|[Ha|Ha]]]; [lia| lia| |].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Ha. lia.
      - unfold RERRNO_A in Ha. lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ zcX1 D n B k (shadow_of a')).
    { intros a' Ha Xa.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (XH _ Xa) as [Hx|[Hx|[Hx|Hx]]]; unfold SHB, HIGHMEM_LO in SR.
      - lia.
      - lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hx. lia.
      - unfold RERRNO_A in Hx. lia. }
    assert (XNI : forall iv a, In iv CI -> fst iv <= a < snd iv -> zcX1 D n B k a ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a \/ (RERRNO_A <= a < RERRNO_A + 4)).
    { intros iv a IN Ha Xa.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      destruct (XH a Xa) as [Hx|[Hx|[Hx|Hx]]]; [lia| lia| left; exact Hx| right; exact Hx]. }
    (* ---- the raw keeps ---- *)
    assert (KOF : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
                  ~ zcX1 D n B k a -> rd_keep m m' a).
    { intros a Ha HC NX. destruct (ZP a Ha HC NX) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (KS : forall x, sp <= x < 2^47 -> rd_keep m m' x).
    { intros x Hx. apply KOF; [lia| left; lia|]. intros Xa. pose proof (XLT x Xa). lia. }
    assert (NHK : forall x, AddrAU.img_lo <= x < AddrAU.d_fa_n \/ (AddrAU.d_fa_n + 0x4) <= x < AddrAU.d_tramp_armed + 8 \/ AddrAU.d_tramp_armed + 12 <= x ->
                  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x).
    { intros x Hx Hh. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv ->
                 ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x -> ~ (RERRNO_A <= x < RERRNO_A + 4) ->
                 rd_keep m m' x).
    { intros iv x IN Hx NH NE.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply KOF; [lia| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. destruct (XNI iv x IN Hx Xa) as [Y|Y]; [exact (NH Y)| exact (NE Y)]. }
    assert (KH : forall a', ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a'
                            \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake (LBa F LA LBL) a' ->
                 rd_keep m m' (shadow_of a')).
    { intros a' Ha'.
      assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Y|[(iv & Hin & Hr)|(cl & A' & k' & Hin & Hr)]]; [lia| |].
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hin) as HL.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (HB0 & _ & HB).
          cbn in HB0, HB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HB0. lia. }
      apply KOF.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right. exists a'. split; [exact Ha'| symmetry; apply A_sitesA.shad_shadow_of].
      - apply XNS. exact A47. }
    (* ---- V's fake frame ---- *)
    (* Orig/: VFK is opened above, before XH *)
    assert (INFL : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INFL) as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in VB0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INFL INbsL
                  ltac:(destruct bs as [[??]?]; discriminate)) as DVS.
    (* Orig/ cut (the local lies in V's own frame: no second fake block): pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Orig.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INFL INFB
                  ltac:(intros E; injection E; intros; apply FB2; congruence)) as DVF. *)
    destruct bs as [[pbs Abs] kbs].
    unfold ab3_addr, ab3_size in BS2, BS3, BSK, BSZ, BST, XH. cbn [fst snd] in BS2, BS3, BSK, BSZ, BST, XH.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size
         to_ablock fst snd] in DVS.
    assert (KV : forall x, V_A F <= x < ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf ->
                 rd_keep m m' x).
    { intros x Hx. apply KOF; [lia| right; right; left; exists (FKBa cf (ac_fr F)); split; [exact INFL| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[Hr|Hr]]]; [lia| lia| |].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hr. lia.
      - unfold RERRNO_A in Hr. lia. }
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact V|].
      intros x Hx. rewrite vcells_size in Hx. apply KV. unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    (* ---- a heap block of the list other than the destination's keeps all of its bytes ---- *)
    assert (KBLK : forall b x, In b (ac_lb F ++ LA ++ LBL) -> to_ablock b <> to_ablock (pbs, Abs, kbs) ->
                   ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m' x).
    { intros [[p A] kk] x Hb NE Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, kk)) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INbsL NE) as DJ1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INFB
                    ltac:(discriminate)) as DJ2.
      cbn in DJ1, DJ2.
      apply KOF; [lia| right; right; left; exists (to_ablock (p, A, kk)); split; [exact IN| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[Hr|Hr]]]; [lia| lia| |].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hr. lia.
      - unfold RERRNO_A in Hr. lia. }
    (* ---- a block's 16-byte header ---- *)
    assert (KHDR : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + 16 ->
                   ab3_addr b + 16 <= ab3_addr b + ab3_size b -> rd_keep m m' x).
    { intros [[p A] kk] x Hb Hx HS. unfold ab3_addr, ab3_size in Hx, HS. cbn [fst snd] in Hx, HS.
      destruct (Z.eq_dec A Abs) as [EA|NEA].
      - subst A.
        assert (IN : In (to_ablock (p, Abs, kk)) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INFB
                      ltac:(discriminate)) as DJ2. cbn in DJ2.
        apply KOF; [lia| right; right; left; exists (to_ablock (p, Abs, kk)); split; [exact IN| cbn; lia]|].
        intros Xa. destruct (XH x Xa) as [Hr|[Hr|[Hr|Hr]]]; [lia| lia| |].
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hr. lia.
        + unfold RERRNO_A in Hr. lia.
      - apply (KBLK (p, A, kk) x Hb); [unfold to_ablock; intros E; injection E; intros; lia| unfold ab3_addr, ab3_size; cbn; lia]. }
    (* ---- the input buffer's block is not the destination's ---- *)
    assert (NBUF : to_ablock (ac_buf F) <> to_ablock (pbs, Abs, kbs)).
    { intros E. apply (scr_neqA AI _ _ _ F LA LBL m (pbs, Abs, kbs) (to_ablock (ac_buf F)) HP BS1).
      - apply in_or_app; left. apply in_map. apply in_or_app; left. exact INB.
      - symmetry. exact E. }
    assert (KBUF : forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> rd_keep m m' x).
    { intros x Hx. apply (KBLK (ac_buf F) x); [apply in_or_app; left; exact INB| exact NBUF| exact Hx]. }
    (* ---- the stack's shadow window ---- *)
    set (LW := ac_sp F - ARM_STACK_A) in *.
    assert (LW8 : LW mod 8 = 0) by (unfold LW, ARM_STACK_A; lia).
    assert (LWA : ATOP <= LW) by (unfold LW, ARM_STACK_A in *; lia).
    assert (NW : Z.of_nat (nshz LW ARM_STACK_A) = ARM_STACK_A / 8).
    { rewrite nshz_val by (unfold LW, ARM_STACK_A in *; lia). unfold ARM_STACK_A. Z.div_mod_to_equations. lia. }
    assert (KW : forall i, 0 <= i < Z.of_nat (nshz LW ARM_STACK_A) -> rd_keep m m' (shadow_of LW + i)).
    { intros i Hi. rewrite NW in Hi.
      replace (shadow_of LW + i) with (shadow_of (LW + 8 * i))
        by (unfold shadow_of; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shr3_add by lia; ring).
      apply KH. left. unfold LW, ARM_STACK_A in *. lia. }
    (* ---- the conjuncts ---- *)
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split.
    { rewrite EAR. eapply A_pendGA.arena_chain_keepHA; [| exact CH]. intros b x Hb HS Hx.
      eapply KHDR; [apply in_or_app; right; apply in_or_app; left; exact Hb| exact Hx| lia]. }
    split; [exact SCR'|].
    split; [exact HP'|].
    split; [exact LR'|].
    split; [exact AEF'|].
    split.
    { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes.
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F1|]|].
      { pose proof ACI_FILE as (iv & IN & L & H). intros x Hx. cbn in Hx. apply (KI iv x IN); [lia| apply NHK; lia|].
        unfold RERRNO_A. lia. }
      split; [exact F2|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F3|]|].
      { pose proof ACI_BUF as (iv & IN & L & H). intros x Hx. cbn in Hx. apply (KI iv x IN); [lia| apply NHK; lia|].
        unfold RERRNO_A. lia. }
      split; [exact F4|]. split; [exact F5| exact F6]. }
    assert (TB : forall A0 bs0, bytes_at psegs m A0 bs0 -> ab3_addr (ac_buf F) <= A0 ->
                 A0 + Z.of_nat (length bs0) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at psegs m' A0 bs0).
    { intros A0 bs0 H B1 B2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact H|].
      intros i Hi. apply (proj1 (KBUF (A0 + Z.of_nat i) ltac:(lia))). }
    rewrite EP, EC.
    split. { apply (TB _ _ PAY); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split.
    { destruct SPC as [P1 P2]. split.
      - apply ACI_GOTSTD. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP').
      - apply ACI_STDC. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP'). }
    split; [exact MI'|].
    split.
    { pose proof STK as (S0 & S1 & SS). pose proof ST' as (_ & _ & SS'). split; [exact S0|]. split; [exact S1|].
      intros a Ha. destruct (Z.lt_ge_cases a sp) as [Hl|Hg]; [apply SS'; lia|].
      destruct (KS a ltac:(lia)) as [RD WV]. destruct (SS a Ha) as [W1 (b0 & R1)].
      split; [apply WV; exact W1| exists b0; rewrite RD; exact R1]. }
    split.
    { destruct AUX as (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
        pose proof ACI_AUXV as (iv & IN & L & H). intros x Hx. cbn in Hx. apply (KI iv x IN); [lia| apply NHK; unfold RAUXV_CELL in *; lia|].
        unfold RAUXV_CELL, RERRNO_A in *. lia.
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s_length (rauxv_listA auvs aur rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact RT'|].
    split.
    { unfold stk_shz0, shz0, u8ro in *. fold LW in SZS0 |- *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact SZS0|]. intros i Hi.
      rewrite repeat_length in Hi. apply (proj1 (KW (Z.of_nat i) ltac:(lia))). }
    split.
    { unfold stk_shw, shw in *. fold LW in SW0 |- *. eapply A_sitesA.wr_at_keepA; [exact SW0|]. intros x Hx.
      replace x with (shadow_of LW + (x - shadow_of LW)) by ring. apply KW. lia. }
    split.
    { unfold shz0, u8ro in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact SZV|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (V_A F) A_V_SIZE)) by lia.
      rewrite nshz_val in Hi' by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
      replace (shadow_of (V_A F) + Z.of_nat i) with (shadow_of (8 * (V_A F / 8) + 8 * Z.of_nat i)).
      - assert (INF' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake (LBa F LA LBL) (8 * (V_A F / 8) + 8 * Z.of_nat i)).
        { exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
          split; [exact INFL|]. unfold V_A, A_V_OFF, A_V_SIZE in *. Z.div_mod_to_equations. lia. }
        apply (proj1 (KH _ (or_intror (or_intror INF')))).
      - unfold shadow_of. rewrite !Z.shiftr_div_pow2 by (unfold V_A, A_V_OFF in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. unfold V_A, A_V_OFF in *. Z.div_mod_to_equations. lia. }
    split.
    { apply (GS_ACI m m' GS). intros a (iv & IN & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HLo.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply ZP.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right. exists a.
        split; [right; left; exists iv; split; [exact IN| exact Hr]| symmetry; apply A_sitesA.shad_shadow_of].
      - apply XNS. lia. }
    split.
    { destruct VH as (VHW & VHR).
      split; [| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact FPLE| exact VHR]].
      assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
        by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
      pose proof (vhullA_in_frame (ac_fr F) _ FR32 ltac:(lia) FS) as (HL1 & HL64 & HH64 & HLH & HH1).
      fold (V_A F) in HL1, HL64, HH64, HLH, HH1.
      set (HL := vhullA_lo (V_A F)) in *. set (HH := vhullA_hi (V_A F)) in *.
      unfold shw in *. eapply A_sitesA.wr_at_keepA; [exact VHW|]. intros x Hx.
      destruct (vhull_shadow_byte HL HH x ltac:(lia) HL64 HH64 HLH Hx) as (RA & EX). rewrite <- EX.
      apply KH. right; right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
      (*      (         ): this lia on the hull facts alone first (2.2 s u over the whole context); plain lia as fallback *)
      split; [exact INFL| first [ solve [ clear - RA HL1 HL64 HH64 HLH HH1 FS; lia ] | lia ] ]. }
    destruct PEN as (PENm & PENr). split.
    - eapply (A_pendGA.penvA_m_keepXA AI ACI_BUFH ACI_RSEG m m'); [| | exact HP| exact HP'| exact PENm].
      + intros a Ha.
        assert (HC : exists iv, In iv CI /\ fst iv <= a < snd iv).
        { destruct Ha as [Ha|Ha].
          - destruct ACI_SSP as (iv & IN & L & H). exists iv. split; [exact IN| lia].
          - destruct ACI_RSEG as (iv & IN & L & H). exists iv. split; [exact IN| lia]. }
        apply ZP; [lia| right; left; exact HC|].
        intros Xa. destruct (XH a Xa) as [Hr|[Hr|[Hr|Hr]]]; [lia| lia| |].
        * exact (NHK a ltac:(unfold PAEF_BLOCK in *; lia) Hr).
        * unfold RERRNO_A in Hr. lia.
      + intros a' (iv & IN & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HLo.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
        apply ZP.
        * unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
        * right; right; right. exists a'.
          split; [right; left; exists iv; split; [exact IN| exact Hr]| symmetry; apply A_sitesA.shad_shadow_of].
        * apply XNS. lia.
    - eapply A_minvA.penvA_rng_mono; [exact FPLE| exact PENr].
  Qed.

  (*         (the release path): the same close across an fpk call (a call that can free) *)
  Lemma minvc_close_zcA_fpk : forall (librep' : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
      (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d d' : DS) (s s' : PStateA)
      (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv errv' : word) (sp D n B k : Z) (bs : ablk3),
    actx_siteA F -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
    (* the call's frame rule *)
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ zcX1 D n B k a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (* the destination in a scratch block's payload, the local among the arms' locals of V's OWN fake frame (Orig/: target_run's frame; the patched text had it in another live fake frame) *)
    In bs (scr_tailA LA) -> ab3_addr bs + 16 <= D -> D + n <= ab3_addr bs + ab3_size bs ->
    ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS <= B -> B + k <= V_A F ->
    (* the call's post *)
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' -> psa_so s' = psa_so s ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
    (* what the call rewrites, rebuilt by the caller *)
    rw_cells psegs m' RERRNO_A [C4 errv'] -> scratch_okA m' d' LA ->
    (* the model's side *)
    vm_rel hp (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    librep' m' d' (pws c) LA LBL ->
    MemInvAo librep' hp AI glob_shzA F RNG' d' s' m' c LA LBL errv'.
  Proof.
    intros librep' F RNG RNG' d d' s s' m m' c LA LBL errv errv' sp D n B k bs AOK MO SPL SPS FPLE ZP
           BS1 BS2 BS3 FB3 FB4 HP' SOE AEF' MI' RT' ST' ERR' SCR' REL' WF' EAR EP EC LR'.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ---- the two blocks X meets, and where X lies ---- *)
    assert (INbs : In bs (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact BS1).
    pose proof (blkA_range AI _ _ _ F LA LBL m bs HP INbs) as (BSK & BSZ & BST).
    assert (INbsL : In (to_ablock bs) (LBa F LA LBL)) by (apply In_LBa_l; exact INbs).
    destruct VFK as (cf & INF & VSZ). assert (VE : V_A F = ac_fr F + 480) by reflexivity. assert (VS1 : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf) by (unfold A_V_OFF, A_V_SIZE in VSZ; lia). assert (LOC32 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS = 32) by reflexivity. assert (INFB : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (FKA _ INF) as FBK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FBK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BSK, FBK.
    assert (XH : forall a, zcX1 D n B k a ->
              (ab3_addr bs + 16 <= a < ab3_addr bs + ab3_size bs)
              \/ (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS <= a < V_A F)
              \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a \/ (RERRNO_A <= a < RERRNO_A + 4)).
    { intros a [Ha|[Ha|[Ha|Ha]]]; [left; lia| right; left; lia| right; right; left; exact Ha| right; right; right; exact Ha]. }
    assert (XLT : forall a, zcX1 D n B k a -> a < ATOP).
    { intros a Xa. destruct (XH a Xa) as [Ha|[Ha|[Ha|Ha]]]; [lia| lia| |].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Ha. lia.
      - unfold RERRNO_A in Ha. lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ zcX1 D n B k (shadow_of a')).
    { intros a' Ha Xa.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (XH _ Xa) as [Hx|[Hx|[Hx|Hx]]]; unfold SHB, HIGHMEM_LO in SR.
      - lia.
      - lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hx. lia.
      - unfold RERRNO_A in Hx. lia. }
    assert (XNI : forall iv a, In iv CI -> fst iv <= a < snd iv -> zcX1 D n B k a ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a \/ (RERRNO_A <= a < RERRNO_A + 4)).
    { intros iv a IN Ha Xa.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      destruct (XH a Xa) as [Hx|[Hx|[Hx|Hx]]]; [lia| lia| left; exact Hx| right; exact Hx]. }
    (* ---- the raw keeps ---- *)
    assert (KOF : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
                  ~ zcX1 D n B k a -> rd_keep m m' a).
    { intros a Ha HC NX. destruct (ZP a Ha HC NX) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (KS : forall x, sp <= x < 2^47 -> rd_keep m m' x).
    { intros x Hx. apply KOF; [lia| left; lia|]. intros Xa. pose proof (XLT x Xa). lia. }
    assert (NHK : forall x, AddrAU.img_lo <= x < AddrAU.d_fa_n \/ (AddrAU.d_fa_n + 0x4) <= x < AddrAU.d_tramp_armed + 8 \/ AddrAU.d_tramp_armed + 12 <= x ->
                  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x).
    { intros x Hx Hh. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv ->
                 ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x -> ~ (RERRNO_A <= x < RERRNO_A + 4) ->
                 rd_keep m m' x).
    { intros iv x IN Hx NH NE.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply KOF; [lia| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. destruct (XNI iv x IN Hx Xa) as [Y|Y]; [exact (NH Y)| exact (NE Y)]. }
    assert (KH : forall a', ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a'
                            \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake (LBa F LA LBL) a' ->
                 rd_keep m m' (shadow_of a')).
    { intros a' Ha'.
      assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Y|[(iv & Hin & Hr)|(cl & A' & k' & Hin & Hr)]]; [lia| |].
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hin) as HI.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hin) as HL.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
        + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (HB0 & _ & HB).
          cbn in HB0, HB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HB0. lia. }
      apply KOF.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right. exists a'. split; [exact Ha'| symmetry; apply A_sitesA.shad_shadow_of].
      - apply XNS. exact A47. }
    (* ---- V's fake frame ---- *)
    (* Orig/: VFK is opened above, before XH *)
    assert (INFL : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INFL) as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in VB0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INFL INbsL
                  ltac:(destruct bs as [[??]?]; discriminate)) as DVS.
    (* Orig/ cut (the local lies in V's own frame: no second fake block): pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Orig.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INFL INFB
                  ltac:(intros E; injection E; intros; apply FB2; congruence)) as DVF. *)
    destruct bs as [[pbs Abs] kbs].
    unfold ab3_addr, ab3_size in BS2, BS3, BSK, BSZ, BST, XH. cbn [fst snd] in BS2, BS3, BSK, BSZ, BST, XH.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size
         to_ablock fst snd] in DVS.
    assert (KV : forall x, V_A F <= x < ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf ->
                 rd_keep m m' x).
    { intros x Hx. apply KOF; [lia| right; right; left; exists (FKBa cf (ac_fr F)); split; [exact INFL| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[Hr|Hr]]]; [lia| lia| |].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hr. lia.
      - unfold RERRNO_A in Hr. lia. }
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact V|].
      intros x Hx. rewrite vcells_size in Hx. apply KV. unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    (* ---- a heap block of the list other than the destination's keeps all of its bytes ---- *)
    assert (KBLK : forall b x, In b (ac_lb F ++ LA ++ LBL) -> to_ablock b <> to_ablock (pbs, Abs, kbs) ->
                   ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m' x).
    { intros [[p A] kk] x Hb NE Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      assert (IN : In (to_ablock (p, A, kk)) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & BB).
      cbn in B0, BB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INbsL NE) as DJ1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INFB
                    ltac:(discriminate)) as DJ2.
      cbn in DJ1, DJ2.
      apply KOF; [lia| right; right; left; exists (to_ablock (p, A, kk)); split; [exact IN| cbn; lia]|].
      intros Xa. destruct (XH x Xa) as [Hr|[Hr|[Hr|Hr]]]; [lia| lia| |].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hr. lia.
      - unfold RERRNO_A in Hr. lia. }
    (* ---- a block's 16-byte header ---- *)
    assert (KHDR : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + 16 ->
                   ab3_addr b + 16 <= ab3_addr b + ab3_size b -> rd_keep m m' x).
    { intros [[p A] kk] x Hb Hx HS. unfold ab3_addr, ab3_size in Hx, HS. cbn [fst snd] in Hx, HS.
      destruct (Z.eq_dec A Abs) as [EA|NEA].
      - subst A.
        assert (IN : In (to_ablock (p, Abs, kk)) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN INFB
                      ltac:(discriminate)) as DJ2. cbn in DJ2.
        apply KOF; [lia| right; right; left; exists (to_ablock (p, Abs, kk)); split; [exact IN| cbn; lia]|].
        intros Xa. destruct (XH x Xa) as [Hr|[Hr|[Hr|Hr]]]; [lia| lia| |].
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hr. lia.
        + unfold RERRNO_A in Hr. lia.
      - apply (KBLK (p, A, kk) x Hb); [unfold to_ablock; intros E; injection E; intros; lia| unfold ab3_addr, ab3_size; cbn; lia]. }
    (* ---- the input buffer's block is not the destination's ---- *)
    assert (NBUF : to_ablock (ac_buf F) <> to_ablock (pbs, Abs, kbs)).
    { intros E. apply (scr_neqA AI _ _ _ F LA LBL m (pbs, Abs, kbs) (to_ablock (ac_buf F)) HP BS1).
      - apply in_or_app; left. apply in_map. apply in_or_app; left. exact INB.
      - symmetry. exact E. }
    assert (KBUF : forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> rd_keep m m' x).
    { intros x Hx. apply (KBLK (ac_buf F) x); [apply in_or_app; left; exact INB| exact NBUF| exact Hx]. }
    (* ---- the stack's shadow window ---- *)
    set (LW := ac_sp F - ARM_STACK_A) in *.
    assert (LW8 : LW mod 8 = 0) by (unfold LW, ARM_STACK_A; lia).
    assert (LWA : ATOP <= LW) by (unfold LW, ARM_STACK_A in *; lia).
    assert (NW : Z.of_nat (nshz LW ARM_STACK_A) = ARM_STACK_A / 8).
    { rewrite nshz_val by (unfold LW, ARM_STACK_A in *; lia). unfold ARM_STACK_A. Z.div_mod_to_equations. lia. }
    assert (KW : forall i, 0 <= i < Z.of_nat (nshz LW ARM_STACK_A) -> rd_keep m m' (shadow_of LW + i)).
    { intros i Hi. rewrite NW in Hi.
      replace (shadow_of LW + i) with (shadow_of (LW + 8 * i))
        by (unfold shadow_of; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shr3_add by lia; ring).
      apply KH. left. unfold LW, ARM_STACK_A in *. lia. }
    (* ---- the conjuncts ---- *)
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split.
    { rewrite EAR. eapply A_pendGA.arena_chain_keepHA; [| exact CH]. intros b x Hb HS Hx.
      eapply KHDR; [apply in_or_app; right; apply in_or_app; left; exact Hb| exact Hx| lia]. }
    split; [exact SCR'|].
    split; [exact HP'|].
    split; [exact LR'|].
    split; [exact AEF'|].
    split.
    { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes.
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F1|]|].
      { pose proof ACI_FILE as (iv & IN & L & H). intros x Hx. cbn in Hx. apply (KI iv x IN); [lia| apply NHK; lia|].
        unfold RERRNO_A. lia. }
      split; [exact F2|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F3|]|].
      { pose proof ACI_BUF as (iv & IN & L & H). intros x Hx. cbn in Hx. apply (KI iv x IN); [lia| apply NHK; lia|].
        unfold RERRNO_A. lia. }
      split; [exact F4|]. split; [exact F5| exact F6]. }
    assert (TB : forall A0 bs0, bytes_at psegs m A0 bs0 -> ab3_addr (ac_buf F) <= A0 ->
                 A0 + Z.of_nat (length bs0) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at psegs m' A0 bs0).
    { intros A0 bs0 H B1 B2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact H|].
      intros i Hi. apply (proj1 (KBUF (A0 + Z.of_nat i) ltac:(lia))). }
    rewrite EP, EC.
    split. { apply (TB _ _ PAY); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split.
    { destruct SPC as [P1 P2]. split.
      - apply ACI_GOTSTD. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP').
      - apply ACI_STDC. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP'). }
    split; [exact MI'|].
    split.
    { pose proof STK as (S0 & S1 & SS). pose proof ST' as (_ & _ & SS'). split; [exact S0|]. split; [exact S1|].
      intros a Ha. destruct (Z.lt_ge_cases a sp) as [Hl|Hg]; [apply SS'; lia|].
      destruct (KS a ltac:(lia)) as [RD WV]. destruct (SS a Ha) as [W1 (b0 & R1)].
      split; [apply WV; exact W1| exists b0; rewrite RD; exact R1]. }
    split.
    { destruct AUX as (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
        pose proof ACI_AUXV as (iv & IN & L & H). intros x Hx. cbn in Hx. apply (KI iv x IN); [lia| apply NHK; unfold RAUXV_CELL in *; lia|].
        unfold RAUXV_CELL, RERRNO_A in *. lia.
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s_length (rauxv_listA auvs aur rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact RT'|].
    split.
    { unfold stk_shz0, shz0, u8ro in *. fold LW in SZS0 |- *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact SZS0|]. intros i Hi.
      rewrite repeat_length in Hi. apply (proj1 (KW (Z.of_nat i) ltac:(lia))). }
    split.
    { unfold stk_shw, shw in *. fold LW in SW0 |- *. eapply A_sitesA.wr_at_keepA; [exact SW0|]. intros x Hx.
      replace x with (shadow_of LW + (x - shadow_of LW)) by ring. apply KW. lia. }
    split.
    { unfold shz0, u8ro in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact SZV|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (V_A F) A_V_SIZE)) by lia.
      rewrite nshz_val in Hi' by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
      replace (shadow_of (V_A F) + Z.of_nat i) with (shadow_of (8 * (V_A F / 8) + 8 * Z.of_nat i)).
      - assert (INF' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake (LBa F LA LBL) (8 * (V_A F / 8) + 8 * Z.of_nat i)).
        { exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
          split; [exact INFL|]. unfold V_A, A_V_OFF, A_V_SIZE in *. Z.div_mod_to_equations. lia. }
        apply (proj1 (KH _ (or_intror (or_intror INF')))).
      - unfold shadow_of. rewrite !Z.shiftr_div_pow2 by (unfold V_A, A_V_OFF in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. unfold V_A, A_V_OFF in *. Z.div_mod_to_equations. lia. }
    split.
    { apply (GS_ACI m m' GS). intros a (iv & IN & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HLo.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply ZP.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right. exists a.
        split; [right; left; exists iv; split; [exact IN| exact Hr]| symmetry; apply A_sitesA.shad_shadow_of].
      - apply XNS. lia. }
    split.
    { destruct VH as (VHW & VHR).
      split; [| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FPLE| exact VHR| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.vhull_zapart AI F _ _ _ _ AOK HP')]].
      assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
        by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
      pose proof (vhullA_in_frame (ac_fr F) _ FR32 ltac:(lia) FS) as (HL1 & HL64 & HH64 & HLH & HH1).
      fold (V_A F) in HL1, HL64, HH64, HLH, HH1.
      set (HL := vhullA_lo (V_A F)) in *. set (HH := vhullA_hi (V_A F)) in *.
      unfold shw in *. eapply A_sitesA.wr_at_keepA; [exact VHW|]. intros x Hx.
      destruct (vhull_shadow_byte HL HH x ltac:(lia) HL64 HH64 HLH Hx) as (RA & EX). rewrite <- EX.
      apply KH. right; right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
      (*      (         ): this lia on the hull facts alone first (2.2 s u over the whole context); plain lia as fallback *)
      split; [exact INFL| first [ solve [ clear - RA HL1 HL64 HH64 HLH HH1 FS; lia ] | lia ] ]. }
    destruct PEN as (PENm & PENr). split.
    - eapply (A_pendGA.penvA_m_keepXA AI ACI_BUFH ACI_RSEG m m'); [| | exact HP| exact HP'| exact PENm].
      + intros a Ha.
        assert (HC : exists iv, In iv CI /\ fst iv <= a < snd iv).
        { destruct Ha as [Ha|Ha].
          - destruct ACI_SSP as (iv & IN & L & H). exists iv. split; [exact IN| lia].
          - destruct ACI_RSEG as (iv & IN & L & H). exists iv. split; [exact IN| lia]. }
        apply ZP; [lia| right; left; exact HC|].
        intros Xa. destruct (XH a Xa) as [Hr|[Hr|[Hr|Hr]]]; [lia| lia| |].
        * exact (NHK a ltac:(unfold PAEF_BLOCK in *; lia) Hr).
        * unfold RERRNO_A in Hr. lia.
      + intros a' (iv & IN & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HLo.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
        apply ZP.
        * unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
        * right; right; right. exists a'.
          split; [right; left; exists iv; split; [exact IN| exact Hr]| symmetry; apply A_sitesA.shad_shadow_of].
        * apply XNS. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.penvA_rng_fpk; [exact FPLE| exact PENr].
  Qed.

  (** errno's four bytes are library-written (alib_w) *)
  Lemma zc_errno_alibA : forall a, RERRNO_A <= a < RERRNO_A + 4 -> alib_w a.
  Proof. intros a Ha. unfold alib_w. right; right; right. exact Ha. Qed.

  (** [zc_presF_armA] (         ,                   ): the arm-level preservation over winArmA across a zc library call,
      from the call's frame rule at the arm's sp over zcX1: every client address of the arm outside winArmA is a client
      address of the call outside its write set (the destination is a scratch block's payload, the locals window lies in
      target_run's band, the hook's counters in dsl.c's statics, errno in alib_w). The AU form of          's
      a2_presF_zcA (A_A02_call f2665da3), over any zcX1 window *)
  Lemma zc_presF_armA : forall (F : actxA) RNG RNG' (s s' : PStateA) (m m' : mem) LA LBL (bs : ablk3) (D n B k : Z),
    actx_siteA F ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' ->
    In bs (scr_tailA LA) -> ab3_addr bs + 16 <= D -> D + n <= ab3_addr bs + ab3_size bs ->
    ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS <= B ->
    B + k <= ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS
             + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) (ac_sp F) a ->
       ~ zcX1 D n B k a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    presFA AI F (winArmA F) m m'.
  Proof.
    intros F RNG RNG' s s' m m' LA LBL bs D n B k AOK HP HP' BS1 BS2 BS3 FB1 FB2 ZP a Ha HC.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N in FB1, FB2.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (INbs : In bs (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact BS1).
    pose proof (blkA_range AI _ _ _ F LA LBL m bs HP INbs) as (BSK & BSZ & BST).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BSK.
    pose proof (In_LBa_l F LA LBL _ INbs) as INbsB.
    unfold ab3_addr, ab3_size in BS2, BS3, BSK, BSZ, BST.
    (* where X lies *)
    assert (XH : forall x, zcX1 D n B k x ->
              (snd (fst bs) <= x < snd (fst bs) + snd bs) \/ (ac_fr F + 32 <= x < ac_fr F + 480)
              \/ (A_DSLC_LO <= x < A_DSLC_HI) \/ (RERRNO_A <= x < RERRNO_A + 4)).
    { intros x [Hx|[Hx|[Hx|Hx]]]; [left; lia| right; left; lia| right; right; left| right; right; right; exact Hx].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hx.
      unfold A_DSLC_LO, A_DSLC_HI. lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ zcX1 D n B k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')).
    { intros a' Ha' Xa.
      assert (SR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a'
                   < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in SR.
      destruct (XH _ Xa) as [Hx|[Hx|[Hx|Hx]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia. }
    (* a block of the caller's list or a callers' frame, other than bs: none of its addresses outside winArmA is in X *)
    assert (APX : forall b, In b (LBa F LA LBL) -> b <> to_ablock bs ->
                  forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= x
                            < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b ->
                  ~ winArmA F x -> ~ zcX1 D n B k x).
    { intros b Hb N2 x Hx NWx Xx.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP Hb INbsB N2) as D2.
      cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D2.
      unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N in NWx.
      destruct (XH x Xx) as [Hr|[Hr|[Hr|Hr]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia. }
    (* bs is not a caller's block, nor a callers' frame *)
    assert (NB2 : forall b, In b (ac_lb F) -> to_ablock b <> to_ablock bs).
    { intros b Hb E. apply (scr_neqA AI _ _ _ F LA LBL m bs (to_ablock b) HP BS1).
      - apply in_or_app; left. apply in_map. apply in_or_app; left. exact Hb.
      - symmetry. exact E. }
    assert (NF2 : forall b, In b (ac_fk F) -> b <> to_ablock bs).
    { intros b Hb E. unfold LBa in ND.
      apply (nodup_app_neq _ _ _ _ ND (in_map to_ablock _ _ INbs) Hb). symmetry. exact E. }
    unfold aclientA in HC.
    destruct HC as [[Hs NW]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[(Hci & NA)|(a' & Ha' & NW & ->)]]]].
    - (* the stack at or above the arm's sp: X lies below ATOP *)
      apply ZP; [exact Ha| left; lia|]. intros Xa.
      destruct (XH a Xa) as [Hr|[Hr|[Hr|Hr]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A, ARM_STACK_A in *; lia.
    - (* a caller's heap block *)
      assert (INb : In (to_ablock b) (LBa F LA LBL)) by (apply In_LBa_l; apply in_or_app; left; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists (to_ablock b); split; [exact INb| destruct b as [[??]?]; cbn; unfold ab3_addr, ab3_size in Hr; cbn in Hr; lia]|].
      intros Xa.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INb) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb INbsB (NB2 b Hb)) as D2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb
                    (In_LBa_fk F LA LBL _ INF) ltac:(destruct b as [[??]?]; discriminate)) as DF.
      destruct b as [[pb Ab] nb]. unfold ab3_addr, ab3_size in Hr.
      cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in Hr, D2, DF, B0.
      destruct (XH a Xa) as [Hx|[Hx|[Hx|Hx]]]; unfold A_DSLC_LO, A_DSLC_HI, RERRNO_A in *; lia.
    - (* a callers' fake frame, outside the window *)
      assert (INb : In b (LBa F LA LBL)) by (apply In_LBa_fk; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists b; split; [exact INb| exact Hr]|].
      exact (APX b INb (NF2 b Hb) a Hr NW).
    - (* the client image outside alib_w: errno is in alib_w, the hook's counters in dsl.c's statics *)
      apply ZP; [exact Ha| right; left; exact Hci|]. intros Xa.
      destruct (XH a Xa) as [Hr|[Hr|[Hr|Hr]]].
      + destruct Hci as (iv & IN & Hr').
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
      + destruct Hci as (iv & IN & Hr').
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. lia.
      + apply NA. left. exact Hr.
      + apply NA. exact (zc_errno_alibA a Hr).
    - (* the shadow of the stack or of a callers' frame *)
      assert (A47 : 0 <= a' < 2^47).
      { destruct Ha' as [Ha'|(b & Hb & Hr)]; [unfold ARM_STACK_A in *; lia|].
        pose proof (FKA b Hb) as BK. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. lia. }
      destruct Ha' as [Y|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
        split; [left; unfold ARM_STACK_A in *; lia| symmetry; apply A_sitesA.shad_shadow_of].
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP (In_LBa_fk F LA LBL _ Hb) HP'
                      (In_LBa_fk F LA LBL _ Hb) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
          split; [right; right; exists cl, bA, bn; split; [apply In_LBa_fk; exact Hb| exact Hr]|].
          symmetry; apply A_sitesA.shad_shadow_of.
  Qed.
End ZcCloseA.
