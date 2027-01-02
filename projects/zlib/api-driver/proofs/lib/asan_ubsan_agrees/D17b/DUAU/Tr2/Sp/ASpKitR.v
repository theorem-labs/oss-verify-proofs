(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                           ,                
   11-15 ASan+UBSan text D17b/Both/DUA/Sp/ASpKitR.v (            unreplayed edition, md5                                 ) by                                e1 (           
   copy: Both/DUA/Sp -> DUAU/Tr2/Sp): module paths first (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg,
   DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). By hand for r2: the frame bound SPE - s1 = 640 / 656; the r2 AU
   sprivA (four slot runs, pscratchA r4 with the scratch runs' shadow, fkprivA at F + 1128 / 1264 / 1504 / 2040); set_repA,
   slots_splitA, slots_joinA over the 50-slot record (rep = run 4's ninth slot, s1 + 432);     local copies of seven small
   lemmas (Section KitE0); imports of ASpKit / ASpKitB / ASpKitE0 / ASpPres / A_sitesA dropped (nothing else used). *)
(*                             (      ): over                                                              2 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                  (md5         ): rule 2; split partly twinned statements (DUA: Both:DAImg StdioFilesA RTlsA | shared:ModelA | Both:ShadowA StackA ShadowWrA LayoutA; DslSpec: shared:VmCells VmRepA | Both:SpineStmtA); body whole paths to twinned texts given `Both.`: AsanW.ABase 15, AsanW.AFake_iface 2, AsanW.AMalloc_iface 3, D6A.RtCellsA 2, D6A.RtCellsHeapA 1, DUA.Sp.A_sitesA 1, DUA.Sp.A_zallocA 8, DUA.Sp.RelroLawsA 2, DslSpec.PenvA 2. *)
(*            ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r10 / A_minvA r5): dsl_begin's kit (frag_R).
   dsl_begin makes four blocks, each a malloc (AI_malloc: its post keeps the client view at target_run's sp) and then
   target_run's own writes (A_tr_R's block walks: the block, V.arena / V.live, one sc_* static, memset's stack window
   and its shadow). Between the calls the spine's state is RstabA (what neither step writes: the older blocks, the
   statics but sc_*, BaseA, V's shadow and hull, the spine-private cells) plus V's record and the four sc_* cells, which
   the walks rewrite. rstab_keepA carries RstabA across any step that keeps those addresses (byte and writability):
   the malloc gives that by its client view, a block walk by its munch. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs).

(**     local copies (same names, statements word for word up to the AU module paths) of the small pure lemmas this kit
    takes from 11-15 texts whose AU twins are not placed yet: ASpKitE0 l.189-223 (               ,            ),
    A_sitesA l.348 (               ,            ), ASpKitB l.262-265 (            ,            ) *)
Section KitE0.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Lemma shz0_keepA : forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> rd_keep m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
  Proof.
    intros m m' P len H P0 L0 K. unfold shz0, u8ro in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact H|]. intros i Hi.
    rewrite repeat_length in Hi. pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : Z.of_nat i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + Z.of_nat i = shadow_of (Z.max P (8 * (P / 8 + Z.of_nat i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + Z.of_nat i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. apply (proj1 (K _ R)).
  Qed.

  Lemma shw_keepA : forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> rd_keep m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
  Proof.
    intros m m' P len (W0 & W1 & W) P0 L0 K. split; [exact W0|]. split; [exact W1|]. intros i Hi.
    pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + i = shadow_of (Z.max P (8 * (P / 8 + i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. apply (proj2 (K _ R)). rewrite <- E. apply W. exact Hi.
  Qed.

  Lemma stk_keepA : forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) lo hi, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo hi -> (forall x, lo <= x < hi -> rd_keep m m' x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo hi.
  Proof.
    intros m m' lo hi (S0 & S1 & S) K. split; [exact S0|]. split; [exact S1|]. intros a Ha.
    destruct (S a Ha) as [W (b & R)]. destruct (K a Ha) as [RD WV]. split; [apply WV; exact W| exists b; rewrite RD; exact R].
  Qed.

  Lemma cells_keepA : forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs ->
    (forall x, A <= x < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> rd_keep m m' x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A cs.
  Proof. intros. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; eassumption. Qed.

  Lemma arena_chain_keepA : forall m m' head ar LA,
    (forall b A cs, In b LA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A cs) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m head ar LA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' head ar LA.
  Proof.
    intros m m' head ar. revert head.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
    repeat (split; [first [reflexivity| assumption]|]). exists next. split.
    - apply (K (b, A, t) A); [left; reflexivity| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| exact RC].
    - apply IH; [| exact CH']. intros b0 A0 cs Hb. apply K. right. exact Hb.
  Qed.

  Lemma rw_cells_skipB : forall m A cs k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (firstn k cs))) (skipn k cs).
  Proof. intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H. exact (proj2 H). Qed.
  Lemma rw_cells_takeB : forall m A cs k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A (firstn k cs).
  Proof. intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app in H. exact (proj1 H). Qed.
End KitE0.

Section KitR.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis GS_SPINE : forall m, glob_shzA m -> glob_shzS m /\ shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO).
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** what dsl_begin's steps keep: the older blocks and their zero payloads, the statics but sc_*, V's shadow and
      hull, BaseA, the spine-private cells *)
  Definition RstabA (F : actxA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) (s : trslotsA)
      (sv : svregs) (LA : list ablk3) (head armed : Z) : Prop :=
    arena_chain psegs m head (d_arena d) LA
    /\ Forall (fun b : ablk3 => rw_cells psegs m (ab3_addr b + 16)
                  [CB (Z.to_nat (ab3_size b - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (ab3_size b - 16)))]) LA
    /\ 0 <= armed < 256 /\ rw_cells psegs m AddrAU.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]
    /\ rw_cells psegs m AddrAU.d_fa_ready [C1 (Z_to_bv 8 1)]
    /\ rw_cells psegs m AddrAU.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
    /\ shz0 psegs m (V_A F) A_V_SIZE /\ BaseA glob_shzA F d st m /\ vhull_okA RNG m (V_A F)
    /\ sprivA F SPE s sv m.

  #[local] Ltac aciK ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
    pose proof ACI as (iv & IN & L & H);
    let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN);
    (*     (           ): only the size functions, then Z.of_nat of the size by vm_compute (a plain cbn walks the unary
       4096 of the     extension cell: 4.7 s) *)
    cbn [cells_size csize] in Hx;
    repeat match type of Hx with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in Hx end;
    unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST, RAUXV_CELL in *; lia.

  (** RstabA across a step that keeps (byte and writability): the stack from sp, the image ranges but the four sc_*
      cells, target_run's fake frame but V's arena / live, the blocks of the list, and the shadow of the stack from sp,
      of the fake frame and of the image ranges; the step's own stack window below sp comes back as given facts *)
  Lemma rstab_keepA : forall F SPE RNG RNG' (d : DS) st st' m m' s sv LA head armed,
    actx_okA F ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake A_TR_FKC)
          (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) (ac_fk F) ->
    ac_s1 F = ac_sp F -> ac_sp F + 640 <= SPE <= ac_sp F + 656 ->   (* THE r2 AU FRAME: SPE - s1 is 640 or 656 (D17b/DUAU/Tr2/ASpFrame.v tr_s1_cases; 11-15 both: 480 .. 512) *) SPE <= ac_ab F ->
    (forall b, In b LA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                          /\ 16 <= ab3_size b) ->
    RstabA F SPE RNG d st m s sv LA head armed ->
    (forall x, ac_sp F <= x < 2^47 -> rd_keep m m' x) ->
    (forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrAU.d_sc_in <= x < AddrAU.d_sc_win + 8) -> rd_keep m m' x) ->
    (forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F + 176 <= x < V_A F + 192) -> rd_keep m m' x) ->
    (forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m' x) ->
    (forall a', ac_sp F <= a' < 2^47 -> rd_keep m m' (shadow_of a')) ->
    (forall a', ac_fr F <= a' < ac_fr F + 2048 -> rd_keep m m' (shadow_of a')) ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' ->
    (forall i, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None) ->   (* H35: AI_relro at m' *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m' ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> stk_shw psegs m' (ac_sp F) ARM_STACK_A ->
    psa_so st' = psa_so st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    RstabA F SPE RNG' d st' m' s sv LA head armed.
  Proof.
    intros F SPE RNG RNG' d st st' m m' s sv LA head armed AOK FK5 ES1 SPR1 SAB BLA
      (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR) KS KI KF KB KHS KHF KHI MI' ST' RT' RR' PEN' SZ0' SW' SOE LE.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : V_A F + 648 <= ac_fr F + 2048) by (unfold V_A, A_V_OFF; lia).
    assert (KI' : forall iv x, In iv CI -> fst iv <= x < snd iv -> (x < AddrAU.d_sc_in \/ AddrAU.d_sc_win + 8 <= x) ->
                    rd_keep m m' x)
      by (intros iv x IN Hx HS; apply (KI iv x IN Hx); lia).
    (* the older blocks: their chain cells and payloads *)
    split.
    { eapply arena_chain_keepA; [| exact CH].
      intros b A cs Hb H1 H2 RC. eapply cells_keepA; [exact RC|]. intros x Hx. apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
    split.
    { apply Forall_forall. intros b Hb. pose proof (proj1 (Forall_forall _ _) PZ b Hb) as RC. cbv beta in RC.
      eapply cells_keepA; [exact RC|]. intros x Hx.
      pose proof (BLA b Hb) as (_ & B16). cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
      apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
    (* the statics but sc_* *)
    split; [exact AR|].
    split; [eapply cells_keepA; [exact ARMC| aciK ACI_DSLC KI']|].
    split; [eapply cells_keepA; [exact FAR| aciK ACI_DSLC KI']|].
    split; [eapply cells_keepA; [exact IH| aciK ACI_DSLC KI']|].
    (* V's shadow *)
    split.
    { eapply shz0_keepA; [exact SZV| unfold V_A, A_V_OFF in *; lia| unfold A_V_SIZE; lia|]. intros a' Ha'. apply KHF.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    (* BaseA *)
    split.
    { destruct BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
      exists errv.
      split.
      { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
        split; [eapply cells_keepA; [exact A1| aciK ACI_DSLC KI']|].
        split; [eapply cells_keepA; [exact A2| aciK ACI_DSLC KI']|].
        split; [eapply cells_keepA; [exact A3| aciK ACI_DSLC KI']|].
        exists rest. split; [exact LRr| eapply cells_keepA; [exact A4| aciK ACI_DSLC KI']]. }
      split.
      { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
        exists flags, mode, tail, bufbytes.
        split; [eapply cells_keepA; [exact F1| aciK ACI_FILE KI']|]. split; [exact F2|].
        split; [eapply cells_keepA; [exact F3| aciK ACI_BUF KI']|]. split; [exact F4|]. split; [exact F5| exact F6]. }
      assert (INBb : In (ac_buf F) (ac_lb F ++ LA)) by (apply in_or_app; left; exact INB).
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact PAY|]. intros i Hi.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
        apply (proj1 (KB (ac_buf F) (ac_pay F + Z.of_nat i) INBb ltac:(lia))). }
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact CFG|]. intros i Hi.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
        apply (proj1 (KB (ac_buf F) (ac_cfg F + Z.of_nat i) INBb ltac:(lia))). }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [eapply cells_keepA; [exact ERR| aciK ACI_ERRNO KI']|].
      split; [destruct SPC as [U1 U2]; split; [(apply ACI_GOTSTD; exact RR')
                                               | (apply ACI_STDC; exact RR')]|].
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { destruct AUX as (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, auvs, aur, rnd. split; [| split; [| split]].
        - eapply cells_keepA; [exact C1| aciK ACI_AUXV KI'].
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s_length (rauxv_listA auvs aur rnd)) as LN.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
        - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
        - repeat (split; [assumption|]). exact XS. }
      split; [exact RT'|]. split; [exact SZ0'|]. split; [exact SW'|].
      assert (G' : glob_shzA m') by exact (GS_FRAME m m' GLOB KHI).
      destruct (GS_SPINE m' G') as (GS' & SH').
      split; [exact G'|]. split; [exact GS'|]. split; [exact SH'| exact PEN']. }
    (* V's hull *)
    split.
    { destruct VHU as (VHW & VHR). split; [| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact VHR]].
      unfold vhullA_lo, vhullA_hi, V_A, A_V_OFF, VSIZE in *.
      eapply shw_keepA; [exact VHW| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia|].
      intros a' Ha'. apply KHF. Z.div_mod_to_equations. lia. }
    (* the spine-private cells *)
    (* r2 AU sprivA (ASpInv): the four slot runs, [s1 + 480, +496), F at s1 + 496, pscratchA (r4: four scratch runs, the
       locals band and its shadow, the runs' shadow zero and writable), the saves, fkprivA (header, F + 1128, the line,
       F + 1504, F + 2040, two shadow stretches), the real frame's shadow / stack / writable shadow *)
    { destruct SPR as (SL & (j1 & P2) & P3 & PS & P5 & FK & Z1 & Z2 & SW).
      destruct SL as (R1 & R2 & R3 & R4).
      destruct PS as ((c1 & C1) & (c2 & C2) & (c3 & C3) & (c4 & C4) & (lb & LB) & BND & SZ1 & SW1 & SZ2 & SW2 & SZ3 & SW3
                      & SZ4 & SW4).
      destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j3 & K4) & K5 & K6 & K7).
      unfold sprivA, pscratchA, slots_cellsA, fkprivA.
      pose proof (slotsA_runs_size s) as (SR1 & SR2 & SR3 & SR4).
      unfold A_TR_LINE, A_TR_SLOT_FR2, A_TR_SAVES, A_TR_LOCALS, A_SCR1, A_SCR2, A_SCR3, A_SCR4,
        A_SLOT_RUN1, A_SLOT_RUN2, A_SLOT_RUN3, A_SLOT_RUN4 in *.
      assert (KSc : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= SPE ->
                      rw_cells psegs m' A cs).
      { intros A cs H HA1 HA2. eapply cells_keepA; [exact H|]. intros x Hx. apply KS. lia. }
      assert (KFc : forall A cs, rw_cells psegs m A cs -> ac_fr F <= A -> A + Z.of_nat (cells_size cs) <= ac_fr F + 2048 ->
                      (A + Z.of_nat (cells_size cs) <= V_A F + 176 \/ V_A F + 192 <= A) -> rw_cells psegs m' A cs).
      { intros A cs H HA1 HA2 HV. eapply cells_keepA; [exact H|]. intros x Hx. apply KF; lia. }
      (* the fake frame's shadow: [shadow_of F, shadow_of F + 256) *)
      assert (KSh : forall A cs, rw_cells psegs m A cs -> shadow_of (ac_fr F) <= A ->
                      A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 256 -> rw_cells psegs m' A cs).
      { intros A cs H HA1 HA2. eapply cells_keepA; [exact H|]. intros x Hx.
        replace x with (shadow_of (ac_fr F + 8 * (x - shadow_of (ac_fr F))))
          by (rewrite !shadow_of_div in *; Z.div_mod_to_equations; lia).
        apply KHF. rewrite !shadow_of_div in *. Z.div_mod_to_equations. lia. }
      split.
      { split; [apply KSc; [exact R1| lia| rewrite SR1; cbn; lia]|].
        split; [apply KSc; [exact R2| lia| rewrite SR2; cbn; lia]|].
        split; [apply KSc; [exact R3| lia| rewrite SR3; cbn; lia]| apply KSc; [exact R4| lia| rewrite SR4; cbn; lia]]. }
      split; [exists j1; apply KSc; [exact P2| lia| cbn; lia]|].
      split; [apply KSc; [exact P3| lia| cbn; lia]|].
      split.
      { split; [exists c1; apply KSc; [exact C1| lia| cbn; lia]|].
        split; [exists c2; apply KSc; [exact C2| lia| cbn; lia]|].
        split; [exists c3; apply KSc; [exact C3| lia| cbn; lia]|].
        split; [exists c4; apply KSc; [exact C4| lia| cbn; lia]|].
        split; [exists lb; apply KFc; [exact LB| lia| cbn; lia| unfold V_A, A_V_OFF; cbn; lia]|].
        split; [apply KSh; [exact BND| rewrite !shadow_of_div; lia| change (cells_size fkband_cells) with 56%nat; lia]|].
        split; [eapply shz0_keepA; [exact SZ1| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        split; [eapply shw_keepA; [exact SW1| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        split; [eapply shz0_keepA; [exact SZ2| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        split; [eapply shw_keepA; [exact SW2| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        split; [eapply shz0_keepA; [exact SZ3| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        split; [eapply shw_keepA; [exact SW3| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        split; [eapply shz0_keepA; [exact SZ4| lia| lia|]; intros a' Ha'; apply KHS; lia|].
        eapply shw_keepA; [exact SW4| lia| lia|]; intros a' Ha'; apply KHS; lia. }
      split; [apply KSc; [exact P5| lia| cbn; lia]|].
      split.
      { split; [apply KFc; [exact K1| lia| cbn; lia| unfold V_A, A_V_OFF; cbn; lia]|].
        split; [exists j2; apply KFc; [exact K2| lia| cbn; lia| unfold V_A, A_V_OFF; cbn; lia]|].
        split; [exists ln; apply KFc; [exact K3| lia| cbn; lia| unfold V_A, A_V_OFF; cbn; lia]|].
        split; [exists j3; apply KFc; [exact K4| lia| cbn; lia| unfold V_A, A_V_OFF; cbn; lia]|].
        split; [apply KFc; [exact K5| lia| cbn; lia| unfold V_A, A_V_OFF; cbn; lia]|].
        split; [apply KSh; [exact K6| lia| cbn; lia]| apply KSh; [exact K7| lia| cbn; lia]]. }
      split; [eapply shz0_keepA; [exact Z1| lia| lia|]; intros a' Ha'; apply KHS; lia|].
      split; [eapply stk_keepA; [exact Z2|]; intros x Hx; apply KS; lia|].
      eapply shw_keepA; [exact SW| lia| lia|]. intros a' Ha'. apply KHS. lia. }
  Qed.

  (** BaseA alone across a step that keeps its image cells, the input buffer, the stack above ac_ab and the image ranges'
      shadow, given the step's own facts below sp *)
  Lemma BaseA_rdkeepA : forall F (d : DS) st st' m m',
    BaseA glob_shzA F d st m ->
    (forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrAU.d_sc_in <= x < AddrAU.d_sc_win + 8) ->
                  ~ (AddrAU.d_ihdr <= x < AddrAU.d_ihdr + 48) -> rd_keep m m' x) ->
    (forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> rd_keep m m' x) ->
    (forall x, ac_ab F <= x < 2^47 -> rd_keep m m' x) ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' ->
    (forall i, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None) ->   (* H35: AI_relro at m' *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m' ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> stk_shw psegs m' (ac_sp F) ARM_STACK_A -> psa_so st' = psa_so st ->
    BaseA glob_shzA F d st' m'.
  Proof.
    intros F d st st' m m' (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                              & GLOBS & SHWD & PENV) KI KB KA KHI MI' ST' RT' RR' PEN' SZ0' SW' SOE.
    assert (KI' : forall iv x, In iv CI -> fst iv <= x < snd iv ->
                    (x < AddrAU.d_ihdr \/ AddrAU.d_sc_win + 8 <= x) -> rd_keep m m' x)
      by (intros iv x IN Hx HS; apply (KI iv x IN Hx); lia).
    exists errv.
    split.
    { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
      split; [eapply cells_keepA; [exact A1| aciK ACI_DSLC KI']|].
      split; [eapply cells_keepA; [exact A2| aciK ACI_DSLC KI']|].
      split; [eapply cells_keepA; [exact A3| aciK ACI_DSLC KI']|].
      exists rest. split; [exact LRr| eapply cells_keepA; [exact A4| aciK ACI_DSLC KI']]. }
    split.
    { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes.
      split; [eapply cells_keepA; [exact F1| aciK ACI_FILE KI']|]. split; [exact F2|].
      split; [eapply cells_keepA; [exact F3| aciK ACI_BUF KI']|]. split; [exact F4|]. split; [exact F5| exact F6]. }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact PAY|]. intros i Hi.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi. apply (proj1 (KB (ac_pay F + Z.of_nat i) ltac:(lia))). }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact CFG|]. intros i Hi.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi. apply (proj1 (KB (ac_cfg F + Z.of_nat i) ltac:(lia))). }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply cells_keepA; [exact ERR| aciK ACI_ERRNO KI']|].
    split; [destruct SPC as [U1 U2]; split; [(apply ACI_GOTSTD; exact RR')
                                             | (apply ACI_STDC; exact RR')]|].
    split; [exact MI'|]. split; [exact ST'|].
    split.
    { destruct AUX as (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - eapply cells_keepA; [exact C1| aciK ACI_AUXV KI'].
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s_length (rauxv_listA auvs aur rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KA (av + Z.of_nat i) ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KA (rnd + 8 + Z.of_nat i) ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact RT'|]. split; [exact SZ0'|]. split; [exact SW'|].
    assert (G' : glob_shzA m') by exact (GS_FRAME m m' GLOB KHI).
    destruct (GS_SPINE m' G') as (GS' & SH').
    split; [exact G'|]. split; [exact GS'|]. split; [exact SH'| exact PEN'].
  Qed.

  (** the repeat slot set, the other 49 kept (r2 AU frame: D17b/DUAU/Tr2/ASpFrame.v trslotsA, 50 slots in four runs; the
      rep slot is run 4's ninth, s1 + 432; 11-15 both: 37 slots, rep at s1 + 296) *)
  Definition set_repA (s : trslotsA) (r : Z) : trslotsA :=
    TRSA (ta_vp96 s) (ta_nvh s) (ta_c8 s) (ta_c s) (ta_fr s) (ta_shv s) (ta_fkr s) (ta_slen38 s) (ta_far s) (ta_st s)
         (ta_dlen s) (ta_kff80 s) (ta_bits496 s) (ta_pend495 s)
         (ta_dlen37 s) (ta_pend360 s) (ta_pbits s) (ta_bits s) (ta_pend s) (ta_dlen699 s) (ta_kfffff s)
         (ta_any_failed s) (ta_fmt4 s) (ta_vpc s) (ta_step_max s) (ta_terse s) (ta_repeats s) (ta_cfg s) (ta_pay s)
         (ta_pay_len s) (ta_rng s) (ta_rep_last s) (ta_cfg_len s) (ta_ihdr s) (ta_vp104 s) (ta_vp88 s)
         (ta_dlen223 s) (ta_line s) (ta_fmt3 s) (ta_shoff s) (ta_varena s) (ta_scw s) (ta_scd s) (ta_sco s)
         r (ta_sci s) (ta_vp80 s) (ta_vh s) (ta_fnvp s) (ta_fnvb s).

  (** slot run 4 (at s1 + 368) around the rep slot: 8 slots, rep, 5 slots *)
  Lemma slots_splitA : forall m A s, rw_cells psegs m A (wcells (slotsA_run4 s)) ->
    rw_cells psegs m A (firstn 8 (wcells (slotsA_run4 s))) /\ rw_cells psegs m (A + 64) [C8 (Z_to_bv 64 (ta_rep s))]
    /\ rw_cells psegs m (A + 72) (skipn 9 (wcells (slotsA_run4 s))).
  Proof.
    intros m A s H. split; [| split].
    - exact (rw_cells_takeB _ _ _ 8 H).
    - pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 8 H)) as H1. unfold wcells, slotsA_run4 in H1.
      cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1.
      replace (A + 64) with (A + 64) by lia. exact H1.
    - pose proof (rw_cells_skipB _ _ _ 9 H) as H1. unfold wcells, slotsA_run4 in H1 |- *.
      cbn [firstn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1.
  Qed.

  Lemma slots_joinA : forall m A s r,
    rw_cells psegs m A (firstn 8 (wcells (slotsA_run4 s))) -> rw_cells psegs m (A + 64) [C8 (Z_to_bv 64 r)] ->
    rw_cells psegs m (A + 72) (skipn 9 (wcells (slotsA_run4 s))) -> rw_cells psegs m A (wcells (slotsA_run4 (set_repA s r))).
  Proof.
    intros m A s r H1 H2 H3.
    change (wcells (slotsA_run4 (set_repA s r))) with
      (firstn 8 (wcells (slotsA_run4 s)) ++ [C8 (Z_to_bv 64 r)] ++ skipn 9 (wcells (slotsA_run4 s))).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app. split; [exact H1|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app.
    unfold wcells, slotsA_run4 in *. cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in *.
    split; [exact H2|]. replace (A + 64 + 8) with (A + 72) by lia. exact H3.
  Qed.
End KitR.
