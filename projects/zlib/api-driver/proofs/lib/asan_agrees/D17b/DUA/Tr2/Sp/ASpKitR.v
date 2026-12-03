(*               (             ,               FREE, the one waiting row is my A_S02_R),             the r2 twin of the
   11-15 ASan D17b/DUA/Sp/ASpKitR (       , replay-free), over           's e11 base, 11-15 names kept. FORCED r2 changes:
   (1) the 11-15 ASpFrags import is r2's D17b/DUA/Tr2/Seg/A_SegBase (sprivXA, BaseA and the spine predicates;             );
   (2) set_repA / set_rep_keepsA: r2's atrsA has at_j16 where 11-15 had at_f248 (ArmStmtA r2);
   (3) aflo_splitA / aflo_joinA: the rep word is the r2 frame word 480, cells 0..59 below and 61..70 above (11-15: 456,
   57 / 58). Statements otherwise unchanged.
   Original header follows. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 over the mover's
   twin (kept beside as .source; the twin is RED in box round o10 at `trslotsA`, a name of the patched slot record).
   WHAT DIFFERS FROM THE TWIN:
   - [RstabA] takes the spine's frame words [T : atrsA] and the fragment predicate [sprivXA F SPE T sv m]
     (ASpFrags) where the twin had the slot record and sprivA;
   - [rstab_keepA]: way (A) (`ac_sp F = ac_s1 F + A_TRF_SIZE`, SPE within [s1 + 704, s1 + 720]); the steps run at
     sp = s1, so the stack and shadow keeps start at the frame BASE ac_s1 F, and the caller gives the stack BELOW
     the base at the new memory (the frame's own bytes come back by the keep). The six address keeps are stated as
     [eqon] (the byte itself and its writability), which both kinds of step give (the heap's client view; a walk's
     munch with wmono: ASpKitS.eqon_munchA); [eqon_rdA] turns them into the twin's rd_keep for the cells the twin's
     proof carries, and the frame predicate crosses by ASpKitS.aframeA_eqonA / sprestA_eqonA and
     ASpKitG.afkA_eqonA, as in ASpKitE0.free_keepA;
   - the repeat word is the contract's frame word 456 ([at_rep T]): [set_repA] on atrsA, and the frame's low cells
     cut around it ([aflo_splitA] / [aflo_joinA]; the twin cut the slot record around 320).
   [BaseA_rdkeepA] is the twin's text.
              ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r10 / A_minvA r5): dsl_begin's kit (frag_R).
   dsl_begin makes four blocks, each a malloc (AI_malloc: its post keeps the client view at target_run's sp) and then
   target_run's own writes (A_tr_R's block walks: the block, V.arena / V.live, one sc_* static, memset's stack window
   and its shadow). Between the calls the spine's state is RstabA (what neither step writes: the older blocks, the
   statics but sc_*, BaseA, V's shadow and hull, the spine-private cells) plus V's record and the four sc_* cells, which
   the walks rewrite. rstab_keepA carries RstabA across any step that keeps those addresses (byte and writability):
   the malloc gives that by its client view, a block walk by its munch. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB ASpKitS ASpKitW ASpKitG ASpKitF ASpKitE0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs).

Section KitR.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis GS_SPINE : forall m, glob_shzA m -> glob_shzS m /\ shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO).
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** what dsl_begin's steps keep: the older blocks and their zero payloads, the statics but sc_*, V's shadow and
      hull, BaseA, the spine-private cells *)
  (** an [eqon] keep is an rd_keep *)
  Lemma eqon_rdA : forall (m m' : mem) x, eqon m m' x -> rd_keep m m' x.
  Proof.
    intros m m' x [E W]. split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact W].
  Qed.

  Definition RstabA (F : actxA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) (T : atrsA)
      (sv : svregs) (LA : list ablk3) (head armed : Z) : Prop :=
    arena_chain psegs m head (d_arena d) LA
    /\ Forall (fun b : ablk3 => rw_cells psegs m (ab3_addr b + 16)
                  [CB (Z.to_nat (ab3_size b - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (ab3_size b - 16)))]) LA
    /\ 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]
    /\ rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)]
    /\ rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
    /\ shz0 psegs m (V_A F) A_V_SIZE /\ BaseA glob_shzA F d st m /\ vhull_okA RNG m (V_A F)
    /\ sprivXA F SPE T sv m.

  #[local] Ltac aciK ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
    pose proof ACI as (iv & IN & L & H);
    let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN); cbn in Hx;
    clear - L H Hx;   (*     (             ): the interval goal needs only these (as A_sitesA's aci_cells) *)
    unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST, RAUXV_CELL in *; lia.

  (*     (             ): the     extension's size as a closed number, so that aciK's cbn does not compute
     Z.of_nat 4096 from the unary size (4-5 s per use) *)
  Lemma aef_ext_sizeA : forall l, Z.of_nat (cells_size [CB 4096 l]) = 4096.
  Proof. intros l. reflexivity. Qed.

  (** RstabA across a step that keeps (byte and writability): the stack from sp, the image ranges but the four sc_*
      cells, target_run's fake frame but V's arena / live, the blocks of the list, and the shadow of the stack from sp,
      of the fake frame and of the image ranges; the step's own stack window below sp comes back as given facts *)
  Lemma rstab_keepA : forall F SPE RNG RNG' (d : DS) st st' m m' T sv LA head armed,
    actx_okA F ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
          (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) (ac_fk F) ->
    ac_sp F = ac_s1 F + A_TRF_SIZE -> ac_s1 F + 704 <= SPE <= ac_s1 F + 720 -> SPE <= ac_ab F ->
    (forall b, In b LA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                          /\ 16 <= ab3_size b) ->
    RstabA F SPE RNG d st m T sv LA head armed ->
    (forall x, ac_s1 F <= x < 2^47 -> eqon m m' x) ->
    (forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrA.d_sc_in <= x < AddrA.d_sc_win + 8) -> eqon m m' x) ->
    (forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F + 176 <= x < V_A F + 192) -> eqon m m' x) ->
    (forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> eqon m m' x) ->
    (forall a', ac_s1 F <= a' < 2^47 -> eqon m m' (shadow_of a')) ->
    (forall a', ac_fr F <= a' < ac_fr F + 2048 -> eqon m m' (shadow_of a')) ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_s1 F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' ->
    (forall i, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None) ->   (* H35: AI_relro at m' *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m' ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> stk_shw psegs m' (ac_sp F) ARM_STACK_A ->
    psa_so st' = psa_so st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    RstabA F SPE RNG' d st' m' T sv LA head armed.
  Proof.
    intros F SPE RNG RNG' d st st' m m' T sv LA head armed AOK FK5 ESP SPR1 SAB BLA
      (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR) ES EI EF EB EHS EHF KHI MI' ST1 RT' RR' PEN' SZ0' SW' SOE LE.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    (* Orig/: the twin's rd_keep facts, from the eqon keeps *)
    assert (KS : forall x, ac_s1 F <= x < 2^47 -> rd_keep m m' x) by (intros x Hx; apply eqon_rdA; exact (ES x Hx)).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrA.d_sc_in <= x < AddrA.d_sc_win + 8) -> rd_keep m m' x)
      by (intros iv x IN Hx HS; apply eqon_rdA; exact (EI iv x IN Hx HS)).
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F + 176 <= x < V_A F + 192) -> rd_keep m m' x)
      by (intros x Hx HV; apply eqon_rdA; exact (EF x Hx HV)).
    assert (KB : forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m' x)
      by (intros b x Hb Hx; apply eqon_rdA; exact (EB b x Hb Hx)).
    assert (KHS : forall a', ac_s1 F <= a' < 2^47 -> rd_keep m m' (shadow_of a'))
      by (intros a' Ha; apply eqon_rdA; exact (EHS a' Ha)).
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> rd_keep m m' (shadow_of a'))
      by (intros a' Ha; apply eqon_rdA; exact (EHF a' Ha)).
    (* Orig/: the stack up to the frame's top at the new memory: below the base from the caller, the frame's own
       bytes kept *)
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)).
    { pose proof BASE as (errv0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK0 & _).
      pose proof (stk_split _ _ _ (ac_s1 F) _ STK0 ltac:(lia)) as (_ & ZB).
      eapply stk_merge; [exact ST1| eapply stk_keepA; [exact ZB|]; intros x Hx; apply KS; lia| lia]. }
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : V_A F + 648 <= ac_fr F + 2048) by (unfold V_A, A_V_OFF; lia).
    assert (KI' : forall iv x, In iv CI -> fst iv <= x < snd iv -> (x < AddrA.d_sc_in \/ AddrA.d_sc_win + 8 <= x) ->
                    rd_keep m m' x)
      by (intros iv x IN Hx HS; apply (KI iv x IN Hx); lia).
    (* the older blocks: their chain cells and payloads *)
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.arena_chain_keepA; [| exact CH].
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
        exists rest. split; [exact LRr| eapply cells_keepA; [exact A4| rewrite aef_ext_sizeA; aciK ACI_DSLC KI']]. }
      split.
      { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
        exists flags, mode, tail, bufbytes.
        split; [eapply cells_keepA; [exact F1| aciK ACI_FILE KI']|]. split; [exact F2|].
        split; [eapply cells_keepA; [exact F3| aciK ACI_BUF KI']|]. split; [exact F4|]. split; [exact F5| exact F6]. }
      assert (INBb : In (ac_buf F) (ac_lb F ++ LA)) by (apply in_or_app; left; exact INB).
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact PAY|]. intros i Hi.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
        apply (proj1 (KB (ac_buf F) (ac_pay F + Z.of_nat i) INBb ltac:(lia))). }
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact CFG|]. intros i Hi.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
        apply (proj1 (KB (ac_buf F) (ac_cfg F + Z.of_nat i) INBb ltac:(lia))). }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [eapply cells_keepA; [exact ERR| aciK ACI_ERRNO KI']|].
      split; [destruct SPC as [U1 U2]; split; [(apply ACI_GOTSTD; exact RR')
                                               | (apply ACI_STDC; exact RR')]|].
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, auxvs, auxr, rnd. split; [| split; [| split]].
        - eapply cells_keepA; [exact C1| aciK ACI_AUXV KI'].
        - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
        - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
        - repeat (split; [assumption|]). exact XS. }
      split; [exact RT'|]. split; [exact SZ0'|]. split; [exact SW'|].
      assert (G' : glob_shzA m') by exact (GS_FRAME m m' GLOB KHI).
      destruct (GS_SPINE m' G') as (GS' & SH').
      split; [exact G'|]. split; [exact GS'|]. split; [exact SH'| exact PEN']. }
    (* V's hull *)
    split.
    { destruct VHU as (VHW & VHR). split; [| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact VHR]].
      unfold vhullA_lo, vhullA_hi, V_A, A_V_OFF, VSIZE in *.
      eapply shw_keepA; [exact VHW| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia|].
      intros a' Ha'. apply KHF. Z.div_mod_to_equations. lia. }
    (* the spine-private cells *)
    { (* Orig/: the frame predicate through the eqon keeps (as ASpKitE0.free_keepA): every byte from the frame base
         up, target_run's fake frame outside V's arena / live, the shadow of both *)
      assert (EHX : forall x lo hi, 0 <= lo -> hi <= 256 -> shadow_of (ac_fr F) + lo <= x < shadow_of (ac_fr F) + hi ->
                      eqon m m' x).
      { intros x lo hi L0 H256 Hx.
        replace x with (shadow_of (ac_fr F + 8 * (x - shadow_of (ac_fr F))))
          by (rewrite !shadow_of_div in *; Z.div_mod_to_equations; lia).
        apply EHF. rewrite !shadow_of_div in *. Z.div_mod_to_equations. lia. }
      destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & SR0 & AK0).
      eapply (sprivXA_close F SPE T X0 hv0 sn0 sw0 h20 fsv0 sv m' FSZ).
      - eapply aframeA_eqonA; [exact FSZ| exact AF0|]. intros a Ha. apply ES. lia.
      - eapply sprestA_eqonA; [exact SR0| | | |].
        + intros a Ha. apply ES. lia.
        + intros a Ha. apply EF; [lia| unfold V_A, A_V_OFF; lia].
        + intros a Ha. destruct Ha as [Ha|Ha]; [apply (EHX a 0 4)| apply (EHX a 141 196)]; lia.
        + intros a Ha. unfold nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
          replace a with (shadow_of (ac_sp F + 8 * (a - shadow_of (ac_sp F))))
            by (rewrite !shadow_of_div in *; Z.div_mod_to_equations; lia).
          apply EHS. rewrite !shadow_of_div in *. Z.div_mod_to_equations. lia.
      - eapply afkA_eqonA; [exact AK0|]. intros a Ha.
        destruct Ha as [Ha|Ha]; [apply EF; [lia| unfold V_A, A_V_OFF; lia]| apply (EHX a 4 60); lia]. }
  Qed.

  (** BaseA alone across a step that keeps its image cells, the input buffer, the stack above ac_ab and the image ranges'
      shadow, given the step's own facts below sp *)
  Lemma BaseA_rdkeepA : forall F (d : DS) st st' m m',
    BaseA glob_shzA F d st m ->
    (forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrA.d_sc_in <= x < AddrA.d_sc_win + 8) ->
                  ~ (AddrA.d_ihdr <= x < AddrA.d_ihdr + 48) -> rd_keep m m' x) ->
    (forall x, ab3_addr (ac_buf F) <= x < ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> rd_keep m m' x) ->
    (forall x, ac_ab F <= x < 2^47 -> rd_keep m m' x) ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' ->
    (forall i, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None) ->   (* H35: AI_relro at m' *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m' ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> stk_shw psegs m' (ac_sp F) ARM_STACK_A -> psa_so st' = psa_so st ->
    BaseA glob_shzA F d st' m'.
  Proof.
    intros F d st st' m m' (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                              & GLOBS & SHWD & PENV) KI KB KA KHI MI' ST' RT' RR' PEN' SZ0' SW' SOE.
    assert (KI' : forall iv x, In iv CI -> fst iv <= x < snd iv ->
                    (x < AddrA.d_ihdr \/ AddrA.d_sc_win + 8 <= x) -> rd_keep m m' x)
      by (intros iv x IN Hx HS; apply (KI iv x IN Hx); lia).
    exists errv.
    split.
    { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
      split; [eapply cells_keepA; [exact A1| aciK ACI_DSLC KI']|].
      split; [eapply cells_keepA; [exact A2| aciK ACI_DSLC KI']|].
      split; [eapply cells_keepA; [exact A3| aciK ACI_DSLC KI']|].
      exists rest. split; [exact LRr| eapply cells_keepA; [exact A4| rewrite aef_ext_sizeA; aciK ACI_DSLC KI']]. }
    split.
    { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes.
      split; [eapply cells_keepA; [exact F1| aciK ACI_FILE KI']|]. split; [exact F2|].
      split; [eapply cells_keepA; [exact F3| aciK ACI_BUF KI']|]. split; [exact F4|]. split; [exact F5| exact F6]. }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact PAY|]. intros i Hi.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi. apply (proj1 (KB (ac_pay F + Z.of_nat i) ltac:(lia))). }
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact CFG|]. intros i Hi.
      unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi. apply (proj1 (KB (ac_cfg F + Z.of_nat i) ltac:(lia))). }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply cells_keepA; [exact ERR| aciK ACI_ERRNO KI']|].
    split; [destruct SPC as [U1 U2]; split; [(apply ACI_GOTSTD; exact RR')
                                             | (apply ACI_STDC; exact RR')]|].
    split; [exact MI'|]. split; [exact ST'|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - eapply cells_keepA; [exact C1| aciK ACI_AUXV KI'].
      - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KA (av + Z.of_nat i) ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KA (rnd + 8 + Z.of_nat i) ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact RT'|]. split; [exact SZ0'|]. split; [exact SW'|].
    assert (G' : glob_shzA m') by exact (GS_FRAME m m' GLOB KHI).
    destruct (GS_SPINE m' G') as (GS' & SH').
    split; [exact G'|]. split; [exact GS'|]. split; [exact SH'| exact PEN'].
  Qed.

  (** Orig/: the repeat word (r2: the contract's frame word 480, [at_rep]) set, the other words of T kept.
      FORCED r2: atrsA's third field is at_j16 (11-15 at_f248, ArmStmtA r2) *)
  Definition set_repA (T : atrsA) (r : Z) : atrsA :=
    ATRSA (at_j0 T) (at_j8 T) (at_j16 T) (at_f256 T) (at_repeats T) (at_step_max T) (at_terse T)
          (at_cfg T) (at_cfg_len T) (at_pay T) (at_pay_len T) (at_seed T) (at_c03 T) r (at_j544 T) (at_j552 T).

  (** Orig/: the contract's low frame cells cut around the repeat word. FORCED r2 (ArmStmtA.aflo_cells r2): 60 words, the
      word at 480, 10 words (11-15: 57 words, the word at 456, 13 words) *)
  Lemma aflo_splitA : forall m A FB T X, rw_cells psegs m A (aflo_cells FB T X) ->
    rw_cells psegs m A (firstn 60 (aflo_cells FB T X)) /\ rw_cells psegs m (A + 480) [C8 (Z_to_bv 64 (at_rep T))]
    /\ rw_cells psegs m (A + 488) (skipn 61 (aflo_cells FB T X)).
  Proof.
    intros m A FB T X H. split; [| split].
    - exact (ASpKitB.rw_cells_takeB _ _ _ 60 H).
    - pose proof (ASpKitB.rw_cells_takeB _ _ _ 1 (ASpKitB.rw_cells_skipB _ _ _ 60 H)) as H1. unfold aflo_cells in H1.
      cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1.
    - pose proof (ASpKitB.rw_cells_skipB _ _ _ 61 H) as H1. unfold aflo_cells in H1 |- *.
      cbn [firstn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1.
  Qed.

  Lemma aflo_joinA : forall m A FB T X r,
    rw_cells psegs m A (firstn 60 (aflo_cells FB T X)) -> rw_cells psegs m (A + 480) [C8 (Z_to_bv 64 r)] ->
    rw_cells psegs m (A + 488) (skipn 61 (aflo_cells FB T X)) -> rw_cells psegs m A (aflo_cells FB (set_repA T r) X).
  Proof.
    intros m A FB T X r H1 H2 H3.
    change (aflo_cells FB (set_repA T r) X)
      with (firstn 60 (aflo_cells FB T X) ++ [C8 (Z_to_bv 64 r)] ++ skipn 61 (aflo_cells FB T X)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app. split; [exact H1|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app.
    unfold aflo_cells in *. cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in *.
    split; [exact H2|]. replace (A + 480 + 8) with (A + 488) by lia. exact H3.
  Qed.

  (** Orig/: the frame predicate with the repeat word rewritten: the contract's frame re-read around the word
      (FORCED r2: at_j16 for the 11-15 at_f248) *)
  Lemma set_rep_keepsA : forall T r,
    at_cfg (set_repA T r) = at_cfg T /\ at_pay (set_repA T r) = at_pay T /\ at_pay_len (set_repA T r) = at_pay_len T
    /\ at_cfg_len (set_repA T r) = at_cfg_len T /\ at_repeats (set_repA T r) = at_repeats T
    /\ at_c03 (set_repA T r) = at_c03 T /\ at_terse (set_repA T r) = at_terse T
    /\ at_step_max (set_repA T r) = at_step_max T /\ at_seed (set_repA T r) = at_seed T
    /\ at_j16 (set_repA T r) = at_j16 T /\ at_f256 (set_repA T r) = at_f256 T /\ at_rep (set_repA T r) = r.
  Proof. intros T r. repeat split. Qed.
End KitR.
