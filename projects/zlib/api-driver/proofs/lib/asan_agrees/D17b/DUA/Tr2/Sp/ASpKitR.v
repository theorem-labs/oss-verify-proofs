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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ASpKitR () := KReplay.lz_vm "##`TI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr28ArmStmtA5atrsA!swpscrA00C9!swT3Lib4Step8rw_cellsC:!td]5DAImg5psegsC!uTk:aflo!tj%K!x115Logic3and01C!sA+5Lists7ListDef6firstnI!v9Y5Cells4cell!zg/!yW23nat!zC/!sE71I!u2<0C56Stdlib6ZArith6BinInt1Z3add!|,>Z!{`I1!th<4list02K!v;e1C!~G@7Z_to_bv!y'l6at_rep!uPB!y+<5skipnC<!t\a2Sp7ASpKitB>!|M'_takeB!x@<6of_natC!w8_:!t7%size!u8xskipBI!vxA0I4ELinuxProcessSemantics?!s<2<MemImageType7Segment00C!|;<app!v<V6Common;Startup_kit<!uG+app!z7l7A_V_OFF!}j=sub!#6BU!u7&3Dsl8DslBytes9fnv_prime!swobasi!#7Dl7at_j544!swr52I4!w#&9micromega:ZM!s1';!w<%!t7$00K!sR56VarMap1t0!sp7!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!|e=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#9|>!uq$1!vX<8B!uJ&C!y%@CZ!sT$Checker_sound!#>o72eq!#<}3!t\-boo!#>'>!sF%!#=e82eq!xp8!tt-=!tt0C!zY<4fin!#>:@1C!tQ76eq_ind!#;?:3ma!#5bl5at_j0!suq8!#>aoj16!svc7ShadowA9s!s-$_of!tpnx_112!svq20!svr8!svq36!svq!#9qm!sv$5!wVr6!wVr6!wVr7!wVq248!#>Iof25!tom:!#JT$eat!#A7l;at_step_max!s{l8at_terse!#5docfg!vipcfg_len!trppay!trppay!trp7at_seed!w_q03!};p42!#5kc!#;=&3SHB".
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
    ltac2:(KReplay.run1z (kr_t_ASpKitR ()) [] "##3Rp%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/%O1S15O1g002;Q10Q11Q!sA'pB1000g002]S16Q16g003;g004Lg005]S17g006bS18f4f3g007jS19f2f1f0O3O4g009>S1:Q17Q18f5f!s8$YS1;g00:8S1<g00;<S1=Q!s%~!s%xg00;[S1>!vc'!s$~!s$8S1?Q19f3f2f1O3S1@O3S1A!w9$<!w6+g00<US1B!w>$=2S1C!y&5=PS1DQ!s%&3!t,,E!t<-2g00>5Q!wu$>Ug00?YQ15g00@?f2O1O2!yV$AOQ1<O1O3O4S1F!tR'Q1Bf4Q!tH0DQ!t+/S1G!t/$AoS1HQ1<!v~$?O1S1IQ!uM%JO4S1K!sK$BMS1Lf5f4Q1@Q1?f0O5Q1:Q1FQ1KQ1L!t=&g00CgS1Mg00DGS1NQ1A!u>%S1OQ!t3&?!t'&P!t>$>!u8$EOS1Q!t+1O5!u?,OQ1;!to'>O1Q1PO3O4f0i202H1pB2120Q!sg-I!tm%!u~0MQ1N!sm'!uV%!th%Q1JO4f0!sT&6Q1Bf5Q1GO2!t~'IQ19f4f3f2O3O3O4e!t>%O4O4i211HpB0121i221X!s1$2i231T!s1$3i242FB!s2$4i251A!s1$5i261m!s1$6o").
Qed.

  Lemma aflo_joinA : forall m A FB T X r,
    rw_cells psegs m A (firstn 60 (aflo_cells FB T X)) -> rw_cells psegs m (A + 480) [C8 (Z_to_bv 64 r)] ->
    rw_cells psegs m (A + 488) (skipn 61 (aflo_cells FB T X)) -> rw_cells psegs m A (aflo_cells FB (set_repA T r) X).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ASpKitR ()) [] "##~}p%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q15O1O1O1pB1!t4$:g002]S1;Q1;g003;g004L!s3%5]S1<g006bS1=f5f4g009YS1>g00:8S1?g00;<S1@Q!s%~!s%xg00;[!v#%!s$,S1A!s93!s${S1Bg007jS1Cf3f2f1O3O3O4Q1<Q1=f6g00<US1Df5g00=2S1E!xj5=PS1FQ!s%&!xs&GO1S1HO1S1IO1S1J!s<%K!s,%LO2g00>5S1MQ!x%$>US1Ng00?YS1OQ19f1O2!yC$AOS1PQ1?O1!tc-7Q1Df6Q!tY0FQ1I!uK/Q!t1$AoS1RQ1?!w1$BO1S1SQ1Cf5f4f3!u^%g00FiS1Tg00GIS1UO1Q1:Q1;Q1T!tE$!s-'g00<:S1VQ1<f4f3f2g00HHS1WQ1?f1f0!tm%!sE$!t+$f2!t}$f5f4Q1Df3g00CgS1Xg00DGS1Yf2!tx$2f1O4O2S1Z!{l%Q!t0-f1!si%4f3Q1Df2Q1XQ1Yf!uY%2f0O4O2!t>+Q!tX%!x-%4!|a'[Q1ZQ1<f6!tV%!sI$3f2!sI,g00He!t='f0O5f0n20010!s#$12!s-%0i203cs2pB0120i213cs1!s3$1i221A!s1$2i231m!s1$3i244segs!s4$4S1\!ve$!v{<Q1[pB1120!s+$1!s+$2!s+$3!s+$4S1]f0Q1=f9f8Q1>!x@$BQ1Cf7f6f5O3S1^O3S1_!uY%Q!ym$Q1NQ!yc%4O2O1Q!y^+Q!y%&SQ1^O3O3S1`g009>S1a!yw&!t4$_!z-+9Q1Df8!wE%Q1_!wF%Q1`O!w>$\Q!tk':Q1Df9!sN'!tt-8f7f6O3S1bO!|,$O2S1c!tt35!tt1S1d!tw-bO3S1eQ!tp+!t9-@!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%lSO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$72S1fQ1d!#@o':Q1DQ1fQ1XQ1A!#@k$!#@&/!#H9,!#I^'!s5+!s+5!s5/!#Ho-!#J9%gO1S1h!s2%i!th1S1j!s,%k!s,%l!sE3mO2O1S1n!to4DQ1Df8g00J8S1oO2S1pQ!#Kr2!ti+!tW&q!t&1rO2S1s!#Bd$!t+3f8!st:5!sb%t!so/uO2S1v!so6g00KIS1w!sr4!s%~!s%j8O1S1xO1S1yO1S1zO1S1{!v^/!uw/|!s?9!s$eS1}!vZ$FQ!t2&2S1~!y%$20!w{H2Q!xd221O2S22!ws:fS23!t,%4!sD5M7S25!sD%6!sD5NHS27f7O1!t%9OYS28!sE:f8!#J%0!s$64f3Q1;Q1Pg00PjS29!#Mc$2!#YY$QVQ1;f1O2g00R4Q1;!s<$RRg00S6S2:!s8'Sag00T@S2;Q2;g00T`S2<g00U@!#Yl$UkS2=!s1%VN!t>$3O2S2>g00W1S2?!s9$QO2O3g00WTQ!sS$!s+'>Q!sG&LO2O3!s3'E!|A$S2@O2!#T,%X;O7g00X[Q!tg&Q2<!u0$Y=f0f!s/$og00ZIS2Ag00ZiS2B!sF$[IS2CQ!s;$[cf0f2O2Q2BO3dg00\O!u,%\n!#Ro$i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#RB$8!uE$C!u5$Df0!uh$!#3w%0!uT$Q!uD%pB1128f0f:O1i297__arith!sx$9!sg,9!sg/9!sg/g00]L!sL&:!sL&;!#7I%<f!{G+!#5S9:Q1oO2Q1rO2!#4r9:Q1u!sC0!|C8:Q21!sL1!{b'!{M4Q27f9!{%8Q28!s@:f:!{CEi2:1z!wB$:f3!uU,!vH'f0O6i2;1H!vy$;!#Yo&!#T1;g00]h!vi$!zB%!tX'0O2O!xQ%:!ts$;g00^Df7!u&&;g00_S!s50`b!s5,!#3g;!#8j$4O1S2D!#3j$E!s,%F!#3|%2!sg<!#9J$hO1S2G!#4U,!sW,g00b2f8O1!s^$J!sB,f8!s-1!tl8!s{:!sO,iO1S2H!sC7y!u-@!s%%!t+/!sTBFQ1g!sT/S2I!sW58!sl,g00cDf6!wQ-dT!s50ed!s50g4!s50h!sb1i!sb1j!sb1l!sb1m!sb-!#A?<!#A#'j!u{0!s$+!uR+Q1pQ!uc72Q!w?$!vV67!s;7K!s;6!yw$!sP4x!s;4r!vt-n!v%1od!{G/wQ!#<^+2!s%4F!s%C!uF$S2JO1S2KO1S2L!v:9!s$+2!vD01EQ16!xq/115!tlD!t`A2Q2K!tRB!tT-!t/S2Q!uXM!{v5z!sO/!ui+2I!#4/-13^!s5050!s506@!s507T!s508d!s50:8!s50;!t7-!~;7!{G+k!uM5!w}+!#4~5!#G@,!ut?y!svH!wF-!#6Z$!s$0!t,>{!t,HFQ!#7Q$!sv1g01<Y!~b8!t0/!s++!s5/6!tr4!tU6!{-V!z'%J!t+?!s$&!v25F!t--lO1S2M!sW/!ui+=i!s`7!tG%MO1S2N!s[3!t23!sH5g00@?!y}/m!s/'s!s/'v!s/'~!s/&2!u8'23!s/'5!s/'7!sr-2!{5-f8Q1PQ1;!#?F9!s$~!s$B4S2O!#lq'2P!#T232P!#@I&dO1O1S2QO2!#lt+!sb$4O2e!#@~/c!#Tx4cQ!s_%e!sT$O6!#A^&!s0'i2<2H3pB012<i2=2H!#r8$=i2>2H!#AH$>i2?1r!s1$?i2@1X!s1$@i2A1T!s1$Ai2B2FB!s2$!s+%!sk%3o").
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
