(*              published path D17b/DUAU/Tr2/Sp/A_fr_R4.v (module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fr_R4); generated from my src/AU_fr_R4.v by               (re-root from the private root only: Require lines, qualified names, file names in comments) *)
(*                        (api r2          ASAN+UBSAN, pin         , lps         ): frag R part 4 for row AU_S02_R:
   rpre_closeA, the state at the first dsl_zalloc entry (11-15 Both/DUA/Sp/A_fr_R4.v l.88-106: the statement there; its 11-15
   proof is replay text, never read: this proof is written fresh). From the repeat head's invariant (RepHeadA, sprivA,
   slots_invA) and my walk A_tr_Rpre's post (V = the fresh record, the slots with the new rep, ihdr zero, the munch over
   rpre_ws) to RentA at dsl_zalloc's first entry. r2: the AU register file lregsA, the 50-slot record (rep = run 4's ninth
   slot), the stack's shadow window bounded by HighMem's shadow, rt_cellsA from the heap invariant (RtCellsHeapA). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit RtCellsHeapA RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB ASpKitR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_R A_fr_R A_fr_R2 A_fr_R3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad VmCells VmRepA ArmSpecA DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs).
Local Notation wz z := (Z_to_bv 64 z).

Section FrR4.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis GS_SPINE : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.glob_shzS m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO).
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.

  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation RENT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fr_R2.RentA hp AI glob_shzA).

  (** V's fresh record against the fresh D-state (vm_rel, field by field; the 16 empty handles by LR_HP_NONE) *)
  Lemma vm_rel_freshA : forall F K (s : trslotsA) out sch ab ac bl t,
    ta_pay s = ac_pay F -> ta_pay_len s = zlength (k_prog K) -> ta_cfg s = ac_cfg F -> ta_cfg_len s = zlength (k_cfg K) ->
    ta_repeats s = k_repeats K -> ta_terse s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.zb (k_terse K) ->
    ta_step_max s = k_step_max K -> ta_rng s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslRun.seed_of (nth 1 (k_cfg K) 0) ->
    ta_fnvb s = A_FNV_BASIS ->
    vm_rel hp (ac_pay F) (ac_cfg F)
      (fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K) out sch ab ac bl t)
      (fresh_vmcA s ab).
  Proof.
    intros F K s out sch ab ac bl t E1 E2 E3 E4 E5 E6 E7 E8 E9.
    unfold vm_rel, fresh_vmcA, fresh_dstate. cbn.
    rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9.
    repeat split; try reflexivity; try (apply LR_HP_NONE; reflexivity); try lia.
  Qed.

  (** zero shadow kept when every covered granule's shadow byte is outside W *)
  Lemma shz0_keep_outA : forall W (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) P len,
    shz0 psegs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W (shadow_of a')) -> shz0 psegs m' P len.
  Proof.
    intros W m m' P len H MU P0 L0 K. unfold shz0, u8ro in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact H| exact MU|]. intros i Hi.
    rewrite repeat_length in Hi. pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : Z.of_nat i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + Z.of_nat i = shadow_of (Z.max P (8 * (P / 8 + Z.of_nat i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + Z.of_nat i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. exact (K _ R).
  Qed.

  (** the state at the first dsl_zalloc entry, from the repeat head's invariant and A_tr_Rpre's post (11-15 A_fr_R4.v
      l.88-106, r2 form) *)
  Lemma rpre_closeA : forall F K SPE RNG (d : DS) st m m' s sv rep
      (y5 y6 y7 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> RepHeadA AI glob_shzA F RNG d st m -> sprivA F SPE s sv m -> slots_invA F K s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d = k_prog K -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d = k_cfg K ->
    vm_wf (fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena_calls d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d)) ->
    0 <= rep < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    VAT psegs m' (V_A F) (fresh_vmcA s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) ->
    rw_cells psegs m' (ac_s1 F + 240) (wcells (slotsA_run3 s)) ->
    rw_cells psegs m' (ac_s1 F + 368) (firstn 8 (wcells (slotsA_run4 s))) -> rw_cells psegs m' (ac_s1 F + 432) [C8 (wz rep)] ->
    rw_cells psegs m' (ac_s1 F + 440) (skipn 9 (wcells (slotsA_run4 s))) ->
    rw_cells psegs m' AddrAU.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    munch (rpre_ws (V_A F) (ac_s1 F) (ac_sp F)) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    stk_shz0 psegs m' (ac_sp F) 4096 ->
    exists armed, RENT F K SPE (set_repA s rep) sv m RNG A_TR_RZ1 8192 0 [] 0 0 0 0 armed
      (fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena_calls d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d)) st RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (lregsA F SPE (wz A_TR_RZ1) y5 y6 y7 (wz (V_A F)) (wz 8192) y12 y13 y14 y15 y16 y17
                    x18 x19 x20 x22 x25 y28 y29 y30 y31)
          FR (wz A_TR_ZALLOC) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m m' s sv rep y5 y6 y7 y12 y13 y14 y15 y16 y17 x18 x19 x20 x22 x25 y28 y29 y30 y31 FR fc
      SP FP RH SPR SLI DP DCF VMWF RR FRM VZ SL3 SL4a SLR SL4b IHZ MU WM MI' SZS'.
    pose proof RH as ((vjunk & VJ & VJS) & SZV & S0 & HP & BASE & VHU).
    destruct S0 as ((armed & ARB & ARMC) & FAR & IH & SCI & SCO & SCD & SCW).
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    assert (SPB : ac_sp F + 640 <= SPE <= ac_sp F + 656) by (rewrite ESP; destruct TS as [TS|TS]; rewrite TS; lia). clear TS.
    unfold ARM_STACK_A in ALS.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : V_A F = ac_fr F + 480) by (unfold V_A, A_V_OFF; reflexivity).
    assert (FB : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    assert (HMS : HIGHMEM_LO + 4096 <= ac_lo F) by (unfold HIGHMEM_LO; lia).
    (* the written windows: the rep slot, V, ihdr, the stack window below sp, its shadow [shadow_of (sp - 4096), shadow_of sp) *)
    assert (SWE : shadow_of (ac_sp F - 4096) + Z.of_nat (nshz (ac_sp F - 4096) 4096) = shadow_of (ac_sp F)).
    { rewrite (nshz_val (ac_sp F - 4096) 4096 ltac:(lia) ltac:(lia)), !shadow_of_div. clear - A32 HMS ALS. unfold HIGHMEM_LO in HMS. Z.div_mod_to_equations. lia. }
    assert (SWL : shadow_of (ac_sp F - 4096) = shadow_of (ac_sp F) - 512).
    { rewrite !shadow_of_div. clear - A32 HMS ALS. unfold HIGHMEM_LO in HMS. Z.div_mod_to_equations. lia. }
    (* a data address apart from the five windows *)
    assert (OUTD : forall x, (x < SHB \/ HIGHMEM_LO <= x) -> ~ (ac_s1 F + 432 <= x < ac_s1 F + 440) ->
                     ~ (V_A F <= x < V_A F + 648) -> ~ (AddrAU.d_ihdr <= x < AddrAU.d_ihdr + 48) ->
                     ~ (ac_sp F - 4096 <= x < ac_sp F) -> outside (rpre_ws (V_A F) (ac_s1 F) (ac_sp F)) x).
    { intros x H1 H2 H3 H4 H5. unfold rpre_ws. cbn [outside]. rewrite SWE, SWL.
      assert (SB : SHB + 2 ^ 44 = HIGHMEM_LO) by (unfold SHB, HIGHMEM_LO; reflexivity).
      assert (SS : SHB <= shadow_of (ac_sp F) - 512 /\ shadow_of (ac_sp F) <= HIGHMEM_LO).
      { rewrite shadow_of_div. clear - HMS ALS AAB AB47 SB. Z.div_mod_to_equations. unfold HIGHMEM_LO in *. lia. }
      repeat split; try exact I; lia. }
    (* the shadow byte of an address not in the stack window *)
    assert (OUTSH : forall a', 0 <= a' < 2 ^ 47 -> (ac_sp F <= a' \/ a' < ac_sp F - 4096) ->
                      outside (rpre_ws (V_A F) (ac_s1 F) (ac_sp F)) (shadow_of a')).
    { intros a' H1 H2. unfold rpre_ws. cbn [outside]. rewrite SWE, SWL.
      unfold amem_rng, A_V_SIZE in RV.
      assert (SA : SHB <= shadow_of a' < HIGHMEM_LO) by (rewrite shadow_of_div; unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; lia).
      assert (SO : shadow_of (ac_sp F) <= shadow_of a' \/ shadow_of a' < shadow_of (ac_sp F) - 512).
      { rewrite !shadow_of_div. clear - H1 H2 A32 HMS ALS. unfold HIGHMEM_LO in HMS. Z.div_mod_to_equations. lia. }
      unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    (* every address outside the windows keeps its byte and its writability *)
    assert (KO : forall x, 0 <= x < 2^64 -> outside (rpre_ws (V_A F) (ac_s1 F) (ac_sp F)) x -> rd_keep m m' x).
    { intros x Hx O. apply A_zallocA.rd_keep_eq; [apply MU; rewrite Mem.wa_unsigned by lia; exact O| apply WM]. }
    clear RV.   (*      the disjunctions lia does not need go as soon as possible *)
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    set (LB := map to_ablock (ac_lb F) ++ ac_fk F) in *.
    (* the buffer block (a heap block of the list) *)
    assert (INBb : In (to_ablock (ac_buf F)) LB) by (subst LB; apply in_or_app; left; apply in_map; exact INB).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INBb) as (BB0 & BB2 & BB1).
    destruct (ac_buf F) as [[qb Ab] nb] eqn:EB.
    cbn [to_ablock fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BB0, BB1, BB2.
    unfold ab3_addr, ab3_size in IB1, IB2, IB3. cbn [fst snd] in IB1, IB2, IB3.
    assert (NEb : to_ablock (qb, Ab, nb) <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake A_TR_FKC) (ac_fr F)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) by discriminate.
    assert (FK5' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake A_TR_FKC) (ac_fr F)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) LB)
      by (subst LB; apply in_or_app; right; exact FK5).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  INBb FK5' NEb) as DBF.
    cbn in DBF. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in DBF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BB0.
    (* the buffer block lies in LowMem below KLS or in HighMem (AI_block's ablock_range) *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ qb Ab nb HP INBb)
      as (_ & (ABK & _ & _ & _) & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    (* the heap list at m': the five windows are client ranges *)
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m st) LB m').
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG (psa_m st) _ m m' _ HP MU WM _).
      unfold rpre_ws. rewrite SWE, SWL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]]].
      all: cbn [fst snd].
      - left. left. lia.
      - left. right. right. exists A_TR_FKC, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC).
        split; [exact FK5'|]. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048. lia.
      - left. right. left. destruct ACI_DSLC as (iv & IN & I1 & I2). exists iv. split; [exact IN|].
        unfold A_DSLC_LO, A_DSLC_HI in *. lia.
      - left. left. lia.
      - right. right. left. rewrite shadow_of_div. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB.
        clear - A32 HMS ALS ALO AAB AB47 AL. unfold HIGHMEM_LO in HMS. Z.div_mod_to_equations. lia. }
    (* the runtime cells, from the heap invariant at m' *)
    assert (RT' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m')
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP' RTC).
    (* data cells and shadow bytes apart from the windows *)
    assert (DK : forall A cs, rw_cells psegs m A cs ->
                   (forall x, A <= x < A + Z.of_nat (cells_size cs) ->
                      (x < SHB \/ HIGHMEM_LO <= x) /\ ~ (ac_s1 F + 432 <= x < ac_s1 F + 440) /\ ~ (V_A F <= x < V_A F + 648)
                      /\ ~ (AddrAU.d_ihdr <= x < AddrAU.d_ihdr + 48) /\ ~ (ac_sp F - 4096 <= x < ac_sp F)) ->
                   rw_cells psegs m' A cs).
    { intros A cs H KK. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact H| exact MU|].
      intros x Hx. destruct (KK x Hx) as (K1 & K2 & K3 & K4 & K5). exact (OUTD x K1 K2 K3 K4 K5). }
    assert (SK : forall P len, shz0 psegs m P len -> 0 <= P -> 0 < len -> P + len <= 2^47 ->
                   (ac_sp F <= P \/ P + len <= ac_sp F - 4096) -> shz0 psegs m' P len).
    { intros P len H P0 L0 PH HR. eapply shz0_keep_outA; [exact H| exact MU| exact P0| exact L0|].
      intros a' Ha'. apply OUTSH; lia. }
    assert (HMV : HIGHMEM_LO <= ac_sp F - 4096) by lia.
    assert (SBH : SHB < HIGHMEM_LO) by (unfold SHB, HIGHMEM_LO; lia).
    (* BaseA at m' over the old D-state, then over the fresh one *)
    assert (BASEm : BaseA glob_shzA F d st m').
    { eapply (BaseA_rdkeepA AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                F d st st m m' BASE).
      - clear FKF ABK DBF. intros iv x IN Hx NS NI. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in H1.
        apply KO; [lia|]. apply OUTD; unfold SHB, HIGHMEM_LO in *; lia.
      - clear FKF. intros x Hx. rewrite EB in Hx. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
        apply KO; [lia|]. apply OUTD; unfold SHB, HIGHMEM_LO in *; lia.
      - clear FKF ABK DBF. intros x Hx. apply KO; [lia|]. apply OUTD; lia.
      - clear FKF ABK DBF. intros a (iv & Hiv & Hr). pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in H1.
        split; [| apply WM]. apply MU. rewrite Mem.wa_unsigned by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
        apply OUTSH; lia.
      - exact MI'.
      - eapply stk_wmono_hi; [exact STK| exact WM| lia].
      - exact RT'.
      - clear FKF ABK DBF. intros i Hi. pose proof Hi as Hi0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI in Hi0.
        rewrite MU; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP i Hi)|].
        rewrite Mem.wa_unsigned by lia. apply OUTD; unfold SHB, HIGHMEM_LO in *; lia.
      - clear ABK DBF.
        assert (SS : HIGHMEM_LO / 8 + SHB <= shadow_of (ac_sp F) - 512)
          by (rewrite shadow_of_div; clear - HMS ALS; unfold HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        #[local] Ltac pdj E1 E2 := unfold rpre_ws, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard in *;
          rewrite ?E1, ?E2; cbn [disjoint_from]; repeat split; try exact I; unfold SHB, HIGHMEM_LO in *; lia.
        eapply penvA_m_munchA; [exact PENV| exact MU| exact WM| | | | | |].
        + (* ashsafe: 14 image cells, one sentence each (   ) *)
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe.
          split; [pdj SWE SWL|]. split; [pdj SWE SWL|]. split; [pdj SWE SWL|]. split; [pdj SWE SWL|].
          split; [pdj SWE SWL|]. split; [pdj SWE SWL|]. split; [pdj SWE SWL|]. split; [pdj SWE SWL|].
          split; [pdj SWE SWL|]. split; [pdj SWE SWL|]. split; [pdj SWE SWL|]. split; [pdj SWE SWL|].
          split; [pdj SWE SWL|]. pdj SWE SWL.
        + pdj SWE SWL.
        + pdj SWE SWL.
        + pdj SWE SWL.
        + pdj SWE SWL.
        + pdj SWE SWL.
      - clear FKF ABK DBF. unfold stk_shz0, ARM_STACK_A in *.
        replace 131072 with (131072 - 4096 + 4096) by lia.
        replace (ac_sp F - (131072 - 4096 + 4096)) with (ac_sp F - 131072) by lia.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app; [lia| lia| lia| clear - A32; Z.div_mod_to_equations; lia
          | clear - A32; Z.div_mod_to_equations; lia| lia| |].
        + apply SK; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia| lia| lia| lia| lia].
        + replace (ac_sp F - 131072 + (131072 - 4096)) with (ac_sp F - 4096) by lia. exact SZS'.
      - unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM].
      - reflexivity. }
    clear ABK DBF.
    (* the fresh D-state reads the same prog / cfg /     fields *)
    set (dF := fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena_calls d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d)) in *.
    assert (EP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog dF = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d)
      by (subst dF; cbn; symmetry; exact DP).
    assert (EC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg dF = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d)
      by (subst dF; cbn; symmetry; exact DCF).
    assert (ES : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 dF = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d)
      by (subst dF; reflexivity).
    assert (EA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n dF = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
      by (subst dF; reflexivity).
    assert (BASE' : BaseA glob_shzA F dF st m')
      by (unfold BaseA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells in *; rewrite EP, EC, ES, EA; exact BASEm).
    (* shadow cells of target_run's fake frame *)
    assert (SKc : forall A cs, rw_cells psegs m A cs -> shadow_of (ac_fr F) <= A ->
                    A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 256 -> rw_cells psegs m' A cs).
    { intros A cs H HA1 HA2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact H| exact MU|].
      intros x Hx.
      replace x with (shadow_of (ac_fr F + 8 * (x - shadow_of (ac_fr F))))
        by (rewrite !shadow_of_div in *; clear - FR32 Hx HA1 HA2; Z.div_mod_to_equations; lia).
      apply OUTSH; [| right]; rewrite !shadow_of_div in *; clear - FR32 FB HMS ALS AAB AB47 Hx HA1 HA2; unfold HIGHMEM_LO in *;
        Z.div_mod_to_equations; lia. }
    exists armed. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fr_R2.RentA.
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl|].
    split; [exact FP|].
    split; [subst dF; reflexivity|].
    exists (fresh_vmcA s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)), y5, y6, y7, y12, y13, y14, y15, y16, y17,
      x18, x19, x20, x22, x25, y28, y29, y30, y31, FR, fc, m'.
    split; [reflexivity|].
    split; [exact FRM|].
    split.
    { (* RstabA over the empty arena *)
      unfold RstabA.
      split; [subst dF; cbn; reflexivity|].
      split; [constructor|].
      split; [exact ARB|].
      split; [eapply DK; [exact ARMC| intros x Hx; cbn in Hx; unfold SHB, HIGHMEM_LO in *; repeat split; lia]|].
      split; [eapply DK; [exact FAR| intros x Hx; cbn in Hx; unfold SHB, HIGHMEM_LO in *; repeat split; lia]|].
      split; [exact IHZ|].
      split; [apply SK; [exact SZV| lia| unfold A_V_SIZE; lia| unfold A_V_SIZE; lia| unfold A_V_SIZE; lia]|].
      split; [exact BASE'|].
      split; [destruct VHU as (VHW & VHR); split; [unfold shw in *; eapply wr_at_transport; [exact VHW| exact WM]| exact VHR]|].
      (* sprivA for the slots with the new rep *)
      destruct SPR as (SL & (j1 & P2) & P3 & PS & P5 & FK & Z1 & Z2 & SWr).
      destruct SL as (R1 & R2 & R3 & R4).
      destruct PS as ((c1 & C1) & (c2 & C2) & (c3 & C3) & (c4 & C4) & (lbj & LBc) & BND & SZ1 & SW1 & SZ2 & SW2 & SZ3 & SW3
                      & SZ4 & SW4).
      destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j3 & K4) & K5 & K6 & K7).
      unfold sprivA, slots_cellsA, pscratchA, fkprivA.
      pose proof (slotsA_runs_size s) as (SR1 & SR2 & SR3 & SR4).
      unfold A_TR_LINE, A_TR_SLOT_FR2, A_TR_SAVES, A_TR_LOCALS, A_SCR1, A_SCR2, A_SCR3, A_SCR4,
        A_SLOT_RUN1, A_SLOT_RUN2, A_SLOT_RUN3, A_SLOT_RUN4 in *.
      #[local] Ltac dks := intros x Hx; cbn [cells_size csize Nat.add fkhdr_cells] in Hx; unfold SHB, HIGHMEM_LO, V_A, A_V_OFF in *;
        repeat split; lia.
      split.
      { split; [eapply DK; [exact R1| rewrite SR1; dks]|].
        split; [eapply DK; [exact R2| rewrite SR2; dks]|].
        split; [exact SL3|].
        eapply slots_joinA; [exact SL4a| replace (ac_s1 F + 368 + 64) with (ac_s1 F + 432) by lia; exact SLR
                            | replace (ac_s1 F + 368 + 72) with (ac_s1 F + 440) by lia; exact SL4b]. }
      split; [exists j1; eapply DK; [exact P2| dks]|].
      split; [eapply DK; [exact P3| dks]|].
      split.
      { split; [exists c1; eapply DK; [exact C1| dks]|].
        split; [exists c2; eapply DK; [exact C2| dks]|].
        split; [exists c3; eapply DK; [exact C3| dks]|].
        split; [exists c4; eapply DK; [exact C4| dks]|].
        split; [exists lbj; eapply DK; [exact LBc| dks]|].
        split; [apply SKc; [exact BND| lia| change (cells_size fkband_cells) with 56%nat; lia]|].
        split; [apply SK; [exact SZ1| lia| lia| lia| left; lia]|].
        split; [unfold shw in *; eapply wr_at_transport; [exact SW1| exact WM]|].
        split; [apply SK; [exact SZ2| lia| lia| lia| left; lia]|].
        split; [unfold shw in *; eapply wr_at_transport; [exact SW2| exact WM]|].
        split; [apply SK; [exact SZ3| lia| lia| lia| left; lia]|].
        split; [unfold shw in *; eapply wr_at_transport; [exact SW3| exact WM]|].
        split; [apply SK; [exact SZ4| lia| lia| lia| left; lia]|].
        unfold shw in *; eapply wr_at_transport; [exact SW4| exact WM]. }
      split; [eapply DK; [exact P5| intros x Hx; unfold sv_cells in Hx; cbn [cells_size csize Nat.add map] in Hx;
                          unfold SHB, HIGHMEM_LO in *; repeat split; lia]|].
      split.
      { split; [eapply DK; [exact K1| dks]|].
        split; [exists j2; eapply DK; [exact K2| dks]|].
        split; [exists ln; eapply DK; [exact K3| dks]|].
        split; [exists j3; eapply DK; [exact K4| dks]|].
        split; [eapply DK; [exact K5| dks]|].
        split; [apply SKc; [exact K6| lia| cbn; lia]| apply SKc; [exact K7| lia| cbn; lia]]. }
      split; [apply SK; [exact Z1| lia| lia| lia| left; lia]|].
      split; [eapply stk_wmono_hi; [exact Z2| exact WM| lia]|].
      unfold shw in *. eapply wr_at_transport; [exact SWr| exact WM]. }
    clear FKF.
    split; [intros b []|].
    split; [exact VZ|].
    (* V's record: well formed, related to the fresh D-state *)
    pose proof SLI as (SCX & EPLEN & ECL & EREP & ERL & ETER & ESM & ERNG).
    pose proof SCX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EVPC & ECFG & EPAY & EIH
                       & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EFNVB).
    pose proof (vw_prog_len _ VMWF) as WPL. pose proof (vw_cfg_len _ VMWF) as WCL. pose proof (vw_repeats _ VMWF) as WRP.
    pose proof (vw_step_max _ VMWF) as WSM. pose proof (vw_rng _ VMWF) as WRN. pose proof (vw_alloc_n _ VMWF) as WAN.
    subst dF. cbn [fresh_dstate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_repeats OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_step_max
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_rng OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n] in WPL, WCL, WRP, WSM, WRN, WAN.
    split.
    { apply fresh_vmcA_wf.
      all: rewrite ?EPAY, ?EPLEN, ?ECFG, ?ECL, ?EREP, ?ETER, ?ESM, ?ERNG, ?EFNVB.
      all: unfold zlength, A_FNV_BASIS in *; try lia.
      all: try (destruct (k_terse K); cbn; lia). }
    split; [apply vm_rel_freshA; assumption|].
    split; [exact VMWF|].
    split; [eapply DK; [exact SCI| intros x Hx; cbn in Hx; unfold SHB, HIGHMEM_LO in *; repeat split; lia]|].
    split; [eapply DK; [exact SCO| intros x Hx; cbn in Hx; unfold SHB, HIGHMEM_LO in *; repeat split; lia]|].
    split; [eapply DK; [exact SCD| intros x Hx; cbn in Hx; unfold SHB, HIGHMEM_LO in *; repeat split; lia]|].
    split; [eapply DK; [exact SCW| intros x Hx; cbn in Hx; unfold SHB, HIGHMEM_LO in *; repeat split; lia]|].
    split; [rewrite app_nil_r; exact HP'|].
    (* presFA from m: no client address of F is written *)
    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia.
    unfold aclientA, winFA, alib_w in HC.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply OUTD; unfold SHB, HIGHMEM_LO, V_A, A_V_OFF in *; lia.
    - assert (INb : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. cbn [to_ablock] in INb. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q A0 n0 HP INb)
        as (_ & (ABK0 & _ & _ & _) & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK0.
      assert (NE0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap q) A0 n0
                    <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake A_TR_FKC) (ac_fr F)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb FK5' NE0) as D0.
      cbn in D0. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in D0.
      apply OUTD; unfold SHB, HIGHMEM_LO, V_A, A_V_OFF in *; lia.
    - pose proof (FKA _ Hb) as FKb.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKb.
      apply OUTD; unfold SHB, HIGHMEM_LO, V_A, A_V_OFF in *; lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in H1.
      unfold A_DSLC_LO, A_DSLC_HI in NA.
      apply OUTD; unfold SHB, HIGHMEM_LO, V_A, A_V_OFF in *; lia.
    - destruct Ha' as [X|(b & Hb & Hr)].
      + apply OUTSH; lia.
      + pose proof (FKA _ Hb) as FKb.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKb.
        apply OUTSH; unfold HIGHMEM_LO in *; lia.
  Qed.
End FrR4.
