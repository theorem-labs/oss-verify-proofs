(*                        (                ,                   (a) of       ): D17b/DUA/Tr2/Sp/A_serKeepA.v, NEW for r2.
   ArmFrameA.minv_keepA with dsl.c's serialization window ser_win [AddrA.d_ser_win, + AddrA.dz_ser_win) left free: the
   K_DEF / K_INF bodies write their GetDictionary output there, inside the DSLC band, which keepA keeps whole. The proof
   is minv_keepA's (ArmFrameA, placed), checked component by component: no conjunct of MemInvAo reads ser_win's bytes
   (the scratch pointers d_sc_in .. d_sc_win, the     / trampoline cells, ERRNO, the stdout FILE and buffer, the auxv
   cell lie above or outside it; the blocks, V's frame and every shadow lie above the image), except the library's
   representation, whose frame law is LR_FRAMEsw (LR_FRAMEc with ser_win allowed to change, ruling (b)).
   Two lemmas (                    ): minv_keep_swA (Section SerKeepA) and penvA_m_keep_swA (Section SerPenvA).
   FINDING behind the second: the post's penvA_m step (PenvKeepA.penvA_m_imgA / penvA_m_keepA) asks every CLIENT IMAGE
   RANGE kept, and ser_win lies in one (ACI_DSLC); penvA_m itself reads, of the image, only the stack guard and the spine's
   strings in the R segment, both outside ser_win, so penvA_m_keep_swA is penvA_m_keepA with that range left free. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA RtCellsHeapA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA EntryKitA ArmFrameA A_hsiteA PenvKeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F'
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)).

(** dsl.c's serialization window *)
Definition in_ser_winA (x : Z) : Prop := AddrA.d_ser_win <= x < AddrA.d_ser_win + AddrA.dz_ser_win.

Section SerKeepA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs).
  (** the library's frame law with ser_win free (ruling (b)): LR_FRAMEc, its DSLC band minus ser_win *)
  Hypothesis LR_FRAMEsw : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI /\ ~ in_ser_winA a)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  (** ArmFrameA's other laws, word for word *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  #[local] Ltac aci_cellsE ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
    pose proof ACI as (iv & IN & L & H);
    let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN); cbn in Hx;
    unfold in_ser_winA, A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST in *; lia.

  (** MemInvAo moved to a context with another fake-frame list, across a step that keeps [keepA] outside ser_win *)
  Lemma minv_keep_swA : forall F F2 RNG (d : DS) s m c LA LBL errv (m1 : mem),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.fk_onlyA F F2 -> actx_siteA F ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    (forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA F LA LBL x -> ~ in_ser_winA x ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.rawkeepA m m1 x) ->
    mem_inv psegs m1 -> stk psegs m1 (ac_lo F) (ac_sp F) ->
    stk_shz0 psegs m1 (ac_sp F) ARM_STACK_A -> stk_shw psegs m1 (ac_sp F) ARM_STACK_A ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F2 LA LBL) m1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m1 ->
    MemInvAo librep hp AI glob_shzA F2 RNG d s m1 c LA LBL errv.
  Proof.
    intros F F2 RNG d s m c LA LBL errv m1 FO AOK MO KR MI1 ST1 SZ1 SW1 HA1 PEN1.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    destruct VFK as (cf & INF & VSZ).
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (INFL : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INFL) as (VB0 & _ & VBB).
    cbn in VB0, VBB. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in VB0.
    pose proof (vhullA_in_frame (ac_fr F) 2048 FR32 ltac:(lia) ltac:(lia)) as (HL1 & HL64 & HH64 & HLH & HH1).
    (* ---- the keeps, per kind of address (ser_win apart: every one below lies outside it) ---- *)
    assert (KE : forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
                 ~ in_ser_winA x -> rd_keep m m1 x).
    { intros x Hx K NW. destruct (KR x Hx K NW) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; [exact E| exact W]. }
    assert (KS : forall x, ac_sp F <= x < 2^47 -> rd_keep m m1 x).
    { intros x Hx. apply KE; [lia| right; left; lia| unfold in_ser_winA; lia]. }
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ in_ser_winA x -> rd_keep m m1 x).
    { intros iv x IN Hx NW.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply KE; [lia| | exact NW]. left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI. lia. }
    assert (BBd : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b ->
                  AddrA.img_hi <= x < 2^64).
    { intros [[p A] k] x Hb Hx.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb))
        as (B0 & _ & BB).
      cbn in B0, BB. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m1 x).
    { intros b x Hb Hx. pose proof (BBd b x Hb Hx) as BX.
      apply KE; [lia| | unfold in_ser_winA; lia]. right; right; left. exists b. split; [exact Hb| exact Hx]. }
    assert (KV : forall x, ac_fr F <= x < ac_fr F + 2048 -> rd_keep m m1 x).
    { intros x Hx. apply KE; [lia| right; right; right; left; exact Hx| unfold in_ser_winA; lia]. }
    assert (KVS : forall a', ac_fr F <= a' < ac_fr F + 2048 -> rd_keep m m1 (shadow_of a')).
    { intros a' Ha'. apply KE.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right; right. exists a'. split; [right; exact Ha'| reflexivity].
      - unfold in_ser_winA, shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
    (* ---- the conjuncts that do not name the context ---- *)
    assert (V1 : VAT psegs m1 (V_A F) c).
    { unfold VAT in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact V|].
      intros x Hx. rewrite vcells_size in Hx. unfold VSIZE, V_A, A_V_OFF in *. apply KV. lia. }
    assert (SZV1 : shz0 psegs m1 (V_A F) A_V_SIZE).
    { unfold shz0, u8ro, V_A, A_V_OFF, A_V_SIZE in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact SZV|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (ac_fr F + 480) 648)) by lia. rewrite nshz_val in Hi' by lia.
      assert (EA : shadow_of (ac_fr F + 480) + Z.of_nat i = shadow_of (ac_fr F + 480 + 8 * Z.of_nat i)).
      { unfold shadow_of. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.shr3_add by (Z.div_mod_to_equations; lia). ring. }
      rewrite EA. refine (proj1 (KVS (ac_fr F + 480 + 8 * Z.of_nat i) _)). Z.div_mod_to_equations. lia. }
    assert (VH1 : vhull_okA RNG m1 (V_A F)).
    { unfold V_A in *. destruct VH as (VHW & VHR). split; [| exact VHR].
      unfold shw in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.wr_at_keepA; [exact VHW|]. intros x Hx.
      destruct (vhull_shadow_byte (vhullA_lo (ac_fr F + A_V_OFF)) (vhullA_hi (ac_fr F + A_V_OFF)) x ltac:(lia) HL64 HH64 HLH Hx)
        as (RA & EX).
      rewrite <- EX. apply KVS. lia. }
    assert (GS1 : glob_shzA m1).
    { apply (GS_ACI m m1 GS). intros a Ha. pose proof Ha as (iv & IN & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply KR.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right; right. exists a.
        split; [left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI; lia| reflexivity].
      - unfold in_ser_winA, shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
    assert (LR1 : librep m1 d (pws c) LA LBL).
    { apply (LR_FRAMEsw m m1 d (pws c) LA LBL LR); [| eapply arena_chain_blocks_ofA; exact CH].
      intros a Ha HA.
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[(Hd & NW)|(a' & Ha' & ->)]]].
      - assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
        pose proof (BBd b a Hb' Hr) as BX.
        apply KR; [exact Ha| | unfold in_ser_winA; lia]. right; right; left. exists b. split; [exact Hb'| exact Hr].
      - assert (Hb' : In b (ac_lb F ++ LA ++ LBL))
          by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb).
        pose proof (BBd b a Hb' Hr) as BX.
        apply KR; [exact Ha| | unfold in_ser_winA; lia]. right; right; left. exists b. split; [exact Hb'| exact Hr].
      - apply KR; [exact Ha| | exact NW]. left. pose proof ACI_DSLC as (iv & IN & IL & IH).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *. lia.
      - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr.
          - apply in_or_app; right; apply in_or_app; right; exact Hb.
          - apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA; exact Hb. }
        destruct HB as ([[p A] k] & Hb & Hr). unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
        assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
        assert (IN2 : In (to_ablock (p, A, k)) (LBa F2 LA LBL)).
        { unfold LBa. destruct FO as (_ & _ & _ & E4 & _). rewrite E4. apply in_or_app. left. apply in_map. exact Hb. }
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP IN HA1
                    IN2 Hr) as [E W].
        split; [exact E| intros _; exact W]. }
    assert (TB : forall A0 bs, bytes_at psegs m A0 bs -> ab3_addr (ac_buf F) <= A0 ->
                 A0 + Z.of_nat (length bs) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at psegs m1 A0 bs).
    { intros A0 bs H B1 B2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact H|].
      intros i Hi. apply (proj1 (KB (ac_buf F) (A0 + Z.of_nat i) (in_or_app _ _ _ (or_introl INB)) ltac:(lia))). }
    (* ---- the target context ---- *)
    destruct FO as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9).
    assert (EV : V_A F2 = V_A F) by (unfold V_A; rewrite E2; reflexivity).
    assert (HA2 : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F2) m1)
      by (unfold LBa in HA1; rewrite E4 in HA1; exact HA1).
    unfold MemInvAo. rewrite EV, E1, E3, E4, E5, E6, E7, E8, E9.
    split; [exact V1|]. split; [exact REL|]. split; [exact WF|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.arena_chain_keepA; [| exact CH]. intros bq A0 cs Hb B1 B2 RC.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx.
      apply (KB bq x); [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]. }
    split.
    { pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                         & S1 & S2 & S3 & S4 & J1 & J2 & J3).
      assert (INS : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                    In b (ac_lb F ++ LA ++ LBL)).
      { intros bq Hb. apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right; exact Hb. }
      (* the scratch pointers lie in the DSLC band above ser_win *)
      assert (KG : forall A0 cs, rw_cells psegs m A0 cs -> AddrA.d_ser_win + AddrA.dz_ser_win <= A0 ->
                   A0 + Z.of_nat (cells_size cs) <= A_DSLC_HI -> rw_cells psegs m1 A0 cs).
      { intros A0 cs RC L H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
        pose proof ACI_DSLC as (iv & IN & IL & IH). intros x Hx. apply (KI iv x IN); unfold in_ser_winA, A_DSLC_LO, A_DSLC_HI in *; lia. }
      unfold A_DSLC_LO, A_DSLC_HI in KG.
      assert (Q1 : Z.of_nat 8192 = 8192) by (vm_compute; reflexivity).
      assert (Q2 : Z.of_nat 16384 = 16384) by (vm_compute; reflexivity).
      assert (Q3 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity).
      unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      split; [apply KG; [exact S1| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S2| cbn; lia| cbn; lia]|].
      split; [apply KG; [exact S3| cbn; lia| cbn; lia]|]. split; [apply KG; [exact S4| cbn; lia| cbn; lia]|].
      split.
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.cb_keepA m m1); [exact J1|]. intros x Hx. rewrite Q1 in Hx.
        apply (KB (p1, A1, 8208) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
      split.
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.cb_keepA m m1); [exact J2|]. intros x Hx. rewrite Q2 in Hx.
        apply (KB (p2, A2, 16400) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.cb_keepA m m1); [exact J3|]. intros x Hx. rewrite Q3 in Hx.
        apply (KB (p3, A3, 32784) x); [apply INS; cbn; tauto| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. } }
    split; [exact HA2|].
    split; [exact LR1|].
    split.
    { destruct AEF as (A1 & A2 & A3 & rest & LRr & A4).
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A1| aci_cellsE ACI_DSLC KI]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A2| aci_cellsE ACI_DSLC KI]|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A3| aci_cellsE ACI_DSLC KI]|].
      exists rest. split; [exact LRr|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact A4|].
      (* aci_cellsE ACI_DSLC KI, its steps one per sentence (    ) *)
      pose proof ACI_DSLC as (ivD & IND & LD & HD). intros xD HxD. apply (KI ivD xD IND).
      (* the size by vm_compute (csize (CB n _) = n), not cbn over the unary 4096 *)
      all: first [ match type of HxD with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n in HxD end
                 | cbn in HxD ].
      all: unfold in_ser_winA, A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST in *.
      all: lia. }
    split.
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2' & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes.
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F1|]|].
      { pose proof ACI_FILE as (iv & IN & L & H). intros x Hx. apply (KI iv x IN); cbn in Hx; unfold in_ser_winA; lia. }
      split; [exact F2'|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F3|]|].
      { pose proof ACI_BUF as (iv & IN & L & H). intros x Hx. apply (KI iv x IN); cbn in Hx; unfold in_ser_winA; lia. }
      split; [exact F4|]. split; [exact F5| exact F6]. }
    split. { apply (TB _ _ PAY); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact ERR|]. aci_cellsE ACI_ERRNO KI. }
    split.
    { destruct SPC as [P1 P2]. split.
      - (apply ACI_GOTSTD; lazymatch goal with |- forall _, _ -> ?mm _ = None => match goal with Hh : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ mm |- _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro _ _ _ _ _ _ Hh) end end).
      - (apply ACI_STDC; lazymatch goal with |- forall _, _ -> ?mm _ = None => match goal with Hh : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ mm |- _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro _ _ _ _ _ _ Hh) end end). }
    split; [exact MI1|]. split; [exact ST1|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
        pose proof ACI_AUXV as (iv & IN & L & H). intros x Hx. apply (KI iv x IN); cbn in Hx; unfold in_ser_winA, RAUXV_CELL in *; lia.
      - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HA1 RT)|].
    split; [exact SZ1|]. split; [exact SW1|]. split; [exact SZV1|]. split; [exact GS1|]. split; [exact VH1|].
    split; [exact PEN1| exact (proj2 PEN)].
  Qed.
End SerKeepA.

Section SerPenvA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  (** PenvKeepA's client image ranges, word for word *)
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdout__buf + 0x428) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.

  (** PenvKeepA.penvA_m_keepA with ser_win free: penvA_m reads, of the client image, the stack guard and the spine's
      strings in the R segment (both outside ser_win); every other read is a shadow byte. Its proof, word for word but for
      the two reads' ser_win side conditions *)
  Lemma penvA_m_keep_swA : forall m m' L RNG st LB0 L' RNG' st' LB',
    (forall a, (exists iv, In iv CI /\ fst iv <= a < snd iv) -> ~ in_ser_winA a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (forall a', (exists iv, In iv CI /\ fst iv <= a' < snd iv) ->
       m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
       /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)) ->
    AHEAPa L RNG st LB0 m -> AHEAPa L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m'.
  Proof.
    intros m m' L RNG st LB0 L' RNG' st' LB' KCI KCS HP HP'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m.
    intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP') as RTC'.
    (* a shadow byte of a client range keeps its byte and its writability *)
    assert (KSH : forall lo hi s0, (exists iv, In iv CI /\ fst iv <= 8 * (lo / 8) /\ hi <= snd iv) -> 0 <= lo -> lo < hi ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad lo <= s0
                <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad (hi - 1) ->
              m' (Mem.wa s0) = m (Mem.wa s0) /\ (wview psegs m (Mem.wa s0) <> None -> wview psegs m' (Mem.wa s0) <> None)).
    { intros lo hi s0 (iv & IN & I1 & I2) L0 LH Hs.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in Hs.
      rewrite !Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs.
      assert (E : shadow_of (8 * (s0 - 2147450880)) = s0).
      { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (s0 - 2147450880)) with ((s0 - 2147450880) * 8) by ring. rewrite Z.div_mul by lia. lia. }
      rewrite <- E. apply KCS. exists iv. split; [exact IN|].
      Z.div_mod_to_equations. lia. }
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.PenvKeepA.artcells_ashenvP _ RTC')|].
    split.
    { exists can. split.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact S1|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp in Ha.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP' a),
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP a)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI; lia).
        reflexivity.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact S2|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard in Ha.
        destruct ACI_SSP as (iv & IN & I1 & I2).
        apply (proj1 (KCI a ltac:(exists iv; split; [exact IN| lia]) ltac:(unfold in_ser_winA; lia))). }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout in *.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_lo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_hi
           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi] in *.
      split; [| exact LT]. destruct SH as (U & H64 & WR & AB).
      split; [| split; [exact H64| split; [| exact AB]]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
        apply (proj1 (KSH (AddrA.d_stdout__buf + 8) (AddrA.d_stdout__buf + 0x408) s0
                        ltac:(destruct ACI_BUFH as (iv & IN & I1 & I2); exists iv; split; [exact IN| cbn; lia])
                        ltac:(lia) ltac:(lia) Hs)).
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.wr_at_keepA; [exact WR|]. intros x Hx. cbn in Hx.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in Hx.
        rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
        assert (Hx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad AddrA.d_ofl_lock <= x
                      <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad ((AddrA.d_stdout__buf + 0x428) - 1)).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        destruct (KSH AddrA.d_ofl_lock (AddrA.d_stdout__buf + 0x428) x
                    ltac:(destruct ACI_BUFH as (iv & IN & I1 & I2); exists iv; split; [exact IN| cbn; lia])
                    ltac:(lia) ltac:(lia) Hx') as [E W].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.PenvKeepA.spine_strs_rsegP as SB.
    apply Forall_forall. intros [a str] Hp.
    pose proof (proj1 (Forall_forall _ _) STRS _ Hp) as (B & FB & A1 & A2 & U & AW).
    pose proof (proj1 (Forall_forall _ _) SB _ Hp) as (R1 & R2). cbn [fst snd] in *.
    destruct ACI_RSEG as (iv & IN & I1 & I2).
    assert (CI1 : forall x, AddrA.img_lo <= x < (AddrA.seg1_lo + 0x1000) -> exists iv, In iv CI /\ fst iv <= x < snd iv)
      by (intros x Hx; exists iv; split; [exact IN| lia]).
    split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B|]. intros i Hi.
      rewrite length_app in Hi. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.F_fmt_fp_lib.zb in Hi.
      rewrite length_map in Hi. cbn [length] in Hi. unfold zlength in R2.
      destruct (KCI (a + Z.of_nat i) ltac:(apply CI1; lia) ltac:(unfold in_ser_winA; lia)) as [E _].
      unfold mrd. rewrite E. reflexivity.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
      apply (proj1 (KSH a (a + zlength str + 1) s0
                      ltac:(exists iv; split; [exact IN| unfold zlength in *; Z.div_mod_to_equations; lia])
                      ltac:(lia) ltac:(unfold zlength in *; lia) Hs)).
    - destruct AW as (AR & AN & RLO & RHI & W1 & W2 & W3 & W4 & SW). split; [exact AR|]. split; [exact AN|].
      exists (64 * (a / 64)), (64 * ((a + (zlength str + 1) + 63) / 64)).
      assert (Wb : RLO <= 64 * (a / 64) /\ 64 * ((a + (zlength str + 1) + 63) / 64) <= RHI) by (Z.div_mod_to_equations; lia).
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      unfold shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at in *. destruct SW as (Sw0 & Sw1 & Sw2).
      unfold zlength in *.
      assert (WIN : shadow_of RLO <= shadow_of (64 * (a / 64))
                    /\ shadow_of (64 * (a / 64))
                       + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                       <= shadow_of RLO + Z.of_nat (nshz RLO (RHI - RLO))
                    /\ AddrA.img_lo <= 8 * (shadow_of (64 * (a / 64)) - 2147450880)
                    /\ 8 * (shadow_of (64 * (a / 64))
                            + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                            - 2147450880) <= (AddrA.seg1_lo + 0x1000)).
      { unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      destruct WIN as (WN1 & WN2 & WN3 & WN4).
      split; [lia|]. split; [lia|]. intros i Hi.
      assert (E : shadow_of (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) = shadow_of (64 * (a / 64)) + i).
      { unfold shadow_of at 1. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) with ((shadow_of (64 * (a / 64)) + i - 2147450880) * 8) by ring.
        rewrite Z.div_mul by lia. lia. }
      destruct (KCS (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) ltac:(apply CI1; lia)) as [_ W1'].
      rewrite E in W1'. apply W1'.
      replace (shadow_of (64 * (a / 64)) + i) with (shadow_of RLO + (shadow_of (64 * (a / 64)) + i - shadow_of RLO)) by ring.
      apply Sw2. lia.
  Qed.
End SerPenvA.
