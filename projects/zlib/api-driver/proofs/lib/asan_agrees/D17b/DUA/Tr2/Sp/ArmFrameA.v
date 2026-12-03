(*                         (                      , re-taken by      from          ;             ): D17b/DUA/Tr2/Sp/ArmFrameA.v =
             's relabel e7 base (        ;         D17b/DUA/Sp/ArmFrameA relabelled + repathed), names and statements unchanged
   (fpA_mono and every lemma keep their e7 statements). Edits, proof scripts only:
   - the 11-15 image top          -> AddrA.img_hi (2 asserts in minv_exitA's keep proof; abnums unfolds ABase.AIMG_HI to it);
   -      speed: one `repeat split; lia` (2.64 s u at load 268) split into one lia sentence per conjunct; one
     `eapply rw_cells_keep; [exact A4| aci_cellsE ..]` (2.46 s u) split after the eapply's own dispatch, and that
     aci_cellsE call (then 2.17 s u) written out as its four steps (same tactics, one sentence each).
   0x10007fff8000 (kHighMemBeg, LayoutA.HIGHMEM_LO: an ASan runtime layout constant, not a program address) stays as in 11-15,
   with             rows (as           ASegKitA,             A_hsiteA). *)
(*         (the ASan arm model kit's frame part,          ; DRAFT           , twin only): what every ASan arm needs to
   carry the opened invariant (A_minvA.MemInvAo) through dsl_step's own frame. dsl_step's entry (A_entryA.arm_entryA)
   takes a class-3 fake frame F' and keeps everything in EntryKitA.entry_keepA; the arm's sites run at the context
   push_fkA F (FKBa 3 F') (ArmStmtA r11: F' rides in ac_fk; the sites take actx_siteA); arm_exitA releases F'.
   - lb_ablk_LBa: the live blocks lie in the client windows (A_entryA's lb_ablk premise);
   - minv_keepA: MemInvAo moved to a context with another fake-frame list, across any step that keeps [keepA];
   - minv_entryA (A_entryA r3's continuation) and minv_exitA (arm_exitA's post) are its two uses. minv_exitA takes the
     slot flag's placement as premises (                                  item 2: no AHEAP law gives it yet).
   - penvA_m at the new memory is a premise of all three (         's keep-site file states the keep, H21 item 3).
   The keeps follow A_sitesA's zalloc closing (rd_keep per kind of address; ACI_* place the image cells in aci). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA EntryKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** dsl_step's class-[c] fake frame at [F'] (FrameA's notation) *)
Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F'
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)).

(* ===================================================================== *)
(** ** The frame kit                                                     *)
(* ===================================================================== *)
Section ArmFrameA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rd_keep psegs).
  (** A_sitesA's laws, in the same forms (the arm passes the same instances) *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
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

  (** the live blocks lie in the two client windows: the heap blocks by AI_block, the callers' fake frames by actx *)
  Lemma lb_ablk_LBa : forall L RNG st F LA LBL m,
    AHEAPa L RNG st (LBa F LA LBL) m ->
    (forall b, In b (ac_fk F) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.EntryKitA.lb_ablk (LBa F LA LBL).
  Proof.
    intros L RNG st F LA LBL m HP FKA b Hb. pose proof Hb as Hb0. unfold LBa in Hb. apply in_app_or in Hb.
    destruct Hb as [Hb|Hb]; [| exact (FKA b Hb)].
    apply in_map_iff in Hb. destruct Hb as ([[p A] n] & <- & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP Hb0)
      as (_ & (ABK & _) & _). exact ABK.
  Qed.

  (** the arm footprint grows along a run *)
  Lemma fpA_mono : forall F RNG RNG', OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG' -> fpA F RNG -> fpA F RNG'.
  Proof.
    intros F RNG RNG' LE FP. unfold fpA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng in *.
    destruct FP as (R1 & R2 & R3 & R4 & (R5 & R6 & R7) & R8 & R9 & R10 & R11).
    refine (conj _ (conj _ (conj _ (conj _ (conj (conj _ (conj _ _)) (conj _ (conj _ (conj _ _))))))));
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; (exact LE || eassumption).
  Qed.

  (** a free class-c slot among the callers' fake frames is free in the whole list (heap blocks are not fake frames) *)
  Lemma sm_free_LBa : forall F LA LBL c,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (LBa F LA LBL) c.
  Proof.
    intros F LA LBL c (pos & P & NI). exists pos. split; [exact P|]. intros H. unfold LBa in H.
    apply in_app_or in H. destruct H as [H|H]; [| exact (NI H)].
    apply in_map_iff in H. destruct H as ([[p A] n] & E & _). unfold to_ablock in E. discriminate E.
  Qed.

  (** the addresses an opened invariant reads, besides its heap list, the heap blocks' shadow (AI_block pins it) and the
      stack window's shadow: the image and the shadow of aci, the stack at/above sp, the heap blocks, and V's frame
      [ac_fr, ac_fr + 2048) (target_run's fake frame holds at least that) with its shadow *)
  Definition keepA (F : actxA) (LA LBL : list ablk3) (x : Z) : Prop :=
    x < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI
    \/ (ac_sp F <= x < 2^47)
    \/ in_ablk3 (ac_lb F ++ LA ++ LBL) x
    \/ (ac_fr F <= x < ac_fr F + 2048)
    \/ (exists a', ((0 <= a' < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI) \/ ac_fr F <= a' < ac_fr F + 2048)
                   /\ x = shadow_of a').

  Definition rawkeepA (m m' : mem) (x : Z) : Prop :=
    m' (Mem.wa x) = m (Mem.wa x) /\ (wview psegs m (Mem.wa x) <> None -> wview psegs m' (Mem.wa x) <> None).

  (** two contexts that differ in their fake-frame list only (MemInvAo reads ac_fk in its heap list alone) *)
  Definition fk_onlyA (F F2 : actxA) : Prop :=
    ac_sp F2 = ac_sp F /\ ac_fr F2 = ac_fr F /\ ac_buf F2 = ac_buf F /\ ac_lb F2 = ac_lb F /\ ac_pay F2 = ac_pay F
    /\ ac_cfg F2 = ac_cfg F /\ ac_lo F2 = ac_lo F /\ ac_ab F2 = ac_ab F /\ ac_L F2 = ac_L F.

  Lemma stk_keepA : forall (m m' : mem) lo hi, stk psegs m lo hi -> (forall a, lo <= a < hi -> rd_keep m m' a) -> stk psegs m' lo hi.
  Proof.
    intros m m' lo hi (S0 & S1 & SS) K. split; [exact S0|]. split; [exact S1|]. intros a Ha.
    destruct (SS a Ha) as [W1 (b0 & R1)]. destruct (K a Ha) as [RD WV].
    split; [apply WV; exact W1| exists b0; rewrite RD; exact R1].
  Qed.

  #[local] Ltac aci_cellsE ACI KI := let iv := fresh "iv" in let IN := fresh "IN" in let L := fresh "L" in let H := fresh "H" in
    pose proof ACI as (iv & IN & L & H);
    let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply (KI iv x IN); cbn in Hx;
    unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST in *; lia.

  (** MemInvAo moved to a context with another fake-frame list, across a step that keeps [keepA] *)
  Lemma minv_keepA : forall F F2 RNG (d : DS) s m c LA LBL errv (m1 : mem),
    fk_onlyA F F2 -> actx_siteA F ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    (forall x, 0 <= x < 2^64 -> keepA F LA LBL x -> rawkeepA m m1 x) ->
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
    (* ---- the keeps, per kind of address ---- *)
    assert (KE : forall x, 0 <= x < 2^64 -> keepA F LA LBL x -> rd_keep m m1 x).
    { intros x Hx K. destruct (KR x Hx K) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; [exact E| exact W]. }
    assert (KS : forall x, ac_sp F <= x < 2^47 -> rd_keep m m1 x).
    { intros x Hx. apply KE; [lia|]. right; left. lia. }
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> rd_keep m m1 x).
    { intros iv x IN Hx.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply KE; [lia|]. left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI. lia. }
    assert (BBd : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> 0 <= x < 2^64).
    { intros [[p A] k] x Hb Hx.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb))
        as (B0 & _ & BB).
      cbn in B0, BB. unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rd_keep m m1 x).
    { intros b x Hb Hx. apply KE; [exact (BBd b x Hb Hx)|]. right; right; left. exists b. split; [exact Hb| exact Hx]. }
    assert (KV : forall x, ac_fr F <= x < ac_fr F + 2048 -> rd_keep m m1 x).
    { intros x Hx. apply KE; [lia|]. right; right; right; left. exact Hx. }
    assert (KVS : forall a', ac_fr F <= a' < ac_fr F + 2048 -> rd_keep m m1 (shadow_of a')).
    { intros a' Ha'. apply KE.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right; right. exists a'. split; [right; exact Ha'| reflexivity]. }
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
      apply KR.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
        unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right; right. exists a. split; [left; lia| reflexivity]. }
    assert (LR1 : librep m1 d (pws c) LA LBL).
    { apply (LR_FRAMEc m m1 d (pws c) LA LBL LR); [| eapply arena_chain_blocks_ofA; exact CH].
      intros a Ha HA.
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
      - apply KR; [exact Ha|]. right; right; left. exists b.
        split; [apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr].
      - apply KR; [exact Ha|]. right; right; left. exists b.
        split; [apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb| exact Hr].
      - apply KR; [exact Ha|]. left. pose proof ACI_DSLC as (iv & IN & IL & IH).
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
      assert (KG : forall A0 cs, rw_cells psegs m A0 cs -> A_DSLC_LO <= A0 -> A0 + Z.of_nat (cells_size cs) <= A_DSLC_HI ->
                   rw_cells psegs m1 A0 cs).
      { intros A0 cs RC L H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
        pose proof ACI_DSLC as (iv & IN & IL & IH). intros x Hx. apply (KI iv x IN). lia. }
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
      (* = cbn in HxD (2.18 s u: cbn over the unary 4096 of [CB 4096 ..]); the size by vm_compute instead (csize (CB n _) = n) *)
      first [ match type of HxD with context [Z.of_nat (cells_size ?cs)] =>
                let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n in HxD end
            | cbn in HxD ].
      unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, A_GOT_STDOUT, A_STDOUT_CONST in *.
      lia. }
    split.
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2' & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes.
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F1|]|].
      { pose proof ACI_FILE as (iv & IN & L & H). intros x Hx. apply (KI iv x IN). cbn in Hx. lia. }
      split; [exact F2'|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F3|]|].
      { pose proof ACI_BUF as (iv & IN & L & H). intros x Hx. apply (KI iv x IN). cbn in Hx. lia. }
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
        pose proof ACI_AUXV as (iv & IN & L & H). intros x Hx. apply (KI iv x IN). cbn in Hx. lia.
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

  (** MemInvAo through dsl_step's entry: at the context that holds dsl_step's frame F' *)
  Lemma minv_entryA : forall F RNG (d : DS) s m c LA LBL errv (m1 : mem) F',
    actx_okA F ->
    MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.EntryKitA.entry_presA (ac_sp F) (LBa F LA LBL) m m1 ->
    wmono psegs m m1 -> mem_inv psegs m1 -> stk psegs m1 (ac_lo F) (ac_sp F) ->
    AHEAPa (ac_L F) RNG (psa_m s) (FKBa 3 F' :: LBa F LA LBL) m1 ->
    stk_shz0 psegs m1 (ac_sp F) ARM_STACK_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m1 ->
    MemInvAo librep hp AI glob_shzA (push_fkA F (FKBa 3 F')) RNG d s m1 c LA LBL errv.
  Proof.
    intros F RNG d s m c LA LBL errv m1 F' AOK MO EP WM MI1 ST1 HA1 SZ1 PEN1.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SW0 & _).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF & U2 & U1 & VR & VIM & VAB).
    destruct VFK as (cf & INF & VSZ).
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (INFL : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    apply (minv_keepA F (push_fkA F (FKBa 3 F')) RNG d s m c LA LBL errv m1).
    - unfold fk_onlyA, push_fkA. cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L].
      repeat split; reflexivity.
    - apply actx_okA_site. exact AOK.
    - exact MO.
    - intros x Hx K. unfold rawkeepA.
      destruct K as [K|[K|[(b & Hb & Hr)|[K|(a' & [Ha'|Ha'] & ->)]]]].
      + split; [apply EP; [exact Hx| left; exact K]| intros W; apply WM; exact W].
      + split; [apply EP; [exact Hx| right; left; exact K]| intros W; apply WM; exact W].
      + split; [| intros W; apply WM; exact W]. apply EP; [exact Hx|]. right; right; left. exists (to_ablock b).
        split; [apply In_LBa_l; exact Hb|]. destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn. exact Hr.
      + split; [| intros W; apply WM; exact W]. apply EP; [exact Hx|]. right; right; left.
        exists (FKBa cf (ac_fr F)). split; [exact INFL|]. cbn. lia.
      + split; [| intros W; apply WM; exact W]. apply EP; [exact Hx|]. right; right; right. exists a'.
        split; [right; right; exact Ha'| reflexivity].
      + split; [| intros W; apply WM; exact W]. apply EP; [exact Hx|]. right; right; right. exists a'.
        split; [| reflexivity]. right; left. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf).
        split; [exact INFL| lia].
    - exact MI1.
    - exact ST1.
    - exact SZ1.
    - unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW0| exact WM].
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm AI); [| exact HA1].
      unfold LBa, push_fkA. cbn [ac_lb ac_fk]. apply Permutation_middle.
    - exact PEN1.
  Qed.

  #[local] Ltac abnums := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *.

  (** the shadow of a client-window address lies between the two windows *)
  Lemma shadow_band : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= a -> a < ATOP ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS < shadow_of a /\ shadow_of a < 0x10007fff8000.
  Proof.
    intros a H1 H2. pose proof (@ATOP_hi rc). rewrite shadow_of_div. abnums. unfold SHB. Z.div_mod_to_equations. lia.
  Qed.

  (** MemInvAo through arm_exitA: back at the context without dsl_step's frame F' (arm_exitA's post writes F''s header,
      its 64 shadow bytes and its slot flag) *)
  Lemma minv_exitA : forall F RNG (d : DS) s m c LA LBL errv (m1 : mem) F' FL,
    actx_okA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F' (F' + 512) -> F' mod 64 = 0 ->
    MemInvAo librep hp AI glob_shzA (push_fkA F (FKBa 3 F')) RNG d s m c LA LBL errv ->
    munch [(F', F' + 8); (shadow_of F', shadow_of F' + 64); (FL, FL + 1)] m m1 ->
    mem_inv psegs m1 ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m1 ->
    (* the slot flag: in the fake region's flag area, outside every live block (FrameA's stack_malloc post; not handed
       to the arm by arm_entryA today) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk FL (FL + 1) ->
    (forall b, In b (LBa F LA LBL) ->
       ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= FL
          < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m1 ->
    MemInvAo librep hp AI glob_shzA F RNG d s m1 c LA LBL errv.
  Proof.
    intros F RNG d s m c LA LBL errv m1 F' FL AOK FBK F64 MO MU MI1 HA1 FLR FLB PEN1.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK & _ & _ & SZS0 & SW0 & _).
    fold (LBa (push_fkA F (FKBa 3 F')) LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    destruct VFK as (cf & INF & VSZ).
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    (* F' and the V block in the source list, distinct, hence apart *)
    assert (INF' : In (FKBa 3 F') (LBa (push_fkA F (FKBa 3 F')) LA LBL)).
    { unfold LBa, push_fkA. cbn [ac_lb ac_fk]. apply in_or_app. right. left. reflexivity. }
    assert (INV2 : In (FKBa cf (ac_fr F)) (LBa (push_fkA F (FKBa 3 F')) LA LBL)).
    { unfold LBa, push_fkA. cbn [ac_lb ac_fk]. apply in_or_app. right. right. exact INF. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INF') as (FB0 & _ & FBB).
    cbn in FB0, FBB. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) with 512 in FBB.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FK1 & FK2).
    unfold push_fkA in FK1, FK2. cbn [ac_L] in FK1, FK2.
    assert (NEV : FKBa cf (ac_fr F) <> FKBa 3 F').
    { intros E. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      unfold LBa, push_fkA in ND. cbn [ac_lb ac_fk] in ND. apply NoDup_app_remove_l in ND.
      apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI. rewrite <- E. exact INF. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INV2 INF' NEV) as DV.
    cbn in DV. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) with 512 in DV.
    pose proof (FKA _ INF) as VBK. cbn in VBK.
    pose proof (shadow_band F' ltac:(lia) ltac:(lia)) as (SB1 & SB2). rewrite shadow_of_div in SB1, SB2.
    assert (SB3 : F' / 8 + SHB + 64 <= 0x10007fff8000) by (unfold SHB; Z.div_mod_to_equations; lia).
    assert (FLA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= FL < ATOP) by (abnums; lia).
    assert (FLK : FL < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS \/ 0x10007fff8000 <= FL)
      by (abnums; lia).
    assert (F'K : F' + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS \/ 0x10007fff8000 <= F') by (abnums; lia).
    (* ---- every kept address is outside the exit's writes ---- *)
    assert (OW : forall x, 0 <= x < 2^64 -> keepA (push_fkA F (FKBa 3 F')) LA LBL x ->
                 outside [(F', F' + 8); (shadow_of F', shadow_of F' + 64); (FL, FL + 1)] x).
    { intros x Hx K. unfold keepA, push_fkA in K. cbn [ac_sp ac_fr ac_lb] in K. cbn [outside].
      rewrite !shadow_of_div in *.
      destruct K as [K|[K|[(b & Hb & Hr)|[K|(a' & [Ha'|Ha'] & ->)]]]].
      - abnums. unfold SHB in *. repeat split; lia.
      - unfold SHB in *. repeat split; lia.
      - destruct b as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
        assert (INB2 : In (to_ablock (p, A, k)) (LBa (push_fkA F (FKBa 3 F')) LA LBL)).
        { unfold LBa, push_fkA. cbn [ac_lb ac_fk]. apply in_or_app. left. apply in_map. exact Hb. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INB2 INF'
                      ltac:(discriminate)) as DB.
        cbn in DB. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) with 512 in DB.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP INB2)
          as (_ & (ABK & _) & _).
        pose proof (FLB _ (In_LBa_l _ _ _ _ Hb)) as NFL. cbn in NFL.
        abnums. unfold SHB in *. repeat split.
        + lia.
        + lia.
        + lia.
      - pose proof (FLB _ (In_LBa_fk _ _ _ _ INF)) as NFL. cbn in NFL.
        abnums. unfold SHB in *. repeat split; lia.
      - assert (AR : 0 <= a' < AddrA.img_hi) by (abnums; lia).
        rewrite shadow_of_div. unfold SHB in *. clear - AR F64 F'K FLK FB0 AH AL. abnums.
        Z.div_mod_to_equations. repeat split; lia.
      - assert (AR : AddrA.img_hi <= a' /\ a' + 1 <= ATOP) by (abnums; lia).
        assert (DA : a' < F' \/ F' + 512 <= a') by lia.
        rewrite shadow_of_div. unfold SHB in *. clear - AR DA F64 F'K FLK AH AL. abnums. Z.div_mod_to_equations.
        repeat split; lia. }
    assert (KO : forall x, 0 <= x < 2^64 -> outside [(F', F' + 8); (shadow_of F', shadow_of F' + 64); (FL, FL + 1)] x ->
                 rawkeepA m m1 x).
    { intros x Hx O. assert (E : m1 (Mem.wa x) = m (Mem.wa x)) by (apply MU; rewrite Mem.wa_unsigned by lia; exact O).
      split; [exact E| intros W; unfold wview in *; rewrite E; exact W]. }
    assert (KOr : forall x, 0 <= x < 2^64 -> outside [(F', F' + 8); (shadow_of F', shadow_of F' + 64); (FL, FL + 1)] x ->
                  rd_keep m m1 x).
    { intros x Hx O. destruct (KO x Hx O) as [E W]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    (* the stack window and its shadow lie above every write *)
    assert (KST : forall x, ac_lo F <= x < 2^47 -> rd_keep m m1 x).
    { intros x Hx. apply KOr; [lia|]. cbn [outside]. rewrite !shadow_of_div. unfold SHB in *. repeat split; lia. }
    assert (KSH : forall x, shadow_of (ac_sp F - ARM_STACK_A) <= x < shadow_of (ac_sp F) -> rd_keep m m1 x).
    { intros x Hx. rewrite !shadow_of_div in Hx. unfold ARM_STACK_A, SHB in *.
      assert (XR : 0 <= x < 2^64) by (clear - Hx LOS ALO AL AB47 SPAB; Z.div_mod_to_equations; lia).
      apply KOr; [exact XR|]. cbn [outside]. rewrite !shadow_of_div. unfold SHB.
      clear - Hx LOS ALO AL AH FBB F'K FLK FLA AB47 SPAB. abnums. Z.div_mod_to_equations. repeat split; lia. }
    apply (minv_keepA (push_fkA F (FKBa 3 F')) F RNG d s m c LA LBL errv m1).
    - unfold fk_onlyA, push_fkA. cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L].
      repeat split; reflexivity.
    - apply actx_site_pushA; [exact AOK|]. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) with 512. exact FBK.
    - exact MO.
    - intros x Hx K. apply KO; [exact Hx|]. apply OW; assumption.
    - exact MI1.
    - unfold push_fkA in STK |- *. cbn [ac_lo ac_sp] in STK |- *.
      apply (stk_keepA m m1 _ _ STK). intros a Ha. apply KST. lia.
    - unfold push_fkA in SZS0 |- *. cbn [ac_sp] in SZS0 |- *. unfold stk_shz0, shz0, u8ro in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact SZS0|].
      intros i Hi. rewrite repeat_length in Hi. refine (proj1 (KSH _ _)).
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A)) by lia.
      rewrite nshz_val in Hi' by (unfold ARM_STACK_A; lia). rewrite !shadow_of_div. unfold ARM_STACK_A in *.
      clear - Hi' A32 LOS ALO AL. Z.div_mod_to_equations. lia.
    - unfold push_fkA in SW0 |- *. cbn [ac_sp] in SW0 |- *. unfold stk_shw, shw in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.wr_at_keepA; [exact SW0|].
      intros x Hx. apply KSH. rewrite nshz_val in Hx by (unfold ARM_STACK_A; lia). rewrite !shadow_of_div in Hx.
      rewrite !shadow_of_div. unfold ARM_STACK_A in *. clear - Hx A32 LOS ALO AL. Z.div_mod_to_equations. lia.
    - exact HA1.
    - exact PEN1.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** presFA across dsl_step's frame: entry, the sites' context, exit *)
  (* ------------------------------------------------------------------ *)
  (** the sites' client view holds the arm's: presFA at push_fkA F b gives presFA at F *)
  Lemma presFA_popA : forall F b W m m', presFA AI (push_fkA F b) W m m' -> presFA AI F W m m'.
  Proof.
    intros F b W m m' H a Ha C. apply H; [exact Ha|]. unfold aclientA, push_fkA in *.
    cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L] in *.
    destruct C as [C|[C|[(b' & Hb & C)|[C|(a' & [C|(b' & Hb & C)] & NW & ->)]]]].
    - left; exact C.
    - right; left; exact C.
    - right; right; left. exists b'. split; [right; exact Hb| exact C].
    - right; right; right; left; exact C.
    - right; right; right; right. exists a'. split; [left; exact C|]. split; [exact NW| reflexivity].
    - right; right; right; right. exists a'. split; [right; exists b'; split; [right; exact Hb| exact C]|].
      split; [exact NW| reflexivity].
  Qed.

  (** dsl_step's entry keeps every client address of the arm's context *)
  Lemma presFA_entryA : forall F RNG st LA LBL (m m1 : mem) F',
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> AHEAPa (ac_L F) RNG st (FKBa 3 F' :: LBa F LA LBL) m1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.EntryKitA.entry_presA (ac_sp F) (LBa F LA LBL) m m1 -> wmono psegs m m1 ->
    presFA AI F (fun _ => False) m m1.
  Proof.
    intros F RNG st LA LBL m m1 F' HP HA1 EP WM a Ha C. unfold aclientA in C.
    destruct C as [[C _]|[(b & Hb & C)|[(b & Hb & C & _)|[(C & _)|(a' & [C|(b & Hb & C)] & _ & ->)]]]].
    - split; [apply EP; [exact Ha| right; left; exact C]| intros W; apply WM; exact W].
    - split; [| intros W; apply WM; exact W]. apply EP; [exact Ha|]. right; right; left. exists (to_ablock b).
      split; [apply In_LBa_l; apply in_or_app; left; exact Hb|]. destruct b as [[p A] k]. exact C.
    - split; [| intros W; apply WM; exact W]. apply EP; [exact Ha|]. right; right; left. exists b.
      split; [apply In_LBa_fk; exact Hb| exact C].
    - split; [| intros W; apply WM; exact W]. apply EP; [exact Ha|]. left. destruct C as (iv & IN & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN). lia.
    - split; [| intros W; apply WM; exact W]. apply EP; [exact Ha|]. right; right; right. exists a'.
      split; [left; exact C| reflexivity].
    - destruct b as [[p|cl] A k].
      + (* a heap block among the callers' frames: AI_block pins its shadow *)
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in C.
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A k a' HP
                    (In_LBa_fk _ _ _ _ Hb) HA1 (or_intror (In_LBa_fk _ _ _ _ Hb)) C) as [E W].
        split; [exact E| intros _; exact W].
      + split; [| intros W; apply WM; exact W]. apply EP; [exact Ha|]. right; right; right. exists a'.
        split; [right; left; exists cl, A, k; split; [apply In_LBa_fk; exact Hb| exact C]| reflexivity].
  Qed.

  (** arm_exitA's writes (F''s header, its shadow, its slot flag) touch no client address of the arm's context *)
  Lemma presFA_exitA : forall F RNG st LA LBL (m m1 : mem) F' FL,
    actx_okA F -> AHEAPa (ac_L F) RNG st (LBa (push_fkA F (FKBa 3 F')) LA LBL) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F' (F' + 512) -> F' mod 64 = 0 ->
    munch [(F', F' + 8); (shadow_of F', shadow_of F' + 64); (FL, FL + 1)] m m1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk FL (FL + 1) ->
    (forall b, In b (LBa F LA LBL) ->
       ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= FL
          < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b)) ->
    presFA AI F (fun _ => False) m m1.
  Proof.
    intros F RNG st LA LBL m m1 F' FL AOK HP FBK F64 MU FLR FLB.
    fold (LBa (push_fkA F (FKBa 3 F')) LA LBL) in HP.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SMF & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    assert (INF' : In (FKBa 3 F') (LBa (push_fkA F (FKBa 3 F')) LA LBL)).
    { unfold LBa, push_fkA. cbn [ac_lb ac_fk]. apply in_or_app. right. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INF') as (FB0 & _ & FBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FB0, FBB.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) with 512 in FBB.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FK1 & FK2).
    unfold push_fkA in FK1, FK2. cbn [ac_L] in FK1, FK2.
    assert (ND : ~ In (FKBa 3 F') (ac_fk F)).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as N.
      unfold LBa, push_fkA in N. cbn [ac_lb ac_fk] in N. apply NoDup_app_remove_l in N.
      apply NoDup_cons_iff in N. destruct N as [NI _]. exact NI. }
    assert (DJ : forall b, In b (LBa F LA LBL) -> b <> FKBa 3 F' ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b <= F'
                 \/ F' + 512 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b).
    { intros b Hb NE.
      assert (Hb2 : In b (LBa (push_fkA F (FKBa 3 F')) LA LBL)).
      { unfold LBa, push_fkA in Hb |- *. cbn [ac_lb ac_fk]. apply in_app_or in Hb. apply in_or_app.
        destruct Hb as [Hb|Hb]; [left; exact Hb| right; right; exact Hb]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP Hb2 INF' NE) as D.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in D.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) with 512 in D. exact D. }
    pose proof (shadow_band F' ltac:(lia) ltac:(lia)) as (SB1 & SB2). rewrite shadow_of_div in SB1, SB2.
    assert (SB3 : F' / 8 + SHB + 64 <= 0x10007fff8000) by (unfold SHB; Z.div_mod_to_equations; lia).
    assert (FLK : FL < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS \/ 0x10007fff8000 <= FL)
      by (abnums; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *; lia).
    assert (F'K : F' + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS \/ 0x10007fff8000 <= F') by (abnums; lia).
    assert (FLA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= FL < ATOP) by (abnums; lia).
    intros a Ha C.
    assert (OW : outside [(F', F' + 8); (shadow_of F', shadow_of F' + 64); (FL, FL + 1)] a).
    { cbn [outside]. rewrite !shadow_of_div. unfold aclientA in C.
      destruct C as [[C _]|[(b & Hb & C)|[(b & Hb & C & _)|[(C & _)|(a' & [C|(b & Hb & C)] & _ & ->)]]]].
      - unfold SHB in *. repeat split; lia.
      - destruct b as [[p A] k]. unfold ab3_addr, ab3_size in C. cbn [fst snd] in C.
        assert (Hb' : In (to_ablock (p, A, k)) (LBa F LA LBL)) by (apply In_LBa_l; apply in_or_app; left; exact Hb).
        pose proof (DJ _ Hb' ltac:(discriminate)) as D. cbn in D.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP
                      (In_LBa_l (push_fkA F (FKBa 3 F')) LA LBL (p, A, k) (in_or_app _ _ _ (or_introl Hb))))
          as (_ & (ABK & _) & _).
        pose proof (FLB _ Hb') as NFL. cbn in NFL.
        abnums. unfold SHB in *. repeat split; lia.
      - assert (NE : b <> FKBa 3 F') by (intros ->; exact (ND Hb)).
        pose proof (DJ _ (In_LBa_fk _ _ _ _ Hb) NE) as D. pose proof (FKA _ Hb) as BK. pose proof (FLB _ (In_LBa_fk _ _ _ _ Hb)) as NFL.
        abnums. unfold SHB in *. repeat split; lia.
      - destruct C as (iv & IN & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI.
        abnums. unfold SHB in *. repeat split; lia.
      - rewrite shadow_of_div. unfold SHB in *. clear - C SB3 LOS ALO AL AH F'K FLK FBB. abnums.
        repeat split; Z.div_mod_to_equations; lia.
      - assert (NE : b <> FKBa 3 F') by (intros ->; exact (ND Hb)).
        pose proof (DJ _ (In_LBa_fk _ _ _ _ Hb) NE) as D. pose proof (FKA _ Hb) as BK.
        assert (AR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= a' /\ a' + 1 <= ATOP) by (abnums; lia).
        assert (DA : a' < F' \/ F' + 512 <= a') by lia.
        rewrite shadow_of_div. unfold SHB in *. clear - AR DA F64 F'K FLK AH AL. abnums. Z.div_mod_to_equations.
        repeat split; lia. }
    assert (E : m1 (Mem.wa a) = m (Mem.wa a)) by (apply MU; rewrite Mem.wa_unsigned by lia; exact OW).
    split; [exact E| intros W; unfold wview in *; rewrite E; exact W].
  Qed.
End ArmFrameA.
