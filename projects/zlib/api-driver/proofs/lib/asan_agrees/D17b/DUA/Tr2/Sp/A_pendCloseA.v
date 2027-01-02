(*                      (                         ;             ,            directs): D17b/DUA/Tr2/Sp/A_pendCloseA.v = the
   11-15         D17b/DUA/Sp/A_pendCloseA.v (replay-free) RETARGETED to the r2 ASan pin          (     same module base name,
   same lemma names and statements). Made by           's tools, then one counted rule file:               (6 code / object
   literals, 1 layout term),              (20 From lines, 47 qualified names to the D17b/DUA/Tr2 vocabulary),             
   (0 string renames), and                                                      ACI_BUFH's end (the relabel could not place
   it: three objects named buf) written as AddrA.d_stdout__buf + 0x428, as in A_pendGA; and (r1, SUPERSEDES r0         ) the
   RSEG bound as addr! (AddrA.seg1_lo + 0x1000), as the placed law AsanLawsA_r2 states it (relabel_a1 had read it as
   Allocator::ReInitialize + 0x170, the wrong object;    ). The 11-15 header follows. *)
(* reloc14 9051297008dd27756cddabeaf48b93a6 *)
(*         (ASan copy tail, DRAFT           ; A_pendGA family, placed with         by                 ): the closes after a
   form-(i) call that writes the stream of new_stream's block, the ASan twins of        's DU/Sp/A_pendG.call_agree /
   pend_close / plain_close. The representation before the call is at the arena list BEFORE new_stream's grant (U's
   librepG; on ASan zalloc_siteA's granted post gives it: librep at the old list and D-state, AHEAP at the grown list).
   - [call_agreeA]: what such a call leaves of the representation: its footprint at the grown list is kept, the table
     footprint does not meet the new block's payload, and no occupied slot's word lies there (PEND_INTRO_A's three
     side conditions). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS A_hsiteA A_sitesA A_hputLS A_pendGA A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Lemma bmapA_In : forall bl LBL b blk, bmapA bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' x] bl IH]; intros [|blk' LBL] b blk H; cbn in H; try discriminate.
  destruct (b' =? b)%N; [injection H as <-; left; reflexivity| right; eapply IH; exact H].
Qed.

Lemma pay_arena_In : forall (b : ablk3) LA, In b (A_hsiteS.pay_arenaA LA) -> In b LA.
Proof. intros b LA H. unfold A_hsiteS.pay_arenaA in H. rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H. Qed.

Section PendCloseA.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIBX := (librepAx srep_defA srep_infA trepA tfpA).
  Hypothesis TFP : TREP_FP_A trepA tfpA.
  Hypothesis TAR : TREP_ARENA_A trepA tfpA.
  Hypothesis PI : A_hputLS.PEND_INTRO_A srep_defA srep_infA trepA tfpA.
  Variable hp : option zobj -> Z -> Prop.
  Variable glob_shzA : mem -> Prop.
  (** A_pendGA's laws (minvc_close_callA's) *)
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
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdout__buf + 0x428) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (addr! (AddrA.seg1_lo + 0x1000)) <= snd iv.

  (** the head block is apart from every other block of the heap list *)
  Lemma head_apartA : forall F (blk : ablk3) LA0 LBL b, List.NoDup (LBa F (blk :: LA0) LBL) -> In b (LA0 ++ LBL) ->
    to_ablock blk <> to_ablock b.
  Proof.
    intros F blk LA0 LBL b ND Hb E. unfold LBa in ND. rewrite map_app in ND. cbn [app map] in ND.
    rewrite map_app in ND. cbn [app map] in ND.
    rewrite <- app_assoc in ND. cbn [app] in ND.
    apply NoDup_remove_2 in ND. apply ND. apply in_or_app. right. rewrite E. apply in_or_app. left.
    rewrite <- map_app. apply in_map. exact Hb.
  Qed.

  Lemma call_agreeA : forall F RNG s (blk : ablk3) LA0 LBL sp m m' (X : Z -> Prop) (d : DS) ps HA L' RNG' st' LB',
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F (blk :: LA0) LBL) m -> ac_lo F <= sp ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F (blk :: LA0) LBL) sp a -> ~ X a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (forall a, X a -> (ab3_addr blk + 16 <= a < ab3_addr blk + ab3_size blk)
                      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a) ->
    AHEAPa L' RNG' st' LB' m' -> incl (LBa F (blk :: LA0) LBL) LB' ->
    LIBX m d ps LA0 LBL HA -> 1 <= ab3_size blk ->
    keepsA m m' (A_hputLS.lib_fpA tfpA d ps (blk :: LA0) LBL HA)
    /\ (forall a, ab3_addr blk <= a < ab3_addr blk + ab3_size blk -> tfpA (d_t d) (blk :: LA0) HA a -> False)
    /\ (forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> ab3_addr blk + 16).
  Proof.
    intros F RNG s blk LA0 LBL sp m m' X d ps HA L' RNG' st' LB' AOK HP SPL ZP XB HP' INC LX BS1.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (INB : forall b, In b (LA0 ++ LBL) -> In (to_ablock b) (LBa F (blk :: LA0) LBL)).
    { intros b Hb. apply in_or_app; left. apply in_map. apply in_or_app; right. right. exact Hb. }
    assert (INblk : In (to_ablock blk) (LBa F (blk :: LA0) LBL)).
    { apply in_or_app; left. apply in_map. apply in_or_app; right. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INblk) as (BK0 & BKs & BK1).
    destruct blk as [[pk Ak] nk]. unfold ab3_addr, ab3_size in BS1, XB |- *. cbn [fst snd] in *.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size
         to_ablock fst snd] in BK0, BKs, BK1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK0.
    (* a block of LA0 / LBL: apart from the head block, kept by the call *)
    assert (KBL : forall b a, In b (LA0 ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  (m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None))
                  /\ ~ (Ak <= a < Ak + nk) /\ ab3_addr b <> Ak).
    { intros [[p A] n] a Hb Ha. unfold ab3_addr, ab3_size in Ha |- *. cbn [fst snd] in Ha |- *.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (INB _ Hb)) as (B0 & Bs & B1).
      cbn in B0, Bs, B1. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (INB _ Hb) INblk
                    (not_eq_sym (head_apartA F (pk, Ak, nk) LA0 LBL (p, A, n) ND Hb))) as DJ. cbn in DJ.
      split; [| split; lia].
      apply ZP; [lia| right; right; left; exists (to_ablock (p, A, n)); split; [exact (INB _ Hb)| cbn; lia]|].
      intros Xa. destruct (XB a Xa) as [Hr|Hh]; [unfold ab3_addr, ab3_size in Hr; cbn [fst snd] in Hr; lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    (* a block's shadow: pinned by the heap before and after *)
    assert (KBS : forall b a', In b (LA0 ++ LBL) -> ab3_addr b <= a' < ab3_addr b + ab3_size b ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)).
    { intros [[p A] n] a' Hb Ha. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP (INB _ Hb) HP' (INC _ (INB _ Hb)) Ha) as [E W].
      split; [exact E| intros _; exact W]. }
    (* dsl.c's statics and ihdr: client image, apart from the hook's counters and from the head block *)
    assert (KST : forall a, statics_rngA a \/ ihdr_rangeA a ->
                  (m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None))
                  /\ ~ (Ak <= a < Ak + nk)).
    { intros a Ha. pose proof ACI_DSLC as (iv & IN & IL & IH). unfold A_DSLC_LO, A_DSLC_HI in IL, IH.
      assert (R : AddrA.d_dsl_alloc_armed <= a < (AddrA.d_sc_win + 0x8)) by (unfold statics_rngA, ihdr_rangeA in Ha; lia).
      split; [| lia].
      apply ZP; [lia| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. destruct (XB a Xa) as [Hr|Hh]; [unfold ab3_addr, ab3_size in Hr; cbn [fst snd] in Hr; lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    (* the tables' footprint at the grown list: ihdr or a block of the old library arena *)
    assert (TSUB : forall a, tfpA (d_t d) ((pk, Ak, nk) :: LA0) HA a -> ihdr_rangeA a \/ in_ablk3 (lib_arenaA LA0) a).
    { intros a Ha. destruct (TAR m (d_t d) LA0 HA (pk, Ak, nk) TR ltac:(lia)) as [_ SUB].
      exact (TFP m (d_t d) LA0 HA a TR (SUB a Ha)). }
    assert (LAI : forall b, In b (lib_arenaA LA0) -> In b (LA0 ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply In_lib_arenaA; exact Hb).
    assert (PAI : forall b, In b (A_hsiteS.pay_arenaA LA0) -> In b (LA0 ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply pay_arena_In; exact Hb).
    assert (LBI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' (LA0 ++ LBL))
      by (intros b blk' E; apply in_or_app; right; eapply bmapA_In; exact E).
    (* a slot's footprint: its payload in a payload-arena block of LA0, its state's blocks in LBL, their shadow *)
    assert (SLF : forall j a, (j < 16)%nat ->
              slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
              exists b, In b (LA0 ++ LBL) /\ ((ab3_addr b <= a < ab3_addr b + ab3_size b)
                                             \/ exists a', ab3_addr b <= a' < ab3_addr b + ab3_size b /\ a = shadow_of a')).
    { intros j a Hj HS. pose proof (SLOTS j Hj) as SR. unfold slot_repA in SR. unfold slot_fpA in HS.
      destruct SR as (_ & _ & SR).
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; try contradiction.
      - destruct SR as (_ & _ & (b & Hb & Ew & Hn)). exists b. split; [exact (PAI b Hb)|]. left.
        assert (0 <= zlength bs) by (unfold zlength; lia). lia.
      - destruct SR as (_ & _ & (b & Hb & Ew & Hn)). exists b. split; [exact (PAI b Hb)|]. left.
        assert (0 <= zlength bs) by (unfold zlength; lia). lia.
      - destruct SR as ((b & Hb & Ew & Hn) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        + exists b. split; [exact (PAI b Hb)|]. left. unfold fp_strmA in Hs. lia.
        + exists blk'. split; [exact (LBI b' blk' E')| left; exact Hr'].
        + exists b. split; [exact (PAI b Hb)|]. right. exists a'. unfold fp_strmA in Hs. split; [lia| reflexivity].
        + exists blk'. split; [exact (LBI b' blk' E')| right; exists a'; split; [exact Hr'| reflexivity]].
      - destruct SR as ((b & Hb & Ew & Hn) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        + exists b. split; [exact (PAI b Hb)|]. left. unfold fp_strmA in Hs. lia.
        + exists blk'. split; [exact (LBI b' blk' E')| left; exact Hr'].
        + exists b. split; [exact (PAI b Hb)|]. right. exists a'. unfold fp_strmA in Hs. split; [lia| reflexivity].
        + exists blk'. split; [exact (LBI b' blk' E')| right; exists a'; split; [exact Hr'| reflexivity]]. }
    split; [| split].
    - intros a Ha0 [HST|[HT|(j & Hj & HS)]].
      + exact (proj1 (KST a (or_introl HST))).
      + destruct (TSUB a HT) as [Hi|(b & Hb & Hr)]; [exact (proj1 (KST a (or_intror Hi)))|].
        exact (proj1 (KBL b a (LAI b Hb) Hr)).
      + destruct (SLF j a Hj HS) as (b & Hb & [Hr|(a' & Hr & ->)]); [exact (proj1 (KBL b a Hb Hr))| exact (KBS b a' Hb Hr)].
    - intros a Ha HT. destruct (TSUB a HT) as [Hi|(b & Hb & Hr)].
      + unfold ihdr_rangeA in Hi. lia.
      + exact (proj1 (proj2 (KBL b a (LAI b Hb) Hr)) Ha).
    - intros j Hj HN E. pose proof (SLOTS j Hj) as SR. unfold slot_repA in SR. destruct SR as (_ & _ & SR).
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; [| | | | exact (HN eq_refl)].
      + destruct SR as (_ & _ & (b & Hb & Ew & Hn)). assert (0 <= zlength bs) by (unfold zlength; lia).
        destruct (KBL b (ab3_addr b) (PAI b Hb) ltac:(lia)) as (_ & _ & NA). lia.
      + destruct SR as (_ & _ & (b & Hb & Ew & Hn)). assert (0 <= zlength bs) by (unfold zlength; lia).
        destruct (KBL b (ab3_addr b) (PAI b Hb) ltac:(lia)) as (_ & _ & NA). lia.
      + destruct SR as ((b & Hb & Ew & Hn) & _).
        destruct (KBL b (ab3_addr b) (PAI b Hb) ltac:(lia)) as (_ & _ & NA). lia.
      + destruct SR as ((b & Hb & Ew & Hn) & _).
        destruct (KBL b (ab3_addr b) (PAI b Hb) ltac:(lia)) as (_ & _ & NA). lia.
  Qed.

  (** THE CLOSE AFTER A GRANTING CALL (U's pend_close): the opened invariant before the call at the grown arena list (at a
      fixed header map), the representation at the list before new_stream's grant, the call's facts, its grants and the
      new stream's representation at new_stream's payload -> the opened invariant over the pending representation *)
  Lemma pend_closeA : forall F RNG RNG' (d0 d d' : DS) s s' m m' c (blk : ablk3) LA0 LBL NL errv sp (o : zobj) n
      (nb : list (N * (aptrA * Z))) HA,
    actx_siteA F ->
    MemInvAo (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG d s m c (blk :: LA0) LBL errv ->
    LIBX m d0 (pws c) LA0 LBL HA -> d_t d0 = d_t d -> d_h d0 = d_h d -> d_blocks d0 = d_blocks d ->
    16 + 112 <= ab3_size blk ->
    ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F (blk :: LA0) LBL) sp a ->
       ~ A_copyCS.copyX (ab3_addr blk + 16) a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F (blk :: LA0) (NL ++ LBL)) m' -> psa_so s' = psa_so s ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
    vm_rel hp (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_h d' = d_h d ->
    d_blocks d' = nb ++ d_blocks d ->
    lbl_relA nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
    lib_payload (Some o) = true -> Permutation (map fst nb) (obj_blksA (Some o)) ->
    A_hputLS.srep_ofA srep_defA srep_infA m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA (ab3_addr blk + 16) o ->
    zt_slot_okA (d_t d) (A_hsiteS.hput_eA (kind_ofA (Some o)) o n) ->
    MemInvAo (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA o (ab3_addr blk + 16) n nb) hp AI glob_shzA
      F RNG' d' s' m' c (blk :: LA0) (NL ++ LBL) errv.
  Proof.
    intros F RNG RNG' d0 d d' s s' m m' c blk LA0 LBL NL errv sp o n nb HA AOK MO LX0 ET0 EH0 EB0 BSZ SPL SPS FPLE ZP
           HP' SOE AEF' MI' RT' ST' REL' WF' EAR ET EP EC EH EB LRn FRS LP PM SR ZO.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F (blk :: LA0) LBL) in HP.
    pose proof LX0 as (_ & _ & _ & _ & _ & LEN4 & _).
    assert (INC : incl (LBa F (blk :: LA0) LBL) (LBa F (blk :: LA0) (NL ++ LBL))).
    { unfold LBa. intros x Hx. apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [apply in_or_app; left| apply in_or_app; right; exact Hx].
      apply in_map_iff in Hx. destruct Hx as (b & <- & Hb). apply in_map.
      apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb|]. apply in_or_app; right.
      apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb|]. apply in_or_app; right.
      apply in_or_app; right; exact Hb. }
    assert (XB : forall a, A_copyCS.copyX (ab3_addr blk + 16) a ->
                 (ab3_addr blk + 16 <= a < ab3_addr blk + ab3_size blk)
                 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a).
    { intros a [Hs|Hh]; [left; unfold fp_strmA in Hs; lia| right; exact Hh]. }
    destruct (call_agreeA F RNG s blk LA0 LBL sp m m' (A_copyCS.copyX (ab3_addr blk + 16)) d0 (pws c) HA (ac_L F) RNG'
                (psa_m s') (LBa F (blk :: LA0) (NL ++ LBL)) AOK HP SPL ZP XB HP' INC LX0 ltac:(lia)) as (KP & TA & DW).
    unfold A_hputLS.lib_fpA in KP. rewrite ET0, EB0, EH0 in KP. rewrite ET0 in TA. rewrite EH0 in DW.
    assert (LRP : A_hputLS.librepPendA srep_defA srep_infA trepA tfpA o (ab3_addr blk + 16) n nb m' d' (pws c) (blk :: LA0)
                    (NL ++ LBL)).
    { assert (IA : in_lib_arenaA (blk :: LA0) (ab3_addr blk + 16) 112).
      { exists blk. split; [| split; [reflexivity| lia]].
        unfold A_hsiteS.pay_arenaA. cbn [length]. replace (S (length LA0) - 4)%nat with (S (length LA0 - 4)) by lia.
        cbn [firstn]. left. reflexivity. }
      assert (PVR : 0 < ab3_addr blk + 16 < 2^64).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ (to_ablock blk) HP
                      ltac:(apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity)) as (B0 & Bs & B1).
        pose proof (@ATOP_hi rc) as AH. destruct blk as [[pk Ak] nk].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size
             to_ablock fst snd] in B0, Bs, B1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0. unfold ab3_addr in *. cbn [fst snd] in *. lia. }
      assert (TA' : forall a, fp_strmA (ab3_addr blk + 16) a -> tfpA (d_t d) (blk :: LA0) HA a -> False).
      { intros a Ha HT. unfold fp_strmA in Ha. apply (TA a); [lia| exact HT]. }
      exact (PI m m' d d' (pws c) (blk :: LA0) LBL HA o (ab3_addr blk + 16) n nb NL LR KP LRn FRS LP PM IA PVR SR TA' DW ZO
               EH ET EB). }
    eapply (A_pendGA.minvc_close_callA (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA GS_ACI ACI_DSLC ACI_ERRNO
              ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG
              (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA o (ab3_addr blk + 16) n nb)
              F RNG RNG' d d' s s' m m' c (blk :: LA0) LBL NL errv sp (A_copyCS.copyX (ab3_addr blk + 16)));
      try eassumption.
    intros a Xa. destruct (XB a Xa) as [Hr|Hh]; [left| right; exact Hh].
    exists blk. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.head_in_lib_arenaA; cbn [length]; lia| exact Hr].
  Qed.

  (*         (the release path): the same close across an fpk call (a call that can free) *)
  Lemma pend_closeA_fpk : forall F RNG RNG' (d0 d d' : DS) s s' m m' c (blk : ablk3) LA0 LBL NL errv sp (o : zobj) n
      (nb : list (N * (aptrA * Z))) HA,
    actx_siteA F ->
    MemInvAo (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG d s m c (blk :: LA0) LBL errv ->
    LIBX m d0 (pws c) LA0 LBL HA -> d_t d0 = d_t d -> d_h d0 = d_h d -> d_blocks d0 = d_blocks d ->
    16 + 112 <= ab3_size blk ->
    ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F (blk :: LA0) LBL) sp a ->
       ~ A_copyCS.copyX (ab3_addr blk + 16) a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F (blk :: LA0) (NL ++ LBL)) m' -> psa_so s' = psa_so s ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
    vm_rel hp (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_h d' = d_h d ->
    d_blocks d' = nb ++ d_blocks d ->
    lbl_relA nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
    lib_payload (Some o) = true -> Permutation (map fst nb) (obj_blksA (Some o)) ->
    A_hputLS.srep_ofA srep_defA srep_infA m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA (ab3_addr blk + 16) o ->
    zt_slot_okA (d_t d) (A_hsiteS.hput_eA (kind_ofA (Some o)) o n) ->
    MemInvAo (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA o (ab3_addr blk + 16) n nb) hp AI glob_shzA
      F RNG' d' s' m' c (blk :: LA0) (NL ++ LBL) errv.
  Proof.
    intros F RNG RNG' d0 d d' s s' m m' c blk LA0 LBL NL errv sp o n nb HA AOK MO LX0 ET0 EH0 EB0 BSZ SPL SPS FPLE ZP
           HP' SOE AEF' MI' RT' ST' REL' WF' EAR ET EP EC EH EB LRn FRS LP PM SR ZO.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F (blk :: LA0) LBL) in HP.
    pose proof LX0 as (_ & _ & _ & _ & _ & LEN4 & _).
    assert (INC : incl (LBa F (blk :: LA0) LBL) (LBa F (blk :: LA0) (NL ++ LBL))).
    { unfold LBa. intros x Hx. apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [apply in_or_app; left| apply in_or_app; right; exact Hx].
      apply in_map_iff in Hx. destruct Hx as (b & <- & Hb). apply in_map.
      apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb|]. apply in_or_app; right.
      apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb|]. apply in_or_app; right.
      apply in_or_app; right; exact Hb. }
    assert (XB : forall a, A_copyCS.copyX (ab3_addr blk + 16) a ->
                 (ab3_addr blk + 16 <= a < ab3_addr blk + ab3_size blk)
                 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a).
    { intros a [Hs|Hh]; [left; unfold fp_strmA in Hs; lia| right; exact Hh]. }
    destruct (call_agreeA F RNG s blk LA0 LBL sp m m' (A_copyCS.copyX (ab3_addr blk + 16)) d0 (pws c) HA (ac_L F) RNG'
                (psa_m s') (LBa F (blk :: LA0) (NL ++ LBL)) AOK HP SPL ZP XB HP' INC LX0 ltac:(lia)) as (KP & TA & DW).
    unfold A_hputLS.lib_fpA in KP. rewrite ET0, EB0, EH0 in KP. rewrite ET0 in TA. rewrite EH0 in DW.
    assert (LRP : A_hputLS.librepPendA srep_defA srep_infA trepA tfpA o (ab3_addr blk + 16) n nb m' d' (pws c) (blk :: LA0)
                    (NL ++ LBL)).
    { assert (IA : in_lib_arenaA (blk :: LA0) (ab3_addr blk + 16) 112).
      { exists blk. split; [| split; [reflexivity| lia]].
        unfold A_hsiteS.pay_arenaA. cbn [length]. replace (S (length LA0) - 4)%nat with (S (length LA0 - 4)) by lia.
        cbn [firstn]. left. reflexivity. }
      assert (PVR : 0 < ab3_addr blk + 16 < 2^64).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ (to_ablock blk) HP
                      ltac:(apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity)) as (B0 & Bs & B1).
        pose proof (@ATOP_hi rc) as AH. destruct blk as [[pk Ak] nk].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size
             to_ablock fst snd] in B0, Bs, B1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0. unfold ab3_addr in *. cbn [fst snd] in *. lia. }
      assert (TA' : forall a, fp_strmA (ab3_addr blk + 16) a -> tfpA (d_t d) (blk :: LA0) HA a -> False).
      { intros a Ha HT. unfold fp_strmA in Ha. apply (TA a); [lia| exact HT]. }
      exact (PI m m' d d' (pws c) (blk :: LA0) LBL HA o (ab3_addr blk + 16) n nb NL LR KP LRn FRS LP PM IA PVR SR TA' DW ZO
               EH ET EB). }
    eapply (A_pendGA.minvc_close_callA_fpk (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA GS_ACI ACI_DSLC ACI_ERRNO
              ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG
              (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA o (ab3_addr blk + 16) n nb)
              F RNG RNG' d d' s s' m m' c (blk :: LA0) LBL NL errv sp (A_copyCS.copyX (ab3_addr blk + 16)));
      try eassumption.
    intros a Xa. destruct (XB a Xa) as [Hr|Hh]; [left| right; exact Hh].
    exists blk. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.head_in_lib_arenaA; cbn [length]; lia| exact Hr].
  Qed.

  (** the representation reads only its footprint (U's lrx_frame, from the stream and table frame laws) *)
  Hypothesis SDF : SREP_DEF_FRAME_A srep_defA.
  Hypothesis SIF : SREP_INF_FRAME_A srep_infA.
  Hypothesis TRF : TREP_FRAME_A trepA tfpA.

  Lemma librepAx_keepA : forall m m' d ps LA LBL HA, LIBX m d ps LA LBL HA ->
    keepsA m m' (A_hputLS.lib_fpA tfpA d ps LA LBL HA) -> LIBX m' d ps LA LBL HA.
  Proof.
    intros m m' d ps LA LBL HA LX KP.
    destruct LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    assert (KS : forall a, statics_rngA a -> m' (Mem.wa a) = m (Mem.wa a)).
    { intros a Ha. assert (R : 0 <= a < 2^64) by (unfold statics_rngA in Ha; lia).
      exact (proj1 (KP a R (or_introl Ha))). }
    assert (RCK : forall A0 cs, rw_cells psegs m A0 cs -> (forall a, A0 <= a < A0 + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                  rw_cells psegs m' A0 cs).
    { intros A0 cs RC HR. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact RC|].
      intros a Ha. apply KS. apply HR. exact Ha. }
    split; [split|].
    { destruct STA as ((armed & AR & C1) & (w1 & C2) & (w2 & C3) & (w3 & C4) & (w4 & C5)).
      split; [exists armed; split; [exact AR| apply (RCK _ _ C1); intros a Ha; cbn in Ha; unfold statics_rngA; lia]|].
      split; [exists w1; apply (RCK _ _ C2); intros a Ha; cbn in Ha; unfold statics_rngA; lia|].
      split; [exists w2; apply (RCK _ _ C3); intros a Ha; cbn in Ha; unfold statics_rngA; lia|].
      split; [exists w3; apply (RCK _ _ C4); intros a Ha; cbn in Ha; unfold statics_rngA; lia|].
      exists w4; apply (RCK _ _ C5); intros a Ha; cbn in Ha; unfold statics_rngA; lia. }
    { unfold fa_ready1A in *. apply (RCK _ _ FR1). intros a Ha. cbn in Ha. unfold statics_rngA. lia. }
    split; [split|].
    { apply (TRF m m' (d_t d) LA HA TR). intros a Ha Ht. apply KP; [exact Ha| right; left; exact Ht]. }
    { intros i Hi. pose proof (SLOTS i Hi) as SR. unfold slot_repA in SR |- *.
      destruct SR as (K1 & K2 & SR). split; [exact K1|]. split; [exact K2|].
      assert (KF : forall a, 0 <= a < 2^64 -> slot_fpA (bmapA (d_blocks d) LBL) (nth i ps 0) (nth i (d_h d) h_empty) a ->
                   m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
      { intros a Ha Hs. apply KP; [exact Ha| right; right; exists i; split; [exact Hi| exact Hs]]. }
      unfold slot_fpA in KF.
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; [| | | | exact I].
      - destruct SR as (Hn & BA & IA). split; [exact Hn|]. split; [| exact IA].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact BA|]. intros j Hj.
        unfold to_bytes in Hj. rewrite length_map in Hj. pose proof BA as (B0 & B1 & _).
        unfold to_bytes in B1. rewrite length_map in B1.
        destruct (KF (nth i ps 0 + Z.of_nat j) ltac:(lia) ltac:(unfold zlength; lia)) as [E _].
        unfold mrd. rewrite E. reflexivity.
      - destruct SR as (Hn & BA & IA). split; [exact Hn|]. split; [| exact IA].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact BA|]. intros j Hj.
        unfold to_bytes in Hj. rewrite length_map in Hj. pose proof BA as (B0 & B1 & _).
        unfold to_bytes in B1. rewrite length_map in B1.
        destruct (KF (nth i ps 0 + Z.of_nat j) ltac:(lia) ltac:(unfold zlength; lia)) as [E _].
        unfold mrd. rewrite E. reflexivity.
      - destruct SR as (IA & SRp). split; [exact IA|]. apply (SDF m m' _ HA _ z ds SRp). intros a Ha Hs. exact (KF a Ha Hs).
      - destruct SR as (IA & SRp). split; [exact IA|]. apply (SIF m m' _ HA _ z st SRp). intros a Ha Hs. exact (KF a Ha Hs). }
    repeat (split; [assumption|]). exact BTA.
  Qed.

  (** the D-state frame of the representation at a fixed header map (LIB_LAWS_AH's ll_vmA) *)
  Hypothesis LVM : forall HA m (d d' : DS) ps LA LBL, LIBX m d ps LA LBL HA -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIBX m d' ps LA LBL HA.

  (** THE CLOSE AFTER A FAILED GRANTING CALL (U's plain_close): no grant; the destination's payload may hold the source's
      z_stream (deflateCopy writes it before its allocation), which no slot names -> the opened invariant at the
      representation before the call *)
  Lemma plain_closeA : forall F RNG RNG' (d0 d d' : DS) s s' m m' c (blk : ablk3) LA0 LBL errv sp HA,
    actx_siteA F ->
    MemInvAo (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG d s m c (blk :: LA0) LBL errv ->
    LIBX m d0 (pws c) LA0 LBL HA -> d_t d0 = d_t d -> d_h d0 = d_h d -> d_blocks d0 = d_blocks d ->
    16 + 112 <= ab3_size blk ->
    ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F (blk :: LA0) LBL) sp a ->
       ~ A_copyCS.copyX (ab3_addr blk + 16) a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F (blk :: LA0) ([] ++ LBL)) m' -> psa_so s' = psa_so s ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
    vm_rel hp (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_h d' = d_h d ->
    d_blocks d' = d_blocks d ->
    MemInvAo (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG' d' s' m' c (blk :: LA0) ([] ++ LBL) errv.
  Proof.
    intros F RNG RNG' d0 d d' s s' m m' c blk LA0 LBL errv sp HA AOK MO LX0 ET0 EH0 EB0 BSZ SPL SPS FPLE ZP
           HP' SOE AEF' MI' RT' ST' REL' WF' EAR ET EP EC EH EB.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F (blk :: LA0) LBL) in HP.
    assert (INC : incl (LBa F (blk :: LA0) LBL) (LBa F (blk :: LA0) ([] ++ LBL))) by (intros x Hx; exact Hx).
    assert (XB : forall a, A_copyCS.copyX (ab3_addr blk + 16) a ->
                 (ab3_addr blk + 16 <= a < ab3_addr blk + ab3_size blk)
                 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a).
    { intros a [Hs|Hh]; [left; unfold fp_strmA in Hs; lia| right; exact Hh]. }
    destruct (call_agreeA F RNG s blk LA0 LBL sp m m' (A_copyCS.copyX (ab3_addr blk + 16)) d0 (pws c) HA (ac_L F) RNG'
                (psa_m s') (LBa F (blk :: LA0) ([] ++ LBL)) AOK HP SPL ZP XB HP' INC LX0 ltac:(lia)) as (KP & _ & _).
    unfold A_hputLS.lib_fpA in KP. rewrite ET0, EB0, EH0 in KP.
    assert (LR' : librepAH srep_defA srep_infA trepA tfpA HA m' d' (pws c) (blk :: LA0) ([] ++ LBL)).
    { unfold librepAH. cbn [app]. apply (LVM HA m' d d' (pws c) (blk :: LA0) LBL); [| exact EH| exact ET| exact EB| exact EAR].
      apply (librepAx_keepA m m' d (pws c) (blk :: LA0) LBL HA LR). exact KP. }
    eapply (A_pendGA.minvc_close_callA (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA GS_ACI ACI_DSLC ACI_ERRNO
              ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG
              (librepAH srep_defA srep_infA trepA tfpA HA)
              F RNG RNG' d d' s s' m m' c (blk :: LA0) LBL [] errv sp (A_copyCS.copyX (ab3_addr blk + 16)));
      try eassumption.
    intros a Xa. destruct (XB a Xa) as [Hr|Hh]; [left| right; exact Hh].
    pose proof LX0 as (_ & _ & _ & _ & _ & LEN4 & _).
    exists blk. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.head_in_lib_arenaA; cbn [length]; lia| exact Hr].
  Qed.

  (*         (the release path): the same close across an fpk call (a call that can free) *)
  Lemma plain_closeA_fpk : forall F RNG RNG' (d0 d d' : DS) s s' m m' c (blk : ablk3) LA0 LBL errv sp HA,
    actx_siteA F ->
    MemInvAo (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG d s m c (blk :: LA0) LBL errv ->
    LIBX m d0 (pws c) LA0 LBL HA -> d_t d0 = d_t d -> d_h d0 = d_h d -> d_blocks d0 = d_blocks d ->
    16 + 112 <= ab3_size blk ->
    ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F (blk :: LA0) LBL) sp a ->
       ~ A_copyCS.copyX (ab3_addr blk + 16) a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F (blk :: LA0) ([] ++ LBL)) m' -> psa_so s' = psa_so s ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
    vm_rel hp (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_h d' = d_h d ->
    d_blocks d' = d_blocks d ->
    MemInvAo (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG' d' s' m' c (blk :: LA0) ([] ++ LBL) errv.
  Proof.
    intros F RNG RNG' d0 d d' s s' m m' c blk LA0 LBL errv sp HA AOK MO LX0 ET0 EH0 EB0 BSZ SPL SPS FPLE ZP
           HP' SOE AEF' MI' RT' ST' REL' WF' EAR ET EP EC EH EB.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F (blk :: LA0) LBL) in HP.
    assert (INC : incl (LBa F (blk :: LA0) LBL) (LBa F (blk :: LA0) ([] ++ LBL))) by (intros x Hx; exact Hx).
    assert (XB : forall a, A_copyCS.copyX (ab3_addr blk + 16) a ->
                 (ab3_addr blk + 16 <= a < ab3_addr blk + ab3_size blk)
                 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a).
    { intros a [Hs|Hh]; [left; unfold fp_strmA in Hs; lia| right; exact Hh]. }
    destruct (call_agreeA F RNG s blk LA0 LBL sp m m' (A_copyCS.copyX (ab3_addr blk + 16)) d0 (pws c) HA (ac_L F) RNG'
                (psa_m s') (LBa F (blk :: LA0) ([] ++ LBL)) AOK HP SPL ZP XB HP' INC LX0 ltac:(lia)) as (KP & _ & _).
    unfold A_hputLS.lib_fpA in KP. rewrite ET0, EB0, EH0 in KP.
    assert (LR' : librepAH srep_defA srep_infA trepA tfpA HA m' d' (pws c) (blk :: LA0) ([] ++ LBL)).
    { unfold librepAH. cbn [app]. apply (LVM HA m' d d' (pws c) (blk :: LA0) LBL); [| exact EH| exact ET| exact EB| exact EAR].
      apply (librepAx_keepA m m' d (pws c) (blk :: LA0) LBL HA LR). exact KP. }
    eapply (A_pendGA.minvc_close_callA_fpk (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA GS_ACI ACI_DSLC ACI_ERRNO
              ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG
              (librepAH srep_defA srep_infA trepA tfpA HA)
              F RNG RNG' d d' s s' m m' c (blk :: LA0) LBL [] errv sp (A_copyCS.copyX (ab3_addr blk + 16)));
      try eassumption.
    intros a Xa. destruct (XB a Xa) as [Hr|Hh]; [left| right; exact Hh].
    pose proof LX0 as (_ & _ & _ & _ & _ & LEN4 & _).
    exists blk. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.head_in_lib_arenaA; cbn [length]; lia| exact Hr].
  Qed.
End PendCloseA.
