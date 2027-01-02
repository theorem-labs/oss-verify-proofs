(*                        (                , for           ): D17b/DUA/Tr2/Sp/A_serRawA.v, r2 EDITION. ArmStmtA's
   ser_stmtA for K_RAW and K_ZBUF (the contract, unchanged), over the r2 frame wrapper A_serWrapA.ser_wrapA (both
   frames) and the r2 bytes loop A_serBytesA.ser_bytesA (RAWZ, register / pc relabel of 11-15's,            OK).
   Base:         D17b/DUA/Sp/A_serRawA (11-15). WHAT DIFFERS FROM 11-15:
   (1) the Section hypotheses are A_serWrapA's r2 ones: HSM1 (FrameOccAnyA.stack_malloc_any6a AHEAPa 1, r2's
       __asan_stack_malloc_1 with both outcomes) where 11-15 had HSM0 (FrameOccA.stack_malloc_occ6a AHEAPa 0), and
       ACI_BUFH / ACI_RSEG in the placed PenvKeepA's r2 forms; LR_BYTES and every other one are 11-15's word for word;
   (2) the body meets ser_bodyA's r2 form: the payload block is found in the frame's heap list LB2 of either frame, and
       the bytes loop's post (S written) is carried to ser_bodyA's hand-back (its six windows, the stack below sp0, the
       8192-byte zero shadow, the locals' shadow pattern).
   The statements ser_stmtA20d / ser_rawA / ser_zbufA / ser_rawA_stmt / ser_zbufA_stmt are 11-15's word for word. *)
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
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA FrameOccA RtCellsA FrameA FrameOccAnyA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ArmFrameA ShadowKitA A_serEntA A_serRelA A_serBytesA A_serWrapA ASpMach.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** the payload's bytes read back as the stream (dinv's di_bytes: they are bytes) *)
Lemma map_unsigned_to_bytesA : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  unfold to_bytes. induction l as [|b l IH]; intros H; [reflexivity|].
  inversion H as [|? ? Hb Hl]; subst. cbn [map]. rewrite IH by exact Hl. f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. apply Z.mod_small. lia.
Qed.

Section SerRawA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  (** A_serWrapA's laws (its r2 Section hypotheses, word for word) *)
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
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdout__buf + 0x428) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  Hypothesis HSM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccAnyA.stack_malloc_any6a AHEAPa 1.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.
  (** the K_RAW / K_ZBUF payloads (arm_machA's lr_bytesA; 11-15's, word for word) *)
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = DslZlib.ZO_raw bs \/ o = DslZlib.ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arenaA LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.

  (** ArmStmtA's ser_stmtA itself, premise for premise (11-15's, word for word) *)
  Definition ser_stmtA20d (kind : Z) (streamf : DS -> zobj -> Z -> option (list Z)) : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (c : vmc)
           (i : N) (o : zobj) (n : Z) (stream : list Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d s m c -> dinv d -> S_cells0A m F ->
      ac_sp F = ac_s1 F + A_TRF_SIZE -> S_A F + 20 <= ac_ab F -> S_A F + 20 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F) ->
      shz0 psegs m (S_A F) 20 -> shw psegs m (S_A F) 20 ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |} -> streamf d o n = Some stream ->
      sp = wz (ac_s1 F) -> gp = wz (ac_gp F) -> tp = wz RATP_A ->
      (ra = wz A_SER_RA_SNAP \/ ra = wz A_SER_RA_OBJ) ->
      a0 = wz kind -> a1 = wz (nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (S_A F) -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG
          (ser_postA librep hp AI glob_shzA F RNG m stream d s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz AddrA.f_dsl_serialize) fc None m (seg_rom psegs)).

  Lemma ser_bytes_kindA : forall kind, kind = DslZlib.K_RAW \/ kind = DslZlib.K_ZBUF ->
    ser_stmtA20d kind OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Proof.
    intros kind HK F RNG d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 t3 t4 t5 t6 FR fc m AOK FP MO DI SC0 S1E SAB STP SZS SWS HI NTH SF -> -> -> RA -> -> -> -> FRM.
    assert (KK : kind = 1 \/ kind = 2) by (unfold DslZlib.K_RAW, DslZlib.K_ZBUF in HK; exact HK).
    (* the payload object: a byte list, the stream itself *)
    assert (OB : o = DslZlib.ZO_raw stream \/ o = DslZlib.ZO_zbuf stream).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMach.ser_bytes_streamfA in SF.
      destruct o; try discriminate SF; injection SF as <-; auto. }
    assert (HPO : h_p (nthN i (d_h d) h_empty) = Some o) by (rewrite NTH; reflexivity).
    pose proof DI as [DWF _ _ _ DBY _].
    assert (INE : In (nthN i (d_h d) h_empty) (d_h d)).
    { rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ DWF) as HL. lia. }
    assert (BR : Forall (fun b => 0 <= b < 256) stream).
    { rewrite Forall_forall in DBY.
      apply (DBY _ INE stream). rewrite HPO. destruct OB as [-> | ->]; [left| right]; reflexivity. }
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof FP as (RSTK & RSTKS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in LOS.
    pose proof S1E as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (SEQ : S_A F = ac_s1 F + 568) by (unfold S_A, A_S_OFF; reflexivity).
    set (cs := [C8 (wz (fnv64 (firstn (Z.to_nat 4194304) stream))); C8 (wz (zlength (firstn (Z.to_nat 4194304) stream)));
                C4 (wz (if zlength stream <=? 4194304 then 0 else 1))]).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_mono.
    { eapply A_serWrapA.ser_wrapA with (cs := cs) (r := 0) (kind := kind); try eassumption.
    - lia.
    - reflexivity.
    - (* the body: the dispatch's bytes branch, then the bytes *)
      intros Q LA LBL errv m2 Fk L0 sp0 LB2 y1 y5 y6 y7 z12 z13 z14 z15 z16 y17 y28 y29 y30 y31 FRG
             MO' KEEP2 FRM' HA2 MI2 SC2 SZS2 ST2 SZ2 GL SHP K.
      pose proof MO' as (V & REL & WF & CH & SCR & HP & LR & _).
      fold (LBa F LA LBL) in HP.
      destruct (LR_BYTES m d (pws c) LA LBL i o stream LR HI HPO OB) as (HN & PB & p & A & t & INA & PA & PT).
      rewrite NTH in HN. cbn [h_n] in HN.
      set (P := nthN i (pws c) 0) in *.
      (* the payload's block is in the frame's heap list, in either frame *)
      assert (INL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A t) (LBa F LA LBL)).
      { apply (In_LBa_l F LA LBL (p, A, t)). apply in_or_app; right; apply in_or_app; left.
        apply In_lib_arenaA. exact INA. }
      assert (INB2 : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A t) LB2).
      { destruct FRM' as [(_ & _ & _ & ->)|(_ & _ & _ & _ & ->)]; [exact INL| right; exact INL]. }
      (* sp0 and L0: below target_run's frame; L0's shadow below the stack *)
      assert (SP0B : ac_s1 F - 256 <= sp0 <= ac_s1 F - 160) by (destruct FRM' as [(_ & E1 & E2 & _)|(_ & _ & E2 & _)]; lia).
      assert (L0B : 0 <= shadow_of L0 /\ shadow_of L0 + 12 <= ac_lo F).
      { destruct FRM' as [(_ & -> & _ & _)|(_ & -> & _ & ABK0 & _)].
        - rewrite shadow_of_div. unfold SHB. clear - ALO LOS ESPn AL AH SPAB AB47. Z.div_mod_to_equations. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in ABK0.
          change (2 ^ (6 + 1)) with 128 in ABK0.
          rewrite shadow_of_div. unfold SHB. clear - ABK0 ALO AL AH. Z.div_mod_to_equations. lia. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A t HA2 INB2)
        as (NB & (ABK & N0 & ATP & A16) & RA0 & RSH & ASH & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABK.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
        as (_ & TOPA & TOP47 & _).
      assert (LENs : Z.of_nat (length stream) = n) by (unfold zlength in HN; lia).
      (* the dispatch: kind 1 or 2 *)
      eapply (A_serEntA.ser_dispA Q RNG kind); [lia| intros _| intros E; exfalso; lia| intros E; exfalso; lia
                                               | intros E; exfalso; lia].
      (* the bytes *)
      eapply (A_serBytesA.ser_bytesA Q RNG (S_A F) (Z.shiftr (S_A F) 3 + SHB) P n [] 0 (to_bytes stream) m2).
      + rewrite SEQ. clear - A32 ESPn. Z.div_mod_to_equations. lia.
      + unfold HIGHMEM_LO. lia.
      + lia.
      + reflexivity.
      + rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB. clear - SEQ ALO LOS ESPn AL AH SPAB AB47.
        Z.div_mod_to_equations. lia.
      + lia.
      + lia.
      + left. lia.
      + unfold to_bytes. rewrite length_map. exact LENs.
      + change (zlength (@nil Z)) with 0. lia.
      + intros NP. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShzHeapA.shz_of_ablock_any psegs m2 A t P n ASH); lia.
      + exact MI2.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact PB|].
        intros j Hj. unfold to_bytes in Hj. rewrite length_map in Hj. unfold mrd.
        rewrite (KEEP2 (P + Z.of_nat j)); [reflexivity| lia|].
        right; right; left. exists (p, A, t).
        split; [apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact INA|].
        unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      + unfold shz0, u8ro, shadow_of in SZS2.
        replace (nshz (S_A F) 20) with 3%nat in SZS2; [exact SZS2|].
        unfold nshz. replace (Z.shiftr (S_A F + 20 - 1) 3 - Z.shiftr (S_A F) 3 + 1) with 3; [reflexivity|].
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite SEQ. clear - A32 ESPn. Z.div_mod_to_equations. lia.
      + exact SC2.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| lia| lia].
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTKS| |];
          unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          clear - SEQ ALO LOS ESPn A32 AL AH SPAB AB47 STP TOPA TOP47; Z.div_mod_to_equations; lia.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA0| lia| lia].
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RSH.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSH| |];
          unfold nshz, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.
      + (* the bytes' post (S written) is the body's hand-back *)
        intros mb y5' y11' y12' y13' y14' y15' y16' y17' y19' y20' y22' MUb WMb MIb SCb.
        assert (SC3 : rw_cells psegs mb (S_A F) cs).
        { rewrite (map_unsigned_to_bytesA stream BR) in SCb.
          exact (A_serBytesA.ser_cells_conv0A_K (Z.to_nat 4194304) mb (S_A F) stream n (Z2Nat.id 4194304 ltac:(lia)) LENs SCb). }
        eapply K.
        * eapply munch_weaken; [| exact MUb]. intros x O. cbn [outside] in O |- *.
          destruct O as (_ & _ & O3 & _). exact (conj O3 I).
        * exact WMb.
        * exact MIb.
        * exact SC3.
        * eapply (stk_transport psegs _ m2 mb (ac_lo F) sp0 ST2 MUb WMb).
          intros x Hx. left. cbn [outside]. split; [| exact I]. lia.
        * intros Z2. unfold stk_shz0, shz0, u8ro in Z2 |- *.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact Z2| exact MUb|].
          intros j Hj. rewrite repeat_length in Hj. cbn [outside]. split; [| exact I].
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serBytesA.nshz_valB (sp0 - 8192) 8192
                        ltac:(lia) ltac:(lia)) as NV.
          rewrite shadow_of_div. clear - Hj NV SP0B SEQ ALO LOS ESPn AL AH SPAB AB47. unfold SHB.
          Z.div_mod_to_equations. lia.
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact SHP| exact MUb|].
          intros x Hx. unfold A_serEntA.ser_shpatA in Hx. cbn [map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
          cbn [outside]. split; [| exact I]. clear - Hx L0B SEQ ALO LOS ESPn. lia. }
    intros ms' Hm. exact Hm.
  Qed.

  Lemma ser_rawA : ser_stmtA20d DslZlib.K_RAW OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Proof. apply ser_bytes_kindA. left. reflexivity. Qed.
  Lemma ser_zbufA : ser_stmtA20d DslZlib.K_ZBUF OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Proof. apply ser_bytes_kindA. right. reflexivity. Qed.

  (** the two, as ArmStmtA states them *)
  Lemma ser_rawA_stmt : ser_stmtA librep hp AI glob_shzA DslZlib.K_RAW
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Proof. exact ser_rawA. Qed.
  Lemma ser_zbufA_stmt : ser_stmtA librep hp AI glob_shzA DslZlib.K_ZBUF
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Proof. exact ser_zbufA. Qed.
End SerRawA.
