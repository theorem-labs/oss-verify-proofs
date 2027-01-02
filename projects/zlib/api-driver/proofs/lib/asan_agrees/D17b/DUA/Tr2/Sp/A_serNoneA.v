(*                        (                , for           ): D17b/DUA/Tr2/Sp/A_serNoneA.v, r2 EDITION. ArmStmtA's
   ser_none_stmtA (the contract, unchanged): dsl_serialize's default case (a live slot without a payload: a0 := 1, S and
   the state kept), over the r2 frame wrapper A_serWrapA.ser_wrapA (both frames). Base:         D17b/DUA/Sp/A_serNoneA
   (11-15). WHAT DIFFERS FROM 11-15:
   (1) the Section hypotheses are A_serWrapA's r2 ones: HSM1 (FrameOccAnyA.stack_malloc_any6a AHEAPa 1) where 11-15 had
       HSM0 (FrameOccA.stack_malloc_occ6a AHEAPa 0), and ACI_BUFH / ACI_RSEG in the placed PenvKeepA's r2 forms;
       LR_KINDS and every other one are 11-15's word for word;
   (2) r2 code route (OTHER via + 0x2b4): r2's dispatch sends any other kind to OTHER (f_dsl_serialize + 0x2b4:
       li a0,1 ; j the epilogue + 0x7cc), where 11-15's default case went to the epilogue itself: ser_otherA walks those
       two instructions (a proof step, not a contract change;                     );
   (3) the body meets ser_bodyA's r2 form (nothing written: the hand-back is the dispatch's state).
   The statements ser_none_stmtA20d / ser_noneA / ser_noneA_stmt are 11-15's word for word. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA FrameOccA RtCellsA FrameA FrameOccAnyA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serEntA A_serRelA A_serWrapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* the footprint kit, for OTHER's two steps *)

Section SerOtherA.
  Context {rc : runConstT}.

  (** OTHER (+ 0x2b4): li a0,1 ; j the epilogue (A_serRelA.A_SER_REL, + 0x7cc) *)
  Lemma ser_otherA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_serRelA.A_SER_REL) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_serEntA.A_SER_OTHER) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros K. unfold A_serEntA.A_SER_OTHER, A_serRelA.A_SER_REL in *.
    zstep. zstep. exact K.
  Qed.
End SerOtherA.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section SerNoneA.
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
  (** the library kinds (arm_machA's lr_kindsA; 11-15's, word for word) *)
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = DslZlib.K_DEF <-> exists z ds, h_p e = Some (DslZlib.ZO_def z ds))
      /\ (h_kind e = DslZlib.K_INF <-> exists z st, h_p e = Some (DslZlib.ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = DslZlib.K_RAW <-> exists bs, h_p e = Some (DslZlib.ZO_raw bs))
      /\ (h_kind e = DslZlib.K_ZBUF <-> exists bs, h_p e = Some (DslZlib.ZO_zbuf bs)).

  (** ArmStmtA's ser_none_stmtA itself, premise for premise (11-15's, word for word) *)
  Definition ser_none_stmtA20d : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (c : vmc)
           (i : N) (kind n : Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d s m c -> dinv d -> S_cells0A m F ->
      ac_sp F = ac_s1 F + A_TRF_SIZE -> S_A F + 20 <= ac_ab F -> S_A F + 20 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F) ->
      shz0 psegs m (S_A F) 20 -> shw psegs m (S_A F) 20 ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := kind; h_p := None; h_n := n |} -> kind <> 0 ->
      sp = wz (ac_s1 F) -> gp = wz (ac_gp F) -> tp = wz RATP_A ->
      (ra = wz A_SER_RA_SNAP \/ ra = wz A_SER_RA_OBJ) ->
      a0 = wz kind -> a1 = wz (nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (S_A F) -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG
          (ser_none_postA librep hp AI glob_shzA F RNG m d s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz AddrA.f_dsl_serialize) fc None m (seg_rom psegs)).

  Lemma ser_noneA : ser_none_stmtA20d.
  Proof.
    intros F RNG d s c i kind n ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 FR fc m AOK FP MO DI SC0 S1E SAB STP SZS SWS HI NTH K0 -> -> -> RA -> -> -> -> FRM.
    (* the kind: a live slot's kind is at most 64 (vm_wf), and a payload-less one is none of the library kinds *)
    pose proof MO as MO1. apply MemInvAc_iff in MO1. destruct MO1 as (LA & LBL & errv & MOo).
    pose proof MOo as (V & REL & WF & CH & SCR & HP & LR & _).
    assert (INE : In {| h_kind := kind; h_p := None; h_n := n |} (d_h d)).
    { rewrite <- NTH, nthN_nth. apply nth_In. pose proof (vw_h_len _ WF) as HL. lia. }
    pose proof (vw_h _ WF) as VH64. rewrite Forall_forall in VH64. pose proof (VH64 _ INE) as (KB & _).
    cbn [h_kind] in KB.
    pose proof (LR_KINDS m d _ _ _ _ LR INE) as (KD & KI & _ & _ & KR & KZ).
    cbn [h_kind h_p] in KD, KI, KR, KZ.
    assert (KN : kind <> 1 /\ kind <> 2 /\ kind <> 3 /\ kind <> 4).
    { unfold DslZlib.K_DEF, DslZlib.K_INF, DslZlib.K_RAW, DslZlib.K_ZBUF in *.
      repeat split; intros ->;
        first [ destruct (proj1 KR eq_refl) as (? & E) | destruct (proj1 KZ eq_refl) as (? & E)
              | destruct (proj1 KD eq_refl) as (? & ? & E) | destruct (proj1 KI eq_refl) as (? & ? & E) ];
        discriminate E. }
    destruct KN as (KN1 & KN2 & KN3 & KN4).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_mono.
    { eapply A_serWrapA.ser_wrapA with (cs := [C8 (wz fnv_basis); C8 (wz 0); C4 (wz 0)]) (r := 1) (kind := kind);
        try eassumption.
      - lia.
      - reflexivity.
      - (* the body: the dispatch's OTHER case, a0 := 1, to the epilogue; nothing written *)
        intros Q LA' LBL' errv' m2 Fk L0 sp0 LB2 y1 y5 y6 y7 z12 z13 z14 z15 z16 y17 y28 y29 y30 y31 FRG
               MO' KEEP2 FRM' HA2 MI2 SC2 SZS2 ST2 SZ2 GL SHP K.
        eapply (A_serEntA.ser_dispA Q RNG kind); [lia | intros [E|E]; exfalso; lia | intros E; exfalso; lia
                                                 | intros E; exfalso; lia |].
        intros _. apply ser_otherA.
        eapply K; [apply munch_refl| apply wmono_refl| exact MI2| exact SC2| exact ST2| exact (fun H => H)| exact SHP]. }
    intros ms' Hm. exact Hm.
  Qed.

  (** the same, as ArmStmtA states it *)
  Lemma ser_noneA_stmt : ser_none_stmtA librep hp AI glob_shzA.
  Proof. exact ser_noneA. Qed.
End SerNoneA.
