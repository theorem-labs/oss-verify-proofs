(* reloc14 b03244161148432b3cd1081c7cc9d1a3 *)
(*         (ASan arm 12's DCOPY, layer C, r0           ): ONE ZALLOC HOOK STEP of deflateCopy's replay over
   A_dcMidC.midC, the form the five calls (state, window, prev, head, pending_buf) share:             's
   ZdInitHookA1.hook_stepA at the hook's sp = sp - 208 (zlib 1.4), the caller's cells (in a block of the heap list or in deflateCopy's
   frame) carried across, then A_dcMidC.inv_hookC: the grant (if any) in front of the invariant's list. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitHookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdInitLibA ZdInitHookA1 ZdEndA2 A_dcMidC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).

(** a caller's cell entry: its cells at [mk], in a block of the list or in deflateCopy's frame (at or above sp - 208) *)
Definition clC (NL : list ablk3) (sp : Z) (mk : mem) (c : Z * list cell) : Prop :=
  rw_cells psegs mk (fst c) (snd c)
  /\ ((exists k, In k NL /\ ab3_addr k <= fst c /\ fst c + Z.of_nat (cells_size (snd c)) <= ab3_addr k + ab3_size k)
      \/ (sp - 208 <= fst c /\ fst c + Z.of_nat (cells_size (snd c)) <= 2^47)).

Lemma clC_weaken : forall NL NL' sp (mk : mem) CL, (forall k, In k NL -> In k NL') ->
  Forall (clC NL sp mk) CL -> Forall (clC NL' sp mk) CL.
Proof.
  intros NL NL' sp mk CL INC F. eapply Forall_impl; [| exact F]. intros c (RW & [(k & IK & K1 & K2)|X]).
  - split; [exact RW|]. left. exists k. split; [exact (INC k IK)| lia].
  - split; [exact RW| right; exact X].
Qed.

(** after a step: the same entries at [m'], with the step's blocks in front *)
Lemma clC_step : forall NL NLg sp (mk m' : mem) CL,
  Forall (clC NL sp mk) CL -> Forall (fun c => rw_cells psegs m' (fst c) (snd c)) CL ->
  Forall (clC (NLg ++ NL) sp m') CL.
Proof.
  intros NL NLg sp mk m' CL F F'. induction CL as [|c CL IH]; [constructor|].
  apply Forall_cons_iff in F as [(_ & B) F]. apply Forall_cons_iff in F' as [RW F'].
  constructor; [| exact (IH F F')]. split; [exact RW|].
  destruct B as [(k & IK & K1 & K2)|X]; [left; exists k; split; [apply in_or_app; right; exact IK| lia]| right; exact X].
Qed.

(** an optional grant's body as a cell entry (ZdInitMidA1.oclA) *)
Definition oclC (o : option (aptrA * Z * list byte)) (n : nat) : list (Z * list cell) :=
  match o with Some (_, A, b) => [(A + 32, [CB n b])] | None => [] end.

Lemma ocl_entryC : forall (m : mem) NL sp (o : option (aptrA * Z * list byte)) n,
  ZdInitLibA.obodyA m o n ->
  (forall p A b, o = Some (p, A, b) -> In (p, A, 32 + Z.of_nat n) NL) ->
  Forall (clC NL sp m) (oclC o n).
Proof.
  intros m NL sp [[[p A] b]|] n OB IN; cbn [oclC]; [| constructor].
  destruct OB as [RW _]. constructor; [| constructor]. split; [exact RW|].
  left. exists (p, A, 32 + Z.of_nat n). split; [exact (IN p A b eq_refl)|].
  unfold ab3_addr, ab3_size. cbn [fst snd cells_size csize]. lia.
Qed.

Lemma ocl_backC : forall (m m' : mem) NL sp (o : option (aptrA * Z * list byte)) n, ZdInitLibA.obodyA m o n ->
  Forall (clC NL sp m') (oclC o n) -> ZdInitLibA.obodyA m' o n.
Proof.
  intros m m' NL sp [[[p A] b]|] n OB F; cbn [oclC] in F; [| exact I].
  destruct OB as [_ LN]. apply Forall_cons_iff in F as [(RW & _) _]. exact (conj RW LN).
Qed.

Section HookC.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlib.zt) (H:=DslZlib.zobj)).

  (** an optional grant's pointer, a word *)
  Lemma oval_rangeC : forall L RNG st LH (m : mem) (o : option (aptrA * Z * list byte)) sz,
    AHEAPa L RNG st LH m -> (forall p A b, o = Some (p, A, b) -> In (to_ablock (p, A, sz)) LH) -> 32 <= sz ->
    0 <= ZdInitLibA.ovalA o < 2^64.
  Proof.
    intros L RNG st LH m [[[p A] b]|] sz HA IN S32; cbn [ZdInitLibA.ovalA]; [| lia].
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p, A, sz) HA (IN p A b eq_refl)) as (K & _ & T & _).
    unfold ab3_addr, ab3_size in K, T. cbn [fst snd] in K, T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in K.
    pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX in AHI. lia.
  Qed.

  Lemma hook_midC : forall {C} (t : Z) (L : alayout) (RNG0 RNG : footprint) (D : DS) (ps0 ps : PStateA)
      (LB LBL : list ablk3) (FK : list ablock) (NL : list ablk3) (m mk : mem)
      (ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (sp lo pd items size : Z) (bz : ablk3) (rest : list zev) (K : MDA C) Q
      (CL : list (Z * list cell)),
    A_dcMidC.midC AI L RNG0 RNG ps0 ps LB LBL FK NL m mk sp lo pd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV -> A_hookStmt.hook_ciA CI ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA]
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT mk (sd_alloc_n D t) ->
    0 <= d_sched32 D < 2^32 -> 0 <= t < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg D) ->
    0 <= items < 2^32 -> 0 <= size < 2^32 ->
    A_hookStmt.HOOK_HDR_A + items * size <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX ->
    rng RNG0 lo (al_top L - lo) -> rng RNG0 AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    In bz LB -> ab3_addr bz <= pd -> pd + 112 <= ab3_addr bz + ab3_size bz -> pd mod 8 = 0 -> 0 <= pd ->
    ATOP + 4096 <= lo -> lo + A_dcMidC.DC_STACK_C <= sp -> sp <= al_top L -> sp mod 16 = 0 ->
    Forall (clC (NL ++ LB ++ LBL) sp mk) CL ->
    (forall (og : option (aptrA * Z * list byte)) ps' RNG' (m' : mem)
            (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
       ZdInitLibA.isnoneA og = aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t ->
       ITreeAU2.fp_le RNG RNG' ->
       A_dcMidC.midC AI L RNG0 RNG' ps0 ps' LB LBL FK (ZdInitLibA.onlA og (req_fa items size) ++ NL) m m' sp lo pd ->
       ZdInitLibA.obodyA m' og (Z.to_nat (items * size)) ->
       aef_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n D (DslBytes.m32 (t + 1))) ->
       Forall (clC ((ZdInitLibA.onlA og (req_fa items size) ++ NL) ++ LB ++ LBL) sp m') CL ->
       implMDA RNG' (bindD (RP rest) (fun _ => K)
                           (sd_blocks D (ZdInitLibA.onbA og t (req_fa items size) ++ d_blocks D))) ps' Q
         (MS (mkR ra (wz (sp - 208)) gp (wz RATP_A) u0 u1 u2 s0 s1 (wz (ZdInitLibA.ovalA og))
                  b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implMDA RNG
      (bindD (RP (ZdInitHookU.zev_of (aef_bit (d_sched32 D) (sched_ext (d_cfg D)) t) t items size :: rest))
             (fun _ => K) D)
      ps Q
      (MS (mkR ra (wz (sp - 208)) gp (wz RATP_A) t0 t1 t2 s0 s1 a0 (wz items) (wz size)
               a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_hookStmt.A_FA_ZALLOC) fc None mk (seg_rom psegs)).
  Proof.
    intros C t L RNG0 RNG D ps0 ps LB LBL FK NL m mk ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11 t3 t4 t5 t6 F fc sp lo pd items size bz rest K Q CL
      MID RV HCI U2 U1 AEF SCH TR CFG HI HS HN FSTK FIMG IZ Z1 Z2 PD8 PD0 LOA LOS SPT SP16 FCL KONT.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof MID as (HA & SO & LE & MI & RT & ST & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold A_dcMidC.DC_STACK_C in LOS.
    eapply (ZdInitHookA1.hook_stepA AI RESV t L RNG D ps (map to_ablock (NL ++ LB ++ LBL) ++ FK) mk)
      with (CL := CL) (SH := []).
    - exact HA.
    - exact RV.
    - exact HCI.
    - exact MI.
    - exact ST.
    - exact LOA.
    - unfold A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK. lia.
    - clear - SP16. Z.div_mod_to_equations. lia.
    - lia.
    - exact U2.
    - exact U1.
    - exact RT.
    - exact AEF.
    - exact SCH.
    - exact TR.
    - exact CFG.
    - exact HI.
    - exact HS.
    - exact HN.
    - exact (ITreeAU2.rng_fp_le _ _ _ _ LE FSTK).
    - exact (ITreeAU2.rng_fp_le _ _ _ _ LE FIMG).
    - eapply Forall_impl; [| exact FCL]. intros [A cs] (RW & B). cbn [fst snd] in RW, B |- *.
      split; [exact RW|].
      destruct B as [(k & IK & K1 & K2)|X]; [left| right; lia].
      exists (to_ablock k). split; [apply in_or_app; left; apply in_map; exact IK|].
      destruct k as [[pk Ak] nk]. unfold ab3_addr, ab3_size in K1, K2. cbn [fst snd] in K1, K2. cbn. lia.
    - apply Forall_nil.
    - intros og ps' RNG' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 BOS LE' HA' SO' OBS AEF' MI' ST' RT' HPR FCL' _.
      pose proof (A_dcMidC.inv_hookC AI L RNG0 RNG RNG' ps0 ps ps' LB LBL FK NL (ZdInitLibA.onlA og (req_fa items size))
                    m mk m' sp lo pd bz MID HA' SO' LE' MI' RT' ST' HPR IZ Z1 Z2 PD8 PD0 LOA
                    ltac:(unfold A_dcMidC.DC_STACK_C; lia) ltac:(lia) SP16) as MID'.
      apply (KONT og ps' RNG' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 BOS LE' MID' OBS AEF').
      + rewrite <- app_assoc. exact (clC_step _ _ sp mk m' CL FCL FCL').
  Qed.
End HookC.
