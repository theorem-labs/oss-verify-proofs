(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (         ,               M2,           ;            retarget_r5 +            , REVIEW lines decided in                    ): retarget_r5 changed nothing (no image literal, or only names). *)
(*        (J2-W, main() on ASan, bridges r0,           ): read(fd, read_stage, want) from main's READ point over the
   read-phase context A_mnBrA.mrc: A_mnReadA.read_stage_run6a under A_mnKitA.implMDA_msysA, its post folded back
   into mrc (the heap through AI_frame, the stack below sp, the cumulative agreement through mn_keep_munch, errno and
   read_stage given back), plus the stage's bytes on data. The runtime cells come from the heap (AI_rtcells, and
   RtCellsHeapA from the memory after the prologue); the stage's shadow and its 64-aligned shadow window from that
   memory through the agreement. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require DrvAgree Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeIO6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitE0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mainStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWRA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnBrA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le.
Local Notation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
Local Notation astate := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate.
Local Notation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs).
Local Notation read_ret := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.read_ret.

(** the stage's 64-aligned window (read_stage, 65536 bytes) *)
Definition A_STG_WLO : Z := Eval vm_compute in (64 * (AddrAU.d_read_stage / 64)).
Definition A_STG_WHI : Z := Eval vm_compute in (64 * ((AddrAU.d_read_stage + 65536 + 63) / 64)).

(** lia over the image constants main's read phase names *)
Ltac ul := unfold RATP_A, A_READ_STAGE, A_READ_STAGE_LEN, RERRNO_A, HIGHMEM_LO, A_STG_WLO, A_STG_WHI,
  TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A, MN_STACK_A, A_MN_FRAME in *; lia.

(** the runtime cells the read and memcpy interceptors read, from the heap interface's artcells *)
Lemma artcells_io : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeIO6a.rt_io_slots m.
Proof.
  intros m H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells in H.
  destruct H as (_ & _ & _ & _ & _ & _ & H7 & _ & _ & _ & _ & _ & _ & _ & _ & H16 & _).
  split; [exact H16| exact H7].
Qed.

(** a CB cell split at k, and two CB cells joined *)
Lemma cb_split2 : forall (m : mem) A (n k : nat) (bs : list byte), length bs = n -> (k <= n)%nat ->
  rw_cells psegs m A [CB n bs] ->
  rw_cells psegs m A [CB k (firstn k bs)] /\ rw_cells psegs m (A + Z.of_nat k) [CB (n - k) (skipn k bs)].
Proof.
  intros m A n k bs HL HK H.
  assert (H2 : rw_cells psegs m A ([CB k (firstn k bs)] ++ [CB (n - k) (skipn k bs)])).
  { eapply Stdio_pure.rw_cells_recast; [exact H| | |].
    - cbn. rewrite length_firstn, length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn.
    - cbn [cells_size csize app]. lia. }
  apply Stdio_pure.rw_cells_app in H2. destruct H2 as [H2 H3]. cbn [cells_size csize] in H3.
  rewrite Nat.add_0_r in H3. split; [exact H2| exact H3].
Qed.

Lemma cb_join2 : forall (m : mem) A (k l : nat) (b1 b2 : list byte), length b1 = k -> length b2 = l ->
  rw_cells psegs m A [CB k b1] -> rw_cells psegs m (A + Z.of_nat k) [CB l b2] ->
  rw_cells psegs m A [CB (k + l) (b1 ++ b2)].
Proof.
  intros m A k l b1 b2 L1 L2 H1 H2.
  assert (H : rw_cells psegs m A ([CB k b1] ++ [CB l b2])).
  { apply Stdio_pure.rw_cells_app. split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  eapply Stdio_pure.rw_cells_recast; [exact H| | |].
  - cbn. rewrite length_app. split; [lia| exact I].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize app]. lia.
Qed.

Lemma cb2_join : forall (m : mem) A (k l : nat) (b1 b2 : list byte), length b1 = k -> length b2 = l ->
  rw_cells psegs m A [CB k b1; CB l b2] -> rw_cells psegs m A [CB (k + l) (b1 ++ b2)].
Proof.
  intros m A k l b1 b2 L1 L2 H. eapply Stdio_pure.rw_cells_recast; [exact H| | |].
  - cbn. rewrite length_app. split; [lia| exact I].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize app]. lia.
Qed.

Lemma stk_join : forall (m : mem) lo mid hi, stk psegs m lo mid -> stk psegs m mid hi -> stk psegs m lo hi.
Proof.
  intros m lo mid hi (A0 & A1 & A) (B0 & B1 & B). split; [lia|]. split; [lia|].
  intros a Ha. destruct (Z_lt_le_dec a mid); [apply A| apply B]; lia.
Qed.

Lemma mapped_of_stk : forall (m : mem) lo hi a n, stk psegs m lo hi -> lo <= a -> a + n <= hi -> AddrAU.img_hi <= lo ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m a n.
Proof.
  intros m lo hi a n (H0 & H1 & H) Ha Hn Hlo x Hx.
  destruct (H (bv_unsigned x) ltac:(lia)) as [W _].
  unfold Mem.wa in W. rewrite Z_to_bv_bv_unsigned in W. rewrite ref_wview_overlay in W by lia. exact W.
Qed.

Section MnBrB.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variables (L : alayout) (usp lo : Z) (m1 : mem) (RNG0 : footprint) (st1 : astate) (LB1 : list ablock).
  Hypothesis HUSP : HIGHMEM_LO <= lo /\ ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A /\ usp mod 16 = 0
                    /\ usp + 192 <= 2 ^ 47.
  Hypothesis HRSTK : rng RNG0 lo (usp + -48 - lo).
  Hypothesis HRIMG : rng RNG0 AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
  Hypothesis HRIMGS : rng RNG0 (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_STAGE : exists iv, In iv CI /\ fst iv <= A_STG_WLO /\ A_STG_WHI <= snd iv.
  Hypothesis H1_heap : AHEAPa L RNG0 st1 LB1 m1.
  Hypothesis H1_rt : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1.
  Hypothesis H1_shz : shz psegs m1 A_READ_STAGE A_READ_STAGE_LEN.
  Hypothesis H1_shw : shw psegs m1 A_STG_WLO (A_STG_WHI - A_STG_WLO).
  Local Notation MRC := (mrc AI L usp lo m1 RNG0).
  Local Notation SP := (wz (usp + -128)).

  (** the agreement from m1 keeps the stage's shadow and its window's writability *)
  Lemma mrc_stage_shadow : forall RNG st LB m, MRC RNG st LB m ->
    shz psegs m A_READ_STAGE A_READ_STAGE_LEN /\ shw psegs m A_STG_WLO (A_STG_WHI - A_STG_WLO).
  Proof.
    intros RNG st LB m (_ & _ & _ & _ & _ & KP & _).
    destruct ACI_STAGE as (iv & IN & I1 & I2).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as I0.
    assert (KS0 : forall a', A_STG_WLO <= a' < A_STG_WHI ->
              m (Mem.wa (shadow_of a')) = m1 (Mem.wa (shadow_of a'))
              /\ (wview psegs m1 (Mem.wa (shadow_of a')) <> None -> wview psegs m (Mem.wa (shadow_of a')) <> None)).
    { intros a' Ha. unfold A_STG_WLO, A_STG_WHI in *. apply KP.
      - rewrite shadow_of_div8 by lia. unfold SHB. Z.div_mod_to_equations. lia.
      - right. right. exists a'. split; [right; exists iv; split; [exact IN| unfold A_STG_WLO, A_STG_WHI in *; lia]| reflexivity]. }
    assert (KS : forall a', A_STG_WLO <= a' < A_STG_WHI -> rd_keep m1 m (shadow_of a')).
    { intros a' Ha. destruct (KS0 a' Ha) as [E W]. split; [unfold Mem.mrd; rewrite E; reflexivity| exact W]. }
    split.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz_keepK;
        [unfold A_READ_STAGE; lia| unfold A_READ_STAGE; reflexivity| unfold A_READ_STAGE_LEN; lia| exact H1_shz|].
      intros a Ha. apply (proj1 (KS0 a ltac:(unfold A_READ_STAGE, A_READ_STAGE_LEN, A_STG_WLO, A_STG_WHI in *; lia))).
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shw_keepA;
        [exact H1_shw| unfold A_STG_WLO; lia| unfold A_STG_WLO, A_STG_WHI; lia|].
      intros a' Ha'. apply KS. lia.
  Qed.

  (** read(fd, read_stage, want) from main's READ point, over mrc *)
  Lemma mn_read_br : forall RNG (s : PStateA) LB (m : mem) (fd want : Z) (gp : word)
      (Q : read_ans -> PStateA -> footprint -> machine_state -> Prop)
      (t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    MRC RNG (psa_m s) LB m -> 3 <= fd < 2 ^ 32 -> 1 <= want <= 65536 ->
    (forall (a : read_ans) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       MRC RNG (psa_m s) LB m' ->
       (forall (x : Z) (cs : list cell), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= x ->
          x + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegs m x cs -> rw_cells psegs m' x cs) ->
       (match a with
        | RdData bs => (length bs <= Z.to_nat want)%nat /\ bytes_at psegs m' A_READ_STAGE bs
        | RdErr _ => True
        end) ->
       Q a s RNG
         (MS (mkR (wz A_MN_RD_RA) SP gp (wz RATP_A) t0' t1' t2' s0 s1 (read_ret a) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (wz A_MN_RD_RA) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (msys (NRead fd A_READ_STAGE want) (dec_read A_READ_STAGE want)) s Q
      (MS (mkR (wz A_MN_RD_RA) SP gp (wz RATP_A) t0 t1 t2 s0 s1 (wz fd) (wz A_READ_STAGE) (wz want) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz A_MN_READ_TR) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros MR FD HW K.
    pose proof (mrc_stage_shadow RNG (psa_m s) LB m MR) as [SHZ SHW].
    pose proof MR as (HP & MI & ST & SZ & SW & KP & (errv & ER) & (sj & SJL & SJ) & FP).
    destruct HUSP as (U0 & U1 & U2 & U3 & U4).
    unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2. unfold HIGHMEM_LO in U0.
    pose proof (@ATOP_lo rc) as AL.
    unfold A_READ_STAGE_LEN in SJL, SJ.
    destruct (cb_split2 m A_READ_STAGE (Z.to_nat 65536) (Z.to_nat want) sj SJL ltac:(lia) SJ) as [SJ1 SJ2].
    rewrite Z2Nat.id in SJ2 by lia.
    apply A_mnKitA.implMDA_msysA.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_epost_mono.
    - eapply (A_mnReadA.read_stage_run6a RNG (wz A_MN_RD_RA) SP gp (wz RATP_A) t0 t1 t2 s0 s1 (wz fd) (wz A_READ_STAGE) (wz want)
                a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fd A_READ_STAGE want
                (firstn (Z.to_nat want) sj) errv);
        rewrite ?unsigned_lit by (unfold RATP_A; lia).
      all: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, A_READ_STAGE, RATP_A in *.
      all: try first [ reflexivity | lia | exact MI | exact SJ1 | exact ER
                     | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ H1_heap HP H1_rt)
                     | exact (artcells_io m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP)) ].
      (* the stack window, its shadow and mapping *)
      + change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs. unfold stk_shz0 in *.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ]; ul.
      + eapply mapped_of_stk; [exact ST| ul| ul| ul].
      (* the stage: its shadow and its window *)
      + change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.shz_sub; [exact SHZ| | | |];
          unfold A_READ_STAGE, A_READ_STAGE_LEN; ul.
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB; ul|].
        split; [ul|]. exists A_STG_WLO, A_STG_WHI. unfold A_STG_WLO, A_STG_WHI in *.
        split; [reflexivity|]. split; [reflexivity|]. split; [ul|]. split; [ul|].
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs. exact SHW.
      (* the footprint *)
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap].
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRSTK| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]| ul| ul].
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]| ul| ul].
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMG| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]| ul| ul].
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRIMGS| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_mnBrA.mzap]| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
          rewrite ?shadow_of_div8 by ul; rewrite ?Z.shiftr_div_pow2 by (Z.div_mod_to_equations; ul);
          change (2 ^ 3) with 8; unfold SHB; Z.div_mod_to_equations; ul.
    - (* the post, folded back into mrc *)
      intros a RNG' ms' [PI SZW].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.I_read.read_i_post in PI.
      destruct PI as (ER' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & MU & WM & MI' & ST' & AM).
      subst ms' RNG'.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.errno_addr in MU, AM.
      rewrite (unsigned_lit (usp + -128)) in MU, ST' by ul. rewrite (unsigned_lit RATP_A) in MU, AM by ul.
      assert (MU2 : munch [(usp + -128 - 2208, usp + -128); (A_READ_STAGE, A_READ_STAGE + Z.of_nat (Z.to_nat want));
                           (RATP_A - 164, RATP_A - 164 + 4)] m m') by exact MU.
      clear MU. rename MU2 into MU.
      replace (ret_pc (wz A_MN_RD_RA)) with (wz A_MN_RD_RA)
        by (symmetry; apply ret_pc_even; unfold A_MN_RD_RA; [lia| reflexivity]).
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with psegs in MU, WM, MI', ST', AM.
      idtac.
      assert (WS : Forall (mn_wsafe usp) [(usp + -128 - 2208, usp + -128); (A_READ_STAGE, A_READ_STAGE + Z.of_nat (Z.to_nat want));
                                             (RATP_A - 164, RATP_A - 164 + 4)]).
      { repeat apply Forall_cons; try apply Forall_nil; unfold mn_wsafe; cbn [fst snd]; unfold A_READ_STAGE, A_READ_STAGE_LEN, RERRNO_A, HIGHMEM_LO;
          [left; ul| right; right; left; ul| right; right; right; left; ul]. }
      assert (OUT : forall x, (x < usp + -128 - 2208 \/ usp + -128 <= x) -> (x < A_READ_STAGE \/ A_READ_STAGE + want <= x) ->
                              (x < RATP_A - 164 \/ RATP_A - 164 + 4 <= x) ->
                    outside [(usp + -128 - 2208, usp + -128); (A_READ_STAGE, A_READ_STAGE + Z.of_nat (Z.to_nat want));
                             (RATP_A - 164, RATP_A - 164 + 4)] x).
      { intros x H1 H2 H3. cbn. rewrite Z2Nat.id by ul. repeat split; ul. }
      assert (KX : forall x, 0 <= x < 2 ^ 64 -> (x < usp + -128 - 2208 \/ usp + -128 <= x) -> (x < A_READ_STAGE \/ A_READ_STAGE + want <= x) ->
                             (x < RATP_A - 164 \/ RATP_A - 164 + 4 <= x) -> rd_keep m m' x).
      { intros x Hx H1 H2 H3. split.
        - unfold Mem.mrd. rewrite (MU (Mem.wa x)); [reflexivity|]. rewrite Mem.wa_unsigned by ul. apply OUT; assumption.
        - apply WM. }
      apply K.
      + split.
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
          destruct ACI_STAGE as ([l1 h1] & IN1 & I11 & I12). destruct ACI_ERRNO as ([l2 h2] & IN2 & I21 & I22).
          cbn [fst snd] in I11, I12, I21, I22.
          apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range; unfold fst, snd; cbv beta iota.
          - left. left. ul.
          - left. right. left. exists (l1, h1). split; [exact IN1|]. unfold fst, snd; cbv beta iota.
            rewrite Z2Nat.id by ul. ul.
          - left. right. left. exists (l2, h2). split; [exact IN2|]. unfold fst, snd; cbv beta iota. ul. }
        split; [exact MI'|].
        split.
        { destruct (Frame.stk_split psegs m lo (usp + -128 - 4096) (usp + -128) ST ltac:(ul)) as [STa _].
          apply (stk_join m' lo (usp + -128 - 4096) (usp + -128)); [| exact ST'].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.stk_munchA; [exact STa| exact MU| exact WM|].
          cbn. rewrite Z2Nat.id by ul. repeat split; ul. }
        split.
        { unfold stk_shz0, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in *.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shz0_keepA; [exact SZ| ul| ul|].
          intros a' Ha'. rewrite shadow_of_div8 by ul. unfold SHB. apply KX; Z.div_mod_to_equations; ul. }
        split.
        { unfold stk_shw, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in *.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shw_keepA; [exact SW| ul| ul|].
          intros a' Ha'. rewrite shadow_of_div8 by ul. unfold SHB. apply KX; Z.div_mod_to_equations; ul. }
        split.
        { eapply DrvAgree.magree_trans; [exact KP|].
          eapply (mn_keep_munch AI usp _ m m'); [ul| ul| ul| exact U3| exact MU| exact WM| exact WS]. }
        assert (REST : rw_cells psegs m' (A_READ_STAGE + Z.of_nat (Z.to_nat want))
                         [CB (Z.to_nat 65536 - Z.to_nat want) (skipn (Z.to_nat want) sj)]).
        { replace (A_READ_STAGE + Z.of_nat (Z.to_nat want)) with (A_READ_STAGE + want) by (rewrite Z2Nat.id by ul; reflexivity).
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.rw_cells_munchD; [exact SJ2| exact MU|].
          cbn [cells_size csize]. cbn. rewrite !Z2Nat.id by ul. repeat split; ul. }
        destruct a as [e|bs]; cbn in AM.
        * destruct AM as (AS & AE & _). split; [eexists; exact AE|].
          split; [| exact FP].
          exists (firstn (Z.to_nat want) sj ++ skipn (Z.to_nat want) sj). split; [rewrite firstn_skipn; exact SJL|].
          unfold A_READ_STAGE_LEN.
          replace (Z.to_nat 65536) with (Z.to_nat want + (Z.to_nat 65536 - Z.to_nat want))%nat by ul.
          apply cb_join2; [rewrite length_firstn; ul| rewrite length_skipn; ul| exact AS| exact REST].
        * destruct AM as (AS & AE & AL'). split; [eexists; exact AE|].
          split; [| exact FP].
          set (junk' := skipn (length bs) (firstn (Z.to_nat want) sj)) in AS.
          assert (LJ : length junk' = (Z.to_nat want - length bs)%nat) by (subst junk'; rewrite length_skipn, length_firstn; ul).
          pose proof (cb2_join m' A_READ_STAGE (length bs) (Z.to_nat want - length bs) bs junk' eq_refl LJ AS) as AS2.
          replace (length bs + (Z.to_nat want - length bs))%nat with (Z.to_nat want) in AS2 by ul.
          exists ((bs ++ junk') ++ skipn (Z.to_nat want) sj). split.
          { rewrite !length_app, LJ, length_skipn. ul. }
          unfold A_READ_STAGE_LEN.
          replace (Z.to_nat 65536) with (Z.to_nat want + (Z.to_nat 65536 - Z.to_nat want))%nat by ul.
          apply cb_join2; [rewrite length_app, LJ; ul| rewrite length_skipn; ul| exact AS2| exact REST].
      + (* r1 (the loop): the cells above the image and below the heap's top are untouched *)
        intros x cs HX1 HX2 RW. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.rw_cells_munchD; [exact RW| exact MU|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HX1.
        cbn [disjoint_from]. rewrite ?Z2Nat.id by ul. repeat split; ul.
      + destruct a as [e|bs]; [exact I|]. cbn in AM. destruct AM as (AS & _ & AL').
        split; [exact AL'|].
        apply Stdio_pure.rw_cells_app with (cs1 := [CB (length bs) bs]) in AS. destruct AS as [AS _].
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.rw_cells_bytes_at' _ _ _ _ AS) as BA.
        cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA. exact BA.
  Qed.
End MnBrB.
