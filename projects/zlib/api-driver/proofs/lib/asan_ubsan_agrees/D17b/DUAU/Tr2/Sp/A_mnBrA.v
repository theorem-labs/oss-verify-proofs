(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (         ,               M2,           ;            retarget_r5 +            , REVIEW lines decided in                    ): retarget_r5 changed nothing (no image literal, or only names). *)
(*        (J2-W, main() on ASan, bridges r0,           ): main's read phase between its calls as one context
   (mrc: the heap, the stack below main's sp and its shadow, errno, read_stage, and the cumulative agreement on
   mn_keep from the memory after the prologue), and the callee contracts turned into steps over it.
   - mn_malloc_br: malloc(n) from main (AI_malloc through ImplAKit.implMDA_amalloc; the unwinder stops at once: s0 = 2);
   - mrc_heap_keep: what an allocator call keeps (aheap_pres at main's sp + the new heap). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitE0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mainStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnWRA.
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
Local Notation aptr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation rd_keep := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs).

(**         (the release path): main's footprint carries [AFpZone.fpk L RNG0 RNG] (main frees in its loop); the
    ranges it carries lie apart from the zone: the stack above ATOP (AFpZone.zapart_atop), the image below AIMG_HI
    (zapart_img), and their shadows (these two) *)
Section MnZap.
  Context {rc : runConstT}.

  Lemma mn_zap_shimg : forall L,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart L (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).
  Proof.
    intros L. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_low.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, shadow_of, SHB. lia.
  Qed.

  Lemma mn_zap_shstk : forall L lo n, ATOP <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart L (shadow_of lo) n.
  Proof.
    intros L lo n H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hi.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.shr3_mono _ _ H).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
      shadow_of, SHB in *. lia.
  Qed.

  (** r1 (main's four): a 64-aligned shadow window of a string above ATOP (CalleeF6a.win_shad_rng's form) *)
  Lemma mn_zap_shwin : forall L x n, ATOP + 64 <= x ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart L (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (64 * (x / 64))) n.
  Proof.
    intros L x n H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hi.
    assert (H' : ATOP <= 64 * (x / 64)) by (Z.div_mod_to_equations; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.shr3_mono _ _ H').
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad in *. lia.
  Qed.
End MnZap.

Ltac mzap := first [ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zap | apply mn_zap_shimg | (apply mn_zap_shstk; lia)
                   | (apply mn_zap_shwin; lia) ].

Section MnBr.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variables (L : alayout) (usp lo : Z) (m1 : mem) (RNG0 : footprint).
  Hypothesis HUSP : HIGHMEM_LO <= lo /\ ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A /\ usp mod 16 = 0
                    /\ usp + 192 <= 2 ^ 47.
  Hypothesis HRSTK : rng RNG0 lo (usp + -48 - lo).
  Hypothesis HRTOP : rng RNG0 lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo).
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_STAGE : exists iv, In iv CI /\ fst iv <= A_READ_STAGE /\ A_READ_STAGE + A_READ_STAGE_LEN <= snd iv.
  Hypothesis HRESV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV.

  Local Notation SP := (wz (usp + -128)).

  (** main's read phase at a memory between calls *)
  Definition mrc (RNG : footprint) (st : astate) (LB : list ablock) (m : mem) : Prop :=
    AHEAPa L RNG st LB m /\ mem_inv psegs m /\ stk psegs m lo (usp + -128)
    /\ stk_shz0 psegs m (usp + -128) TR_STACK_A /\ stk_shw psegs m (usp + -128) TR_STACK_A
    /\ DrvAgree.magree psegs (mn_keep AI usp) m1 m
    /\ (exists errv, rw_cells psegs m RERRNO_A [C4 errv])
    /\ (exists sj, length sj = Z.to_nat A_READ_STAGE_LEN /\ rw_cells psegs m A_READ_STAGE [CB (Z.to_nat A_READ_STAGE_LEN) sj])
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG0 RNG.

  Lemma fp_le_trans : forall R1 R2 R3, fp_le R1 R2 -> fp_le R2 R3 -> fp_le R1 R3.
  Proof. intros R1 R2 R3 H1 H2 b j H. apply H2, H1, H. Qed.

  (** what an allocator call at main's sp keeps of the context, given the new heap *)
  Lemma mrc_heap_keep : forall RNG RNG' st st' LB LB' LBp (m m' : mem),
    mrc RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' -> AHEAPa L RNG' st' LB' m' -> mem_inv psegs m' -> stk psegs m' lo (usp + -128) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI LBp (usp + -128) m m' ->
    mrc RNG' st' LB' m'.
  Proof.
    intros RNG RNG' st st' LB LB' LBp m m' (HP & MI & ST & SZ & SW & KP & (errv & ER) & (sj & SJL & SJ) & FP) FP' HP' MI' ST' PR.
    destruct HUSP as (U0 & U1 & U2 & U3 & U4). unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2.
    pose proof (@ATOP_lo rc) as AL.
    assert (KS : forall a', ATOP <= a' < 2 ^ 47 -> rd_keep m m' (shadow_of a')).
    { intros a' Ha. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.kpA; [exact PR| |].
      - rewrite shadow_of_div8 by lia. unfold SHB. Z.div_mod_to_equations. lia.
      - right. right. right. exists a'. split; [left; exact Ha|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB. lia. }
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> rd_keep m m' x).
    { intros iv x IN Hx. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in H1.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.kpA; [exact PR| lia|]. right. left. exists iv. split; [exact IN| lia]. }
    split; [exact HP'|]. split; [exact MI'|]. split; [exact ST'|].
    split.
    { unfold stk_shz0, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shz0_keepA; [exact SZ| lia| lia|]. intros a' Ha'. apply KS. lia. }
    split.
    { unfold stk_shw, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.shw_keepA; [exact SW| lia| lia|]. intros a' Ha'. apply KS. lia. }
    split; [eapply DrvAgree.magree_trans; [exact KP| eapply mn_keep_heap; [exact PR| lia| lia]]|].
    split.
    { exists errv. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact ER|].
      destruct ACI_ERRNO as (iv & IN & I1 & I2). intros x Hx. apply (KI iv x IN). cbn in Hx. lia. }
    split.
    { exists sj. split; [exact SJL|]. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitE0.cells_keepA; [exact SJ|].
      destruct ACI_STAGE as (iv & IN & I1 & I2). intros x Hx. apply (KI iv x IN). cbn in Hx.
      unfold A_READ_STAGE_LEN, A_READ_STAGE in *. rewrite ?Z2Nat.id in Hx by lia. lia. }
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FP FP').
  Qed.

  (** malloc(n) from main (ra = rr, one of main's two malloc returns): AI_malloc; the unwinder stops at main (s0 = 2) *)
  Lemma mn_malloc_br : forall RNG (s : PStateA) LB (m : mem) (n rr : Z) (gp : word)
      (Q : option aptr -> PStateA -> footprint -> machine_state -> Prop)
      (t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    mrc RNG (psa_m s) LB m -> 1 <= n <= 2 ^ 27 -> 4096 <= rr < 2 ^ 32 -> rr mod 2 = 0 ->
    rr <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; rr] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    (forall (p : aptr) (A : Z) (junk : list byte) (s' : PStateA) (RNG' : footprint) (m' : mem)
            (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       mrc RNG' (psa_m s') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.HB p A n :: LB) m' ->
       psa_so s' = psa_so s -> fp_le RNG RNG' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A n ->
       rw_cells psegs m' A [CB (Z.to_nat n) junk] -> rng RNG' A n ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI LB (usp + -128) m m' ->
       Q (Some p) s' RNG'
         (MS (mkR (wz rr) SP gp (wz RATP_A) t0' t1' t2' (wz 2) s1 (wz A) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (wz rr) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (amallocD RESV n) s Q
      (MS (mkR (wz rr) SP gp (wz RATP_A) t0 t1 t2 (wz 2) s1 (wz n) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_SYM) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros MR HN HR HR2 HRP UM UZ K.
    pose proof MR as (HP & MI & ST & _ & _ & _ & _ & _ & FP).
    destruct HUSP as (U0 & U1 & U2 & U3 & U4). unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2.
    unfold HIGHMEM_LO in U0. pose proof (@ATOP_lo rc) as AL.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_amalloc.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_epost_mono.
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_malloc AI L RNG
                (wz rr) SP gp (wz RATP_A) t0 t1 t2 (wz 2) s1 (wz n) a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (psa_m s) LB n lo [] RESV);
        rewrite ?unsigned_lit by lia.
      all: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX in *.
      all: try first [ exact HP | exact MI | exact HRESV | reflexivity | lia | (Z.div_mod_to_equations; lia)
                     | (replace (usp - 128) with (usp + -128) by lia; exact ST)
                     | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zap];
                        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact HRSTK| lia| lia]) ].
      (* the unwinder: main keeps no frame pointer (s0 = 2) *)
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw. rewrite !unsigned_lit by lia.
      destruct (Z_lt_le_dec (usp - 128 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L)) as [HT|HT].
      + left. split; [lia|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_stop; lia|].
        split; [cbn; lia|]. split; [exact UM|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRTOP| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zap].
      + right. split; [lia|]. split; [lia| exact UZ].
    - intros [st' r] RNG' ms' PO. destruct r as [p|]; [|exact I]. cbn [fst snd].
      destruct PO as (FP' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & MI' & ST' & PR & RR).
      cbn [snd] in RR. destruct RR as (A & junk & EA & BR & HA2 & BLK & RA & RAS' & _). subst a0' ms'.
      rewrite unsigned_lit in ST', PR by lia.
      replace (ret_pc (wz rr)) with (wz rr) by (symmetry; apply ret_pc_even; lia).
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
      eapply K; [| reflexivity| exact FP'| exact BR| exact BLK| exact RA
                | first [exact PR | (replace (usp + -128) with (usp - 128) by lia; exact PR)]].
      eapply (mrc_heap_keep RNG RNG' (psa_m s) st' LB _ LB m m' MR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FP') HA2 MI'); [| exact PR].
      replace (usp + -128) with (usp - 128) by lia. exact ST'.
  Qed.

  (** free(A) from main (ra = rr; s0 = v, a small value, so the unwinder stops at main): AI_free, then the model's afreeD *)
  Lemma mn_free_br : forall RNG (s : PStateA) LB (m : mem) (p : aptr) (A n rr v : Z) (gp : word)
      (Q : unit -> PStateA -> footprint -> machine_state -> Prop)
      (t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    AHEAPa L RNG (psa_m s) LB m -> mem_inv psegs m -> stk psegs m lo (usp + -128) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG0 RNG ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.HB p A n) LB ->
    4096 <= rr < 2 ^ 32 -> rr mod 2 = 0 -> rr <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC -> 0 <= v < 2 ^ 32 ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; rr] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    (forall (st' : astate) (RNG' : footprint) (m' : mem)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       AHEAPa L RNG' st' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove p LB) m' ->
       mem_inv psegs m' -> stk psegs m' lo (usp + -128) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove p LB) (usp + -128) m m' ->
       Q tt (set_ma st' s) RNG'
         (MS (mkR (wz rr) SP gp (wz RATP_A) t0' t1' t2' (wz v) s1 a0' a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (wz rr) fc None m' (seg_rom psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (afreeD p) s Q
      (MS (mkR (wz rr) SP gp (wz RATP_A) t0 t1 t2 (wz v) s1 (wz A) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_SYM) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros HP MI ST FP IN HR HR2 HRP HV UF UZ K.
    destruct HUSP as (U0 & U1 & U2 & U3 & U4). unfold MN_STACK_A, A_MN_FRAME, TR_STACK_A, A_TR_FRAME, ArmStmtA.ARM_STACK_A in U2.
    unfold HIGHMEM_LO in U0. pose proof (@ATOP_lo rc) as AL.
    apply A_mnKitA.implMDA_afreeA.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.implF_epost_mono.
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_free AI L RNG
                (wz rr) SP gp (wz RATP_A) t0 t1 t2 (wz v) s1 (wz A) a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (psa_m s) LB p A n lo []);
        rewrite ?unsigned_lit by lia.
      all: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in *.
      all: try first [ exact HP | exact MI | exact IN | reflexivity | lia | (Z.div_mod_to_equations; lia)
                     | (replace (usp - 128) with (usp + -128) by lia; exact ST)
                     | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zap];
                        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact HRSTK| lia| lia]) ].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw. rewrite !unsigned_lit by lia.
      destruct (Z_lt_le_dec (usp - 128 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L)) as [HT|HT].
      + left. split; [lia|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_stop; lia|].
        split; [cbn; lia|]. split; [exact UF|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact FP| exact HRTOP| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zap].
      + right. split; [lia|]. split; [lia| exact UZ].
    - intros st' RNG' ms' PO.
      destruct PO as (FP' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & MI' & ST' & PR & HA2). subst ms'.
      rewrite unsigned_lit in ST', PR by lia.
      replace (ret_pc (wz rr)) with (wz rr) by (symmetry; apply ret_pc_even; lia).
      change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
      eapply K; [exact HA2| exact MI'| | exact FP'|].
      + replace (usp + -128) with (usp - 128) by lia. exact ST'.
      + replace (usp + -128) with (usp - 128) by lia. exact PR.
  Qed.
End MnBr.
