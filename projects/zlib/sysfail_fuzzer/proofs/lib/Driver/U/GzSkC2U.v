(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSeekSUK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma seek_post_last9 : forall A B C D E G H I J : Prop,
  A /\ B /\ C /\ D /\ E /\ G -> H -> I -> J -> A /\ B /\ C /\ D /\ E /\ G /\ H /\ I /\ J.
Proof. tauto. Qed.

Section SkPost.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Definition sk_in_blks (LB : list block) (a : Z) : Prop := exists k, In k LB /\ blk_addr k <= a < blk_addr k + blk_size k.
  Definition sk_tsys (tp : word) (a : Z) : Prop :=
    (PLAN_TAB AddrUS.d_fabsent <= a < SYS_END AddrUS.d_fabsent) \/ (errno_addr tp <= a < errno_addr tp + 4).
  Definition sk_xsys (tp : word) (a : Z) : Prop := sk_tsys tp a \/ sched_fp a.
  Hypothesis HB : forall st LB m k, RHEAP st LB m -> In k LB -> 0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
  Hypothesis HAX : forall st LB m a, RHEAP st LB m -> sk_in_blks LB a -> ~ sk_xsys (Z_to_bv 64 RATPS) a.
  Hypothesis HRT : forall st LB m m', RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> ~ sk_in_blks LB (bv_unsigned x) -> ~ sk_tsys (Z_to_bv 64 RATPS) (bv_unsigned x) ->
       m' x = m x) -> RHEAP st LB m'.
  Hypothesis HAT : forall st LB m m' B, rauxv_okS m B -> RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, (bv_unsigned x < ATOP /\ ~ sk_in_blks LB (bv_unsigned x) /\ ~ sk_tsys (Z_to_bv 64 RATPS) (bv_unsigned x))
       \/ B <= bv_unsigned x -> m' x = m x) -> rauxv_okS m' B.
  Hypothesis HRX : forall LB lo sp (X : Z -> Prop) m m', ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) ->
    wmono psegsUS m m' -> (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
    rpresS LB sp X m m'.
  Hypothesis HSF : forall m m' d, sched_rep m d -> wmono psegsUS m m' -> (forall x : word, sched_fp (bv_unsigned x) -> m' x = m x) ->
    sched_rep m' d.
  Hypothesis HSB : forall a, sched_fp a -> 0 <= a < ATOP.
  Hypothesis HSA : forall a, sched_fp a -> ~ sk_tsys (Z_to_bv 64 RATPS) a.
  Hypothesis HSD : forall m (d d' : DS), sched_rep m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> sched_rep m d'.
  Hypothesis HTLS : errno_addr (Z_to_bv 64 RATPS) + 4 <= ATOP.
   
  Hypothesis HBMI : forall bl LBL x k, bmapS bl LBL x = Some k -> In k LBL.

   
  Lemma seek_post_nf :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m' : mem) (st : PState) (d d' : DS) (LB LBL : list block) (p : Z)
           (g g' : gzst) (lo B D r : Z),
      @GzSeekPS.gz_seek_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS bmapS sched_rep rauxv_okS RATPS prelro0S gz_defrep
        gz_infrep D GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      48 <= D ->
      munch [(bv_unsigned sp - 48, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
             (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m' ->
      wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
      sys_cells psegsUS AddrUS.d_fabsent m' (DslZlibS.zt_sys (DState.d_t d')) ->
      rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d')))] ->
      DState.d_blocks d' = DState.d_blocks d -> DState.d_alloc_n d' = DState.d_alloc_n d ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
      gzrep psegsUS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d) LBL) p g' ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g' LBL ->
      (gz_mode g' = GZ_READ -> GzReadM.gz_rhinv g') ->
      (gz_mode g' = GZ_WRITE -> gz_have g' = 0 /\ GzCallP.gz_whinv psegsUS m' (bmapS (DState.d_blocks d) LBL) p g') ->
      GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep
        gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B ((r, g'), d') st
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (ret_pc ra) fc None m' (seg_rom psegsUS)).
  Proof using rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S gz_defrep gz_infrep HB HAX HRT HAT HRX HSF HSB HSA HSD HTLS HBMI.
    intros until r. intros Hpre HD MU' WM' MI' ST' SC' ERR' HDB HDA HDS HDC Hrep' Hheap' Hrd' Hwr'.
    destruct Hpre as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    subst tp.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    assert (FRB : ATOP <= bv_unsigned sp - 48) by (clear - HATL HLOD HD; lia).
    pose proof Hheap as Hheap0.
    destruct Hheap0 as (_ & HIN & _).
    assert (HSELF : forall a, p <= a < p + 248 -> sk_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct HS as (k0 & HL1 & HA1 & HN1).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-.
      exists k0. split; [apply in_or_app; right; exact HI2| lia]. }
    assert (HBLK : forall a, sk_in_blks (LB ++ LBL) a -> 0 <= a < ATOP).
    { intros a (k & Hk & Hr). destruct (HB _ _ _ k HR0 Hk) as (B0 & B1 & B2). lia. }
    assert (PSP : p + 248 <= bv_unsigned sp - 48).
    { destruct (HBLK p (HSELF p ltac:(lia))). destruct (HBLK (p + 247) (HSELF (p + 247) ltac:(lia))). lia. }
    unfold GzSeekSUK.gz_seek_postK. cbv beta iota.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    apply seek_post_last9;
      [| intros k _; reflexivity
       | intros x e k _ _ Hk; exact (HBMI _ _ _ _ Hk)
       | intros b _ _; rewrite HDB; reflexivity ].
    split; [reflexivity|].
    rewrite HDB.
     
    assert (AGR : forall x : word, bv_unsigned x < ATOP -> ~ sk_in_blks (LB ++ LBL) (bv_unsigned x) ->
                  ~ sk_tsys (Z_to_bv 64 RATPS) (bv_unsigned x) -> m' x = m x).
    { intros x Hx Hb Hn. apply MU'. unfold sk_tsys in Hn. cbn [outside].
      split; [clear - Hx FRB; lia|]. split; [intro; apply Hn; left; lia|]. split; [intro; apply Hn; right; lia|].
      split; [intro; apply Hb, HSELF; lia|]. split; [intro; apply Hb, HSELF; lia| exact I]. }
    split.
    { unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      split; [| split; [exact (conj HFRM HBRK)| rewrite HDA, HDB; exact (conj HND HIDS)]].
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { eapply HAT; [exact HAUX| exact HR0| exact WM'|]. intros x [(Hx & Hb & Hn)|Hx]; [exact (AGR x Hx Hb Hn)|].
        apply MU'. cbn [outside]. unfold PLAN_TAB, SYS_END in *.
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
      split. { eapply HRT; [exact HR0| exact WM'|]. intros x Hx Hb Hn. exact (AGR x Hx Hb Hn). }
      split. { rewrite HDB. exact HL0. }
      split.
      { eapply HRX; [exact HATL| intros k Hk; destruct (HB _ _ _ k HR0 Hk) as (_ & _ & HK); exact HK| exact WM'|].
        intros x Hlo Hn. apply MU'. unfold GzCallP.gz_xsys in Hn. cbn [outside].
        split; [clear - Hlo HLOD HD; lia|]. split; [intro; apply Hn; right; left; lia|].
        split; [intro; apply Hn; right; right; left; lia|].
        split; [intro; apply Hn; left; left; lia|]. split; [intro; apply Hn; left; left; lia| exact I]. }
      split. { exact SC'. }
      split. { exact ERR'. }
      split.
      { eapply HSD; [eapply HSF; [exact HSCH| exact WM'|]| exact HDS| exact HDA| exact HDC].
        intros x Hx. destruct (HSB _ Hx) as [Hx0 Hx1]. apply AGR; [lia| | exact (HSA _ Hx)].
        intro Hb. apply (HAX _ _ _ _ HR0 Hb). right. exact Hx. }
      { intros k Hk. left. exact Hk. } }
    split; [exact Hrep'|]. split; [exact Hheap'|]. split; [exact Hrd'| exact Hwr'].
  Qed.
End SkPost.
