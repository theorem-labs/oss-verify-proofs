(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmKeepKitSAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.
#[local] Abbreviation hook_XA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA.

Section PendCSA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).

   
  Definition libdomA (LA LBL : list ablk3) (XL : Z -> Prop) : Prop :=
    forall a, XL a ->
      (exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
      \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b).

  

  Definition callpresA (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (SPR : Z) (XL : Z -> Prop)
      (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB SPR a ->
      ~ (XL a \/ hook_XA a) ->
      m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None).

   
  Lemma hook_XA_alib : forall a, hook_XA a -> alib_w a.
  Proof.
    intros a [H|H]; left; unfold A_DSLC_LO, A_DSLC_HI;
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA in *;
      assert (bounds : ((A_DSLC_LO <=? PAEF_BLOCK + 8) && (PAEF_BLOCK + 12 <=? A_DSLC_HI) && (A_DSLC_LO <=? AddrAUS.d_fa_n) && (AddrAUS.d_fa_n + 4 <=? A_DSLC_HI)) = true) by (vm_compute; reflexivity); repeat rewrite Bool.andb_true_iff in bounds; repeat rewrite Z.leb_le in bounds; unfold A_DSLC_LO, A_DSLC_HI in bounds; lia.
  Qed.

  

  Lemma presSA_call_shadow : forall F RNG s LA LBL XL SPR m m',
    AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m -> actx_siteA F ->
    (forall p A n x, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n) (ac_fk F) -> A<=x<A+n ->
       m' (wa (shadow_of x)) = m (wa (shadow_of x)) /\
       (wview psegsAUS m (wa (shadow_of x)) <> None -> wview psegsAUS m' (wa (shadow_of x)) <> None)) ->
    SPR <= ac_sp F -> libdomA LA LBL XL ->
    callpresA (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) SPR XL m m' ->
    presFA AI F (fun _ => False) m m'.
  Proof.
    intros F RNG s LA LBL XL SPR m m' HP AOK exceptional SPL XLH PR a Ha HC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    unfold ARM_STACK_A in ALS.
    set (LB := map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
     
    assert (BB : forall b, In b LB ->
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= ab_addr b
                   /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP)
      by (intros b Hb; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ b HP Hb)).
     
    pose proof (BB (to_ablock (ac_buf F))
                  ltac:(unfold LB; apply in_or_app; left; apply in_map; apply in_or_app; left; exact INB)) as BBuf.
    unfold to_ablock in BBuf. cbn in BBuf.
     
    assert (XB : forall x, XL x -> exists b, In b (ac_lb F ++ LA ++ LBL) /\ In b (LA ++ LBL)
                   /\ ab3_addr b <= x < ab3_addr b + ab3_size b).
    { intros x Hx. destruct (XLH x Hx) as [(b & Hb & Hr)|(b & Hb & Hr)].
      - exists b. split; [apply in_or_app; right; apply in_or_app; right; exact Hb|].
        split; [apply in_or_app; right; exact Hb| exact Hr].
      - pose proof (In_lib_arenaA _ _ Hb) as HbA.
        exists b. split; [apply in_or_app; right; apply in_or_app; left; exact HbA|].
        split; [apply in_or_app; left; exact HbA| exact Hr]. }
    assert (XT : forall x, XL x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= x < ATOP).
    { intros x Hx. destruct (XB x Hx) as (b & HbL & _ & Hr).
      pose proof (BB (to_ablock b) ltac:(apply in_or_app; left; apply in_map; exact HbL)) as Bb.
      unfold to_ablock in Bb. destruct b as [[p0 A0] n0]. cbn in Bb, Hr |- *. lia. }
    assert (HI : forall x, hook_XA x -> x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI).
    { intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hx.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI. assert (PAEF_BLOCK + 12 <= AddrAUS.img_hi) by (vm_compute; discriminate). assert (AddrAUS.d_fa_n + 4 <= AddrAUS.img_hi) by (vm_compute; discriminate). unfold PAEF_BLOCK in *; lia. }
    assert (access : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB SPR a \/
      m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).
    { pose proof HC as copy. destruct copy as [[H1 _]|[(b & Hb & Hr)|[(b & Hb & Hr & _)|[[Hi _]|(a' & Hsh & _ & ->)]]]].
      - left;left;lia.
      - left;right;right;left. exists (to_ablock b);split.
        + unfold LB;apply in_or_app;left;apply in_map;apply in_or_app;now left.
        + destruct b as [[p A] n];exact Hr.
      - left;right;right;left. exists b;split;[unfold LB;apply in_or_app;now right|exact Hr].
      - left;right;now left.
      - destruct Hsh as [stack|([kind A n] & Hb & Hr)].
        + left;right;right;right. exists a';split;[left;lia|symmetry;apply ArmKeepKitSAU.shad_shadow_of].
        + destruct kind as [p|c].
          * right;exact (exceptional p A n a' Hb Hr).
          * left;right;right;right. exists a';split;[|symmetry;apply ArmKeepKitSAU.shad_shadow_of].
            right;right. exists c,A,n;split;[unfold LB;apply in_or_app;now right|exact Hr]. }
    destruct access as [access|kept];[|exact kept]. apply PR;[exact Ha|exact access|].
    intros [X|X].
      + pose proof (XT a X) as XT1. unfold aclientA in HC.
        destruct HC as [[H1 _]|[(b & Hb & Hr)|[(b & Hb & Hr & _)|[[Hi NA]|(a' & Ha' & _ & ->)]]]].
        * lia.
        * destruct (XB a X) as (b2 & Hb2L & Hb2 & Hr2).
          assert (NDp : List.NoDup (map to_ablock (ac_lb F) ++ map to_ablock (LA ++ LBL))).
          { rewrite <- map_app. unfold LB in ND. exact (NoDup_app_remove_r _ _ ND). }
          assert (NE : to_ablock b <> to_ablock b2)
            by exact (nodup_app_neq _ _ _ _ NDp (in_map _ _ _ Hb) (in_map _ _ _ Hb2)).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _
                        (to_ablock b) (to_ablock b2) HP
                        ltac:(unfold LB; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb)
                        ltac:(unfold LB; apply in_or_app; left; apply in_map; exact Hb2L) NE) as D.
          unfold to_ablock in D. destruct b as [[p0 A0] n0], b2 as [[p1 A1] n1]. cbn in D, Hr, Hr2. lia.
        * destruct (XB a X) as (b2 & Hb2L & _ & Hr2).
          assert (NE : to_ablock b2 <> b)
            by (unfold LB in ND; exact (nodup_app_neq _ _ _ _ ND (in_map _ _ _ Hb2L) Hb)).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _
                        (to_ablock b2) b HP
                        ltac:(unfold LB; apply in_or_app; left; apply in_map; exact Hb2L)
                        ltac:(unfold LB; apply in_or_app; right; exact Hb) NE) as D.
          unfold to_ablock in D. destruct b2 as [[p1 A1] n1]. cbn in D, Hr2. lia.
        * pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI) as AIM.
          destruct Hi as (iv & Hiv & Hr). pose proof (AIM iv Hiv). lia.
        * destruct (XB _ X) as (b2 & Hb2L & _ & Hr2).
          destruct b2 as [[p1 A1] n1].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p1 A1 n1 HP
                        ltac:(unfold LB; apply in_or_app; left;
                              change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p1) A1 n1)
                                with (to_ablock (p1, A1, n1)); apply in_map; exact Hb2L)) as (_ & (ABK & _) & _).
          assert (A47 : 0 <= a' < 2^47).
          { destruct Ha' as [Y|(b & Hb & Hr)]; [lia|].
            pose proof (FKA b Hb) as FK.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FK.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KLOW,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in FK. lia. }
          cbn in Hr2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in ABK.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KLOW,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in ABK.
          unfold shadow_of, SHB in Hr2. rewrite Z.shiftr_div_pow2 in Hr2 by lia.
          Z.div_mod_to_equations. lia.
      + apply (HI a) in X as XH. unfold aclientA in HC.
        destruct HC as [[H1 _]|[(b & Hb & Hr)|[(b & Hb & Hr & _)|[[Hi NA]|(a' & Ha' & _ & ->)]]]].
        * lia.
        * pose proof (BB (to_ablock b) ltac:(unfold LB; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb)) as Bb.
          unfold to_ablock in Bb. destruct b as [[p0 A0] n0]. cbn in Bb, Hr. lia.
        * pose proof (BB b ltac:(unfold LB; apply in_or_app; right; exact Hb)) as Bb. lia.
        * exact (NA (hook_XA_alib a X)).
        * assert (A0 : 0 <= a').
          { destruct Ha' as [Y|(b & Hb & Hr)]; [lia|].
            pose proof (FKA b Hb) as FK.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FK.
            assert (IH0 : 0 <= AddrAUS.img_hi) by (vm_compute; discriminate). lia. }
          unfold shadow_of, SHB in XH. rewrite Z.shiftr_div_pow2 in XH by lia.
          assert (IHS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI < 2147450880)
            by (vm_compute; reflexivity).
          pose proof (Z.div_pos a' (2 ^ 3) A0 ltac:(lia)). lia.
  Qed.


  Lemma presSA_callX : forall F RNG s LA LBL XL SPR m m',
    AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m -> actx_siteA F ->
    (forall b, In b (ac_fk F) -> exists c, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_kind b
                                           = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) ->
    SPR <= ac_sp F -> libdomA LA LBL XL ->
    callpresA (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) SPR XL m m' ->
    presFA AI F (fun _ => False) m m'.
  Proof.
    intros F RNG s LA LBL XL SPR m m' heap site fake le dom keep.
    apply (presSA_call_shadow F RNG s LA LBL XL SPR m m' heap site);[|exact le|exact dom|exact keep].
    intros p A n a here. destruct (fake _ here) as (c & same). discriminate same.
  Qed.

  Lemma presSA_call_heap F RNG s LA LBL XL SPR m m' RNG' s' LA' LBL' :
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> actx_siteA F ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA' LBL') m' ->
    SPR<=ac_sp F -> libdomA LA LBL XL -> callpresA (LBa F LA LBL) SPR XL m m' -> presFA AI F (fun _ => False) m m'.
  Proof.
    intros before site after le dom keep. apply (presSA_call_shadow F RNG s LA LBL XL SPR m m' before site);[|exact le|exact dom|exact keep].
    intros p A n a here within.
    destruct (ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a before (In_LBa_fk F LA LBL _ here) after (In_LBa_fk F LA' LBL' _ here) within) as (same & writable).
    split;[exact same|intros _;exact writable].
  Qed.
  

  Lemma statics_s_factsA :
    (A_DSLC_LO <=? AddrAUS.d_fa_ready) && (AddrAUS.d_sc_win + 32 <=? A_DSLC_HI)
    && (A_DSLC_LO <=? AddrAUS.d_dsl_alloc_armed) && (AddrAUS.d_dsl_alloc_armed + 32 <=? A_DSLC_HI)
    && (A_DSLC_HI <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI)
    && ((AddrAUS.d_fa_n + 4 <=? AddrAUS.d_fa_ready) || (AddrAUS.d_sc_win + 32 <=? AddrAUS.d_fa_n))
    && ((AddrAUS.d_fa_n + 4 <=? AddrAUS.d_dsl_alloc_armed) || (AddrAUS.d_dsl_alloc_armed + 32 <=? AddrAUS.d_fa_n))
    && ((PAEF_BLOCK + 12 <=? AddrAUS.d_fa_ready) || (AddrAUS.d_sc_win + 32 <=? PAEF_BLOCK + 8))
    && ((PAEF_BLOCK + 12 <=? AddrAUS.d_dsl_alloc_armed) || (AddrAUS.d_dsl_alloc_armed + 32 <=? PAEF_BLOCK + 8)) = true.
  Proof. vm_compute. reflexivity. Qed.

  

  Lemma call_agreeSA : forall (librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
      (hp : option zobj -> Z -> Prop) F RNG RNG' s s' m m' (d dg : DS) ps LA0 LBL NL (p : aptrA) A n SPR
      (X : Z -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lib_lawsA librep hp ->
    (exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv) ->
    librep m d ps LA0 LBL -> arena_blocks_ofA d LA0 ->
    d_arena dg = (p, n) :: d_arena d -> d_h dg = d_h d -> d_t dg = d_t d -> d_blocks dg = d_blocks d ->
    AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ ((p, A, n) :: LA0) ++ LBL) ++ ac_fk F) m ->
    AHEAPa (ac_L F) RNG' (psa_m s') (map to_ablock (ac_lb F ++ ((p, A, n) :: LA0) ++ NL ++ LBL) ++ ac_fk F) m' ->
    (forall a, X a -> (A + 16 <= a < A + n) \/ hook_XA a
                      \/ (exists b, In b NL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI
         (map to_ablock (ac_lb F ++ ((p, A, n) :: LA0) ++ LBL) ++ ac_fk F) SPR a -> ~ X a ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    librep m' dg ps ((p, A, n) :: LA0) LBL.
  Proof.
    intros librep hp F RNG RNG' s s' m m' d dg ps LA0 LBL NL p A n SPR X LL ADS LR ABO EA EH ET EB HP HP' XS PR.
    pose proof statics_s_factsA as SF.
    repeat match type of SF with
           | (_ && _) = true => apply andb_prop in SF; destruct SF as [SF ?]
           end.
    repeat match goal with
           | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
           | H : (_ || _) = true |- _ => apply orb_prop in H; rewrite !Z.leb_le in H
           end.
    set (L0 := map to_ablock (ac_lb F ++ ((p, A, n) :: LA0) ++ LBL) ++ ac_fk F) in *.
    set (L1 := map to_ablock (ac_lb F ++ ((p, A, n) :: LA0) ++ NL ++ LBL) ++ ac_fk F) in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP') as ND1.
    assert (BB0 : forall b, In b L0 ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= ab_addr b
                    /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP)
      by (intros b Hb; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ b HP Hb)).
    assert (BB1 : forall b, In b L1 ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= ab_addr b
                    /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP)
      by (intros b Hb; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ b HP' Hb)).
     
    assert (IN0 : forall b, In b LA0 \/ In b LBL -> In (to_ablock b) L0).
    { intros b Hb. unfold L0. apply in_or_app. left. apply in_map. apply in_or_app. right.
      destruct Hb as [Hb|Hb]; [right; apply in_or_app; left; exact Hb| right; apply in_or_app; right; exact Hb]. }
    assert (IN1 : forall b, In b LA0 \/ In b LBL -> In (to_ablock b) L1).
    { intros b Hb. unfold L1. apply in_or_app. left. apply in_map. apply in_or_app. right.
      destruct Hb as [Hb|Hb]; [right; apply in_or_app; left; exact Hb
                              | right; apply in_or_app; right; apply in_or_app; right; exact Hb]. }
    assert (INH : In (to_ablock (p, A, n)) L0).
    { unfold L0. apply in_or_app. left. apply in_map. apply in_or_app. right. left. reflexivity. }
    assert (INN : forall b, In b NL -> In (to_ablock b) L1).
    { intros b Hb. unfold L1. apply in_or_app. left. apply in_map. apply in_or_app. right. right.
      apply in_or_app. right. apply in_or_app. left. exact Hb. }
     
    assert (NEH : forall b, In b LA0 \/ In b LBL -> to_ablock b <> to_ablock (p, A, n)).
    { intros b Hb E.
      assert (NDs : List.NoDup (map to_ablock (((p, A, n) :: LA0) ++ LBL))).
      { unfold L0 in ND0. apply NoDup_app_remove_r in ND0. rewrite map_app in ND0.
        apply NoDup_app_remove_l in ND0. exact ND0. }
      cbn [app map] in NDs. inversion NDs as [|x l NI ND']; subst.
      apply NI. rewrite <- E. apply in_map. apply in_or_app. exact Hb. }
    assert (NEN : forall b b2, In b LA0 \/ In b LBL -> In b2 NL -> to_ablock b <> to_ablock b2).
    { intros b b2 Hb Hb2 E.
      assert (NDs : List.NoDup (map to_ablock (((p, A, n) :: LA0) ++ NL ++ LBL))).
      { unfold L1 in ND1. apply NoDup_app_remove_r in ND1. rewrite map_app in ND1.
        apply NoDup_app_remove_l in ND1. exact ND1. }
      destruct Hb as [Hb|Hb].
      - rewrite (app_assoc ((p, A, n) :: LA0) NL LBL) in NDs. rewrite map_app in NDs.
        apply NoDup_app_remove_r in NDs. rewrite map_app in NDs.
        apply (nodup_app_neq _ _ _ _ NDs (in_map to_ablock ((p,A,n) :: LA0) b (or_intror Hb)) (in_map _ _ _ Hb2)). exact E.
      - rewrite map_app in NDs. apply NoDup_app_remove_l in NDs. rewrite map_app in NDs.
        apply (nodup_app_neq _ _ _ _ NDs (in_map _ _ _ Hb2) (in_map _ _ _ Hb)). symmetry. exact E. }
     
    assert (NXB : forall b a, In b LA0 \/ In b LBL -> ab3_addr b <= a < ab3_addr b + ab3_size b -> ~ X a).
    { intros b a Hb Ha Xa. destruct (XS a Xa) as [Hh|[Hh|(b2 & Hb2 & Hr2)]].
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _
                      (to_ablock b) (to_ablock (p, A, n)) HP (IN0 b Hb) INH (NEH b Hb)) as D.
        unfold to_ablock in D. destruct b as [[p0 A0] n0]. cbn in D, Ha. lia.
      - pose proof (BB0 (to_ablock b) (IN0 b Hb)) as Bb.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA in Hh.
        unfold to_ablock in Bb. destruct b as [[p0 A0] n0]. cbn in Bb, Ha.
        assert (PAEF_BLOCK + 12 <= ABase.AIMG_HI) by (vm_compute; discriminate).
        assert (AddrAUS.d_fa_n + 4 <= ABase.AIMG_HI) by (vm_compute; discriminate).
        unfold ab3_addr, ab3_size in Ha; cbn [fst snd] in Ha. destruct Bb as (low & _); change (ABase.AIMG_HI <= A0) in low. lia.
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _
                      (to_ablock b) (to_ablock b2) HP' (IN1 b Hb) (INN b2 Hb2) (NEN b b2 Hb Hb2)) as D.
        unfold to_ablock in D. destruct b as [[p0 A0] n0], b2 as [[p1 A1] n1]. cbn in D, Ha, Hr2. lia. }
     
    assert (CB : forall b a, In b LA0 \/ In b LBL -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI L0 SPR a).
    { intros b a Hb Ha. right; right; left. exists (to_ablock b). split; [exact (IN0 b Hb)|].
      unfold to_ablock. destruct b as [[p0 A0] n0]. cbn in Ha |- *. lia. }
    destruct LL as [Lfr Lfrs Lvm Lar Lcl Lbeg Lemp Lsta Lfa Lby Lki Lhn Lhs Lhz Lzs].
    apply (Lar m' dg ps LA0 LBL d p A n EA EH ET EB).
    apply (Lfrs m m' d ps LA0 LBL LR); [| exact ABO].
    intros a Ha HC.
    destruct HC as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hs|[Hs|(a' & Ha' & ->)]]]].
    - apply PR; [exact Ha| exact (CB b a (or_intror Hb) Hr)| exact (NXB b a (or_intror Hb) Hr)].
    - pose proof (In_lib_arenaA _ _ Hb) as HbA.
      apply PR; [exact Ha| exact (CB b a (or_introl HbA) Hr)| exact (NXB b a (or_introl HbA) Hr)].
    - destruct ADS as (iv & Hiv & I1 & I2).
      apply PR; [exact Ha| right; left; exists iv; split; [exact Hiv| unfold A_DSLC_LO, A_DSLC_HI in *; lia]|].
      intros Xa. destruct (XS a Xa) as [Hh|[Hh|(b2 & Hb2 & Hr2)]].
      + pose proof (BB0 _ INH) as Bh. cbn in Bh. unfold A_DSLC_LO, A_DSLC_HI in *. lia.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA in Hh. lia.
      + pose proof (BB1 _ (INN b2 Hb2)) as Bn. unfold to_ablock in Bn. destruct b2 as [[p1 A1] n1].
        cbn in Bn, Hr2. unfold A_DSLC_LO, A_DSLC_HI in *. lia.
    - destruct ADS as (iv & Hiv & I1 & I2).
      apply PR; [exact Ha| right; left; exists iv; split; [exact Hiv| unfold A_DSLC_LO, A_DSLC_HI in *; lia]|].
      intros Xa. destruct (XS a Xa) as [Hh|[Hh|(b2 & Hb2 & Hr2)]].
      + pose proof (BB0 _ INH) as Bh. cbn in Bh. unfold A_DSLC_LO, A_DSLC_HI in *. lia.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA in Hh. lia.
      + pose proof (BB1 _ (INN b2 Hb2)) as Bn. unfold to_ablock in Bn. destruct b2 as [[p1 A1] n1].
        cbn in Bn, Hr2. unfold A_DSLC_LO, A_DSLC_HI in *. lia.
    - assert (HB : exists b, (In b LA0 \/ In b LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
      { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)];
          [exists b; split; [right; exact Hb| exact Hr]
          | exists b; split; [left; exact (In_lib_arenaA _ _ Hb)| exact Hr]]. }
      destruct HB as ([[p0 A0] n0] & Hb & Hr).
      destruct (ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p0 A0 n0 a' HP (IN0 _ Hb) HP' (IN1 _ Hb)
                  ltac:(cbn in Hr; lia)) as [E W].
      split; [exact E| intros _; exact W].
  Qed.
End PendCSA.
