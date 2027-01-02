(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import SysfailMainStmtAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section MnCtx.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Local Notation in_ranges := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges.

   
  Definition mn_keep (usp a : Z) : Prop :=
    (usp - 128 <= a < 2 ^ 47)
    \/ (in_ranges CI a /\ ~ (A_READ_STAGE <= a < A_READ_STAGE + A_READ_STAGE_LEN)
        /\ ~ (RERRNO_A <= a < RERRNO_A + 4))
    \/ (exists a', (usp - 128 <= a' < 2 ^ 47 \/ in_ranges CI a') /\ a = shadow_of a').

  

  Definition mn_wsafe (usp : Z) (iv : Z * Z) : Prop :=
    (HIGHMEM_LO <= fst iv /\ snd iv <= usp - 128)
    \/ (shadow_of HIGHMEM_LO <= fst iv /\ snd iv <= shadow_of (usp - 128))
    \/ (A_READ_STAGE <= fst iv /\ snd iv <= A_READ_STAGE + A_READ_STAGE_LEN)
    \/ (RERRNO_A <= fst iv /\ snd iv <= RERRNO_A + 4)
    \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (fst iv) (snd iv).

  Lemma in_ranges_img : forall a, in_ranges CI a -> 0 <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI.
  Proof.
    intros a (iv & IN & L & H).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN). lia.
  Qed.

  Lemma shadow_of_div8 : forall a, 0 <= a -> shadow_of a = a / 8 + SHB.
  Proof. intros a Ha. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

  Lemma mn_wsafe_out : forall usp iv x, ATOP + 4096 <= usp - 128 -> HIGHMEM_LO <= usp - 128 -> usp <= 2 ^ 47 ->
    usp mod 16 = 0 -> mn_wsafe usp iv -> fst iv <= x < snd iv -> ~ mn_keep usp x.
  Proof.
    intros usp [lo hi] x HA HH HU U16 W Hx K. unfold mn_wsafe in W. unfold mn_keep in K. cbn [fst snd] in *.
    rewrite !shadow_of_div8 in W by (unfold HIGHMEM_LO in *; lia).
    unfold A_READ_STAGE, A_READ_STAGE_LEN, RERRNO_A, HIGHMEM_LO, SHB in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in W.
    destruct K as [K|[(K1 & K2 & K3)|(a' & Ha' & ->)]].
    - destruct W as [W|[W|[W|[W|[W|W]]]]]; Z.div_mod_to_equations; lia.
    - apply in_ranges_img in K1. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in K1.
      destruct W as [W|[W|[W|[W|[W|W]]]]]; Z.div_mod_to_equations; lia.
    - assert (A0 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Ha'|Ha']; [lia|]. apply in_ranges_img in Ha'.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Ha'. lia. }
      rewrite shadow_of_div8 in * by lia. unfold SHB in *.
      destruct Ha' as [Ha'|Ha'].
      + destruct W as [W|[W|[W|[W|[W|W]]]]]; Z.div_mod_to_equations; lia.
      + apply in_ranges_img in Ha'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Ha'.
        destruct W as [W|[W|[W|[W|[W|W]]]]]; Z.div_mod_to_equations; lia.
  Qed.

   
  Lemma mn_keep_munch : forall usp W (m m' : mem), ATOP + 4096 <= usp - 128 -> HIGHMEM_LO <= usp - 128 ->
    usp <= 2 ^ 47 -> usp mod 16 = 0 ->
    munch W m m' -> wmono psegsAUS m m' -> Forall (mn_wsafe usp) W ->
    DrvAgree.magree psegsAUS (mn_keep usp) m m'.
  Proof.
    intros usp W m m' HA HH HU U16 MU WM FW a Ha K.
    apply (DrvAgree.magree_of_munch psegsAUS W m m' MU WM a Ha).
    clear MU WM. induction FW as [|[lo hi] W' Hw FW' IH]; cbn [outside]; [exact I|]. split; [|exact IH].
    intros Hx. exact (mn_wsafe_out usp (lo, hi) a HA HH HU U16 Hw Hx K).
  Qed.

   
  Lemma mn_keep_heap : forall usp LB SP (m m' : mem),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI LB SP m m' -> SP <= usp - 128 ->
    ATOP <= usp - 128 ->
    DrvAgree.magree psegsAUS (mn_keep usp) m m'.
  Proof.
    intros usp LB SP m m' P HSP HA a Ha K. apply P; [exact Ha|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr.
    destruct K as [K|[(K1 & _ & _)|(a' & Ha' & ->)]].
    - left. lia.
    - right. left. exact K1.
    - right. right. right. exists a'. split; [destruct Ha' as [X|X]; [left; lia| right; left; exact X]|].
      unfold AsanEmbed.shad, AsanEmbed.ASHOFF, shadow_of, SHB. lia.
  Qed.

  

  Lemma mn_keep_agree : forall usp (F : list (Z * Z)) (dst : Z) (bs : list byte) (m m' : mem),
    ATOP + 4096 <= usp - 128 -> HIGHMEM_LO <= usp - 128 -> usp <= 2 ^ 47 -> usp mod 16 = 0 ->
    0 <= dst -> dst + Z.of_nat (length bs) < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out F (wbytes m (Z_to_bv 64 dst) bs) m' ->
    Forall (fun iv => mn_wsafe usp (fst iv, fst iv + snd iv)) F ->
    mn_wsafe usp (dst, dst + Z.of_nat (length bs)) ->
    DrvAgree.magree psegsAUS (mn_keep usp) m m'.
  Proof.
    intros usp F dst bs m m' HA HH HU U16 D0 D1 AG FW WD a Ha K.
    assert (OF : ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges F (bv_unsigned (Mem.wa a))).
    { unfold Mem.wa. rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; lia).
      clear AG. induction FW as [|[lo n] F' Hw FW' IH]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
      - intros X; exact X.
      - intros [X|X]; [| exact (IH X)]. cbn [fst snd] in Hw.
        exact (mn_wsafe_out usp (lo, lo + n) a HA HH HU U16 Hw ltac:(cbn [fst snd]; lia) K). }
    assert (OD : ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.in_rng (Mem.wa a) (Z_to_bv 64 dst) (Z.of_nat (length bs))).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.in_rng, Mem.wa.
      rewrite !Z_to_bv_unsigned, !bv_wrap_small by (unfold bv_modulus; lia).
      intros X. exact (mn_wsafe_out usp _ a HA HH HU U16 WD ltac:(cbn [fst snd]; lia) K). }
    pose proof (AG (Mem.wa a) OF) as E.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.wbytes_outside bs m (Z_to_bv 64 dst) (Mem.wa a) OD
               ltac:(rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; lia); lia)) in E.
    split; [exact E|]. unfold wview. rewrite E. exact (fun W => W).
  Qed.
End MnCtx.
