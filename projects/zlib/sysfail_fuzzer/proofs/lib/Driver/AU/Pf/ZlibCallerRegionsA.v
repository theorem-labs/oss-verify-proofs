(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ZlibCallerBytesA.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells Bytes Arr InitMem SysStep MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA StackA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtSAE.
Import ListNotations.
Local Open Scope Z_scope.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcStmtSAE.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation mem := (word -> option byte).
Module Keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.
Module Bytes := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ZlibCallerBytesA.
Section Preserve.
  Context {rc : runConstT}.
  #[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
  #[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
  #[local] Abbreviation AHEAPa := (Alloc.AHEAP AI).
  #[local] Abbreviation CI := (Alloc.aci AI).
  Lemma regions : forall (F : actxA) fb RNG (s : PStateA) (m m' : mem) d c err LA LBL (LA0 : list ablk3)
      (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 dlen dlc slc : Z),
    Block.ablk fb (fb+1024) -> actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    AHEAPa (ac_L F) RNG (psa_m s) (LBa (arm_ctxA F fb) LA LBL) m ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> 0 <= dlen <= 16384 ->
    (fb+32 <= dlc /\ dlc+8 <= fb+864) -> ((fb+32 <= slc /\ slc+8 <= fb+864) \/ slc = 0) ->
    Opened.MemInvAo LR HP AI (arm_ctxA F fb) RNG d s m c LA LBL err ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa (arm_ctxA F fb) LA LBL) (ac_s1 F) a ->
       ~ C.zcXA (A2 + 16) dlen dlc slc a -> Bytes.kept m m' a) ->

    (forall x, Block.in_ranges CI x -> ~ A_hookStmt.hook_XA x -> ~ (RERRNO_A<=x<RERRNO_A+4) -> Bytes.kept m m' x) /\
    (forall x, ATOP<=x<2^47 \/ Block.in_ranges CI x \/ Block.in_fake (LBa (arm_ctxA F fb) LA LBL) x -> Bytes.kept m m' (shadow_of x)) /\
    (forall x, V_A F<=x<V_A F+SAU_V_SIZE -> Bytes.kept m m' x) /\
    (forall x, ab3_addr (ac_buf F)<=x<ab3_addr (ac_buf F)+ab3_size (ac_buf F) -> Bytes.kept m m' x) /\
    (forall b x, In b LA -> 16<=ab3_size b -> ab3_addr b<=x<ab3_addr b+16 -> Bytes.kept m m' x).
  Proof.
    intros F fb R s m m' d c err LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 cap dlc slc fake ctx top heap list bound dcell scell opened raw.
    destruct (Bytes.regions F fb R s m m' LA LBL LA0 p1 p2 p3 p4 A1 A2 A3 A4 cap dlc slc fake ctx top heap list bound dcell scell raw)
      as (_ & fake_bytes & _ & _ & block_bytes & dst_bytes).
    pose proof (@ATOP_range rc) as (low & high). unfold ATOP_MIN,ATOP_MAX in low,high.
    pose proof ctx as (_ & _ & _ & _ & _ & _ & input & _ & _ & _ & (cf & member & fit) & _).
    assert (dst : In (p2,A2,16400) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app;right;apply in_or_app;left;rewrite list;apply in_or_app;right;cbn;tauto. }
    pose proof (Opened.blkA_range AI _ _ _ (arm_ctxA F fb) LA LBL m _ heap dst) as (space & _ & ceiling).
    unfold ab3_addr,ab3_size in space,ceiling. cbn [fst snd] in space,ceiling.
    unfold Block.ablk,Block.KLS,Block.AIMG_HI in fake,space.
    assert (in_image : forall x, Block.in_ranges CI x -> 0<=x<AddrAUS.img_hi).
    { intros x (iv & inside & loc). pose proof (Alloc.AI_aci_img AI iv inside). pose proof (Alloc.AI_aci_lo AI iv inside).
      unfold Block.AIMG_HI in *. lia. }
    split.
    { intros x inside nohook noerr. pose proof (in_image x inside) as loc.
      apply raw; [lia|right; left;exact inside|].
      intros [writes|[writes|[[used writes]|[writes|writes]]]];try contradiction;lia. }
    split.
    { intros a region.
      assert (range : 0<=a<2^47).
      { destruct region as [stk|[img|(cl & base & size & live & loc)]].
        - lia.
        - pose proof (in_image a img);lia.
        - pose proof (Alloc.AI_block_bounds AI _ _ _ _ _ _ heap live) as (start & _ & limit).
          cbn [Block.ab_addr Block.ab_size] in start,limit. unfold Block.AIMG_HI in start;lia. }
      assert (number : SHB <= shadow_of a < HIGHMEM_LO) by (rewrite shadow_of_div;unfold SHB,HIGHMEM_LO;clear - range;Z.div_mod_to_equations;lia).
      apply raw; [unfold SHB,HIGHMEM_LO in number;lia|right;right;right;exists a;split;[exact region|symmetry;apply Keep.shad_shadow_of]|].
      intros [writes|[writes|[[used writes]|[writes|writes]]]]; unfold SHB,HIGHMEM_LO,A_hookStmt.hook_XA,PAEF_BLOCK,RERRNO_A in *;lia. }
    split.
    { intros x loc. pose proof (ArmFrameKitSA.arm_fb_apartSA LR HP AI F fb R d s m c LA LBL err ctx opened) as (_ & apart).
      apply (fake_bytes cf (ac_fr F) (AFake_iface.fk_fsize cf) x);[right;exact member| | |].
      - unfold V_A,SAU_V_OFF,SAU_V_SIZE in *;lia.
      - lia.
      - intros [nz writes]. lia. }
    assert (tail : In (p2,A2,16400) (scr_tailA LA)).
    { unfold scr_tailA;rewrite list,length_app;cbn [length].
      replace (length LA0+4-3)%nat with (S (length LA0)) by lia;rewrite skipn_app, skipn_all2 by lia.
      replace (S (length LA0)-length LA0)%nat with 1%nat by lia;cbn;tauto. }
    split.
    { intros x loc. eapply (block_bytes (ac_buf F)); [apply in_or_app;left;exact input| |exact loc].
      intros eq. eapply (Opened.scr_neqA AI _ _ _ (arm_ctxA F fb) LA LBL m (p2,A2,16400) (to_ablock (ac_buf F)) heap tail).
      - apply in_or_app;left;apply in_map;apply in_or_app;left;exact input.
      - symmetry;exact eq. }
    intros [[p base] n] x member' enough loc.
    destruct (Z.eq_dec base A2) as [->|apart].
    - apply dst_bytes;unfold ab3_addr,ab3_size in *;cbn [fst snd] in *;lia.
    - apply (block_bytes (p,base,n));[apply in_or_app;right;apply in_or_app;left;exact member'| |unfold ab3_addr,ab3_size in *;cbn [fst snd] in *;lia].
      intro eq. apply (f_equal Block.ab_addr) in eq. exact (apart eq).
  Qed.
End Preserve.
