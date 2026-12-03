(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step RunConst Arr Cells Mem Frame Walk PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA AddrAUS ExitKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA LayoutA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmLocalKitSA ArmFrameKitSA A_hinsPfA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeMemoryAU GzipOpenModeFrameAU GzipOpenScopeAU GzipOpenReleaseAU GzipOpenOutcomeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module FK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Read := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.
Module Sh := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.
Module Full := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.
Module Store := BuildModeMemoryAU.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
Definition depth := 112.
Section Setup.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Context (fd:bool) (F:actxA) (fb:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (sv:list word) (buf:list byte)
  (la lbl:list (AsanCtrl.aptr*Z*Z)) (err:word).
#[local] Abbreviation j := (GzipOpenReleaseAU.index fd).
#[local] Abbreviation base := (fb+8*j).
#[local] Abbreviation field := (ac_s1 F+GzipOpenOutcomeAU.rw_off fd).
#[local] Abbreviation inner := (ac_s1 F-depth).
#[local] Abbreviation v := (V_A F).
#[local] Abbreviation prog := (to_bytes (d_prog d)).
#[local] Abbreviation zeroes := [Z_to_bv 8 0;Z_to_bv 8 0].
Context (ok:actx_okA F) (stack:ac_sp F=ac_s1 F+SAU_DS_FRAME) (fake:B.ablk fb (fb+1024)) (align:fb mod 64=0)
  (positive:0<zlength (d_prog d)) (inv:Inv.MemInvAo Full.librepFullA HP AI (arm_ctxA F fb) R d s m c la lbl err)
  (slot:LK.arm_slotA Full.librepFullA HP AI F fb R d s m c sv (8*j) j [CB 16 buf] zeroes).
Lemma payload :
  rng R (mv_prog c) (mv_prog_len c) /\ rng R (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))) /\
  mv_prog c+mv_prog_len c<=ac_lo F /\ (base+16<=mv_prog c \/ mv_prog c+mv_prog_len c<=base).
Proof.
  pose proof inv as (_ & (eq & len & _) & _ & _ & _ & heap & _ & _ & _ & _ & _ & start & cfg & end_ & _).
  pose proof ok as (_ & floor & _ & _ & _ & _ & listed & _).
  assert (member:In (ac_buf F) (ac_lb (arm_ctxA F fb)++la++lbl)) by (apply in_or_app;now left).
  pose proof (Inv.blkA_range AI _ _ _ _ _ _ _ _ heap member) as (mapped & capacity & under).
  assert (location:LK.slot_winA fb base (base+16)) by (left;destruct fd;unfold GzipOpenReleaseAU.index,SAU_DS_LOC,SAU_DS_FKN;lia).
  pose proof (LK.slot_blk_apartA AI F fb R (psa_m s) la lbl m _ base (base+16) heap member fake location) as apart.
  change (mv_prog c=ac_pay F) in eq. change (ab3_addr (ac_buf F)<=ac_cfg F) in start.
  change (ac_cfg F+zlength (d_cfg d)<=ac_pay F) in cfg. change (ac_pay F+zlength (d_prog d)<=ab3_addr (ac_buf F)+ab3_size (ac_buf F)) in end_.
  change (mv_prog_len c=zlength (d_prog d)) in len. assert (cfg_len:0<=zlength (d_cfg d)) by (unfold zlength;lia).
  pose proof (Inv.In_LBa_l (arm_ctxA F fb) la lbl _ member) as block.
  destruct (ac_buf F) as [[id a] cap] eqn:buffer. unfold ab3_addr,ab3_size in *;cbn [fst snd] in *.
  destruct (Read.blk_rng_subA AI _ R _ _ m id a cap (mv_prog c) (mv_prog_len c) heap block ltac:(lia) ltac:(lia) ltac:(lia)) as [pr ps].
  split;[exact pr|]. split;[exact ps|]. split;lia.
Qed.
Lemma geometry : Store.layout v base (ac_lo F) inner c prog /\ Store.scalar_layout v base (ac_lo F) inner field /\
  (v+VSIZE<=inner \/ inner+depth<=v) /\ (base+16<=inner \/ inner+depth<=base) /\ (field+4<=inner \/ inner+depth<=field).
Proof.
  destruct (FK.arm_site_ofSA F fb ok fake) as (site & _).
  destruct (Read.rd_pre_ofPA Full.librepFullA HP AI Full.librepFullA _ _ _ _ _ _ _ _ _ site inv positive)
    as (_ & pre & _ & _ & _ & _ & va & pa & img & nonempty).
  destruct payload as (_ & _ & ptop & pmode). destruct (FK.arm_fb_apartSA Full.librepFullA HP AI F fb R d s m c la lbl err ok inv) as [_ different].
  pose proof (GzipOpenModeFrameAU.below F fb ok fake) as (vtop & ftop & _).
  pose proof (LK.arm_slot_numA fb fake) as (above & _). pose proof ok as (al & floor & room & hi & top & _). pose proof (@ATOP_lo rc).
  pose proof (B.ablk_lin _ _ fake) as (_ & f0 & fhi & f47).
  assert (motion:0<=8*j /\ 8*j+16<=1024 /\ 104<=GzipOpenOutcomeAU.rw_off fd<=112 /\ field mod 4=0).
  { destruct fd;unfold GzipOpenReleaseAU.index,GzipOpenOutcomeAU.rw_off,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia. }
  assert (bm:amem_rng base 16) by (unfold amem_rng,B.ablk,B.KLS,B.AIMG_HI,SHB,HIGHMEM_LO in *;lia).
  assert (num:HIGHMEM_LO<=inner-16 /\ ac_lo F+16<=inner /\ field+4<=ac_sp F /\ inner+depth<=field)
    by (unfold depth,SAU_DS_FRAME,ARM_STACK_A,HIGHMEM_LO,ATOP_MIN in *;lia).
  assert (call:amem_rng (inner-16) 16) by (unfold amem_rng;right;unfold depth in *;lia).
  assert (word:amem_rng field 4) by (unfold amem_rng;right;unfold depth in *;lia).
  assert (img_stack:AddrAUS.img_hi<=inner-16) by (change (AddrAUS.img_hi<=inner-16);unfold HIGHMEM_LO in num;lia).
  split.
  - constructor; first [eassumption|unfold depth,SAU_V_SIZE,VSIZE in *;lia|Z.div_mod_to_equations;lia].
  - split;[constructor|];first [eassumption|unfold depth,SAU_V_SIZE,VSIZE in *;lia].
Qed.
Lemma scalar : exists prev, rw_cells psegsAUS m field [C4 prev] /\ bytes_at psegsAUS m (shadow_of field) [Z_to_bv 8 0].
Proof.
  pose proof inv as physical. do 17 (destruct physical as [_ physical]);destruct physical as (stack0 & _ & _ & shadow & _).
  pose proof ok as (al & floor & room & hi & top & _). pose proof (@ATOP_lo rc).
  assert (field_ok:ac_lo F<=field /\ field+4<=ac_sp F /\ field mod 8=0 /\ ac_sp F-ARM_STACK_A<=field).
  { destruct fd;unfold GzipOpenOutcomeAU.rw_off,SAU_DS_FRAME,ARM_STACK_A in *;Z.div_mod_to_equations;lia. }
  destruct (stk_split psegsAUS m (ac_lo F) (field+4) (ac_sp F) stack0 ltac:(lia)) as [to_field _].
  destruct (stk_carve psegsAUS m (ac_lo F) (field+4) 4 to_field ltac:(cbn;lia)) as (_ & bs & cell).
  replace (field+4-Z.of_nat 4) with field in cell by lia.
  destruct cell as [[[len _] data] writable]. change (length bs=4%nat) in len.
  exists (le_bytes_to_word bs);split.
  - assert (encoded:le4 (le_bytes_to_word bs)=bs).
    { unfold le4,le_bytes_to_word;rewrite Z_to_bv_unsigned;unfold bv_wrap,bv_modulus;cbn [Z.of_N].
      rewrite (Z_to_le_bytes_mod 4 _ 64) by lia. rewrite <-len at 1. apply ExitKitSAU.Z_to_le_bytes_bytes_le_to_ZSAU. }
    split;[split;[repeat split|]|exact writable]. cbn [cells_bytes cbytes] in data |- *. rewrite app_nil_r in data |- *. now rewrite encoded.
  - pose proof (Sh.shz0_sub psegsAUS m (ac_sp F-ARM_STACK_A) ARM_STACK_A field 4 ltac:(unfold ATOP_MIN,ARM_STACK_A in *;lia)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) shadow) as clear.
    unfold shz0 in clear. replace (nshz field 4) with 1%nat in clear;[exact clear|].
    apply Nat2Z.inj. rewrite nshz_val by (unfold ATOP_MIN,ARM_STACK_A in *;lia). cbn;Z.div_mod_to_equations;lia.
Qed.
Lemma input : exists prev,
  VAT psegsAUS m v c /\ u8ro psegsAUS m (mv_prog c) prog /\ shz0 psegsAUS m v VSIZE /\ shz psegsAUS m (mv_prog c) (mv_prog_len c) /\
  u8arr psegsAUS m base buf /\ rw_cells psegsAUS m field [C4 prev] /\ bytes_at psegsAUS m (shadow_of base) [Z_to_bv 8 0] /\
  bytes_at psegsAUS m (shadow_of field) [Z_to_bv 8 0] /\ shbase_ok psegsAUS m /\ glob_shzSAU m /\ Z.of_nat (length buf)=16.
Proof.
  destruct (FK.arm_site_ofSA F fb ok fake) as (site & _).
  destruct (Read.rd_pre_ofPA Full.librepFullA HP AI Full.librepFullA _ _ _ _ _ _ _ _ _ site inv positive)
    as (_ & _ & pay & shb & vm & prog' & _). pose proof inv as (physical & _).
  destruct (LK.arm_slot_cellsA Full.librepFullA HP AI _ _ _ _ _ _ _ _ _ _ _ _ slot) as (_ & _ & _ & glob & cell & _).
  pose proof cell as [[[len _] _] _];change (length buf=16%nat) in len. destruct scalar as (prev & word & field_sh).
  destruct (GzipOpenScopeAU.regions Full.librepFullA F fb R d s m c sv j [CB 16 buf]
    ltac:(destruct fd;[now right|now left]) eq_refl slot) as (_ & zero & _).
  assert (sh:shadow_of base=shadow_of fb+j) by (rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
  exists prev;rewrite sh. do 4 (split;[assumption|]). split;[exact (u8arr_of_rw_cells _ _ _ _ _ cell)|].
  repeat first [assumption|split|lia].
Qed.
Lemma ranges :
  rng R (ac_lo F) (inner+depth-ac_lo F) /\ rng R v VSIZE /\ rng R (shadow_of v) (Z.of_nat (nshz v VSIZE)) /\
  rng R base 16 /\ rng R (shadow_of base) 1 /\ rng R field 4 /\ rng R (shadow_of field) 1.
Proof.
  pose proof slot as (fp & mc & _). pose proof fp as (stk_r & stk_sh & _ & _ & _ & vr & vs & _).
  pose proof ok as (alg & floor & room & _ & _ & _ & _ & top & _). pose proof (@ATOP_lo rc).
  assert (bounds:ac_lo F<=field /\ field+8<=B.al_top (ac_L F) /\ ac_s1 F<=B.al_top (ac_L F))
    by (destruct fd;unfold GzipOpenOutcomeAU.rw_off,SAU_DS_FRAME,ARM_STACK_A in *;lia).
  destruct (LK.arm_slot_rngA Full.librepFullA HP AI F fb R d s m c (8*j) 16 j 2 ltac:(destruct fd;vm_compute;intuition congruence) fp mc) as [data shade].
  assert (sh:shadow_of base=shadow_of fb+j) by (rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
  split;[eapply rng_sub;[exact stk_r|lia|unfold depth;lia]|]. split;[exact vr|]. split;[exact vs|]. split;[exact data|].
  split;[rewrite sh;eapply rng_sub;[exact shade|lia|lia]|]. split;[eapply rng_sub;[exact stk_r|lia|lia]|].
  eapply rng_sub;[exact stk_sh| |];rewrite !shadow_of_div;Z.div_mod_to_equations;lia.
Qed.
End Setup.
