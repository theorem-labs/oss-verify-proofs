(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Cells Mem Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzCallAU GzCallInstSAU GzRepsCAU GzWriteSAU WriteKitA TrampSysStmt2SAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterDirectAU WriterCommitAU WriterBufferInputAU WriterBufferModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations. Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation ablk3 := (AsanCtrl.aptr * Z * Z)%type.

Lemma read_prefix (m:mem) buf src n off k :
  0<=off -> 0<=k -> off+k<=n -> n<=zlen src ->
  bytes_at psegsAUS m buf (zbytes (zfirst n src)) ->
  rdn psegsAUS m (wa (buf+off)) (Z.to_nat k) = Some (zbytes (zfirst k (zskip off src))).
Proof.
  intros O K MAX LEN BY.
  assert (BL:length (zbytes (zfirst n src))=Z.to_nat n).
  { unfold zbytes, zfirst, zlen in *. rewrite length_map,length_firstn;lia. }
  pose proof (bytes_at_rdn psegsAUS m buf (zbytes (zfirst n src)) (Z.to_nat off) (Z.to_nat k) BY ltac:(lia)) as RD.
  rewrite Z2Nat.id in RD by lia. rewrite RD;f_equal.
  unfold zbytes,zfirst,zskip. rewrite skipn_map,firstn_map,skipn_firstn_comm,firstn_firstn.
  replace (Nat.min (Z.to_nat k) (Z.to_nat n-Z.to_nat off)) with (Z.to_nat k) by lia. reflexivity.
Qed.

Lemma slice_asan m R buf n off k :
  0<=buf -> buf+n <= 2^60 -> 0<=off -> 0<=k -> off+k<=n ->
  TrampSysStmt2SAU.buf_asanA m R buf n -> TrampSysStmt2SAU.buf_asanA m R (buf+off) k.
Proof.
  intros B E O K MAX [ZERO|(SH & W & SW & RG)].
  - left;lia.
  - destruct (Z.eq_dec k 0) as [->|NE];[left;reflexivity|right].
    split;[eapply WriteKitA.wk_shz_sub;[exact B| | | |exact E|exact SH];lia|].
    split;[eapply WriteKitA.wk_asan_win_sub;[exact W| | |];lia|].
    split;[eapply WriteKitA.wk_win_shad_rng_sub;[exact SW| | | |];lia|].
    eapply ExecF.rng_sub;[exact RG| |];lia.
Qed.

Lemma stack_apart {rc:runConstT} L R st (LB LBL:list ablk3) FK m sc bottom cur k :
  AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L R st (GzCallAU.gz_blocksA LB LBL FK) m ->
  (forall x,cur<=x<cur+Z.max 1 k -> GzCallInstSAU.gzc_aclientA AInstanceFSAU.AI_SA (GzCallAU.gz_blocksA LB LBL FK) sc x) ->
  ATOP<=bottom -> bottom<sc -> 0<=k -> (cur+k<=bottom \/ sc<=cur).
Proof.
  intros AH SRC FL SC K. destruct (Z_le_gt_dec (cur+k) bottom);[auto|].
  destruct (Z_le_gt_dec sc cur);[auto|exfalso].
  assert (Z.max bottom cur < sc) by lia.
  pose proof (SRC (Z.max bottom cur) ltac:(lia)) as F.
  set (q := Z.max bottom cur) in *. pose proof (@ATOP_lo rc) as AL.
  destruct F as [F | [F | [F | F]]];[lia| | |].
  - destruct F as (iv & E & D). pose proof (AMalloc_iface.AI_aci_img AInstanceFSAU.AI_SA iv E) as BD. unfold ABase.AIMG_HI in BD. lia.
  - destruct F as (ob & I & D). pose proof (AMalloc_iface.AI_block_bounds AInstanceFSAU.AI_SA _ _ _ _ _ _ AH I) as (_ & _ & BD). lia.
  - destruct F as (x & Cl & EX). assert (TOP : x < 2^47).
    { destruct Cl as [T | [(iv & E & RR) | (cls & v & sz & I & RR)] ];[lia| |].
      - pose proof (AMalloc_iface.AI_aci_img AInstanceFSAU.AI_SA iv E) as BD. unfold ABase.AIMG_HI in BD. lia.
      - pose proof (AMalloc_iface.AI_block_bounds AInstanceFSAU.AI_SA _ _ _ _ _ _ AH I) as (_ & _ & BD). cbn in BD. lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in EX.
    rewrite Z.shiftr_div_pow2 in EX by lia. Z.div_mod_to_equations. lia.
Qed.

Lemma handle_apart L p g cur k obj b h :
  In b (gz_blks g) -> b<>gz_self g -> L b=Some obj -> 0<=h -> h+k<=ab3_size obj ->
  (forall x,cur<=x<cur+k -> ~gzfpA L p g x) ->
  ab3_addr obj+h+k<=cur \/ cur+k<=ab3_addr obj+h.
Proof.
  intros I NE E H FIT X.
  destruct (Z_le_gt_dec (ab3_addr obj+h+k) cur);[auto|].
  destruct (Z_le_gt_dec (cur+k) (ab3_addr obj+h));[auto|exfalso].
  specialize (X (Z.max cur (ab3_addr obj+h)) ltac:(lia)). apply X.
  right;exists b,obj;intuition lia.
Qed.

Lemma destination {rc:runConstT} L R heap LB blocks FK m obj h k len :
  AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L R heap (GzCallAU.gz_blocksA LB blocks FK) m ->
  In obj blocks -> 0<=ab3_addr obj -> 0<=h -> 0<=k -> h+k<=len -> len<=ab3_size obj ->
  ab3_addr obj+ab3_size obj<=ATOP -> GzLeafStateAU.blk_shA m (ab3_addr obj) len ->
  let dst:=ab3_addr obj+h in
  amem_rng dst k /\ ExecF.rng R dst k /\
  (0<k -> shz psegsAUS m dst k /\ Callee6a.asan_win m dst k /\ CalleeF6a.win_shad_rng R dst k).
Proof.
  cbv zeta. intros AH O A H K FIT SZ AP (SH & AM).
  pose proof (WriterCommitAU.listed LB blocks FK obj O) as LIST.
  split;[unfold amem_rng in *;intuition lia|]. split.
  - destruct (GzCallInstSAU.gzc_aheap_fp_lawA AInstanceFSAU.AI_SA L R heap _ m obj AH LIST) as (RG & _).
    eapply ExecF.rng_sub;[exact RG| |];lia.
  - intro POS;split.
    + eapply WriteKitA.wk_shz_sub;[exact A| |exact POS| | |exact SH];pose proof ATOP_hi;lia.
    + eapply (GzCallInstSAU.gzc_aheap_winA AInstanceFSAU.AI_SA AciLocaleSAU.LOCP_SAU ltac:(split;vm_compute;congruence)
               L R heap _ m obj (ab3_addr obj+h) k AH LIST);lia.
Qed.

Lemma normalize_shadow (m m':mem) p :
  amem_rng p 248 -> munch [(p+136,p+144)] m m' ->
  forall x,0<=x<2^47 -> m' (wa (shadow_of x))=m (wa (shadow_of x)).
Proof.
  intros PM MU x X. pose proof (WriterDirectAU.gwdA_shadow_band 0 0 0 0 0 0 0 0 _ X) as SB.
  apply MU. unfold wa. rewrite unsigned_lit by (unfold SHB,HIGHMEM_LO in SB;lia).
  cbn [outside]. unfold amem_rng in PM. intuition lia.
Qed.

Lemma store_asan (m m':mem) p R addr n :
  0<=n -> amem_rng p 248 -> munch [(p+136,p+144)] m m' -> wmono psegsAUS m m' ->
  TrampSysStmt2SAU.buf_asanA m R addr n -> TrampSysStmt2SAU.buf_asanA m' R addr n.
Proof.
  intros N PM MU WM [Z0|(SH & (AM & SIZE & low & high & H1 & H2 & H3 & H4 & W) & SW & RG)];[now left|right].
  assert (BA : 0<=addr /\ addr+n<2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in AM;lia).
  pose proof (normalize_shadow m m' p PM MU) as S.
  split;[eapply GzLeafStateAU.shz_agreeA;[lia|exact SH|apply S;lia|intros;apply S;lia]|].
  split;[|auto]. split;[exact AM|]. split;[exact SIZE|]. exists low,high.
  split;[exact H1|]. split;[exact H2|]. split;[exact H3|]. split;[exact H4|].
  eapply wr_at_transport;[exact W|exact WM].
Qed.

Lemma normalize_effect m d (LB blocks:list ablk3) FK p g lo sp :
  GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m d blocks p g ->
  GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB blocks FK) lo sp
    (gzfpA (bmapA (DState.d_blocks d) blocks) p g) [(p+136,p+144)].
Proof.
  intros HD. destruct (WriterDirectAU.gwdA_self_blk GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA 0 0 0 0 0 0 0 0
    ltac:(vm_compute;reflexivity) m d LB blocks FK p g (WriterDirectAU.gwdA_wc _ _ m d blocks p g HD))
    as (obj & IN & L & R).
  constructor;[right|constructor]. cbn [fst snd]. split;[exists obj;intuition lia|intros;left;lia].
Qed.
