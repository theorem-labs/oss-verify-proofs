(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Cells Mem Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostSeqA GzCallA GzCallInstSA GzRepsCA GzWriteSA WriteKitA TrampSysStmt2SA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdHeapKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriterDirectA WriterCommitA WriterBufferInputA WriterBufferModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations. Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation ablk3 := (AsanCtrl.aptr * Z * Z)%type.

Lemma read_prefix (m:mem) buf src n off k :
  0<=off -> 0<=k -> off+k<=n -> n<=zlen src ->
  bytes_at psegsAS m buf (zbytes (zfirst n src)) ->
  rdn psegsAS m (wa (buf+off)) (Z.to_nat k) = Some (zbytes (zfirst k (zskip off src))).
Proof.
  intros O K MAX LEN BY.
  assert (BL:length (zbytes (zfirst n src))=Z.to_nat n).
  { unfold zbytes, zfirst, zlen in *. rewrite length_map,length_firstn;lia. }
  pose proof (bytes_at_rdn psegsAS m buf (zbytes (zfirst n src)) (Z.to_nat off) (Z.to_nat k) BY ltac:(lia)) as RD.
  rewrite Z2Nat.id in RD by lia. rewrite RD;f_equal.
  unfold zbytes,zfirst,zskip. rewrite skipn_map,firstn_map,skipn_firstn_comm,firstn_firstn.
  replace (Nat.min (Z.to_nat k) (Z.to_nat n-Z.to_nat off)) with (Z.to_nat k) by lia. reflexivity.
Qed.

Lemma slice_asan m R buf n off k :
  0<=buf -> buf+n <= 2^60 -> 0<=off -> 0<=k -> off+k<=n ->
  TrampSysStmt2SA.buf_asanA m R buf n -> TrampSysStmt2SA.buf_asanA m R (buf+off) k.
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
  AMalloc_iface.AHEAP AInstanceFSA.AI_SA L R st (GzCallA.gz_blocksA LB LBL FK) m ->
  (forall x,cur<=x<cur+Z.max 1 k -> GzCallInstSA.gzc_aclientA AInstanceFSA.AI_SA (GzCallA.gz_blocksA LB LBL FK) sc x) ->
  ATOP<=bottom -> bottom<sc -> 0<=k -> (cur+k<=bottom \/ sc<=cur).
Proof.
  intros AH SRC FL SC K. destruct (Z_le_gt_dec (cur+k) bottom);[auto|].
  destruct (Z_le_gt_dec sc cur);[auto|exfalso].
  assert (Z.max bottom cur < sc) by lia.
  pose proof (SRC (Z.max bottom cur) ltac:(lia)) as F.
  destruct (ZdHeapKitA.aclient_split2A AInstanceFSA.AI_SA L R st [] (LB++LBL) FK m sc (Z.max bottom cur) AH F);lia.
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
  AMalloc_iface.AHEAP AInstanceFSA.AI_SA L R heap (GzCallA.gz_blocksA LB blocks FK) m ->
  In obj blocks -> 0<=ab3_addr obj -> 0<=h -> 0<=k -> h+k<=len -> len<=ab3_size obj ->
  ab3_addr obj+ab3_size obj<=ATOP -> GzStateA.blk_shA m (ab3_addr obj) len ->
  let dst:=ab3_addr obj+h in
  amem_rng dst k /\ ExecF.rng R dst k /\
  (0<k -> shz psegsAS m dst k /\ Callee6a.asan_win m dst k /\ CalleeF6a.win_shad_rng R dst k).
Proof.
  cbv zeta. intros AH O A H K FIT SZ AP (SH & AM).
  pose proof (WriterCommitA.listed LB blocks FK obj O) as LIST.
  split;[unfold amem_rng in *;intuition lia|]. split.
  - destruct (GzCallInstSA.gzc_aheap_fp_lawA AInstanceFSA.AI_SA L R heap _ m obj AH LIST) as (RG & _).
    eapply ExecF.rng_sub;[exact RG| |];lia.
  - intro POS;split.
    + eapply WriteKitA.wk_shz_sub;[exact A| |exact POS| | |exact SH];pose proof ATOP_hi;lia.
    + eapply (GzCallInstSA.gzc_aheap_winA AInstanceFSA.AI_SA AciLocaleSA.LOCP_SA ltac:(split;vm_compute;congruence)
               L R heap _ m obj (ab3_addr obj+h) k AH LIST);lia.
Qed.

Lemma normalize_shadow (m m':mem) p :
  amem_rng p 248 -> munch [(p+136,p+144)] m m' ->
  forall x,0<=x<2^47 -> m' (wa (shadow_of x))=m (wa (shadow_of x)).
Proof.
  intros PM MU x X. pose proof (WriterDirectA.gwdA_shadow_band 0 0 0 0 0 0 0 0 _ X) as SB.
  apply MU. unfold wa. rewrite unsigned_lit by (unfold SHB,HIGHMEM_LO in SB;lia).
  cbn [outside]. unfold amem_rng in PM. intuition lia.
Qed.

Lemma store_asan (m m':mem) p R addr n :
  0<=n -> amem_rng p 248 -> munch [(p+136,p+144)] m m' -> wmono psegsAS m m' ->
  TrampSysStmt2SA.buf_asanA m R addr n -> TrampSysStmt2SA.buf_asanA m' R addr n.
Proof.
  intros N PM MU WM [Z0|(SH & (AM & SIZE & low & high & H1 & H2 & H3 & H4 & W) & SW & RG)];[now left|right].
  assert (BA : 0<=addr /\ addr+n<2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in AM;lia).
  pose proof (normalize_shadow m m' p PM MU) as S.
  split;[eapply GzStateA.shz_agreeA;[lia|exact SH|apply S;lia|intros;apply S;lia]|].
  split;[|auto]. split;[exact AM|]. split;[exact SIZE|]. exists low,high.
  split;[exact H1|]. split;[exact H2|]. split;[exact H3|]. split;[exact H4|].
  eapply wr_at_transport;[exact W|exact WM].
Qed.

Lemma normalize_effect m d (LB blocks:list ablk3) FK p g lo sp :
  GzWriteSA.gz_whandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m d blocks p g ->
  GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA LB blocks FK) lo sp
    (gzfpA (bmapA (DState.d_blocks d) blocks) p g) [(p+136,p+144)].
Proof.
  intros HD. destruct (WriterDirectA.gwdA_self_blk GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA 0 0 0 0 0 0 0 0
    ltac:(vm_compute;reflexivity) m d LB blocks FK p g (WriterDirectA.gwdA_wc _ _ m d blocks p g HD))
    as (obj & IN & L & R).
  constructor;[right|constructor]. cbn [fst snd]. split;[exists obj;intuition lia|intros;left;lia].
Qed.
