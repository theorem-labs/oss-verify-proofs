(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require NewGlobalKeepA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Definition ptr (file:bool) := if file then AddrAUS.d_sc_file else AddrAUS.d_sc_io.
Definition size (file:bool) : Z := if file then 65536 else 32769.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Ltac number := first [reflexivity|apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity].
Lemma range file : 0<=ptr file /\ AddrAUS.img_lo<=ptr file /\ ptr file+size file<=AddrAUS.img_hi /\
 AddrAUS.img_lo<=64*(ptr file/64) /\ 64*((ptr file+size file+63)/64)<=AddrAUS.img_hi.
Proof. destruct file;repeat split;number. Qed.
Section Source.
 Context {rc:runConstT}.
 Lemma image_geometry_at file R m offset n : 0<=offset -> 0<n -> offset+n<=size file ->
 ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
 ExecF.rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) -> glob_shzSAU m ->
 shz psegsAUS m (ptr file+offset) n /\ Callee6a.asan_win m (ptr file+offset) n /\
 ExecF.rng R (ptr file+offset) n /\ CalleeF6a.win_shad_rng R (ptr file+offset) n.
 Proof.
  intros start len fits image shadow (globals & _).
  assert (row:In (ptr file,size file) GlobShzA.ASAN_GLOBALS_A) by (destruct file;GlobShzA.row_in).
  assert (data:~GlobShzA.relro_globA (ptr file)) by (destruct file;unfold GlobShzA.relro_globA;intros [L H];vm_compute in H;discriminate).
  destruct (range file) as (nonneg & low & high & sl & sh).
  destruct (GlobShzA.glob_okA m (ptr file) (size file) globals row data) as (clean & area & cap & l & h & al & ah & vl & vh & wr).
  split;[eapply A_dkitF.shz_sub;[exact clean|lia|lia|lia|lia]|]. split.
  - split;[unfold amem_rng in *;lia|]. split;[lia|]. exists l,h;repeat first [split;[assumption|]|split;[lia|]|assumption].
  - split;[eapply ExecF.rng_sub';[exact image|lia]|].
    unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub';[exact shadow|].
    unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia.
 Qed.
 Lemma image_geometry file R m n : 0<n<=size file -> ExecF.rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
 ExecF.rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) -> glob_shzSAU m ->
 shz psegsAUS m (ptr file) n /\ Callee6a.asan_win m (ptr file) n /\
 ExecF.rng R (ptr file) n /\ CalleeF6a.win_shad_rng R (ptr file) n.
 Proof.
  intros len image shadow glob. pose proof (image_geometry_at file R m 0 n ltac:(lia) ltac:(lia) ltac:(lia) image shadow glob) as at_root.
  now rewrite Z.add_0_r in at_root.
 Qed.
 Lemma geometry file F R m n : 0<n<=size file -> fpA F R -> glob_shzSAU m ->
 shz psegsAUS m (ptr file) n /\ Callee6a.asan_win m (ptr file) n /\
 ExecF.rng R (ptr file) n /\ CalleeF6a.win_shad_rng R (ptr file) n.
 Proof. intros len (_ & _ & image & shadow & _) globals;apply image_geometry;assumption. Qed.
 Lemma across_grant file F LA LBL sp m mx bs : actx_siteA F ->
  A_zallocA.zpresA AI (LBa F LA LBL) sp (V_A F) m mx -> Z.of_nat (length bs)<=size file ->
  bytes_at psegsAUS m (ptr file) bs -> bytes_at psegsAUS mx (ptr file) bs.
 Proof.
  intros site keep length data.
  eapply (DrvAgree.bytes_at_magree psegsAUS (ABase.in_ranges (AMalloc_iface.aci AI)));[|exact data|].
  - intros a _ client;exact (NewGlobalKeepA.client F LA LBL sp m mx site keep a client).
  - intros a cell. rewrite AInstanceFSAU.AI_SA_aci. eapply (GlobalShadowAU.covb_in_ranges _ a (ptr file) (ptr file+size file));[lia|destruct file;vm_compute;reflexivity].
 Qed.
End Source.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Tac Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require BlkFactsKA AcquireHeadA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Inductive heap_buffer := ScratchDictionary | ScratchOutput.
Definition pointer_cell kind := match kind with ScratchDictionary => AddrAUS.d_sc_dict | ScratchOutput => AddrAUS.d_sc_out end.
Definition payload_size kind : Z := match kind with ScratchDictionary => 32768 | ScratchOutput => 16384 end.
Definition block_size kind := payload_size kind + 16.
Inductive origin := Static (file:bool) | Heap (kind:heap_buffer) (address:Z).
Definition Dictionary := Heap ScratchDictionary.
Definition Output := Heap ScratchOutput.
Definition file o := match o with Static f => f | Heap _ _ => false end.
Definition argument o := match o with Static _ => AddrAUS.d_sc_io | Heap _ a => a end.
Definition address o := match o with Static f => ptr f | Heap _ a => a end.
Definition capacity o := match o with Static f => size f | Heap k _ => payload_size k end.
Lemma capacity_bounds o : 0<capacity o<=65536.
Proof. destruct o as [[]|[] a];cbn;lia. Qed.
Definition located o (m:mem) := match o with Static _ => True | Heap k a =>
  0<a<2^64 /\ rw_cells psegsAUS m (pointer_cell k) [C8 (Z_to_bv 64 a)] end.
Definition member o (LA:list (AsanCtrl.aptr*Z*Z)) := match o with Static _ => True | Heap k a =>
  exists p, In (p,a-16,block_size k) LA end.
Lemma located_keep o m mx sp : AddrAUS.img_hi<=sp-48 -> located o m -> munch [(sp-48,sp)] m mx -> wmono psegsAUS m mx -> located o mx.
Proof.
 destruct o as [f|k a];[tauto|]. intros floor [ar cell] mu mono. split;[exact ar|].
 eapply rw_cells_transport;[exact cell|exact mu|exact mono|]. cbn [disjoint_from]. split;[left|exact I].
 change (pointer_cell k+8<=sp-48). assert (pointer_cell k+8<=AddrAUS.img_hi) by (destruct k;number). lia.
Qed.

Section Arena.
 Context {rc:runConstT}.
 Variables (F:actxA) (R:ExecF.footprint) (s:PStateA) (m:mem) (LA LBL:list (AsanCtrl.aptr*Z*Z)).
 #[local] Abbreviation heap := (AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F LA LBL) m).
 Lemma find o d : located o m -> scratch_okA m d LA -> heap -> member o LA.
 Proof.
  destruct o as [f|k a];[tauto|]. intros (ar & cell) (_ & _ & _ & _ & tail & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4 & j1 & j2 & j3 & ls & _ & c2 & c3 & _) hp.
  assert (selected : exists p base, In (p,base,block_size k) LA /\ rw_cells psegsAUS m (pointer_cell k) [C8 (Z_to_bv 64 (base+16))]).
  { destruct k;[exists p3,a3|exists p2,a2];split;first [assumption|rewrite ls;apply in_or_app;right;cbn;tauto]. }
  destruct selected as (p & base & inside & actual).
  pose proof (blkA_range AI _ _ _ _ _ _ _ _ hp (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl inside))))) as (blk & _).
  change (ABase.ablk base (base+block_size k)) in blk. pose proof (ABase.ablk_lin _ _ blk) as (_ & low & _ & high).
  pose proof (f_equal bv_unsigned (A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ cell actual)) as E.
  assert (base_ok : 0<=base+16<2^64) by (destruct k;change (base+32784+8<=2^47) in high || change (base+16400+8<=2^47) in high;lia).
  rewrite (unsigned_lit a), (unsigned_lit (base+16)) in E by lia. exists p. replace (a-16) with base by lia. exact inside.
 Qed.
 Lemma bounds o : heap -> member o LA -> 0<=address o /\ address o+capacity o<=ATOP.
 Proof.
  intros hp. destruct o as [f|k a].
  - intros _. pose proof (range f) as (low & _ & hi & _). pose proof (@ATOP_lo rc). assert (AddrAUS.img_hi<=ATOP_MIN) by number. cbn;lia.
  - intros (p & inside). pose proof (blkA_range AI _ _ _ _ _ _ _ _ hp (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl inside))))) as (blk & _ & hi).
    change (ABase.ablk (a-16) (a-16+(block_size k))) in blk. pose proof (ABase.ablk_lin _ _ blk) as (_ & low & top & _). cbn [address capacity];unfold block_size in top;lia.
 Qed.
 Lemma regions o n : member o LA -> heap -> fpA F R -> glob_shzSAU m -> 0<n<=capacity o ->
    shz psegsAUS m (address o) n /\ Callee6a.asan_win m (address o) n /\ ExecF.rng R (address o) n /\ CalleeF6a.win_shad_rng R (address o) n.
 Proof.
  destruct o as [f|k a];[intros _ _ fp gs len;exact (geometry f F R m n len fp gs)|]. intros (p & inside) hp _ _ len.
  eapply (BlkFactsKA.blk_factsK AI _ _ _ _ _ p (a-16) (block_size k) a n hp);[apply In_LBa_l with (b:=(p,a-16,(block_size k)));apply in_or_app;right;apply in_or_app;now left|lia|cbn [capacity] in len;unfold block_size;lia|lia].
 Qed.
 Lemma retained o sp mx bs : actx_siteA F -> heap -> member o LA -> A_zallocA.zpresA AI (LBa F LA LBL) sp (V_A F) m mx ->
   Z.of_nat (length bs)<=capacity o -> bytes_at psegsAUS m (address o) bs -> bytes_at psegsAUS mx (address o) bs.
 Proof.
  destruct o as [f|k a];[intros site _ _;exact (across_grant f F LA LBL sp m mx bs site)|].
  intros site hp (p & inside) keep len data. cbn [capacity] in len. assert (all:In (p,a-16,(block_size k)) (ac_lb F++LA++LBL)) by (apply in_or_app;right;apply in_or_app;now left).
  pose proof (V_apart_blk AI F 0 R s LA LBL m hp site (p,a-16,(block_size k)) all) as apart. change (a-16+(block_size k)<=V_A F \/ V_A F+SAU_V_SIZE<=a-16) in apart.
  eapply (DrvAgree.bytes_at_magree psegsAUS (fun x=>a<=x<a+Z.of_nat (length bs)));[|exact data|].
  - intros x valid cell. apply (keep x valid).
    + right;right;left. exists (to_ablock (p,a-16,(block_size k))). split;[apply In_LBa_l;exact all|]. change (a-16<=x<a-16+(block_size k)). unfold block_size;lia.
    + unfold SAU_V_SIZE,block_size in apart. lia.
  - intros x bound;exact bound.
 Qed.
End Arena.
Lemma separated {rc:runConstT} o F R s m p A n LA LBL : 0<n<=capacity o -> member o LA ->
 AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F ((p,A,16+n)::LA) LBL) m ->
 A+16+n<=address o \/ address o+n<=A+16.
Proof.
 intros len own hp. assert (head:In (to_ablock (p,A,16+n)) (LBa F ((p,A,16+n)::LA) LBL)) by (apply In_LBa_l;apply in_or_app;right;now left).
 destruct o as [f|k a].
 - pose proof (range f) as (_ & _ & bound & _). pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ hp head) as (img & _).
   change (AddrAUS.img_hi<=A) in img. right;cbn in *;lia.
 - destruct own as (q & inside). assert (tail:In (q,a-16,(block_size k)) (LA++LBL)) by (apply in_or_app;now left).
   assert (old:In (to_ablock (q,a-16,(block_size k))) (LBa F ((p,A,16+n)::LA) LBL)) by (apply In_LBa_l;apply in_or_app;right;now right).
   pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ hp) as nd.
   pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ hp head old (AcquireHeadA.different _ _ _ _ _ nd tail)) as apart.
   change (A+(16+n)<=a-16 \/ a-16+(block_size k)<=A) in apart. cbn [address capacity] in len |- *;unfold block_size in apart;lia.
Qed.
