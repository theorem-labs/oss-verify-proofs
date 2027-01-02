(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells FP Frame Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU StackA ShadowWrA ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzRepsCAU GzWriteSAU GzStateAU GzCallAU GzCallInstSAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepA A_minvA A_zallocA ShadowKitA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_iinitFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsMemchrWindowAU GzipReadSourceAU GzipReadFieldsAU
  GzipGetsCopyInputsAU GzipGetcCallerAU GzipGetcRangeAU GzipGetcBufferAU GzRdOpsNrLeafPfAU CharNativeRepresentationAU BufferSourceAU.
Import ListNotations. Local Open Scope Z_scope.
Module W := GzipGetsMemchrWindowAU.
Module G := GzipBufferedGets.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Native := GzRdOpsNrLeafPfAU.
Local Notation wz := (Z_to_bv 64).
Local Notation zero := (Z_to_bv 8 0).
Local Notation io := AddrAUS.d_sc_io.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation count bs := (Z.of_nat (length bs)).

Definition ready {rc:runConstT} := @GzipGetsCopyInputsAU.ready rc.

Section Input.
Context {rc:runConstT}.
Local Lemma bounds L R st lb lib fk m d p g : H.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) m ->
  handle m d lib p g -> forall b k, In b (gz_blks g) -> lm d lib b=Some k ->
    AddrAUS.img_hi<=ab3_addr k /\ 0<ab3_size k /\ ab3_addr k+ab3_size k<=ATOP.
Proof.
  intros heap hand b k member mapped.
  assert (present:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)).
  { apply in_or_app;left;apply in_map,in_or_app;right.
    eapply GzStateAU.gz_in_heapA_blk;[exact (proj2 hand)|exact member|exact mapped]. }
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap present) as (low & _ & high).
  pose proof (H.AI_block AI _ _ _ _ _ _ _ _ heap present) as (positive & _).
  refine (conj low (conj _ high)). change (0<snd k). lia.
Qed.

Local Lemma kept table p g m final top k :
  (forall b a, In b (gz_blks g) -> table b=Some a ->
    AddrAUS.img_hi<=ab3_addr a /\ 0<ab3_size a /\ ab3_addr a+ab3_size a<=ATOP) ->
  AddrAUS.img_hi<=p -> p+248<=ATOP -> gz_blkA m p -> ATOP<=top-4240 -> 0<k<=32768 ->
  munch [(io,io+k+1);(top-4240,top-144);(p,p+4);(p+8,p+24)] m final ->
  GzipGetcRangeAU.kept m final table p g.
Proof.
  intros bound above high (_ & _ & app) stack width written.
  assert (region:forall a,p<=a<p+248 \/ gz_blks_fpA table (gz_ownedA g) a -> AddrAUS.img_hi<=a<ATOP).
  { intros a [inside|(id & blk & member & map & inside)];[lia|].
    pose proof (bound id blk (or_intror member) map). change (ab3_addr blk<=a<ab3_addr blk+ab3_size blk) in inside;lia. }
  pose proof (@RunDraw.atop_range rc) as atop.
  assert (picture:0<io /\ io+32769<=AddrAUS.img_hi /\ AddrAUS.img_hi<SHB) by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  assert (shadow:forall a,0<=a<ATOP -> final (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a s. assert (band:SHB<=shadow_of a<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    apply written;rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in band;lia).
    unfold amem_rng,HIGHMEM_LO,SHB in *;cbn [outside];intuition lia. }
  split.
  - intros a member other. pose proof (region _ member). apply written;rewrite wa_unsigned by lia.
    cbn [GzipGetcBufferAU.stores outside] in *;intuition lia.
  - split;[intros a member;apply shadow;pose proof (region _ member);lia|].
    intros b a member mapped. apply shadow. change (0<=ab3_addr a<ATOP). pose proof (bound _ _ (or_intror member) mapped);lia.
Qed.

Lemma terminator m R old index :
  0<=index<32768 -> rw_cells psegsAUS m io [CB 32769 old] -> C.gzc_glob_shzA m ->
  rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) ->
  exists b,rw_cells psegsAUS m (io+index) [C1 b] /\ rng R (io+index) 1 /\
    u8ro psegsAUS m (shadow_of (io+index)) [zero] /\ rng R (shadow_of (io+index)) 1.
Proof.
  intros size whole globals image shfp.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitFS.rw_cells_CB_sub m io 32769 old index 1
    ltac:(lia) ltac:(lia) ltac:(change (index+1<=32769);lia) whole) as one.
  destruct (skipn (Z.to_nat index) old) as [|b rest];[destruct one as [([bad _] & _) _];discriminate|].
  exists b. split;[destruct one as ((_ & v) & wr);split;[split;[cbn;auto|exact v]|exact wr]|].
  assert (picture:AddrAUS.img_lo<=io /\ io+32769<=AddrAUS.img_hi) by (split;apply Z.leb_le;reflexivity).
  split;[eapply rng_sub';[exact image|intros;lia]|].
  destruct (BufferSourceAU.image_geometry false R m 32769 ltac:(change (0<32769<=32769);lia) image shfp globals)
    as ((r & _ & allshadow) & _).
  change (bytes_at psegsAUS m (shadow_of io) (repeat zero 4096++[Z_to_bv 8 r])) in allshadow.
  pose proof (proj1 (proj1 (bytes_at_app _ _ _ _ _) allshadow)) as zeros. change (shz0 psegsAUS m io 32768) in zeros.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m io 32768 (io+index) 1
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) zeros) as shadow.
  unfold shz0,nshz in shadow;replace (io+index+1-1) with (io+index) in shadow by lia;rewrite Z.sub_diag in shadow.
  split;[exact shadow|]. eapply rng_sub';[exact shfp|]. unfold shadow_of,SHB;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8.
  intros;Z.div_mod_to_equations;lia.
Qed.

 
Theorem refill resv D T L R m st d lb lib fk ra sp tp fc lo B p g len cursor off old :
  let top:=bv_unsigned sp in let left:=len-1 in let bytes:=G.line (G.chunk g left) in let k:=count bytes in
  4368<=D -> GzipGetcCallerAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  gz_mode g=GZ_READ -> 0<gz_have g -> 1<len -> 0<=off -> off+len<=32768 -> 0<=cursor<2^64 ->
  rw_cells psegsAUS m (p+8) [C8 (wz cursor)] -> rw_cells psegsAUS m io [CB 32769 old] ->
  exists bx,GzipGetsCopyInputsAU.copy_pre_at R (io+off) cursor (length bytes) (GzStateP.zbytes bytes) bx m (top-144) /\
    0<k<len /\ gz_have g<2^31 /\ gz_ranges g /\ gz_blkA m p /\ gz_fpA R p /\ AddrAUS.img_hi<=p /\ p+248<=ATOP /\
    HIGHMEM_LO<=lo /\ lo<=top-4240 /\ rw_cells psegsAUS m p [C4 (wz (gz_have g))] /\
    rw_cells psegsAUS m (p+16) [C8 (wz (gz_pos g))] /\
    (forall final,munch [(io+off,io+off+k+1);(top-4240,top-144);(p,p+4);(p+8,p+24)] m final ->
       GzipGetcRangeAU.kept m final (lm d lib) p g).
Proof.
  intros top left bytes k deep entry hand mode have limit loff room cr cursor_cell whole.
  pose proof entry as [(heap & _ & _ & _ & cap & sys & _ & _ & floor & valid & rt & globals & stack_shadow & _ &
    (stack_fp & _ & image & shfp) & _) (_ & _ & _ & _ & ceiling & _ & _ & _ & _ & _ & _ & stack_limit & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & reserved).
  change (ATOP+4096<=lo) in floor;fold top in cap,stack,reserved,stack_limit.
  pose proof (@RunDraw.atop_range rc) as atop.
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & _).
  destruct (G.copy_window g left rh have ltac:(unfold left;lia)) as (take & same & _);fold bytes k in take,same.
  assert (kb:0<k<len) by (unfold left in *;lia).
  assert (image_lo:0<AddrAUS.img_hi /\ io+32769<=AddrAUS.img_hi) by (split;apply Z.ltb_lt || apply Z.leb_le;reflexivity).
  pose proof (bounds _ _ _ _ _ _ _ _ _ _ heap hand) as blocks.
  pose proof (proj1 (proj1 hand)) as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & reset & fn & ni & no & ao &
    pad1 & pad2 & zr1 & zr2 & (self & smap & loc & size) & _).
  change (ab3_addr self=p) in loc. change (248<=ab3_size self) in size.
  destruct (blocks _ self (or_introl eq_refl) smap) as (pbase & _ & pmax). rewrite loc in pbase,pmax.
  destruct (GzipReadSourceAU.output _ _ _ _ _ _ m d p g k heap hand mode ltac:(lia)) as
    (h32 & _ & block & countcell & poscell & _ & _ & actual & id & owned & inside & mapped & low & high & ptr & source & sz & rs & sw & ws).
  change (ab3_addr owned<=actual) in low. change (actual+k<=ab3_addr owned+ab3_size owned) in high.
  pose proof (blocks id owned (or_intror inside) mapped) as (base & _ & upper).
  pose proof (f_equal bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ ptr cursor_cell)) as equal.
  rewrite !unsigned_lit in equal by lia;subst actual;rewrite same in source.
  destruct (BufferSourceAU.image_geometry_at false R m off k loff ltac:(lia) ltac:(change (off+k<=32769);lia)
    image shfp globals) as (dz & dw & rd & wd);change (BufferSourceAU.ptr false) with io in *.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitFS.rw_cells_CB_sub m io 32769 old off k
    ltac:(lia) ltac:(lia) ltac:(change (off+k<=32769);lia) whole) as dest.
  unfold k in dest;rewrite Nat2Z.id in dest. eexists;split.
  - unfold GzipGetsCopyInputsAU.copy_pre_at;fold k. split;[exact source|]. split;[apply length_map|].
    split;[exact dest|]. refine (conj sz (conj dz (conj sw (conj dw (conj rt _))))).
    split;[unfold stk_shz0 in *;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub;
      [| | | | |exact stack_shadow];unfold HIGHMEM_LO,top in *;lia|].
    split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped;[exact stack|lia|lia|lia]|].
    split;[eapply rng_sub;[exact stack_fp|unfold top in *;lia|unfold top in *;lia]|]. exact (conj rs (conj rd (conj ws wd))).
  - split;[exact kb|]. split;[exact h32|]. split;[exact (proj1 (GzipReadFieldsAU.status_fields _ _ _ _ (proj1 (proj1 hand))))|].
    split;[exact block|]. split;[exact (CharNativeRepresentationAU.footprint _ _ _ _ _ _ _ _ _ _ hand heap)|].
    split;[exact pbase|]. split;[lia|]. split;[unfold HIGHMEM_LO;lia|]. split;[lia|]. split;[exact countcell|]. split;[exact poscell|].
    intros final written. apply (kept _ p g m final top (off+k) blocks pbase ltac:(lia) block ltac:(lia) ltac:(lia)).
    eapply munch_weaken;[|exact written]. intros x away;clear -away loff;cbn [outside] in *;intuition lia.
Qed.

Theorem at_offset resv D T L R m st d lb lib fk ra sp tp fc lo B p g len cursor off old :
  let top:=bv_unsigned sp in let left:=len-1 in let bytes:=G.line (G.chunk g left) in
  4368<=D -> GzipGetcCallerAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  gz_mode g=GZ_READ -> 0<gz_have g -> 1<len -> 0<=off -> off+len<=32768 -> 0<=cursor<2^64 ->
  rw_cells psegsAUS m (p+8) [C8 (wz cursor)] -> rw_cells psegsAUS m io [CB 32769 old] ->
  GzipGetsCopyInputsAU.ready_at (io+off) R top lo m d lib p g len cursor bytes old.
Proof.
  intros top left bytes deep entry hand mode have width loff capacity cr ptr whole.
  destruct (refill resv D T L R m st d lb lib fk ra sp tp fc lo B p g len cursor off old deep entry hand mode have
    width loff capacity cr ptr whole) as (raw & copy & amount & h32 & ranges & block & hfp & base & high & above &
      lower & count_cell & position & keep).
  fold top left bytes in copy,amount,lower,keep. set (k:=count bytes) in *.
  pose proof entry as [(_ & _ & _ & _ & cap & sys & _ & _ & floor & valid & _ & globals & _ & _ & (sfp & _ & image & shfp) & _)
    (_ & aligned & _ & _ & ceiling & _ & _ & _ & _ & _ & _ & stack_limit & _)]. fold top in cap,aligned,stack_limit.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room);fold top in stack,room.
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc).
  destruct (terminator m R old (off+k) ltac:(lia) whole globals image shfp) as (b & byte & fp & shadow & ws).
  replace (io+(off+k)) with (io+off+k) in byte,fp,shadow,ws by ring.
  exists raw,b. split;[exact copy|]. do 6 (split;[assumption|]). split;[lia|]. split;[exact above|]. split;[lia|]. split;[lia|].
  split;[unfold Native.nrl_geoA;assert (AddrAUS.img_hi<=HIGHMEM_LO) by (apply Z.leb_le;reflexivity);intuition lia|].
  split;[split;[exact image|eapply rng_sub;[exact sfp|lia|lia]]|].
  split;[exact valid|]. split;[apply (proj1 (stk_split _ _ lo (top-144) top stack ltac:(lia)))|].
  exact (conj count_cell (conj ptr (conj position (conj byte (conj fp (conj shadow (conj ws (conj hand (conj whole keep))))))))).
Qed.

Theorem prepare F FB R d s m c la lib er mx p g len cursor :
  let top:=ac_s1 F in let lo:=ac_lo F in let left:=len-1 in let input:=G.chunk g left in let bytes:=G.line input in
  actx_okA F -> ac_sp F=top+SAU_DS_FRAME -> fpA F R -> M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er ->
  handle m d lib p g -> W.window R m p g len cursor -> gz_mode g=GZ_READ -> 0<gz_have g -> 1<len<=32768 ->
  (left<=gz_have g \/ In 10 input) -> munch [(top-2352,top)] m mx -> wmono psegsAUS m mx ->
  mem_inv psegsAUS mx -> stk psegsAUS mx lo (top-144) ->
  exists old, rw_cells psegsAUS m io [CB 32769 old] /\ ready R top lo mx d lib p g len cursor bytes old.
Proof.
  intros top lo left input bytes ok parent area opened hand (clow & chigh & ptr & _) mode have limit complete written wm valid stack.
  set (k:=count bytes).
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & _).
  destruct (G.copy_shape g left rh have ltac:(unfold left;lia) complete) as (take & same & _).
  fold input bytes k in take,same.
  assert (length_ok:0<k<len) by (unfold left in *;lia).
  pose proof ok as (aligned & floor & deep & under & ceiling & _ & _ & stack_top & _). fold lo in floor,deep.
  unfold ARM_STACK_A,SAU_DS_FRAME in deep,parent. pose proof (@RunDraw.atop_range rc) as atop.
  assert (floor_hi:HIGHMEM_LO<=lo) by (unfold HIGHMEM_LO;lia).
  assert (picture:0<io /\ io+32769<=AddrAUS.img_hi /\ AddrAUS.img_hi<SHB /\ SHB<HIGHMEM_LO)
    by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  pose proof (W.opened_heap _ _ _ _ _ _ _ _ _ _ opened) as hp0.
  destruct (W.stack_preserves _ _ _ _ _ _ m mx d p g (top-2352) top hp0 hand ltac:(lia) ltac:(lia) written wm) as (heap & handx).
  pose proof (bounds _ _ _ _ _ _ _ _ _ _ heap handx) as blocks.
  pose proof (proj1 (proj1 handx)) as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & reset & fn & ni & no & ao &
    pad1 & pad2 & zr1 & zr2 &
    (self & smap & loc & size) & _).
  change (ab3_addr self=p) in loc. change (248<=ab3_size self) in size.
  destruct (blocks _ self (or_introl eq_refl) smap) as (pbase & _ & pmax). rewrite loc in pbase,pmax.
  destruct (GzipReadSourceAU.output _ _ _ _ _ _ mx d p g k heap handx mode ltac:(lia)) as
    (have32 & _ & block & countcell & poscell & _ & _ & actual & id & owned & inside & mapped & low & high & ptrx & source & sz & rs & sw & ws).
  assert (cursorx:rw_cells psegsAUS mx (p+8) [C8 (wz cursor)]).
  { eapply rw_cells_transport;[exact ptr|exact written|exact wm|]. cbn [disjoint_from cells_size csize];intuition lia. }
  change (ab3_addr owned<=actual) in low. change (actual+k<=ab3_addr owned+ab3_size owned) in high.
  pose proof (blocks id owned (or_intror inside) mapped) as (blow & _ & bhigh).
  assert (ar:0<=actual<2^64) by lia.
  assert (cr:0<=cursor<2^64) by (change (cursor+Z.min (gz_have g) (len-1)<=ATOP) in chigh;unfold left in take;lia).
  pose proof (f_equal bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ ptrx cursorx)) as same_addr.
  rewrite !unsigned_lit in same_addr by assumption. subst actual. rewrite same in source.
  pose proof (CharNativeRepresentationAU.footprint _ _ _ _ _ _ _ _ _ _ handx heap) as hfp.
  pose proof (proj1 (GzipReadFieldsAU.status_fields _ _ _ _ (proj1 (proj1 handx)))) as ranges.
  assert (buffers:sbufs_cellsA m) by (unfold M.MemInvAo in opened;tauto). destruct buffers as ((old & original) & _).
  assert (whole:rw_cells psegsAUS mx io [CB 32769 old]).
  { eapply rw_cells_transport;[exact original|exact written|exact wm|].
    change (disjoint_from [(top-2352,top)] io 32769). cbn [disjoint_from];intuition lia. }
  assert (edits:GzCallAU.gz_stk_chgA psegsAUS lo (ac_sp F) m mx).
  { split;[exact wm|]. intros addr away. apply written. cbn [outside];intuition lia. }
  assert (runtime:C.gzc_rt_cellsA m) by (unfold M.MemInvAo in opened;tauto).
  assert (globals:C.gzc_glob_shzA m) by (unfold M.MemInvAo in opened;tauto).
  pose proof (@C.gzc_rt_frameA rc m mx lo (ac_sp F) runtime ltac:(lia) edits) as rt.
  pose proof (@C.gzc_glob_frameA rc m mx lo (ac_sp F) globals ltac:(lia) edits) as globalx.
  assert (ss:stk_shz0 psegsAUS m (ac_sp F) ARM_STACK_A /\ stk_shw psegsAUS m (ac_sp F) ARM_STACK_A)
    by (unfold M.MemInvAo in opened;tauto).
  destruct (@C.gzc_stksh_frameA rc m mx ARM_STACK_A lo (ac_sp F) (proj1 ss) (proj2 ss) ltac:(lia) ltac:(unfold ARM_STACK_A;lia) ltac:(lia) edits) as (ssx & _).
  destruct (BufferSourceAU.geometry false F R mx k ltac:(change (0<k<=32769);lia) area globalx) as (dz & dw & rd & wd).
  change (BufferSourceAU.ptr false) with io in *.
  destruct area as (rf & _ & image & shfp & _). fold lo in rf.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iinitFS.rw_cells_CB_sub mx io 32769 old 0 k ltac:(lia) ltac:(lia) ltac:(change (0+k<=32769);lia) whole) as dest.
  rewrite Z.add_0_r in dest. unfold k in dest;rewrite Nat2Z.id in dest.
  destruct (terminator mx R old k ltac:(lia) whole globalx image shfp) as (b & term & termfp & shadow & shadowfp).
  exists old. split;[exact original|]. unfold ready;fold k. exists (firstn (length bytes) old),b. split.
  - unfold GzipGetsCopyInputsAU.copy_pre_at;fold k. split;[exact source|]. split;[apply length_map|].
    split;[exact dest|]. refine (conj sz (conj dz (conj sw (conj dw (conj rt _))))).
    split;[unfold stk_shz0 in *;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub;[| | | | |exact ssx];unfold ARM_STACK_A;lia|].
    split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped;[exact stack|lia|lia|lia]|].
    split;[eapply rng_sub;[exact rf|lia|lia]|]. exact (conj rs (conj rd (conj ws wd))).
  - do 6 (split;[assumption|]). split;[lia|]. split;[exact floor_hi|]. split;[lia|]. split;[lia|].
    split;[unfold Native.nrl_geoA;rewrite parent in aligned;Z.div_mod_to_equations;intuition lia|].
    split;[split;[exact image|eapply rng_sub;[exact rf|lia|lia]]|].
    refine (conj valid (conj stack (conj countcell (conj cursorx (conj poscell (conj term _)))))).
    refine (conj termfp (conj shadow (conj shadowfp (conj handx (conj whole _))))).
    intros final changed.
      apply (kept (lm d lib) p g mx final top k blocks pbase ltac:(lia) block ltac:(lia) ltac:(lia) changed).
Qed.
End Input.
