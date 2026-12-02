(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Frame Walk Arr FP ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzGetsM GzBytesS GzipBufferedGets GzipBufferedRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetsOut43.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LayoutA GzCallAU GzWriteSAU GzRepsCAU GzStateAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA GzRhinvCAU A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsOneInputsAU GzipGetsMemchrAU
  GzipReadSourceAU GzipReadFieldsAU CharNativeRepresentationAU.
Import ListNotations.
Open Scope Z_scope.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Line := GzipBufferedGets.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation link := (wz (AddrAUS.f_gzgets+476)).
Local Notation cap g len := (Z.min (gz_have g) (len-1)).
Local Notation input g len := (Line.chunk g (len-1)).
Local Notation blocks F FB la lib := (GzCallAU.gz_blocksA (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))).
Local Notation heap F FB R s la lib m :=
  (H.AHEAP AI (ac_L F) R (ModelA.psa_m s) (blocks F FB la lib) m).
Local Notation opened F FB R d s m c la lib er :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er).

Definition window {rc:runConstT} R m p g len cursor :=
  AddrAUS.img_hi<=cursor /\ cursor+cap g len<=ATOP /\
  rw_cells psegsAUS m (p+8) [C8 (wz cursor)] /\
  Z.of_nat (length (input g len))=cap g len /\ Forall (fun v=>0<=v<256) (input g len) /\
  bytes_at psegsAUS m cursor (to_bytes (input g len)) /\ shz psegsAUS m cursor (cap g len) /\
  rng R cursor (cap g len) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m cursor (cap g len) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng R cursor (cap g len).

Section Window.
Context {rc:runConstT}.

Lemma source L R st lb lib fk m d p g len :
  H.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  gz_mode g=GZ_READ -> 0<gz_have g -> 1<len<=32768 -> exists cursor,window R m p g len cursor.
Proof.
  intros allocator hand mode occupied width.
  pose proof (proj1 (proj1 (proj2 (proj1 hand)) mode)) as rh.
  destruct (GzipReadSourceAU.output L R st lb lib fk m d p g (cap g len)
    allocator hand mode ltac:(lia)) as (_ & _ & _ & _ & _ & _ & _ &
    cursor & id & k & owned & mapped & start & end_ & ptr & bytes & shadow & rngsrc & win & rngwin).
  assert (member:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)).
  { apply in_or_app;left;apply in_map,in_or_app;right.
    eapply GzStateAU.gz_in_heapA_blk;[exact (proj2 hand)|right;exact owned|exact mapped]. }
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ allocator member) as (lo & _ & hi).
  change (AddrAUS.img_hi<=ab3_addr k) in lo. change (ab3_addr k+ab3_size k<=ATOP) in hi.
  assert (slice:input g len=GzipBufferedRead.bytes g (cap g len)).
  { unfold Line.chunk,GzGetsM.gz_x_avail,GzipBufferedRead.bytes.
    destruct (gz_out g) as [[id' data]|];[rewrite firstn_firstn,Nat.min_l by lia;reflexivity|now rewrite firstn_nil]. }
  pose proof (proj1 (GzipReadFieldsAU.status_fields _ _ _ _ (proj1 (proj1 hand)))) as fields.
  exists cursor. unfold window. split;[exact (Z.le_trans _ _ _ lo start)|]. split;[exact (Z.le_trans _ _ _ end_ hi)|]. split;[exact ptr|]. split.
  - apply Line.chunk_length;first [assumption|lia].
  - split;[apply GzGetsOut43.Forall_firstn43,GzGetsOut43.ub_avail43,GzBytesS.gz_ranges_bytes;exact fields|].
    rewrite slice. exact (conj bytes (conj shadow (conj rngsrc (conj win rngwin)))).
Qed.

Lemma opened_heap F FB R d s m c la lib er : opened F FB R d s m c la lib er -> heap F FB R s la lib m.
Proof.
  intros (_ & _ & _ & _ & _ & original & _). unfold GzCallAU.gz_blocksA. rewrite <-app_assoc. exact original.
Qed.

Theorem prepare F FB R d s m c idx e g p len :
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> dinv d ->
  SA_A43_proof.hslot43 d c idx e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  gz_mode g=GZ_READ -> 0<gz_have g -> 1<len<=32768 ->
  exists la lib er cursor,opened F FB R d s m c la lib er /\ handle m d lib p g /\ window R m p g len cursor.
Proof.
  intros original inv slot payload mode occupied width.
  destruct (GzipGetsOneInputsAU.selected_handle F FB R d s m c idx e g p original inv slot payload)
    as (la & lib & er & arm & hand).
  destruct (source _ _ _ _ _ _ _ _ _ _ len (opened_heap _ _ _ _ _ _ _ _ _ _ arm) hand mode occupied width)
    as (cursor & region). exists la,lib,er,cursor. exact (conj arm (conj hand region)).
Qed.

Lemma stack_preserves L R st lb lib fk m mx d p g first last :
  H.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  ATOP+4096<=first -> last<=2^47 -> munch [(first,last)] m mx -> wmono psegsAUS m mx ->
  H.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) mx /\ handle mx d lib p g.
Proof.
  intros allocator hand floor ceiling writes mono. split.
  - eapply H.AI_frame;[exact allocator|exact writes|exact mono|]. constructor;[|constructor].
    cbn [fst snd]. left;left;lia.
  - eapply (CharNativeRepresentationAU.handle_kept m mx d lb lib fk p g hand mono).
    intros id b n member. pose proof (H.AI_block_bounds AI _ _ _ _ _ _ allocator member) as (bl & _ & bh).
    pose proof (H.AI_block AI _ _ _ _ _ _ _ _ allocator member) as (positive & _).
    change (AddrAUS.img_hi<=b) in bl. change (b+n<=ATOP) in bh.
    split;[lia|]. intros x within. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
    assert (band:SHB<=shadow_of x<LayoutA.HIGHMEM_LO)
      by (unfold shadow_of,SHB,LayoutA.HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    split;apply writes;rewrite wa_unsigned by (unfold SHB,LayoutA.HIGHMEM_LO in *;lia);
      cbn [outside];unfold LayoutA.HIGHMEM_LO in band;intuition lia.
Qed.



Theorem run F FB R d s m c la lib er g p len cursor ms0 saved
    gp tp t0 t1 t2 s6 s7 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let top:=ac_s1 F in let sp:=wz (top-144) in let lo:=ac_lo F in
  actx_okA F -> ac_sp F=top+SAU_DS_FRAME -> fpA F R ->
  opened F FB R d s m c la lib er -> handle m d lib p g -> window R m p g len cursor ->
  gz_mode g=GZ_READ -> 0<gz_have g -> 1<len<=32768 -> p+248<=top-144 ->
  munch [(top-144,top)] m ms0 -> wmono psegsAUS m ms0 -> mem_inv psegsAUS ms0 -> stk psegsAUS ms0 lo (top-144) ->
  rw_cells psegsAUS ms0 (top-144) saved ->
  evtF psegsAUS R (fun ms=>exists u0 u1 u2 x1 x2 x3 x4 x5 x6 x7 u3 u4 u5 u6 mx,
    ms=MS (mkR link sp gp tp u0 u1 u2 (wz (len-1)) (wz (shadow_of (p+16)))
      (wz (GzipGetsMemchrAU.result cursor (input g len))) x1 x2 x3 x4 x5 x6 x7
      (wz p) (wz (p+8)) (wz (p+16)) (wz AddrAUS.d_sc_io) s6 s7 (wz cursor) (wz (shadow_of p))
      (wz (cap g len)) (wz (shadow_of (p+8))) u3 u4 u5 u6) fr link fc None mx (seg_rom psegsAUS) /\
    rw_cells psegsAUS mx (top-144) saved /\ handle mx d lib p g /\ heap F FB R s la lib mx /\
    bytes_at psegsAUS mx cursor (to_bytes (input g len)) /\
    munch [(top-2352,top)] m mx /\ wmono psegsAUS m mx /\ mem_inv psegsAUS mx /\ stk psegsAUS mx lo (top-144))
    (MS (mkR link sp gp tp t0 t1 t2 (wz (len-1)) (wz (shadow_of p+2))
      (wz cursor) (wz 10) (wz (cap g len)) a3 a4 a5 a6 a7
      (wz p) (wz (p+8)) (wz (p+16)) (wz AddrAUS.d_sc_io) s6 s7 (wz cursor) (wz (shadow_of p))
      (wz (cap g len)) (wz (shadow_of p+1)) t3 t4 t5 t6) fr (wz AddrAUS.f___interceptor_trampoline_memchr)
      fc None ms0 (seg_rom psegsAUS)).
Proof.
  intros top sp lo ok upper fp arm hand (cursorlo & cursorhi & ptr & _) mode occupied width apart entered wm valid free frame.
  pose proof ok as (_ & floor & room & ceiling & high & _ & _ & limit & _).
  unfold SAU_DS_FRAME,ARM_STACK_A in room,upper. fold lo in floor,room. fold top in upper.
  pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  assert (spv:bv_unsigned sp=top-144) by (unfold sp;apply unsigned_lit;lia).
  pose proof (opened_heap _ _ _ _ _ _ _ _ _ _ arm) as allocator.
  destruct (stack_preserves _ _ _ _ _ _ m ms0 d p g (top-144) top allocator hand ltac:(lia) ltac:(lia) entered wm)
    as (heap0 & hand0).
  destruct (source _ _ _ _ _ _ _ _ _ _ len heap0 hand0 mode occupied width) as
    (actual & actual_lo & actual_hi & actual_ptr & sized & ranged & bytes & clean & area & win & shfp).
  assert (ptr0:rw_cells psegsAUS ms0 (p+8) [C8 (wz cursor)]).
  { eapply rw_cells_transport;[exact ptr|exact entered|exact wm|]. cbn [disjoint_from cells_size csize]. intuition lia. }
  pose proof (f_equal (@bv_unsigned 64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ actual_ptr ptr0)) as same.
  rewrite !unsigned_lit in same by lia. subst actual.
  pose proof fp as (stackfp & _ & image & _).
  assert (stack_range:rng R lo (top-144-lo)).
  { eapply rng_sub;[exact stackfp|lia|lia]. }
  pose proof (GzipGetsMemchrAU.run AI _ _ _ _ ms0 cursor (cap g len) (input g len) lo sp gp tp t0 t1 t2
    (wz (len-1)) (wz (shadow_of (p+16))) a3 a4 a5 a6 a7
    (wz p) (wz (p+8)) (wz (p+16)) (wz AddrAUS.d_sc_io) s6 s7 (wz cursor) (wz (shadow_of p))
    (wz (cap g len)) (wz (shadow_of (p+8))) t3 t4 t5 t6 fr fc heap0 valid) as scan.
  rewrite spv in scan. specialize (scan free floor ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (eq_sym sized)
    ltac:(lia) ranged bytes clean win image stack_range area shfp).
  replace (shadow_of p+2) with (shadow_of (p+16)) by (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  replace (shadow_of p+1) with (shadow_of (p+8)) by (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  eapply evtF_mono;[exact scan|].
  intros ms (u0 & u1 & u2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 & mx &
    -> & changed & writable & valid' & free' & bytes' & heap').
  rewrite ?spv in changed,free'. exists u0,u1,u2,x1,x2,x3,x4,x5,x6,x7,u3,u4,u5,u6,mx. split;[reflexivity|].
  split.
  - eapply rw_cells_transport;[exact frame|exact changed|exact writable|]. cbn [disjoint_from];intuition lia.
  - assert (all:munch [(top-2352,top)] m mx).
    { intros a out. transitivity (ms0 a);[apply changed|apply entered];cbn [outside] in *;intuition lia. }
    pose proof (wmono_trans _ _ _ _ wm writable) as wm'.
    pose proof (proj2 (stack_preserves _ _ _ _ _ _ m mx d p g (top-2352) top allocator hand ltac:(lia) ltac:(lia) all wm')) as hand'.
    exact (conj hand' (conj heap' (conj bytes' (conj all (conj wm' (conj valid' free')))))).
Qed.
End Window.
