(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcHeadAU CharNativeMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzFkwrInstSAU LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcBufferAU CharNativeClientsAU GzipPrintfNestedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Mem := CharNativeMemoryAU.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Definition updated (p:Z) (original latest:word->option byte) (a:word) :=
  if (p<=?bv_unsigned a) && (bv_unsigned a<?p+24) then latest a else original a.
Local Notation stores := GzipGetcBufferAU.stores.
Local Notation addr := LibBlkMapA.ab3_addr.
Local Notation size := LibBlkMapA.ab3_size.
Local Notation sh := ShadowA.shadow_of.
Local Notation ablock := GzCallAU.to_ablockS.
Local Lemma update_writes p m mm : munch [(p,p+24)] m (updated p m mm).
Proof.
  intros a out;unfold updated. cbn [outside fst snd] in out.
  destruct (Z.leb_spec p (bv_unsigned a)),(Z.ltb_spec (bv_unsigned a) (p+24));cbn;tauto.
Qed.

Local Lemma update_writable p m mm : wmono image m mm ->
  wmono image m (updated p m mm) /\ wmono image (updated p m mm) mm.
Proof.
  intros wm. split;intros a;specialize (wm a).
  all: unfold wview,updated in *;destruct ((p<=?bv_unsigned a) && (bv_unsigned a<?p+24));tauto.
Qed.
Section Release.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Variable resv : list (Z*Z).
Variable depth : Z.
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l => H.aresv_ok l resv) depth 0).

Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation blocks := GzCallAU.gz_blocksA.

Lemma block m d lib p g : handle m d lib p g ->
  exists k, In k lib /\ addr k=p /\ 248<=size k.
Proof.
  intros [[rep _] in_heap].
  destruct rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao &
    q1 & q2 & q3 & q4 & (k & map & at_p & extent) & _).
  exists k;split;[|tauto]. eapply GzStateAU.gz_in_heapA_blk;[exact in_heap|left;reflexivity|exact map].
Qed.

Lemma writes_ok k p bs top (X:Z->Prop) :
  In (ablock k) bs -> addr k=p -> 248<=size k -> (forall a,p<=a<p+24 -> X a) ->
  GzDpostSeqAU.gz_wfx_okA bs top top X [(p,p+24)].
Proof.
  intros listed at_p extent excluded. constructor;[|constructor]. right;split;cbn [fst snd].
  - exists k;split;[exact listed|lia].
  - exact excluded.
Qed.

Lemma before L R m mm st d lb lib fk ra sp tp fc lo bound k p :
  0<depth -> pre L R m st d lb lib fk ra sp tp fc lo bound ->
  In (ablock k) (blocks lb lib fk) -> addr k=p -> 248<=size k ->
  mem_inv image mm -> wmono image m mm ->
  pre L R (updated p m mm) st d lb lib fk ra sp tp fc lo bound.
Proof.
  intros deep orig listed at_p extent inv wm.
  pose proof orig as [(hp & _ & _ & _ & _ & sys & _ & _ & floor & mi & _) (_ & al & ra_even & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
  destruct (update_writable p m mm wm) as [forward _].
  assert (intact:mem_inv image (updated p m mm)).
  { intros a b. unfold updated. destruct ((p<=?bv_unsigned a) && (bv_unsigned a<?p+24));[apply inv|apply mi]. }
  change (ATOP+4096<=lo) in floor. pose proof (@RunDraw.atop_range rc) as atop.
  assert (stk':stk image (updated p m mm) lo (bv_unsigned sp)).
  { eapply A_dkitF.stk_wmonoA;[exact stack|lia|exact forward]. }
  pose proof (@GzDpostSeqAU.gz_call_pre_push_wA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA
    C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv) (C.gzc_aheap_wrA AI) (C.gzc_rauxv_wrA AI)
    (C.gzc_sched_wrA AI) (C.gzc_rt_wrA AI) (C.gzc_glob_wrA AI) (C.gzc_stksh_wrA AI) (C.gzc_locale_wrA AI)
    C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA (C.gzc_sys_wrA AI) (C.gzc_errno_wrA AI) C.gzc_sys_nextA C.gzc_errno_nextA
    C.gzc_sys_pushA C.gzc_errno_pushA depth 0 depth 0 L R m (updated p m mm) st d lb lib fk ra ra sp tp fc
    (bv_unsigned sp) lo bound (fun a=>p<=a<p+24) [(p,p+24)] orig deep ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(rewrite Z.sub_diag;reflexivity) ltac:(lia) ra_even (update_writes p m mm) forward
    (writes_ok k p _ _ _ listed at_p extent (fun _ h=>h)) intact stk') as preserved.
  now rewrite Z_to_bv_bv_unsigned in preserved.
Qed.

Lemma frame L R m first mm st d lb lib fk ra sp tp fc lo bound fb p k s0 s1 s2 s3 s4 s5 s6 s7 s8 :
  4224<=depth -> pre L R m st d lb lib fk ra sp tp fc lo bound ->
  In (ablock k) (blocks lb lib fk) -> addr k=p -> 248<=size k ->
  GzipGetcHeadAU.ready L R m first (ModelA.psa_m st) (blocks lb lib fk) (bv_unsigned sp) lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
  munch (stores p) first mm -> wmono image first mm -> mem_inv image mm ->
  GzipGetcHeadAU.ready L R (updated p m mm) mm (ModelA.psa_m st) (blocks lb lib fk) (bv_unsigned sp) lo fb
      ra s0 s1 s2 s3 s4 s5 s6 s7 s8.
Proof.
  intros deep orig listed at_p extent (alive & al64 & geo & beg & last & active & _ & mono & enter & clients &
    saved & hdr & marked & ptr) changes wm inv.
  pose proof orig as [(hp & _ & _ & _ & _ & sys & _ & _ & floor & _) _].
  change (ATOP+4096<=lo) in floor. destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp listed) as (base & sz & high).
  change (0<=addr k) in base;change (addr k+size k<=ATOP) in high.
  pose proof (AInstanceFSAU.AHI_hb_fake _ _ _ _ _ _ _ _ hp listed) as gap.
  change (addr k+size k<=B.al_fake L \/ B.al_fake L+AFake_iface.FAKESZ<=addr k) in gap.
  pose proof (H.AI_block AI _ _ _ _ _ _ _ _ hp listed) as (_ & (kb & _) & _).
  pose proof (B.ablk_disj_band _ _ kb) as off.
  pose proof (B.shad_in_band fb ltac:(pose proof (B.ablk_lin _ _ geo);lia)) as low_shadow.
  pose proof (B.shad_in_band (fb+56) ltac:(pose proof (B.ablk_lin _ _ geo);lia)) as high_shadow.
  rewrite !GzipPrintfNestedAU.shadow_base in low_shadow,high_shadow.
  replace (sh (fb+56)) with (sh fb+7) in high_shadow by (unfold sh,ShadowA.shadow_of;
    rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  change (snd (fst k)) with (addr k) in off. change (snd k) with (size k) in off.
  assert (wm0:wmono image m mm) by (eapply wmono_trans;eassumption).
  destruct (update_writable p m mm wm0) as [_ wm_final].
  repeat (split;[first [exact alive|exact al64|exact geo|exact beg|exact last]|]).
  split.
  { eapply C.gzc_aheap_wrA with (lo:=lo) (sp:=bv_unsigned sp) (W:=[(p,p+24)]).
    - exact active.
    - exact floor.
    - pose proof orig as [(_ & _ & _ & _ & sb & _) (_ & _ & _ & _ & cap & _)];lia.
    - eapply munch_weaken;[|exact changes]. intros z away;cbn [outside stores fst snd] in *;intuition lia.
    - exact wm.
    - apply (GzDpostSeqAU.wfx_wr_okA _ lo (bv_unsigned sp) _ (fun a=>p<=a<p+24) _ ltac:(lia)).
      apply (writes_ok k p);[right;exact listed|exact at_p|exact extent|auto]. }
  split;[exact inv|]. split;[exact wm_final|]. split.
  { intros a outside_frame. unfold updated. destruct (Z.leb_spec p (bv_unsigned a)),(Z.ltb_spec (bv_unsigned a) (p+24));cbn;try reflexivity.
    all: rewrite changes,enter;try reflexivity;try exact outside_frame;cbn [stores outside fst snd];intuition lia. }
  split.
  { intros cls b n a member within. destruct (clients cls b n a member within) as [ok sh_ok].
    split;unfold updated.
    all: match goal with |- ?mem ?x = _ => destruct (Z.leb_spec p (bv_unsigned x)),(Z.ltb_spec (bv_unsigned x) (p+24)) end;
      cbn;try reflexivity.
    all: rewrite changes;[assumption|cbn [stores outside fst snd];intuition lia]. }
  split;[|split;[|split]].
  all: eapply rw_cells_transport;[eassumption|exact changes|exact wm|].
  all: cbn [stores disjoint_from cells_size csize fst snd map Nat.add];intuition lia.
Qed.
End Release.
