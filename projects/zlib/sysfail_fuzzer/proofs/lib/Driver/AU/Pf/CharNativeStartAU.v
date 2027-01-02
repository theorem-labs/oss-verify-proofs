(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst AddrEval Frame Cells Arr Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeEntryAU CharNativeModeAU CharNativeMemoryAU CharNativeRepresentationAU CharNativeOpenAU CharNativeClientsAU.
Import ListNotations.
Open Scope Z_scope.
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation heap:= (AMalloc_iface.AHEAP AInstanceFSAU.AI_SA).
Definition aligned sp:=Z.land (sp-96) (2^64-32).
Definition local_base top fake:=if fake=?0 then top-64 else fake.
Definition local_sp top fake:=if fake=?0 then local_base top fake else top.
Section Start.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32) (m:word->option BvBase.byte).
  Variables x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word.
  Local Notation ev mm ip regs := (evtF psegsAUS R Q (MS regs F ip fc None mm (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc+ofs))).
  Local Notation blocks LB LBL FK := (GzCallAU.gz_blocksA LB LBL FK).
  Local Notation live f bs := (if f=?0 then bs else ABase.mkABlock (ABase.ABFake 0) f 64::bs).
  Record frame L st d LB LBL FK lo sp p g fake mm : Prop := {
    f_heap : heap L R (psa_m st) (live fake (blocks LB LBL FK)) mm;
    f_handle : handle mm d LBL p g;
    f_memory : mem_inv psegsAUS mm;
    f_writable : wmono psegsAUS m mm;
    f_writes : munch (CharNativeMemoryAU.entered (ABase.al_fake L) lo sp (aligned sp) fake) m mm;
    f_previous : CharNativeClientsAU.keeps_fake (blocks LB LBL FK) m mm;
    f_registered : forall id b n,In (ABase.mkABlock (ABase.ABHeap id) b n) (blocks LB LBL FK) ->
      0<n /\ (forall a,b<=a<b+n -> mm (wz a)=m (wz a) /\ mm (wz (shadow_of a))=m (wz (shadow_of a)));
    f_pointer : rw_cells psegsAUS mm (aligned sp+16) [C8 (wz (local_base (aligned sp) fake))];
    f_header : rw_cells psegsAUS mm (local_base (aligned sp) fake)
      [C8 (wz 0x41b58ab3);C8 (wz 0x1f1ee);C8 (wz AddrAUS.f_gzputc)];
    f_shadow : rw_cells psegsAUS mm (shadow_of (local_base (aligned sp) fake))
      (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243]);
    f_saved : rw_cells psegsAUS mm (sp-72) [C8 x23;C8 x22;C8 x21;C8 x20;C8 x19;C8 x18;C8 x9;C8 x8;C8 x1];
    f_flag : fake<>0 -> let flag:=AFake_iface.fflag L 0 fake in let sh:=shadow_of (local_base (aligned sp) fake) in
      0<=flag<fake /\ (flag+1<=sh \/ sh+8<=flag) /\ rng R flag 1 /\
      rw_cells psegsAUS mm (fake+56) [C8 (wz flag)] /\ rw_cells psegsAUS mm flag [C1 (Z_to_bv 8 1)]
  }.
  Lemma enter resv ticks L st d LB LBL FK lo B sp p g c :
    let top:=aligned sp in
    0<=sp<2^64 -> 0<p -> handle m d LBL p g ->
    write_prekit44 AInstanceFSAU.AI_SA resv DriverCloseDepthA.depth ticks L R m st d LB LBL FK x1 (wz sp) x4 fc lo B ->
    (forall fake mm t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6,
      let fb:=local_base top fake in let sh:=shadow_of fb in let ls:=local_sp top fake in
      frame L st d LB LBL FK lo sp p g fake mm ->
      gz_mode g=GZ_WRITE -> gz_err g=0 \/ gz_again g<>0 ->
      ev mm (wz AddrAUS.f_gz_error) (mkR (pc 0x174) (wz ls) x3 x4 t0 t1 t2 (wz sp) (wz top)
        (wz p) (wz 0) (wz 0) (wz (-13)) a4 a5 a6 a7 (wz fake) (wz c) (wz p) (wz fb) (wz sh)
        (wz SHB) x24 x25 x26 x27 t3 t4 t5 t6)) ->
    (forall fake mm t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6,
      let fb:=local_base top fake in let sh:=shadow_of fb in let ls:=local_sp top fake in
      frame L st d LB LBL FK lo sp p g fake mm ->
      gz_mode g<>GZ_WRITE \/ (gz_err g<>0 /\ gz_again g=0) -> forall u v,
      ev mm (pc 0x2d0) (mkR (pc 100) (wz ls) x3 x4 t0 t1 t2 (wz sp) (wz top)
        (wz (-1)) u v (wz (-13)) a4 a5 a6 a7 (wz fake) (wz c) (wz p) (wz fb) (wz sh)
        (wz SHB) x24 x25 x26 x27 t3 t4 t5 t6)) ->
    ev m (wz AddrAUS.f_gzputc) (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz c) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros top SP POS H PRE OK FAIL.
    pose proof (CharNativeEntryAU.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
    assert (U:bv_unsigned (wz sp)=sp) by (rewrite Z_to_bv_unsigned;change (sp mod (2^64)=sp);now apply Z.mod_small).
    cbv zeta in EF. rewrite U in EF. fold (aligned sp) in EF. fold top in EF.
    destruct EF as (HP & RT & MI & ST & TP & LOW & ROOM & S47 & SPT & AL & RI & RS & SS & SR & S0).
    pose proof (CharNativeRepresentationAU.footprint L R (psa_m st) m d LB LBL FK p g H HP) as FP.
    eapply CharNativeOpenAU.prepare;try solve [eassumption].
    intros m0 junk m1 mm fake t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fb ls sh
           MU0 WM0 SAVE ALLOC IM WM2 MU2 PTR HEAD SHAD WM MU HP2 OLD KEEP SV FLAG.
    assert (H2:handle mm d LBL p g) by (eapply (CharNativeRepresentationAU.handle_kept m mm d LB LBL FK p g);eassumption).
    assert (FR:frame L st d LB LBL FK lo sp p g fake mm) by (constructor;assumption).
    eapply CharNativeModeAU.guard with (d:=d) (LBL:=LBL) (g:=g);
      try solve [eassumption].
    - exact (OK fake mm t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 FR).
    - exact (FAIL fake mm t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 FR).
  Qed.
End Start.
