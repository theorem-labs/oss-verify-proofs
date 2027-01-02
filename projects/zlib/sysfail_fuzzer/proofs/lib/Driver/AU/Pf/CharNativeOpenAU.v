(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeClientsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AFake_sm0gP RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface F_adepot ARepQ ASec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeAllocAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AFakeOkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AHeapP AInstance ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipStackCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeFrameAU CharNativeMarkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzPutcWalkP.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).


Section Fallback.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc + ofs))).


  Lemma open_exhausted (top:Z) :
    let fb:=top-64 in let sh:=shadow_of fb in
    ATOP+4096<=lo -> lo+4096<=top -> top+24<2^47 -> top mod 32=0 ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (top+24) -> stk psegsAUS m sh (sh+8) ->
    rng R lo (top+24-lo) -> rng R sh 8 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall m',mem_inv psegsAUS m' -> wmono psegsAUS m m' ->
      munch [(top-4096,top-4096+8);(top+16,top+24);(fb,fb+24);(sh,sh+8)] m m' ->
      rw_cells psegsAUS m' (top+16) [C8 (wz fb)] ->
      rw_cells psegsAUS m' fb [C8 (wz 0x41b58ab3);C8 (wz 0x1f1ee);C8 (wz AddrAUS.f_gzputc)] ->
      rw_cells psegsAUS m' sh (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243]) ->
      ev m' (pc 248) (mkR x1 (wz fb) x3 x4 x5 x6 x7 x8 (wz top) (wz (-15)) (wz 0x1f1ee) (wz AddrAUS.f_gzputc) (wz (-13)) x14 x15 x16 x17 (wz 0) x19 x20 (wz fb) (wz sh) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 100) (mkR x1 (wz top) x3 x4 x5 x6 x7 x8 (wz top) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    cbv zeta. intros LOW ROOM TOP AL MI ST SS RS SR RI K.
    pose proof (@RunDraw.atop_range rc) as ATR.
    set (fb:=top-64) in *. assert (FB: fb=top-64) by reflexivity.
    set (sh:=shadow_of fb) in *. assert (SH:sh=(fb/8)+SHB) by (unfold sh,shadow_of;rewrite Z.shiftr_div_pow2 by lia;reflexivity).
    assert (BD : AddrAUS.img_hi<=sh /\ sh+8<=fb) by (unfold SHB in *;Z.div_mod_to_equations;lia).
    destruct (GzipStackCells.range_word psegsAUS m lo (top+24) (top-4096) ST ltac:(lia) ltac:(lia)) as [old PROBE].
    eapply CharNativeFrameAU.exhausted;try solve [exact AL|exact MI|exact RI|exact PROBE|lia|solve_rng].
    intros m1 MU1 WM1 MI1 NEW.
    pose proof (A_dkitF.stk_wmonoA m m1 lo (top+24) ST ltac:(lia) WM1) as ST1.
    pose proof (A_dkitF.stk_wmonoA m m1 sh (sh+8) SS ltac:(lia) WM1) as SS1.
    eapply CharNativeMarkAU.from_mapped;try solve [eassumption|lia|solve_rng|Z.div_mod_to_equations;lia].
    all: change (shadow_of (top-64)) with sh;try solve [lia].
    - destruct ST1 as (L0 & H1 & CELLS). split;[lia|]. split;[lia|]. intros a IN. apply CELLS;lia.
    - destruct ST1 as (L0 & H1 & CELLS). split;[lia|]. split;[lia|]. intros a IN. apply CELLS;lia.
    - intros m2 MI2 WM2 MU2 P H S. eapply K;try eassumption.
      + exact (wmono_trans psegsAUS m m1 m2 WM1 WM2).
      + intros a OUT. cbn [outside fst snd] in OUT. rewrite MU2,MU1;cbn [outside fst snd];tauto.
  Qed.
End Fallback.

Section Grant.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc + ofs))).


  Lemma open_granted (top fb:Z) L st blocks (w0 w1 w2 :word) (junk:list byte) :
    let sh:=shadow_of fb in
    ATOP+4096<=lo -> lo<=top -> top+24<2^47 -> top mod 32=0 -> 0<fb ->
    AHeapP.AHEAP_P AInstance.AHI L R st (ABase.mkABlock (ABase.ABFake 0) fb 64::blocks) m ->
    rw_cells psegsAUS m fb [C8 w0;C8 w1;C8 w2;CB 32 junk;C8 (wz (AFake_iface.fflag L 0 fb))] ->
    rw_cells psegsAUS m sh [C8 (wz 0)] ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (top+24) -> rng R lo (top+24-lo) ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall m',mem_inv psegsAUS m' -> wmono psegsAUS m m' ->
      munch [(top+16,top+24);(fb,fb+24);(sh,sh+8)] m m' ->
      rw_cells psegsAUS m' (top+16) [C8 (wz fb)] ->
      rw_cells psegsAUS m' fb [C8 (wz 0x41b58ab3);C8 (wz 0x1f1ee);C8 (wz AddrAUS.f_gzputc)] ->
      rw_cells psegsAUS m' sh (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243]) ->
      ev m' (pc 248) (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz top) (wz (-15)) (wz 0x1f1ee) (wz AddrAUS.f_gzputc) (wz (-13)) x14 x15 x16 x17 (wz fb) x19 x20 (wz fb) (wz sh) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 100) (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz top) (wz fb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    cbv zeta. intros LOW ROOM TOP AL FPOS HP HEAD SHADOW MI ST RS RI K.
    pose proof (@RunDraw.atop_range rc) as ATR.
    pose proof (AFakeOkAU.afake_factsAU _ _ _ _ _ _ HP) as ((RF & RSH & _) & AM & FA8).
    pose proof HP as (_ & _ & _ & FAKE).
    pose proof (AFake_iface.afake_lb L _ m 0 fb 64 FAKE (or_introl eq_refl)) as
      (_ & _ & _ & FB64 & BEGIN & END & BLK & FTOP & _).
    pose proof (ABase.ablk_lin _ _ BLK) as (_ & _ & _ & F47).
    set (sh:=shadow_of fb) in *. assert (SH:sh=fb/8+SHB) by (unfold sh,shadow_of;rewrite Z.shiftr_div_pow2 by lia;reflexivity).
    assert (LOW_SH : 0<=sh /\ sh+8<2^47 /\ sh+8<=top+16) by (unfold SHB in *;Z.div_mod_to_equations;lia).
    assert (DATA_SH : sh+8<=fb \/ fb+64<=sh).
    { unfold amem_rng, HIGHMEM_LO, SHB in *. unfold AFake_iface.FAKESZ in *.
      Z.div_mod_to_equations;lia. }
    assert (RSLOT : rng R sh 8).
    { eapply rng_sub;[exact RSH| |];unfold AsanEmbed.shad,AsanEmbed.shlen,AsanEmbed.ASHOFF,AFake_iface.FAKESZ,SHB in *;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia. }
    eapply CharNativeFrameAU.granted;try solve [exact RI|lia].
    eapply CharNativeMarkAU.from_mapped;try solve [eassumption|lia|Z.div_mod_to_equations;lia|solve_rng].
    - destruct ST as (L0 & H1 & CELLS). split;[lia|]. split;[lia|]. intros a IN. apply CELLS;lia.
    - pose proof (stk_of_rw_cells psegsAUS _ _ _ HEAD) as (L0 & H1 & CELLS).
      cbn [cells_size csize] in *. split;[lia|]. split;[lia|]. intros a IN. apply CELLS;lia.
    - exact (stk_of_rw_cells psegsAUS _ _ _ SHADOW).
  Qed.
End Grant.

Section Ready.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc + ofs))).


  #[local] Abbreviation heap := (AMalloc_iface.AHEAP AInstanceFSAU.AI_SA).
  #[local] Abbreviation result := (AFake_sm0gP.sm0g_postP F_adepot.adepot_iface ARepQ.AQUAR ASec.ASEC_of).
  #[local] Notation aligned := (Z.land (sp-96) (2^64-32)).
  Lemma prepare L st blocks :
    let top:=aligned in
    heap L R st blocks m -> RtCellsA.rt_cellsA m -> mem_inv psegsAUS m -> stk psegsAUS m lo sp ->
    x4=wz ABase.ATP -> ATOP+4096<=lo -> lo+4224<=sp -> sp<2^47 -> sp<=ABase.al_top L -> sp mod 16=0 ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R lo (sp-lo) ->
    stk psegsAUS m (shadow_of (top-64)) (shadow_of (top-64)+8) -> rng R (shadow_of (top-64)) 8 ->
    (forall m0 junk m1 m2 fake t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
      let fb:=if fake=?0 then top-64 else fake in let local_sp:=if fake=?0 then fb else top in let sh:=shadow_of fb in
      munch [(sp-96,sp)] m m0 -> wmono psegsAUS m m0 ->
      rw_cells psegsAUS m0 (sp-96) (CharNativeFrameAU.char_save [x23;x22;x21;x20;x19;x18;x9;x8;x1] junk) ->
      result L R (pc 100) (wz top) x3 x4 (wz sp) (wz top) x18 x11 x10 x21 x22 (wz SHB) x24 x25 x26 x27 F fc st blocks lo m0
        (MS (mkR (pc 100) (wz top) x3 x4 t0 t1 t2 (wz sp) (wz top) (wz fake) a1 a2 a3 a4 a5 a6 a7 x18 x11 x10 x21 x22 (wz SHB) x24 x25 x26 x27 t3 t4 t5 t6) F (pc 100) fc None m1 (seg_rom psegsAUS)) ->
      mem_inv psegsAUS m2 -> wmono psegsAUS m1 m2 ->
      munch ((if fake=?0 then [(top-4096,top-4096+8)] else [])++[(top+16,top+24);(fb,fb+24);(sh,sh+8)]) m1 m2 ->
      rw_cells psegsAUS m2 (top+16) [C8 (wz fb)] ->
      rw_cells psegsAUS m2 fb [C8 (wz 0x41b58ab3);C8 (wz 0x1f1ee);C8 (wz AddrAUS.f_gzputc)] ->
      rw_cells psegsAUS m2 sh (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243]) ->
      wmono psegsAUS m m2 -> munch (CharNativeMemoryAU.entered (ABase.al_fake L) lo sp top fake) m m2 ->
      heap L R st (if fake=?0 then blocks else ABase.mkABlock (ABase.ABFake 0) fake 64::blocks) m2 ->
      CharNativeClientsAU.keeps_fake blocks m m2 ->
      (forall p b n, In (ABase.mkABlock (ABase.ABHeap p) b n) blocks -> 0<n /\
        (forall a,b<=a<b+n -> m2 (wz a)=m (wz a) /\ m2 (wz (shadow_of a))=m (wz (shadow_of a)))) ->
      rw_cells psegsAUS m2 (sp-72) [C8 x23;C8 x22;C8 x21;C8 x20;C8 x19;C8 x18;C8 x9;C8 x8;C8 x1] ->
      (fake<>0 -> let flag:=AFake_iface.fflag L 0 fake in
        0<=flag<fake /\ (flag+1<=sh \/ sh+8<=flag) /\ rng R flag 1 /\
        rw_cells psegsAUS m2 (fake+56) [C8 (wz flag)] /\ rw_cells psegsAUS m2 flag [C1 (Z_to_bv 8 1)]) ->
      ev m2 (pc 248) (mkR (pc 100) (wz local_sp) x3 x4 t0 t1 t2 (wz sp) (wz top) (wz (-15)) (wz 0x1f1ee) (wz AddrAUS.f_gzputc) (wz (-13)) a4 a5 a6 a7 (wz fake) x11 x10 (wz fb) (wz sh) (wz SHB) x24 x25 x26 x27 t3 t4 t5 t6)) ->
    ev m (wz AddrAUS.f_gzputc) (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    cbv zeta. intros H RT MI ST TP LOW DEP HI TOP AL RI RS SS SR K.
    pose proof (@RunDraw.atop_range rc) as ATR.
    set (top:=aligned) in *. assert (AB:sp-127<=top<=sp-96 /\ top mod 32=0).
    { unfold top. change (2^64-32) with 18446744073709551584. rewrite ShadowKitA.land_m32 by lia.
      Z.div_mod_to_equations;lia. }
    eapply CharNativeAllocAU.enter;try solve [eassumption|lia].
    intros m0 junk ms MU0 WM0 SV Qalloc.
    pose proof Qalloc as POST. destruct Qalloc as (fake & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & -> & MI1 & S1 & WM1 & MAP & MU1 & KEEP & CASE).
    assert (RPC : ret_pc (pc 100) = pc 100) by (apply ret_pc_even;[lia|reflexivity]).
    rewrite RPC in POST |- *.
    change (result L R (pc 100) (wz top) x3 x4 (wz sp) (wz top) x18 x11 x10 x21 x22 (wz SHB) x24 x25 x26 x27 F fc st blocks lo m0 (MS (mkR (pc 100) (wz top) x3 x4 t0 t1 t2 (wz sp) (wz top) (wz fake) a1 a2 a3 a4 a5 a6 a7 x18 x11 x10 x21 x22 (wz SHB) x24 x25 x26 x27 t3 t4 t5 t6) F (pc 100) fc None m1 (seg_rom psegsAUS))) in POST.
    pose proof (wmono_trans psegsAUS m m0 m1 WM0 WM1) as WM.
    pose proof (A_dkitF.stk_wmonoA m m1 lo sp ST ltac:(lia) WM) as STALL.
    assert (ST1:stk psegsAUS m1 lo (top+24)) by (exact (proj1 (stk_split psegsAUS m1 lo (top+24) sp STALL ltac:(lia)))).

    unfold CharNativeFrameAU.char_save in SV. pose proof SV as SV0.
    apply Startup_kit.rw_cells_app in SV0 as [_ SV0].
    change (rw_cells psegsAUS m0 (sp-96+24) [C8 x23;C8 x22;C8 x21;C8 x20;C8 x19;C8 x18;C8 x9;C8 x8;C8 x1]) in SV0.
    replace (sp-96+24) with (sp-72) in SV0 by lia.
    change (AHeapP.AHEAP_P AInstance.AHI L R st blocks m) in H. pose proof H as (_ & _ & _ & FAK).
    pose proof (proj1 FAK) as (_ & GLIN & FTOP & _). pose proof (ABase.ablk_lin _ _ GLIN) as (G0 & _ & _ & G47).
    assert (STSH:AsanEmbed.shad (ABase.al_fake L)+AsanEmbed.shlen AFake_iface.FAKESZ<=sp-72).
    { clear -ATR FTOP G0 LOW DEP. unfold AsanEmbed.shad,AsanEmbed.ASHOFF,AsanEmbed.shlen,AFake_iface.FAKESZ.
      rewrite !Z.shiftr_div_pow2 by lia. unfold AFake_iface.FAKESZ in *. Z.div_mod_to_equations;lia. }
    assert (TU:bv_unsigned (wz top)=top) by (rewrite Z_to_bv_unsigned;change (top mod (2^64)=top);apply Z.mod_small;lia).
    change (munch [(bv_unsigned (wz top)-208,bv_unsigned (wz top));(ABase.al_fake L,ABase.al_fake L+AFake_iface.FAKESZ);(AsanEmbed.shad (ABase.al_fake L),AsanEmbed.shad (ABase.al_fake L)+AsanEmbed.shlen AFake_iface.FAKESZ)] m0 m1) in MU1. rewrite TU in MU1.
    assert (SAVED:rw_cells psegsAUS m1 (sp-72) [C8 x23;C8 x22;C8 x21;C8 x20;C8 x19;C8 x18;C8 x9;C8 x8;C8 x1]).
    { eapply rw_cells_transport;[exact SV0|exact MU1|exact WM1|].
      cbn [disjoint_from fst snd cells_size csize]. clear -AB FTOP LOW DEP STSH. intuition lia. }
    assert (FORM:forall f m2,
        (f<>0 -> ABase.al_fake L<=f /\ f+64<=ABase.al_fake L+AFake_iface.FAKESZ) ->
        let b:=if f=?0 then top-64 else f in
        munch ((if f=?0 then [(top-4096,top-4096+8)] else [])++[(top+16,top+24);(b,b+24);(shadow_of b,shadow_of b+8)]) m1 m2 ->
        munch (CharNativeMemoryAU.entered (ABase.al_fake L) lo sp top f) m m2).
    { intros f m2 GR b LAST.
      eapply (CharNativeMemoryAU.setup_frame _ _ _ _ f m m0 m1 m2);try solve [eassumption|lia].
      unfold ABase.al_fake. Z.div_mod_to_equations;lia. }
    assert (PRES:forall f m2,
        (f<>0 -> ABase.al_fake L<=f /\ f+64<=ABase.al_fake L+AFake_iface.FAKESZ) ->
        let b:=if f=?0 then top-64 else f in
        munch ((if f=?0 then [(top-4096,top-4096+8)] else [])++[(top+16,top+24);(b,b+24);(shadow_of b,shadow_of b+8)]) m1 m2 ->
        forall p base n,In (ABase.mkABlock (ABase.ABHeap p) base n) blocks -> 0<n /\
          (forall a,base<=a<base+n -> m2 (wz a)=m (wz a) /\ m2 (wz (shadow_of a))=m (wz (shadow_of a)))).
    { intros f m2 GR b LAST.
      eapply (CharNativeMemoryAU.allocated_bytes L R st blocks m m2 lo sp top);try solve [exact H|lia|Z.div_mod_to_equations;lia].
      eapply CharNativeMemoryAU.entered_within;exact (FORM f m2 GR LAST). }
    assert (OLD:forall f m2,
       let b:=if f=?0 then top-64 else f in
       heap L R st (if f=?0 then blocks else ABase.mkABlock (ABase.ABFake 0) f 64::blocks) m2 ->
       munch ((if f=?0 then [(top-4096,top-4096+8)] else [])++[(top+16,top+24);(b,b+24);(shadow_of b,shadow_of b+8)]) m1 m2 ->
       CharNativeClientsAU.keeps_fake blocks m m2).
    { intros f m2 b AH2 LAST. eapply (CharNativeClientsAU.marked L R st blocks m m0 m1 m2 f lo sp top);try solve [eassumption|lia|Z.div_mod_to_equations;lia]. }
    destruct CASE as [(-> & AH & OCC)|(FP & FA & FB & AH & (w0 & w1 & w2 & rest & C) & SH)].
    - assert (SHPOS:AddrAUS.img_hi<=shadow_of (top-64)) by (unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
      assert (SS1:=A_dkitF.stk_wmonoA m m1 _ _ SS SHPOS WM).
      eapply open_exhausted;try solve [eassumption|exact (proj2 AB)|lia|solve_rng].
      intros m2 IM2 WM2 MU2 P2 H2 S2.
      assert (HP2:heap L R st blocks m2) by (eapply (CharNativeMemoryAU.marked_heap L R st blocks m1 m2 lo sp top 0);try solve [eassumption|lia|Z.div_mod_to_equations;lia]).
      eapply (K m0 junk m1 m2 0 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU0 WM0 SV POST IM2 WM2 MU2 P2 H2 S2).
      + exact (wmono_trans _ _ _ _ WM WM2).
      + exact (FORM 0 m2 ltac:(contradiction) MU2).
      + exact HP2.
      + exact (OLD 0 m2 HP2 MU2).
      + exact (PRES 0 m2 ltac:(contradiction) MU2).
      + eapply rw_cells_transport;[exact SAVED|exact MU2|exact WM2|].
        cbn [disjoint_from fst snd cells_size csize]. unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia.
        clear -AB ATR LOW DEP. Z.div_mod_to_equations;intuition lia.
      + contradiction.
    - replace (AsanEmbed.shad fake) with (shadow_of fake) in SH by (unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB;lia).
      eapply open_granted with (L:=L) (st:=st) (blocks:=blocks);try solve [eassumption|exact (proj2 AB)|lia|solve_rng].
      intros m2 IM2 WM2 MU2 P2 H2 S2.
      pose proof (K m0 junk m1 m2 fake t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MU0 WM0 SV POST IM2 WM2) as CONT.
      assert (NE: (fake=?0)=false) by (apply Z.eqb_neq;lia). rewrite NE in CONT.
      assert (B:ABase.al_fake L<=fake /\ fake+64<=ABase.al_fake L+AFake_iface.FAKESZ).
        { pose proof AH as (_ & _ & _ & FAK1). pose proof (AFake_iface.afake_lb L _ m1 0 fake 64 FAK1 (or_introl eq_refl)) as (_ & _ & _ & _ & BG & EN & _). clear -BG EN;lia. }
      pose proof (CharNativeMemoryAU.marked_heap L R st blocks m1 m2 lo sp top fake) as MARK. rewrite NE in MARK.
      assert (HP2:heap L R st (ABase.mkABlock (ABase.ABFake 0) fake 64::blocks) m2) by (apply MARK;try solve [eassumption|lia|Z.div_mod_to_equations;lia]).
      eapply (CONT MU2 P2 H2 S2).
      + exact (wmono_trans _ _ _ _ WM WM2).
      + pose proof (FORM fake m2 (fun _=>B)) as FX. rewrite NE in FX. exact (FX MU2).
      + exact HP2.
      + pose proof (OLD fake m2) as KE. rewrite NE in KE. exact (KE HP2 MU2).
      + pose proof (PRES fake m2 (fun _=>B)) as K0. rewrite NE in K0. exact (K0 MU2).
      + pose proof AH as (_ & _ & _ & FAKE). pose proof (AFake_iface.afake_lb L _ m1 0 fake 64 FAKE (or_introl eq_refl)) as (_ & _ & _ & _ & _ & _ & _ & FT & _).
        eapply rw_cells_transport;[exact SAVED|exact MU2|exact WM2|].
        cbn [disjoint_from fst snd cells_size csize]. unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia.
        clear -AB ATR LOW DEP FT. Z.div_mod_to_equations;intuition lia.
      + intros FNZ. pose proof AH as (_ & _ & _ & FAKE). pose proof (AFakeOkAU.afake_factsAU _ _ _ _ _ _ AH) as ((RF & _ & _) & AM & _).
        pose proof (AFake_iface.afake_lb L _ m1 0 fake 64 FAKE (or_introl eq_refl))
          as (_ & _ & _ & _ & BEG & END & _ & FT & pos & _ & _ & _ & FLAG).
        pose proof (AFake_iface.afake_flag L _ m1 0 fake 64 FAKE (or_introl eq_refl)) as F1.
        change (rw_cells psegsAUS m1 fake ([C8 w0;C8 w1;C8 w2;CB 32 rest]++[C8 (wz (AFake_iface.fflag L 0 fake))])) in C.
        apply Startup_kit.rw_cells_app in C as [_ PTR]. cbn [cells_size csize] in PTR.
        assert (SEP:AFake_iface.fflag L 0 fake+1<=shadow_of fake \/ shadow_of fake+8<=AFake_iface.fflag L 0 fake).
        { clear -AM FLAG BEG END ATR FT. unfold shadow_of,amem_rng,HIGHMEM_LO,SHB,AFake_iface.FAKESZ in *. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia. }
        split;[clear -FLAG BEG AM;unfold amem_rng,HIGHMEM_LO in AM;lia|]. split;[exact SEP|]. split.
        * eapply rng_sub;[exact RF| |];unfold AFake_iface.FAKESZ in *;clear -FLAG;lia.
        * split.
          -- eapply rw_cells_transport;[exact PTR|exact MU2|exact WM2|].
             cbn [disjoint_from fst snd cells_size csize]. unfold shadow_of,amem_rng,HIGHMEM_LO,SHB,AFake_iface.FAKESZ in AM |- *. rewrite Z.shiftr_div_pow2 by lia.
             clear -AM FT AB ATR G0 BEG END LOW DEP. unfold AFake_iface.FAKESZ in END. Z.div_mod_to_equations;intuition lia.
          -- eapply rw_cells_transport;[exact F1|exact MU2|exact WM2|].
             cbn [disjoint_from fst snd cells_size csize]. clear -FLAG BEG FT AB LOW DEP SEP. intuition lia.
  Qed.
End Ready.
